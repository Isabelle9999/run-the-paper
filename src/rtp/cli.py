"""Command-line entry: `uv run rtp <command>`."""

import contextlib
import json
import os
import platform
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import threading
from collections.abc import Mapping
from fractions import Fraction
from importlib import metadata
from pathlib import Path

from rtp import bench as benchmark
from rtp import contract, hash, migrate
from rtp.capture import child, graph
from rtp.gates import bundle, conformance, corpus, store
from rtp.run import child as runner
from rtp.run import record

ROOT = Path(__file__).resolve().parents[2]
TIMEOUT = 300  # seconds a capture child may run
CAPTURE = (
    "usage: rtp capture <id> <target> [--ports port=param,...] [--format binary32|binary64]"
    " [--lower log_softmax] [--at variant=option,...]"
)
CONFORM = (
    "usage: rtp conform <id> <target> [--ports port=param,...] [--format binary32|binary64]"
    " [--lower log_softmax | --black] [--at variant=option,...]"
)
BENCH = "usage: rtp bench [--freeze | --fresh]"

COMMANDS: dict[str, str] = {
    "schema": "the contract",
    "export": "the spec exporter",
    "vectors": "the vector suite",
    "capture": "graph capture",
    "conform": "the conformance checker",
    "gate": "the gates",
    "card": "method cards",
    "bench": "the benchmark",
}


def schema(out: Path) -> int:
    out.mkdir(parents=True, exist_ok=True)
    for name in contract.SCHEMAS:
        path = out / f"{name}.schema.json"
        path.write_text(contract.json_schema(name), encoding="utf-8", newline="\n")
        print(f"wrote {name}.schema.json")
    return 0


def lake(args: list[str]) -> tuple[int, str, str]:
    """Run lake in `lean/`: its exit code, standard output and standard error."""
    p = subprocess.run(
        ["lake", *args],
        cwd=ROOT / "lean",
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    return p.returncode, p.stdout, p.stderr


def binds(
    p: Path, h: str, model: type[contract.Vectors | contract.Verdict] = contract.Vectors
) -> bool:
    """whether a suite or a verdict on disk names spec hash `h`"""
    try:
        return migrate.load(p, model).specHash == h
    except (ValueError, TypeError):
        return False


def recorded(p: Path, h: str) -> bool:
    """whether a capture or a run record on disk names spec hash `h`"""
    try:
        if p.name.startswith("capture."):
            return migrate.load(p, graph.Capture).specHash == h
        return p.name.startswith("run.") and migrate.load(p, record.Run).specHash == h
    except (ValueError, TypeError):
        return False


def export(ids: list[str]) -> int:
    """Export the named specs, or every spec, to `artifacts/<name>/spec.<hash>.json`.

    The module is built first, since the exporter imports its `.olean`; `latest.json` names the
    new artifact, and the spec's earlier artifacts are removed: every other spec document and every
    suite that does not name the new hash. An unchanged spec keeps its suites, and `latest.json`
    keeps the default suite it named. The stored verdicts, captures and run records that do not name
    the new hash go with the suites. Unknown ids exit 2, a failed build or export exits 1.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    unknown = sorted(set(ids) - {e.id for e in entries})
    if unknown:
        print(f"rtp export: specs.json lists no spec {', '.join(unknown)}")
        return 2
    for e in entries:
        if ids and e.id not in ids:
            continue
        code, out, err = lake(["build", e.module])
        if code != 0:
            print(f"rtp export: lake build {e.module} failed\n{out}{err}")
            return 1
        code, out, err = lake(["exe", "rtp_export", e.id])
        if code != 0:
            print(f"rtp export: rtp_export {e.id} failed\n{err}")
            return 1
        try:
            spec = migrate.load(out, contract.Spec)
        except (ValueError, TypeError) as x:
            print(f"rtp export: the artifact of {e.id} is not a valid Spec\n{x}")
            return 1
        name = f"spec.{hash.hash_of(spec)}.json"
        folder = ROOT / "artifacts" / e.id.removeprefix("rtp:")
        folder.mkdir(parents=True, exist_ok=True)
        text = hash.canonical(spec.model_dump(mode="json")) + "\n"
        for old in folder.glob("spec.*.json"):
            if old.name != name:
                old.unlink()
        kept = []
        for old in folder.glob("vectors.*.json"):
            if binds(old, hash.hash_of(spec)):
                kept.append(old.name)
            else:
                old.unlink()  # a new spec hash binds no earlier suite
        for old in folder.glob(f"{bundle.STORE}/verdict.*.json"):
            if not binds(old, hash.hash_of(spec), contract.Verdict):
                old.unlink()  # nor an earlier verdict
        for old in folder.glob(f"{bundle.CAPTURES}/*"):
            if not recorded(old, hash.hash_of(spec)):
                old.unlink()  # nor the capture or the run it judged
        (folder / name).write_text(text, encoding="utf-8", newline="\n")
        try:
            before = json.loads((folder / "latest.json").read_text(encoding="utf-8"))
        except (OSError, ValueError):
            before = None
        latest = {"spec": name}
        if isinstance(before, dict) and before.get("vectors") in kept:
            latest["vectors"] = before["vectors"]  # the suite the unchanged spec still binds
        (folder / "latest.json").write_text(
            hash.canonical(latest) + "\n", encoding="utf-8", newline="\n"
        )
        print(f"wrote artifacts/{folder.name}/{name}")
    return 0


def width(v: contract.Vectors) -> Fraction:
    """The widest enclosure a suite writes, and zero when it writes none."""
    return max(
        (
            Fraction(hi) - Fraction(lo)
            for c in v.cases
            for o in c.outputs.values()
            for lo, hi in zip(o.lo, o.hi, strict=True)
        ),
        default=Fraction(0),
    )


def vectors(ids: list[str]) -> int:
    """Write the named specs' vector suites, or every spec's, to `artifacts/<name>/`.

    The executable prints one suite per line, the default assignment first; each is written as
    `vectors.<hash>.json`, the spec's earlier suites are removed but those a stored verdict of the
    spec names as its tolerance, a variant's suite that `rtp conform` wrote, or as the suite it is
    judged at, that of an assignment `rtp conform --at` wrote; `latest.json` names
    the spec and the default assignment's suite, and every suite prints its assignment, engine,
    number of cases and widest enclosure. Unknown ids exit 2, a failed build or run 1.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    unknown = sorted(set(ids) - {e.id for e in entries})
    if unknown:
        print(f"rtp vectors: specs.json lists no spec {', '.join(unknown)}")
        return 2
    for e in entries:
        if ids and e.id not in ids:
            continue
        code, out, err = lake(["build", e.module])
        if code != 0:
            print(f"rtp vectors: lake build {e.module} failed\n{out}{err}")
            return 1
        code, out, err = lake(["exe", "rtp_vectors", e.id])
        if code != 0:
            print(f"rtp vectors: rtp_vectors {e.id} failed\n{err}")
            return 1
        try:
            suites = [migrate.load(line, contract.Vectors) for line in out.splitlines()]
        except (ValueError, TypeError) as x:
            print(f"rtp vectors: a suite of {e.id} is not a valid Vectors\n{x}")
            return 1
        if not suites:
            print(f"rtp vectors: rtp_vectors {e.id} printed no suite")
            return 1
        folder = ROOT / "artifacts" / e.id.removeprefix("rtp:")
        folder.mkdir(parents=True, exist_ok=True)
        named = set()  # the suites the spec's stored verdicts are judged by
        for p in folder.glob(f"{bundle.STORE}/verdict.*.json"):
            with contextlib.suppress(ValueError, TypeError):
                w = migrate.load(p, contract.Verdict)
                if w.specHash == suites[0].specHash and w.tolerance is not None:
                    named.add(f"vectors.{w.tolerance.id}.json")
                if w.specHash == suites[0].specHash and w.at is not None:
                    named.add(f"vectors.{w.vectorsHash}.json")  # the suite it is judged at
        for old in folder.glob("vectors.*.json"):
            if old.name not in named:
                old.unlink()
        names = []
        for v in suites:
            names.append(f"vectors.{hash.hash_of(v)}.json")
            text = hash.canonical(v.model_dump(mode="json")) + "\n"
            (folder / names[-1]).write_text(text, encoding="utf-8", newline="\n")
            at = ",".join(f"{i.rpartition(':')[2]}={o}" for i, o in v.assignment.items())
            print(
                f"wrote artifacts/{folder.name}/{names[-1]} {at} {v.engine}"
                f" {len(v.cases)} cases width {width(v)}"
            )
        latest = {"spec": f"spec.{suites[0].specHash}.json", "vectors": names[0]}
        (folder / "latest.json").write_text(
            hash.canonical(latest) + "\n", encoding="utf-8", newline="\n"
        )
    return 0


def gate(ids: list[str]) -> int:
    """Gate the named specs, or every spec, and write each run to `artifacts/<name>/verdicts/`.

    Every finding prints its code, the file it is in, what is wrong, and the hint of its code; the
    corpus report prints after them, over every spec, and fails nothing. A judged spec with a
    finding exits 1, an unknown id 2.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    unknown = sorted(set(ids) - {e.id for e in entries})
    if unknown:
        print(f"rtp gate: specs.json lists no spec {', '.join(unknown)}")
        return 2
    bundles = [bundle.load(ROOT, e) for e in entries]
    found = 0
    for b in bundles:
        if ids and b.id not in ids:
            continue
        findings = [f for g in store.GATES for f in g(b)]
        for f in findings:
            print(f"{f.code} {f.path}: {f.message}")
            print(f"  hint: {store.hint(f.code)}")
        found += len(findings)
        print(f"wrote {store.write(b, findings).relative_to(ROOT).as_posix()}")
    for f in corpus.gate(bundles):
        print(f"report {f.code} {f.path}: {f.message}")
        print(f"  hint: {store.hint(f.code)}")
    return 1 if found else 0


UNSHARE = [
    "--user",
    "--map-root-user",
    "--mount",
    "--net",
    "--pid",
    "--fork",
    "--kill-child",
    "--mount-proc",  # the new pid namespace's proc alone
]
SYSTEM = ("/usr/lib", "/lib", "/lib64", "/dev/null", "/dev/urandom", "/proc")  # loader, libraries
HIDDEN = ("private", "artifacts", "schema", "lean", ".git")  # of a repository, masked
PIVOT = {"x86_64": 155, "aarch64": 41}  # pivot_root, which libc does not wrap
JAIL = """\
import ctypes, json, os, runpy, sys
c, n = ctypes.CDLL(None, use_errno=True), ctypes.c_long
c.mount.argtypes = [ctypes.c_char_p] * 3 + [ctypes.c_ulong, ctypes.c_char_p]
here, ro = os.getcwd(), (1).to_bytes(8, sys.byteorder) + bytes(24)  # mount_attr, rdonly set
kept, links, hidden, pivot = json.loads(sys.argv.pop(1))


def done(r, at):
    if r:
        raise OSError(ctypes.get_errno(), f"{os.strerror(ctypes.get_errno())}: {at}")


def mount(src, at, kind, flags, data):
    done(c.mount(src, at.encode(), kind, flags, data), at)


fds = [(os.open(p, os.O_PATH), os.path.isdir(p)) for p in kept]  # held before the root goes
mount(b"tmpfs", here, b"tmpfs", 6, b"mode=755")  # the new root, empty; nosuid, nodev
for (fd, folder), p in zip(fds, kept):
    os.makedirs(here + p if folder else os.path.dirname(here + p), exist_ok=True)
    if not folder:
        open(here + p, "x").close()
    mount(f"/proc/self/fd/{fd}".encode(), here + p, None, 4096 | 16384, None)  # bind, recursive
    os.close(fd)
for p in hidden:
    if os.path.isdir(here + p):
        mount(b"tmpfs", here + p, b"tmpfs", 6, b"mode=755")
os.makedirs(here + here)
os.chdir(here)
done(c.syscall(n(pivot), b".", b"."), "pivot_root")  # the old root stacked on the new
done(c.umount2(b".", 2), "the old root")  # detached
os.chdir("/")
for at, to in links:  # the links on the way to what is bound back
    if not os.path.lexists(at):
        os.makedirs(os.path.dirname(at), exist_ok=True)
        os.symlink(to, at)
done(c.syscall(n(442), n(-100), b"/", n(0x8000), ro, n(32)), "/")  # mount_setattr, recursive
mount(b"tmpfs", here, b"tmpfs", 6, b"mode=700")
os.unshare(os.CLONE_NEWUSER | os.CLONE_NEWNS)  # a new owner, the mounts locked
os.chdir(here)
sys.argv = sys.argv[1:]
os.write(int(sys.argv[1]), b"contained\\n")
runpy.run_path(sys.argv[0], run_name="__main__")
"""


def chain(p: Path) -> list[list[str]]:
    """every link met resolving a path, with what it reads"""
    out: list[list[str]] = []
    while q := next((a for a in [p, *p.parents][::-1] if a.is_symlink()), None):
        to = q.readlink()
        out.append([str(q), str(to)])
        p = Path(os.path.normpath(q.parent / to / p.relative_to(q)))
    return out


def view(script: Path, keep: list[Path], root: Path = ROOT) -> str:
    """What the jail shows on its empty root: the paths it binds back, the interpreter's file, its
    standard library and shared library, the site-packages it imports from, `SYSTEM`, the
    script's folder and `keep`, never a repository itself; the links on the way to them it makes
    again; the folders of `HIDDEN` it masks, of this repository and of the target's, where a
    folder bound back holds them; and this machine's number of `pivot_root`."""
    paths = sysconfig.get_paths()
    ps = [Path(sys.executable), *(Path(paths[k]) for k in ("stdlib", "purelib", "platlib"))]
    if sysconfig.get_config_var("Py_ENABLE_SHARED"):
        ps.append(Path(sysconfig.get_config_var("LIBDIR"), sysconfig.get_config_var("INSTSONAME")))
    ps = [p.absolute() for p in (*ps, *map(Path, SYSTEM), script.parent, *keep) if p.exists()]
    real = {Path(os.path.realpath(p)) for p in ps}
    kept = sorted(str(p) for p in real if not any(q != p and p.is_relative_to(q) for q in real))
    links = list(dict.fromkeys(tuple(x) for p in ps for x in chain(p)))
    hidden = list(dict.fromkeys(str(r / p) for r in (ROOT, root) for p in HIDDEN))
    return json.dumps([kept, links, hidden, PIVOT.get(platform.machine(), -1)])


def sandbox(
    script: Path,
    request: str,
    timeout: float = TIMEOUT,
    keep: list[Path] | None = None,
    root: Path = ROOT,
) -> tuple[int | None, str, str]:
    """Run a child script contained: its exit code, its result and its log.

    `python -I` with the request on standard input and the write end of a pipe as its one extra
    descriptor, whose number is its argument: the result is what it writes there, and standard
    output and standard error are its log, never read as a result. `unshare` starts it in a
    session of its own, with no controlling terminal, and in new user, mount, network and process
    namespaces with a proc of its own; there, before the script runs, its root is an empty file
    system onto which only what `view` names is bound back, read-only: the interpreter, the
    libraries it loads, two devices, its proc, the script's folder and the folders of `keep`, so
    no socket of the host, such as a session bus, no terminal and no file of the user or of the
    system is reached, nor a repository, whose suites, fixtures, checks and history hold the
    expected outputs; where a folder bound back holds the `HIDDEN` folders of this repository or
    of `root`, the target's, they are masked in turn; the old root is detached, every mount is
    made read-only, a fresh empty file
    system is mounted on its folder, the one writable path, its home and its temporary folder,
    and a user namespace nested in the first locks the mounts read-only. It and every process it
    starts have no network but a loopback that is down, and all of them die with `unshare`, which
    is killed at the timeout, the exit code then None. Where the namespaces or the mounts cannot
    be made, on a platform other than Linux, without `unshare`, or where the kernel refuses them,
    the script does not run and `OSError` says why.
    """
    jail = shutil.which("unshare") if sys.platform == "linux" else None
    if jail is None:
        raise OSError(f"the sandbox needs Linux namespaces and unshare, which {sys.platform} lacks")
    cmd = [jail, *UNSHARE, sys.executable, "-I", "-c", JAIL, view(script, keep or [], root)]
    r, w = os.pipe()
    got: list[bytes] = []
    with os.fdopen(r, "rb") as res, tempfile.TemporaryDirectory() as tmp:
        try:
            p = subprocess.Popen(
                [*cmd, str(script), str(w)],
                cwd=tmp,
                env={"HOME": tmp, "TMPDIR": tmp},
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                pass_fds=(w,),
                start_new_session=True,  # no terminal
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        finally:
            os.close(w)  # the child's alone
        reader = threading.Thread(target=lambda: got.append(res.read()))
        reader.start()
        with p:
            try:
                log, _ = p.communicate(request, timeout=timeout)
            except subprocess.TimeoutExpired:
                p.kill()  # the namespace goes with it
                p.communicate()
                log = None
        reader.join()
    if log is None:
        return None, "", f"no result within {timeout} s"
    head, _, result = got[0].decode("utf-8", "replace").partition("\n")
    if head != "contained":
        raise OSError(f"the sandbox cannot contain the child: {log.strip()[-500:]}")
    return p.returncode, result, log


def named[M: contract.Base](p: Path, model: type[M]) -> M:
    """a document of the store, refused under a name that is not its content hash"""
    doc = migrate.load(p, model)
    if p.name != f"{p.name.split('.')[0]}.{hash.hash_of(doc)}.json":
        raise ValueError(f"{p.name} does not name its content")
    return doc


Bound = tuple[Path, contract.Spec, contract.Vectors, contract.Target, dict[str, str]]


def reading(
    cmd: str, id: str, spec: contract.Spec, at: dict[str, str], kept: Path | None = None
) -> contract.Vectors | int:
    """The suite `rtp_vectors` writes for the assignment `at` names, by variant name or id, every
    other variant at its default, or the suite of it committed in `kept` when one is; or the exit
    code, printed: 2 for a variant the spec does not have, an option it does not list or the
    default assignment, 1 when there is no such suite or a committed one is unreadable."""
    vs = {v.id.rpartition(":")[2]: v for v in spec.variants}
    names = {k.rpartition(":")[2]: o for k, o in at.items()}
    unknown = sorted(set(names) - set(vs))
    bad = sorted(f"{n}={o}" for n, o in names.items() if n in vs and o not in vs[n].options)
    full = {v.id: names.get(n, v.default) for n, v in vs.items()}
    why = []
    if unknown:
        why.append(f"{id} has no variant {', '.join(unknown)}")
    if bad:
        why.append(f"{', '.join(bad)} names no option the spec lists")
    if full == {v.id: v.default for v in spec.variants}:
        why.append(f"{spelled(full)} is the default assignment, judged without --at")
    if why:
        print(f"{cmd}: {why[0]}")
        return 2
    for p in sorted(kept.glob("vectors.*.json")) if kept else []:
        try:
            c = named(p, contract.Vectors)
        except (ValueError, TypeError) as x:
            print(f"{cmd}: {p.name} is no suite: {' '.join(str(x).split())}")
            return 1
        if c.specHash == hash.hash_of(spec) and c.assignment == full:
            return c
    s = suite_of(id, spelled(names))
    if isinstance(s, str):
        print(f"{cmd}: {s}")
        return 1
    if s.specHash != hash.hash_of(spec) or s.assignment != full:
        print(f"{cmd}: the suite rtp_vectors writes for {spelled(names)} is not its")
        return 1
    return s


def bound(
    cmd: str,
    id: str,
    text: str,
    ports: dict[str, str],
    at: dict[str, str] | None = None,
    kept: bool = False,
) -> Bound | int:
    """What a capture or a run is made against: the spec's folder, its spec and default suite, or
    the suite of the assignment `at` names (`reading`; the committed one first when `kept`), the
    target and every input port with the argument it feeds; or the exit code, printed.

    An unknown id, port or target exits 2; torch missing or a spec without a suite exits 1.
    """
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    if id not in {e.id for e in entries}:
        print(f"{cmd}: specs.json lists no spec {id}")
        return 2
    try:
        version = metadata.version("torch")
    except metadata.PackageNotFoundError:
        print(f"{cmd}: torch is not installed; run uv sync --group capture")
        return 1
    folder = ROOT / "artifacts" / id.removeprefix("rtp:")
    try:
        latest = json.loads((folder / "latest.json").read_text(encoding="utf-8"))
        spec = named(folder / latest["spec"], contract.Spec)
        suite = named(folder / latest["vectors"], contract.Vectors)
    except (OSError, ValueError, TypeError, KeyError) as x:
        print(f"{cmd}: {id} has no exported spec with a default suite: {x!r}")
        return 1
    if suite.specHash != hash.hash_of(spec):
        print(f"{cmd}: {latest['vectors']} names another spec than {latest['spec']}")
        return 1
    names = [p.name for p in spec.signature.inputs + spec.signature.parameters]
    unknown = sorted(set(ports) - set(names))
    if unknown:
        print(f"{cmd}: {id} has no port {', '.join(unknown)}")
        return 2
    try:
        t = graph.target(text, ROOT, version)
    except ValueError as x:
        print(f"{cmd}: {x}")
        return 2
    if at is not None:
        got = reading(cmd, id, spec, at, folder if kept else None)
        if isinstance(got, int):
            return got
        suite = got
    return folder, spec, suite, t, {n: ports.get(n, n) for n in names}


def checkout(cmd: str, t: contract.Target, tmp: Path) -> tuple[Path, Path] | None:
    """The root and the file of a target: this repository's, or a clone at its commit in `tmp`."""
    if t.commit.startswith("sha256:"):
        return ROOT, ROOT / t.repository
    root = tmp / "repository"
    module, _, _ = t.entry.partition(":")
    clone = ["clone", "--quiet", "--no-checkout", t.repository, str(root)]
    for args in (clone, ["-C", str(root), "checkout", "--quiet", t.commit]):
        p = subprocess.run(["git", *args], capture_output=True, text=True, check=False)
        if p.returncode != 0:
            print(f"{cmd}: cannot check out {t.repository} at {t.commit}\n{p.stderr}")
            return None
    return root, root / (module.replace(".", "/") + ".py")


def inside(cmd: str, root: Path, file: Path) -> bool:
    """whether a target's folder lies inside its repository, so binding it back binds no root;
    printed when not"""
    if Path(os.path.realpath(root)).is_relative_to(os.path.realpath(file.parent)):
        print(f"{cmd}: a target must sit in a folder of its own inside the repository")
        return False
    return True


def captured(
    id: str,
    text: str,
    ports: dict[str, str],
    fmt: str,
    lowered: list[str],
    at: dict[str, str] | None = None,
) -> tuple[Path, graph.Capture] | int:
    """The capture of one target against a spec's default suite, or the suite of the assignment
    `at` names, and the spec's folder.

    The function is exported once per distinct shape of the suite's judged cases, at the first,
    and compared bit for bit with its own call on every judged case of the shape, in the sandbox,
    from a temporary clone at its commit for a repository target; a refused operator, a target
    that does not load or export or whose export differs from it on a case, named by its number
    from 1, and a child that does not finish are the capture's rejection.
    An unknown id or port exits 2; torch missing, a spec without a suite, a failed clone or
    adapter, a target at its repository's top folder, a sandbox that cannot contain the child, or
    a child result that does not read exits 1.
    """
    b = bound("rtp capture", id, text, ports, at)
    if isinstance(b, int):
        return b
    folder, spec, suite, t, ports = b
    shapes: dict[str, dict[str, object]] = {}
    later: dict[str, list[dict[str, object]]] = {}
    for k, c in enumerate(suite.cases, 1):  # counted as rtp_conform counts
        if c.outputs:  # a judged case
            key = hash.canonical({n: t.shape for n, t in c.inputs.items()})
            inputs: dict[str, object] = {n: t.model_dump(mode="json") for n, t in c.inputs.items()}
            if key in shapes:
                later[key].append({"case": k, "inputs": inputs})
            else:
                shapes[key], later[key] = {"case": k, "inputs": inputs}, []
    with tempfile.TemporaryDirectory() as tmp:
        co = checkout("rtp capture", t, Path(tmp))
        if co is None:
            return 1
        root, file = co
        if not inside("rtp capture", root, file):
            return 1
        code, out, err = lake(["exe", "rtp_conform", "adapter"])
        if code != 0:
            print(f"rtp capture: rtp_conform adapter failed\n{err}")
            return 1
        adapter = Path(tmp) / "adapter" / "adapter.py"  # a folder of its own, not the clone's
        adapter.parent.mkdir()
        adapter.write_text(out, encoding="utf-8")
        request = {
            "file": str(file),
            "function": t.entry.rpartition(":")[2],
            "root": str(root),
            "ports": ports,
            "format": fmt,
            "graphs": list(shapes.values()),
            "later": list(later.values()),
            "lower": lowered,
            "adapter": str(adapter),
        }
        try:
            keep = [adapter.parent, file.parent]  # the target's folder, never its root
            done, out, err = sandbox(
                Path(child.__file__), json.dumps(request), keep=keep, root=root
            )
        except OSError as x:
            print(f"rtp capture: {x}")
            return 1
    try:
        if done == 0:
            result = graph.lower(json.loads(out), fmt, lowered)
        else:
            why = err if done is None else f"the child exited {done}: {err.strip()[-500:]}"
            result = graph.Rejection(operator="sandbox", source="", reason=why)
        rejected = isinstance(result, graph.Rejection)
        cap = graph.Capture.model_validate(
            {
                "schemaVersion": contract.SCHEMA_VERSION,
                "specHash": hash.hash_of(spec),
                "vectorsHash": hash.hash_of(suite),
                "target": t,
                "format": fmt,
                "lowered": lowered,
                "ports": ports,
                "graphs": None if rejected else result,
                "rejection": result if rejected else None,
            }
        )
    except (ValueError, TypeError, KeyError, IndexError) as x:
        print(f"rtp capture: the child's result is no capture: {x!r}")
        return 1
    if cap.rejection is not None:
        r = cap.rejection
        print(f"rtp capture: rejected {r.operator} at {r.source or t.entry}: {r.reason}")
    return folder, cap


def capture(
    id: str,
    text: str,
    ports: dict[str, str],
    fmt: str,
    lowered: list[str],
    at: dict[str, str] | None = None,
) -> int:
    """Capture one target against a spec's default suite, or the suite of the assignment `at`
    names: `artifacts/<name>/captures/`."""
    made = captured(id, text, ports, fmt, lowered, **({"at": at} if at else {}))
    if isinstance(made, int):
        return made
    print(f"wrote {graph.write(*made).relative_to(ROOT).as_posix()}")
    return 0


def ran(
    id: str, text: str, ports: dict[str, str], fmt: str, at: dict[str, str] | None = None
) -> tuple[Path, record.Run] | int:
    """The run of one target on every case of a spec's default suite, or of the suite of the
    assignment `at` names, and the spec's folder.

    The target is called in the sandbox, from a temporary clone at its commit for a repository
    target; a target that does not load and a child that does not finish are the run's reason.
    Exits as `bound` does, and 1 on a failed clone, a target at its repository's top folder, a
    sandbox that cannot contain the child, or a child result that does not read.
    """
    b = bound("rtp conform", id, text, ports, at)
    if isinstance(b, int):
        return b
    folder, spec, suite, t, ports = b
    with tempfile.TemporaryDirectory() as tmp:
        co = checkout("rtp conform", t, Path(tmp))
        if co is None or not inside("rtp conform", *co):
            return 1
        request = {
            "file": str(co[1]),
            "function": t.entry.rpartition(":")[2],
            "root": str(co[0]),
            "ports": ports,
            "format": fmt,
            "cases": [
                {n: x.model_dump(mode="json") for n, x in c.inputs.items()} for c in suite.cases
            ],
        }
        try:
            keep = [co[1].parent]  # the target's folder, never its root
            done, out, err = sandbox(
                Path(runner.__file__), json.dumps(request), keep=keep, root=co[0]
            )
        except OSError as x:
            print(f"rtp conform: {x}")
            return 1
    try:
        if done == 0:
            raw = json.loads(out)
        else:
            raw = {
                "reason": err if done is None else f"the child exited {done}: {err.strip()[-500:]}"
            }
        return folder, record.record(spec, suite, t, raw, fmt, ports)
    except (ValueError, TypeError, KeyError, IndexError) as x:
        print(f"rtp conform: the child's result is no run: {x!r}")
        return 1


def said(v: contract.Verdict) -> str:
    """what a verdict says beyond its outcome: where it separates, or the assignment it matches"""
    if v.localization is not None:
        loc = v.localization
        at = "" if loc.clause is None else f" {loc.clause}"
        at += "".join(f" or {a}" for a in loc.alternatives or [])
        return f" at{at} node {loc.node}: {loc.code}"
    if v.assignment is not None:
        return " " + ",".join(f"{i.rpartition(':')[2]}={o}" for i, o in v.assignment.items())
    return f": {v.reason}" if v.reason is not None else ""


def conform(
    id: str,
    text: str,
    ports: dict[str, str],
    fmt: str,
    lowered: list[str],
    black: bool,
    at: dict[str, str] | None = None,
) -> int:
    """Judge one target against a spec and write each verdict to `artifacts/<name>/verdicts/`.

    The target is captured and, in a sandbox process of its own, run on every case of the default
    suite as a black box, or with `black` only run; the spec's module is built and `rtp_conform`
    judges the capture beside the run record, or the run record alone. A white verdict holds only
    where the run's outputs lie in the graph's enclosure, a check of the graph against the code's
    own outputs, not of good faith: the target runs in the process that writes each record and can
    write any values there. Every line it prints
    is loaded as a `Verdict` and written canonically as `verdict.<hash>.json`, with its outcome and
    where it separates or the assignment it matches. With `at`, an assignment other than the
    default, the cases are those of its suite (`reading`), written beside the spec as
    `vectors.<hash>.json` before `rtp_conform` judges at it. Nothing is written when a step fails:
    each record and that suite is removed again unless an earlier run wrote it. Exits as the
    capture or run does, and 1 when the build or `rtp_conform` fails or prints no verdict.
    """
    more = {"at": at} if at else {}
    first = (
        ran(id, text, ports, fmt, **more)
        if black
        else captured(id, text, ports, fmt, lowered, **more)
    )
    if isinstance(first, int):
        return first
    folder, made = first[0], [first[1]]
    if not black:  # the same target, its outputs as a black box
        second = ran(id, text, ports, fmt, **more)
        if isinstance(second, int):
            return second
        made.append(second[1])
    own = suite_of(id, spelled(at)) if at else None
    if isinstance(own, str) or (own and hash.hash_of(own) != made[0].vectorsHash):
        print(f"rtp conform: {own if isinstance(own, str) else 'the suite judged at moved'}")
        return 1
    paths, earlier = [], []
    for doc in made:
        kind = "run" if isinstance(doc, record.Run) else "capture"
        paths.append(folder / bundle.CAPTURES / f"{kind}.{hash.hash_of(doc)}.json")
        earlier.append(paths[-1].exists())
        if isinstance(doc, record.Run):
            record.write(folder, doc)
        else:
            graph.write(folder, doc)
    kept: list[Path] = []
    if own is not None:  # the suite judged at, which rtp_conform reads
        kept.append(folder / f"vectors.{hash.hash_of(own)}.json")
        earlier.append(kept[0].exists())
        text = hash.canonical(own.model_dump(mode="json")) + "\n"
        kept[0].write_text(text, encoding="utf-8", newline="\n")
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    found = judged(id, next(e.module for e in entries if e.id == id), *paths, at=at)
    verdicts = [] if isinstance(found, str) else found
    asked = [assigned(id, v) for v in verdicts if variant(v)]
    suites = [s for s in asked if isinstance(s, contract.Vectors)]
    why = [found] if isinstance(found, str) else [s for s in asked if isinstance(s, str)]
    if why:
        for p, was in zip(paths + kept, earlier, strict=True):
            if not was:
                p.unlink()
        print(f"rtp conform: {why[0]}")
        return 1
    for p in paths + kept:
        print(f"wrote {p.relative_to(ROOT).as_posix()}")
    for s in suites:
        p = folder / f"vectors.{hash.hash_of(s)}.json"
        text = hash.canonical(s.model_dump(mode="json")) + "\n"
        p.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {p.relative_to(ROOT).as_posix()}")
    (folder / bundle.STORE).mkdir(exist_ok=True)
    for v in verdicts:
        p = folder / bundle.STORE / f"verdict.{hash.hash_of(v)}.json"
        p.write_text(
            hash.canonical(v.model_dump(mode="json")) + "\n", encoding="utf-8", newline="\n"
        )
        print(f"wrote {p.relative_to(ROOT).as_posix()} {v.mode} {v.outcome}{said(v)}")
    return 0


def variant(v: contract.Verdict) -> bool:
    """whether a verdict is a variant judged against the enclosures of its own assignment's suite"""
    return v.outcome == "variant" and v.tolerance is not None and v.tolerance.source == "enclosure"


def spelled(a: Mapping[str, str | None]) -> str:
    """an assignment as `rtp_vectors` and `rtp_conform` read it, `name=option,...`"""
    return ",".join(f"{k.rpartition(':')[2]}={o}" for k, o in a.items())


def suite_of(id: str, pairs: str) -> contract.Vectors | str:
    """the suite `rtp_vectors` writes for the assignment `pairs` names; or why there is none"""
    code, out, err = lake(["exe", "rtp_vectors", id, pairs])
    if code != 0:
        return f"rtp_vectors {id} {pairs} failed\n{err}"
    try:
        return migrate.load(out, contract.Vectors)
    except (ValueError, TypeError) as x:
        return f"the suite of {pairs} is not a valid Vectors\n{x}"


def assigned(id: str, v: contract.Verdict) -> contract.Vectors | str:
    """the suite `rtp_vectors` writes for a variant verdict's assignment, refused unless it is the
    suite the verdict's tolerance names; or why there is none"""
    pairs = spelled(v.assignment or {})
    s = suite_of(id, pairs)
    if isinstance(s, str):
        return s
    if v.tolerance is None or hash.hash_of(s) != v.tolerance.id:
        return f"the suite of {pairs} is not the suite the verdict names"
    return s


def judged(
    id: str, module: str, path: Path, run: Path | None = None, *, at: dict[str, str] | None = None
) -> list[contract.Verdict] | str:
    """the verdicts `rtp_conform` prints for a capture beside the run record of its target, or for
    a run record alone, at the default assignment or the one `at` names, or why there are none"""
    code, out, err = lake(["build", module])
    if code != 0:
        return f"lake build {module} failed\n{out}{err}"
    rel = [Path(os.path.relpath(p, ROOT / "lean")).as_posix() for p in (path, run) if p]
    code, out, err = lake(["exe", "rtp_conform", id, *rel, *([spelled(at)] if at else [])])
    if code != 0:
        return f"rtp_conform {id} failed\n{err}"
    try:
        verdicts = [migrate.load(line, contract.Verdict) for line in out.splitlines()]
    except (ValueError, TypeError) as x:
        return f"a verdict of {id} is not a valid Verdict\n{x}"
    return verdicts or f"rtp_conform {id} printed no verdict"


Judged = tuple[
    graph.Capture | record.Run, list[record.Run], list[contract.Verdict], list[contract.Vectors]
]


def committed(c: contract.BenchCase, b: Bound) -> Judged | str | None:
    """The committed record a fresh run of a case is made on, the committed run each white
    verdict names beside it, the committed verdicts that name it and the committed suite each
    variant's tolerance names; none when no record is committed, or why the record, its verdicts,
    a run or a suite is refused. A record is the case's when it is of its mode and names the spec,
    the suite, the default one or that of the assignment the case is judged at, the target, the
    format, the ports and the lowering a fresh run names, and its verdicts are judged at the case's
    assignment; the `export` check makes each such record again."""
    folder, spec, suite, t, ports = b
    black = c.mode == "black"
    model: type[graph.Capture | record.Run] = record.Run if black else graph.Capture
    kind = "run" if black else "capture"
    want = (hash.hash_of(spec), hash.hash_of(suite), t, c.format, ports)
    hits: list[tuple[Path, graph.Capture | record.Run]] = []
    for p in sorted((folder / bundle.CAPTURES).glob(f"{kind}.*.json")):
        try:
            d = named(p, model)
        except (ValueError, TypeError) as x:
            return f"{p.name} is no {kind} record: {' '.join(str(x).split())}"
        lowered = [] if isinstance(d, record.Run) else d.lowered
        if (d.specHash, d.vectorsHash, d.target, d.format, d.ports) == want and lowered == c.lower:
            hits.append((p, d))
    if not hits:
        return None
    if len(hits) > 1:
        return f"{len(hits)} committed {kind} records are made on {c.target}"
    (p, doc), h = hits[0], hits[0][0].name.split(".")[1]
    found: list[contract.Verdict] = []
    for q in sorted((folder / bundle.STORE).glob("verdict.*.json")):
        try:
            v = named(q, contract.Verdict)
        except (ValueError, TypeError) as x:
            return f"{q.name} is no verdict: {' '.join(str(x).split())}"
        found += [v] if v.inputsHash == h else []
    if not found:
        return f"no committed verdict names {p.name}"
    if any(v.at != c.at for v in found):
        return f"a committed verdict of {p.name} is judged at another assignment than the case"
    beside: list[record.Run] = []
    for r in sorted({v.runHash for v in found if v.runHash}):
        q = folder / bundle.CAPTURES / f"run.{r}.json"
        try:
            beside.append(named(q, record.Run))
        except (OSError, ValueError, TypeError):
            return f"{q.name}, the run {p.name} is judged beside, is not committed"
    own: list[contract.Vectors] = []
    for v in filter(variant, found):
        q = folder / f"vectors.{v.tolerance.id if v.tolerance else ''}.json"
        try:
            own.append(named(q, contract.Vectors))
        except (OSError, ValueError, TypeError):
            return f"{q.name}, the suite a variant of {p.name} names, is not committed"
    return doc, beside, found, own


def fresh(c: contract.BenchCase, module: str) -> Judged | str:
    """the record of one case made as `rtp conform` makes it, a white capture beside a black run
    of its target, in a temporary folder rather than under `artifacts/`, the verdicts
    `rtp_conform` prints for it and each variant's suite, checked but not written; or the step
    that failed. A case judged at an assignment is judged at it, on its committed suite"""
    more = {"at": c.at} if c.at else {}
    made = (
        ran(c.spec, c.target, c.ports, c.format, **more)
        if c.mode == "black"
        else captured(c.spec, c.target, c.ports, c.format, list(c.lower), **more)
    )
    if isinstance(made, int):
        return f"exit {made}"
    docs: list[graph.Capture | record.Run] = [made[1]]
    if c.mode == "white":  # the same target, its outputs as a black box
        second = ran(c.spec, c.target, c.ports, c.format, **more)
        if isinstance(second, int):
            return f"exit {second}"
        docs.append(second[1])
    with tempfile.TemporaryDirectory() as tmp:
        paths = [
            record.write(Path(tmp), d) if isinstance(d, record.Run) else graph.write(Path(tmp), d)
            for d in docs
        ]
        found = judged(c.spec, module, *paths, at=c.at)
    if isinstance(found, str):
        return found
    asked = [assigned(c.spec, v) for v in found if variant(v)]
    why = next((s for s in asked if isinstance(s, str)), None)
    if why is not None:
        return why
    beside = [d for d in docs[1:] if isinstance(d, record.Run)]
    return docs[0], beside, found, [s for s in asked if isinstance(s, contract.Vectors)]


def rerun(
    c: contract.BenchCase, modules: dict[str, str], again: bool = False
) -> tuple[list[contract.Verdict] | str, str]:
    """the verdicts of one case: those committed beside the record a fresh run is made on, where
    that record is committed and `again` is not asked, and else those of a fresh run (`fresh`);
    each verdict held to every rule the conformance gate applies to a verdict over its record, the
    run beside a capture, the spec, the default suite or the suite of the assignment the case is
    judged at, and the variants' suites; or the step or the
    first rule that failed. Beside them, `committed` where they were read from committed records,
    else `fresh`."""
    if c.spec not in modules:
        return f"specs.json lists no spec {c.spec}", "fresh"
    cmd = "rtp conform" if c.mode == "black" else "rtp capture"
    b = bound(cmd, c.spec, c.target, c.ports, c.at or None, not again)
    if isinstance(b, int):
        return f"exit {b}", "fresh"
    latest = json.loads((b[0] / "latest.json").read_text(encoding="utf-8"))
    base = latest["vectors"].split(".")[1]  # the default suite's hash
    kept = None if again else committed(c, b)
    made = fresh(c, modules[c.spec]) if kept is None else kept
    how = "fresh" if kept is None else "committed"
    if isinstance(made, str):
        return made, how
    doc, beside, found, own = made
    suites: dict[str | None, object] = {
        hash.hash_of(s): s.model_dump(mode="json") for s in [b[2], *own]
    }
    rec = doc.model_dump(mode="json")
    held: dict[str, tuple[str, object]] = {
        f"{'run' if isinstance(r, record.Run) else 'capture'}.{hash.hash_of(r)}.json": (
            hash.hash_of(r),
            r.model_dump(mode="json"),
        )
        for r in [doc, *beside]
    }
    spec = b[1].model_dump(mode="json")
    seen: dict[tuple[str, str], list[tuple[str, object, str]]] = {}
    for v in found:
        d = v.model_dump(mode="json")
        says = conformance.evidence(d, held, c.target)[0]
        says += conformance.outcome(d, rec, suites, base, c.target)
        says += conformance.assignment(d, spec, c.target)
        says += conformance.at(d, spec, suites, c.target)
        says += conformance.localization(d, rec, c.target)
        says += conformance.alternatives(d, spec, c.target)
        says += conformance.tolerance(d, suites, c.target)
        says += conformance.contradiction(d, seen, f"verdict.{hash.hash_of(v)}.json", c.target)
        if says:
            return f"{says[0].code}: {says[0].message}", how
    return found, how


def freeze() -> int:
    """`rtp bench --freeze`: the manifest of every case file, and no case run"""
    try:
        text = benchmark.manifest(ROOT)
    except ValueError as x:
        print(f"rtp bench: {x}")
        return 1
    (ROOT / benchmark.MANIFEST).write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {benchmark.MANIFEST}")
    for name, d in json.loads(text).items():
        print(f"{name} {d}")
    return 0


def bench(args: list[str]) -> int:
    """Judge every frozen case and compare what its verdicts say with what it expects.

    A case or manifest problem prints and exits 1 before any case runs. Each case is read from
    its committed record and verdicts, or where none is committed or `--fresh` is given captured
    or run and judged by `rtp_conform` (`rerun`), and printed as one row: its name, the expected
    summaries, `==` or `!=`, the observed ones and `(committed)` or `(fresh)`; nothing is written
    under `artifacts/`. A case that differs exits 1.
    """
    if args == ["--freeze"]:
        return freeze()
    if args not in ([], ["--fresh"]):
        print(BENCH)
        return 2
    cases, problems = benchmark.frozen(ROOT)
    for p in problems:
        print(p)
    if problems:
        return 1
    entries = contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))
    modules = {e.id: e.module for e in entries}
    names = {n: n.removesuffix(".json") for n in cases}
    w = max(map(len, ["case", *names.values()]))
    print(f"{'case':<{w}} expected observed")
    differ = 0
    for n, c in cases.items():
        found, how = rerun(c, modules, args == ["--fresh"])
        same = benchmark.matches(c, found)
        differ += not same
        want = " | ".join(sorted(benchmark.expected(c)))
        got = " | ".join(sorted(benchmark.observed(c, found)))
        print(f"{names[n]:<{w}} {want} {'==' if same else '!='} {got} ({how})")
    print(f"{len(cases)} cases, {differ} differ")
    return 1 if differ else 0


def parse(
    args: list[str], usage: str
) -> tuple[list[str], dict[str, str], str, list[str], bool, dict[str, str] | None] | None:
    """The arguments of `rtp capture` or `rtp conform`, or none when it does not take them."""
    flags = {"--ports": "", "--format": "binary64", "--lower": "", "--at": ""}
    rest, black, i = [], False, 0
    while i < len(args):
        if args[i] in flags and i + 1 < len(args):
            flags[args[i]] = args[i + 1]
            i += 2
        elif args[i] == "--black" and usage == CONFORM:
            black, i = True, i + 1
        else:
            rest.append(args[i])
            i += 1
    pairs = [p.partition("=") for p in flags["--ports"].split(",") if p]
    at = [p.partition("=") for p in flags["--at"].split(",") if p]
    if (
        len(rest) != 2
        or flags["--format"] not in graph.DTYPES
        or flags["--lower"] not in ("", "log_softmax")
        or (black and flags["--lower"])  # a run lowers nothing
        or not all(eq and a and b for a, eq, b in pairs + at)
        or len({a for a, _, _ in at}) != len(at)
    ):
        print(usage)
        return None
    lowered = [flags["--lower"]] if flags["--lower"] else []
    asked = {a: b for a, _, b in at} or None
    return rest, {a: b for a, _, b in pairs}, flags["--format"], lowered, black, asked


def capture_args(args: list[str]) -> int:
    """`rtp capture` from its command line, or its usage and exit 2"""
    p = parse(args, CAPTURE)
    if p is None:
        return 2
    return capture(p[0][0], p[0][1], p[1], p[2], p[3], **({"at": p[5]} if p[5] else {}))


def conform_args(args: list[str]) -> int:
    """`rtp conform` from its command line, or its usage and exit 2"""
    p = parse(args, CONFORM)
    if p is None:
        return 2
    return conform(p[0][0], p[0][1], p[1], p[2], p[3], p[4], **({"at": p[5]} if p[5] else {}))


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] not in COMMANDS:
        print("usage: rtp <" + "|".join(COMMANDS) + "> [args]")
        return 2
    if args[0] == "schema":
        return schema(ROOT / "schema")
    if args[0] == "export":
        return export(args[1:])
    if args[0] == "vectors":
        return vectors(args[1:])
    if args[0] == "gate":
        return gate(args[1:])
    if args[0] == "capture":
        return capture_args(args[1:])
    if args[0] == "conform":
        return conform_args(args[1:])
    if args[0] == "bench":
        return bench(args[1:])
    print(f"rtp {args[0]}: not implemented yet ({COMMANDS[args[0]]} is missing)")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
