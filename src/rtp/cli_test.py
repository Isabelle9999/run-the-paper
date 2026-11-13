import json
import shutil
import subprocess
import tomllib
from pathlib import Path

import pytest

from rtp import cli, contract, hash
from rtp.contract_test import H, spec
from rtp.contract_test import vectors as suite
from rtp.gates import store

ROOT = Path(__file__).resolve().parents[2]


def test_no_args_prints_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main([]) == 2
    out = capsys.readouterr().out
    assert out.startswith("usage: rtp <")
    assert all(name in out for name in cli.COMMANDS)


def test_unknown_command_is_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["nope"]) == 2
    assert "usage:" in capsys.readouterr().out


def test_unimplemented_command_names_what_is_missing(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["capture"]) == 2
    assert "graph capture is missing" in capsys.readouterr().out


def test_schema_writes_one_file_per_model(tmp_path: Path) -> None:
    assert cli.schema(tmp_path) == 0
    assert sorted(p.name for p in tmp_path.iterdir()) == [
        "card.schema.json",
        "spec.schema.json",
        "vectors.schema.json",
        "verdict.schema.json",
    ]
    assert b"\r" not in (tmp_path / "spec.schema.json").read_bytes()  # lf on windows too


def test_schema_command_runs(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setattr(cli, "ROOT", tmp_path)
    assert cli.main(["schema"]) == 0
    assert (tmp_path / "schema" / "spec.schema.json").exists()


def entry(id: str = "rtp:grpo", module: str = "RunThePaper.Spec.GRPO") -> dict[str, object]:
    return {
        "id": id,
        "family": "grpo",
        "title": "t",
        "module": module,
        "declaration": "grpoLoss",
        "papers": [],
        "tags": [],
    }


def project(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, *entries: dict[str, object]) -> Path:
    monkeypatch.setattr(cli, "ROOT", tmp_path)
    (tmp_path / "specs.json").write_text(json.dumps(list(entries)), encoding="utf-8")
    return tmp_path / "artifacts"


def lake(seen: list[list[str]], build: int = 0, exe: tuple[int, str, str] | None = None) -> object:
    def run(args: list[str]) -> tuple[int, str, str]:
        seen.append(args)
        if args[0] == "build":
            return build, "built", ""
        return exe or (0, spec().model_dump_json() + "\n", "")

    return run


def test_export_writes_the_artifact_by_its_hash_and_names_it_latest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.export([]) == 0
    assert seen == [["build", "RunThePaper.Spec.GRPO"], ["exe", "rtp_export", "rtp:grpo"]]
    name = f"spec.{hash.hash_of(spec())}.json"
    assert sorted(p.name for p in (out / "grpo").iterdir()) == ["latest.json", name]
    text = (out / "grpo" / name).read_bytes()
    assert text == (hash.canonical(spec().model_dump(mode="json")) + "\n").encode()
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {"spec": name}
    assert cli.export([]) == 0  # again: byte for byte the same files
    assert sorted(p.name for p in (out / "grpo").iterdir()) == ["latest.json", name]
    assert (out / "grpo" / name).read_bytes() == text
    (out / "grpo" / "spec.old.json").write_text("an earlier spec\n", encoding="utf-8")
    assert cli.export([]) == 0  # a changed spec replaces the earlier artifact
    assert sorted(p.name for p in (out / "grpo").iterdir()) == ["latest.json", name]


def test_export_runs_only_the_named_specs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project(tmp_path, monkeypatch, entry("rtp:a", "RunThePaper.Spec.A"), entry("rtp:grpo"))
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.export(["rtp:grpo"]) == 0
    assert [args[1] for args in seen] == ["RunThePaper.Spec.GRPO", "rtp_export"]


def test_export_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.main(["export", "rtp:nope"]) == 2
    assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out
    assert seen == []


@pytest.mark.parametrize(
    ("build", "exe", "why"),
    [
        (1, None, "lake build RunThePaper.Spec.GRPO failed"),
        (0, (1, "", "rtp_export: no such module"), "rtp_export rtp:grpo failed"),
        (0, (0, "not json", ""), "is not a valid Spec"),
        (0, (0, "[]", ""), "is not a valid Spec"),
        (
            0,
            (0, json.dumps({**spec().model_dump(mode="json"), "family": "Grpo"}), ""),
            "is not a valid Spec",
        ),
    ],
    ids=["build fails", "exporter fails", "not json", "not an object", "not a spec"],
)
def test_export_writes_nothing_when_a_step_fails(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    build: int,
    exe: tuple[int, str, str] | None,
    why: str,
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], build, exe))
    assert cli.main(["export"]) == 1
    assert why in capsys.readouterr().out
    assert not out.exists()


def printed(*bounds: tuple[str, str]) -> str:
    """What rtp_vectors prints: one suite per line, each with its own enclosure, none for `("")`."""
    out = []
    for lo, hi in bounds:
        v = suite()
        enc = {"loss": {"shape": [], "lo": [lo], "hi": [hi]}} if lo or hi else {}
        v["cases"] = [{"inputs": {"logp": {"shape": [1], "data": ["1/2"]}}, "outputs": enc}]
        out.append(json.dumps(v) + "\n")
    return "".join(out)


def written(lines: str) -> list[tuple[str, contract.Vectors]]:
    """The suites of those lines, by the file name each is written as."""
    read = [contract.Vectors.model_validate_json(line) for line in lines.splitlines()]
    return [(f"vectors.{hash.hash_of(v)}.json", v) for v in read]


def test_vectors_writes_one_suite_per_assignment_and_names_the_default_latest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    lines = printed(("-1/3", "7"), ("0", "1/2"))
    monkeypatch.setattr(cli, "lake", lake(seen, exe=(0, lines, "")))
    assert cli.vectors([]) == 0
    assert seen == [["build", "RunThePaper.Spec.GRPO"], ["exe", "rtp_vectors", "rtp:grpo"]]
    (first, v), (second, _) = written(lines)
    assert sorted(p.name for p in (out / "grpo").iterdir()) == sorted(
        ["latest.json", first, second]
    )
    text = (out / "grpo" / first).read_bytes()
    assert text == (hash.canonical(v.model_dump(mode="json")) + "\n").encode()
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {
        "spec": f"spec.{H}.json",  # the document the suites name, by their own spec hash
        "vectors": first,  # the default assignment, which the executable prints first
    }


def test_vectors_replaces_the_suites_of_an_earlier_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, printed(("0", "1/2")), "")))
    assert cli.vectors([]) == 0
    name = written(printed(("0", "1/2")))[0][0]
    before = (out / "grpo" / name).read_bytes()
    assert cli.vectors([]) == 0  # again: byte for byte the same file
    assert (out / "grpo" / name).read_bytes() == before
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, printed(("0", "3")), "")))
    assert cli.vectors([]) == 0  # a changed suite replaces the earlier one
    assert [p.name for p in (out / "grpo").glob("vectors.*.json")] == [
        written(printed(("0", "3")))[0][0]
    ]


def test_exporting_a_spec_removes_the_suites_of_its_earlier_artifact(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, printed(("0", "1/2")), "")))
    assert cli.vectors([]) == 0
    monkeypatch.setattr(cli, "lake", lake([]))
    assert cli.export([]) == 0
    assert list((out / "grpo").glob("vectors.*.json")) == []
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {
        "spec": f"spec.{hash.hash_of(spec())}.json"
    }


def test_exporting_an_unchanged_spec_keeps_its_suites(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([]))
    assert cli.export([]) == 0
    h = hash.hash_of(spec())
    lines = "".join(
        json.dumps({**json.loads(line), "specHash": h}) + "\n"
        for line in printed(("0", "1/2"), ("0", "3")).splitlines()
    )
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, lines, "")))
    assert cli.vectors([]) == 0
    names = sorted(n for n, _ in written(lines))
    first = written(lines)[0][0]
    (out / "grpo" / "vectors.bad.json").write_text("not json\n", encoding="utf-8")
    monkeypatch.setattr(cli, "lake", lake([]))
    assert cli.export([]) == 0  # the same spec hash: its suites stay, an unreadable one goes
    assert sorted(p.name for p in (out / "grpo").glob("vectors.*.json")) == names
    latest = json.loads((out / "grpo" / "latest.json").read_text())
    assert latest == {"spec": f"spec.{h}.json", "vectors": first}
    (out / "grpo" / "latest.json").write_text("not json\n", encoding="utf-8")
    assert cli.export([]) == 0  # a latest.json with no reading names no suite
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {"spec": f"spec.{h}.json"}
    assert sorted(p.name for p in (out / "grpo").glob("vectors.*.json")) == names


def test_exporting_an_edited_module_removes_the_suites_of_the_earlier_text(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    s = spec()
    s.lean.source = "a" * 64
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, s.model_dump_json() + "\n", "")))
    assert cli.export([]) == 0
    h = hash.hash_of(s)
    line = json.dumps({**json.loads(printed(("0", "1/2"))), "specHash": h}) + "\n"
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, line, "")))
    assert cli.vectors([]) == 0
    assert len(list((out / "grpo").glob("vectors.*.json"))) == 1
    s.lean.source = "b" * 64  # the same records, another module text
    assert hash.hash_of(s) != h
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, s.model_dump_json() + "\n", "")))
    assert cli.export([]) == 0
    assert list((out / "grpo").glob("vectors.*.json")) == []
    assert json.loads((out / "grpo" / "latest.json").read_text()) == {
        "spec": f"spec.{hash.hash_of(s)}.json"
    }


def test_vectors_prints_the_maximal_width_of_every_suite(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, entry())
    lines = printed(("-1/3", "7"), ("0", "1/2"), ("", ""))
    monkeypatch.setattr(cli, "lake", lake([], exe=(0, lines, "")))
    assert cli.vectors([]) == 0
    said = capsys.readouterr().out.splitlines()
    assert [line.split(" cases width ")[1] for line in said] == ["22/3", "1/2", "0"]
    assert all("lengthNorm=token lean_interval 1 cases" in line for line in said)


def test_vectors_runs_only_the_named_specs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project(tmp_path, monkeypatch, entry("rtp:a", "RunThePaper.Spec.A"), entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen, exe=(0, printed(("0", "1/2")), "")))
    assert cli.vectors(["rtp:grpo"]) == 0
    assert [args[1] for args in seen] == ["RunThePaper.Spec.GRPO", "rtp_vectors"]


def test_vectors_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, entry())
    seen: list[list[str]] = []
    monkeypatch.setattr(cli, "lake", lake(seen))
    assert cli.main(["vectors", "rtp:nope"]) == 2
    assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out
    assert seen == []


@pytest.mark.parametrize(
    ("build", "exe", "why"),
    [
        (1, None, "lake build RunThePaper.Spec.GRPO failed"),
        (0, (1, "", "rtp_vectors: rtp_vectors links no spec"), "rtp_vectors rtp:grpo failed"),
        (0, (0, "not json\n", ""), "is not a valid Vectors"),
        (0, (0, json.dumps({**suite(), "engine": "lean_float"}) + "\n", ""), "not a valid Vectors"),
        (0, (0, "", ""), "printed no suite"),
    ],
    ids=["build fails", "executable fails", "not json", "not a suite", "no line printed"],
)
def test_vectors_writes_nothing_when_a_step_fails(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    build: int,
    exe: tuple[int, str, str] | None,
    why: str,
) -> None:
    out = project(tmp_path, monkeypatch, entry())
    monkeypatch.setattr(cli, "lake", lake([], build, exe))
    assert cli.main(["vectors"]) == 1
    assert why in capsys.readouterr().out
    assert not out.exists()


def listed() -> list[dict[str, object]]:
    """The entries of the committed specs.json, as the gate command reads them."""
    entries: list[dict[str, object]] = json.loads((ROOT / "specs.json").read_text(encoding="utf-8"))
    return entries


def copied(tmp_path: Path) -> Path:
    """The committed artifacts of the first spec, in a tree of their own: a bundle that gates."""
    name = str(listed()[0]["id"]).removeprefix("rtp:")
    folder = tmp_path / "artifacts" / name
    shutil.copytree(ROOT / "artifacts" / name, folder)
    return folder


def report(folder: Path) -> store.Report:
    p = next((folder / store.STORE).glob("gate.*.json"))
    return store.Report.model_validate_json(p.read_text(encoding="utf-8"))


def tamper(folder: Path) -> None:
    """One character of the committed spec document: the file no longer names its content."""
    p = next(folder.glob("spec.*.json"))
    p.write_text(p.read_text(encoding="utf-8").replace("Group", "group", 1), encoding="utf-8")


def test_gate_writes_a_report_whose_spec_hash_is_the_spec_s_content_hash(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project(tmp_path, monkeypatch, *listed())
    folder = copied(tmp_path)
    assert cli.gate([]) == 0
    named = json.loads((folder / "latest.json").read_text(encoding="utf-8"))["spec"]
    r = report(folder)
    assert r.specHash == named.split(".")[1]
    suites = {p.name for p in folder.glob("vectors.*.json")}
    assert suites  # the committed suites are judged with the spec
    assert set(r.judged) == {"latest.json", named, *suites}
    assert r.findings == []


def test_gate_prints_a_repair_hint_for_every_finding(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    tamper(copied(tmp_path))
    assert cli.gate([]) == 1
    lines = capsys.readouterr().out.splitlines()
    heads = [i for i, line in enumerate(lines) if not line.startswith(("  hint: ", "wrote "))]
    for i in heads:
        code = lines[i].removeprefix("report ").split(" ")[0]
        assert lines[i + 1] == f"  hint: {store.hint(code)}"
    assert len(heads) * 2 + 1 == len(lines)  # every finding its hint, and the one report written


def test_gate_fails_on_a_tampered_spec_artifact_with_binding_findings(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    folder = copied(tmp_path)
    assert cli.main(["gate"]) == 0
    before = report(folder)
    capsys.readouterr()
    tamper(folder)
    assert cli.main(["gate"]) == 1
    assert "binding/content" in capsys.readouterr().out
    r = report(folder)
    assert {f.code for f in r.findings} == {"binding/content", "binding/spec-hash"}
    named = [f.path for f in r.findings if f.code == "binding/spec-hash"]
    assert all(p.startswith(f"artifacts/{folder.name}/vectors.") for p in named)  # the suites
    assert r.inputsHash != before.inputsHash  # the run is bound to what it judged
    assert all(f.path.startswith("artifacts/") and f.hint for f in r.findings)


def test_gate_fails_on_a_latest_document_with_no_canonical_form(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    folder = copied(tmp_path)
    named = json.loads((folder / "latest.json").read_text(encoding="utf-8"))["spec"]
    for text in ('{"spec":1.5}', f'{{"card":0.5,"spec":"{named}"}}', '{"spec":"\\ud800"}'):
        (folder / "latest.json").write_text(text + "\n", encoding="utf-8", newline="\n")
        assert cli.main(["gate"]) == 1
        assert f"schema/invalid artifacts/{folder.name}/latest.json" in capsys.readouterr().out
        assert {f.code for f in report(folder).findings} >= {"schema/invalid"}


def test_gate_judges_only_the_named_specs(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    out = project(tmp_path, monkeypatch, *listed(), entry("rtp:a", "RunThePaper.Spec.A"))
    folder = copied(tmp_path)
    assert cli.gate([str(listed()[0]["id"])]) == 0
    assert sorted(p.name for p in out.iterdir()) == [folder.name]  # rtp:a was not judged
    assert cli.gate([]) == 1  # rtp:a has no artifacts folder
    assert {f.code for f in report(out / "a").findings} == {"schema/missing"}


def test_gate_reports_the_corpus_without_failing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    project(tmp_path, monkeypatch, *listed())
    copied(tmp_path)
    assert cli.gate([]) == 0
    out = capsys.readouterr().out
    assert "report corpus/missing specs.json: no spec covers" in out


def test_gate_refuses_an_unknown_id(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    out = project(tmp_path, monkeypatch, *listed())
    assert cli.main(["gate", "rtp:nope"]) == 2
    assert "specs.json lists no spec rtp:nope" in capsys.readouterr().out
    assert not out.exists()


def test_lake_runs_in_the_lean_folder(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(cli, "ROOT", tmp_path)
    calls: list[tuple[list[str], Path]] = []

    def run(cmd: list[str], **kw: object) -> subprocess.CompletedProcess[str]:
        calls.append((cmd, Path(str(kw["cwd"]))))
        return subprocess.CompletedProcess(cmd, 3, "out", "err")

    monkeypatch.setattr(subprocess, "run", run)
    assert cli.lake(["build", "M"]) == (3, "out", "err")
    assert calls == [(["lake", "build", "M"], tmp_path / "lean")]


def test_specs_json_is_valid() -> None:
    contract.specs((cli.ROOT / "specs.json").read_text(encoding="utf-8"))


def test_the_exporter_writes_the_contract_s_schema_version() -> None:
    text = (cli.ROOT / "lean/RunThePaper/Artifact/Export.lean").read_text(encoding="utf-8")
    assert f'def schemaVersion : String := "{contract.SCHEMA_VERSION}"' in text


def test_the_lean_package_has_the_project_s_version() -> None:
    project = tomllib.loads((cli.ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    lake = tomllib.loads((cli.ROOT / "lean/lakefile.toml").read_text(encoding="utf-8"))
    assert lake["version"] == project["project"]["version"]
