import hashlib
import shutil
from pathlib import Path

from rtp import contract, hash
from rtp.gates import (
    binding,
    bundle,
    conformance,
    corpus,
    provenance,
    schema,
    store,
    structure,
    vectors,
)
from rtp.gates.bundle import Finding

ROOT = Path(__file__).resolve().parents[3]
HEX = "a" * 64


def entry() -> contract.SpecEntry:
    """The first entry of specs.json: the spec whose committed artifacts the runs judge."""
    return contract.specs((ROOT / "specs.json").read_text(encoding="utf-8"))[0]


def copied(tmp_path: Path) -> Path:
    """The committed artifacts of that spec, in a tree of their own; artifacts/ is never edited."""
    name = entry().id.removeprefix("rtp:")
    folder = tmp_path / "artifacts" / name
    shutil.copytree(ROOT / "artifacts" / name, folder)
    return folder


def spec_path(folder: Path) -> Path:
    """The one spec document of the folder; a second one would make the pick an order's."""
    found = list(folder.glob("spec.*.json"))
    assert len(found) == 1, found
    return found[0]


def retitle(folder: Path) -> None:
    """One character of the spec document: the same files, one of them no longer what it was."""
    p = spec_path(folder)
    p.write_text(p.read_text(encoding="utf-8").replace("Group", "group", 1), encoding="utf-8")


def store_folder(folder: Path) -> Path:
    out = folder / store.STORE
    out.mkdir(exist_ok=True)
    return out


def test_the_report_binds_to_the_hash_of_every_file_it_judged(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    beside = store_folder(folder) / f"verdict.{HEX}.json"
    beside.write_text("{}\n", encoding="utf-8", newline="\n")
    r = store.report(bundle.load(tmp_path, entry()), [])
    assert (r.schemaVersion, r.id, r.findings) == (contract.SCHEMA_VERSION, entry().id, [])
    stored = f"{store.STORE}/{beside.name}"
    files = [
        p for d in (folder, folder / store.STORE, folder / bundle.CAPTURES) for p in d.iterdir()
    ]
    files = [
        p
        for p in files
        if p.is_file() and not (p.parent.name == store.STORE and p.name.startswith("gate."))
    ]
    assert set(r.judged) == {p.relative_to(folder).as_posix() for p in files} | {stored}
    assert "latest.json" in r.judged
    assert store.STORE not in r.judged  # a subfolder is no file of the spec
    assert stored in r.judged  # a verdict of the store is judged
    for name, digest in r.judged.items():
        assert digest == hashlib.sha256((folder / name).read_bytes()).hexdigest()
    assert r.inputsHash == hash.sha256(hash.canonical(r.judged))
    assert r.specHash == spec_path(folder).name.split(".")[1]


def test_the_report_is_written_canonically_under_the_verdicts_folder(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    b = bundle.load(tmp_path, entry())
    f = Finding("schema/kind", "artifacts/grpo/notes.json", "the name names no artifact kind")
    p = store.write(b, [f])
    assert p == folder / store.STORE / f"gate.{store.report(b, []).inputsHash}.json"
    text = p.read_text(encoding="utf-8")
    r = store.Report.model_validate_json(text)
    assert text == hash.canonical(r.model_dump(mode="json")) + "\n"
    assert b"\r" not in p.read_bytes()
    assert r.findings == [store.Found(**f._asdict(), hint=store.hint(f.code))]
    assert r.inputsHash == p.name.split(".")[1]


def test_a_second_run_writes_the_same_path_and_bytes(tmp_path: Path) -> None:
    copied(tmp_path)
    first = store.write(bundle.load(tmp_path, entry()), [])
    before = first.read_bytes()
    again = store.write(bundle.load(tmp_path, entry()), [])
    assert again == first
    assert again.read_bytes() == before


def test_an_edited_artifact_moves_the_report_path(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    first = store.write(bundle.load(tmp_path, entry()), [])
    retitle(folder)
    second = store.write(bundle.load(tmp_path, entry()), [])
    assert second.parent == first.parent
    assert second.name != first.name


def test_writing_a_report_replaces_the_earlier_one_and_keeps_its_neighbours(
    tmp_path: Path,
) -> None:
    folder = copied(tmp_path)
    beside = store_folder(folder) / f"verdict.{HEX}.json"
    beside.write_text("{}\n", encoding="utf-8", newline="\n")
    first = store.write(bundle.load(tmp_path, entry()), [])
    retitle(folder)
    second = store.write(bundle.load(tmp_path, entry()), [])
    assert not first.exists()
    kept = [p.name for p in (ROOT / "artifacts" / folder.name / store.STORE).iterdir()]
    kept = [n for n in kept if not n.startswith("gate.")]  # the committed report is replaced
    assert sorted(p.name for p in second.parent.iterdir()) == sorted(
        [*kept, beside.name, second.name]
    )


def test_a_report_without_a_spec_document_names_no_spec_hash(tmp_path: Path) -> None:
    b = bundle.load(tmp_path, entry())  # a spec with no artifacts folder
    r = store.report(b, [])
    assert (r.specHash, r.judged) == (None, {})
    assert r.inputsHash == hash.sha256("{}")
    p = store.write(b, [])
    assert p.parent == tmp_path / "artifacts" / entry().id.removeprefix("rtp:") / store.STORE
    assert store.Report.model_validate_json(p.read_text(encoding="utf-8")) == r


def test_a_second_spec_document_is_a_finding_of_the_run(tmp_path: Path) -> None:
    """The other gates read the one spec of a folder, so a run over two of them still finds it."""
    folder = copied(tmp_path)
    p = spec_path(folder)
    (folder / f"spec.{HEX}.json").write_text(
        p.read_text(encoding="utf-8").replace("Group", "group", 1), encoding="utf-8", newline="\n"
    )
    b = bundle.load(tmp_path, entry())
    found = [f for g in store.GATES for f in g(b)]
    assert "schema/missing" in {f.code for f in found}
    assert store.report(b, found).specHash is None


MODULES = {
    "schema": schema.HINTS,
    "structure": structure.HINTS,
    "provenance": provenance.HINTS,
    "binding": binding.HINTS,
    "vectors": vectors.HINTS,
    "conformance": conformance.HINTS,
    "corpus": corpus.HINTS,
}


def test_every_code_of_every_gate_has_one_hint() -> None:
    codes = [code for hints in MODULES.values() for code in hints]
    assert len(codes) == len(set(codes)) == len(store.HINTS)
    for name, hints in MODULES.items():
        for code, text in hints.items():
            assert code.partition("/")[0] == name
            assert store.hint(code) == text
    per_spec = (
        schema.gate,
        structure.gate,
        provenance.gate,
        binding.gate,
        vectors.gate,
        conformance.gate,
    )
    assert per_spec == store.GATES  # the corpus reads every spec at once, so it runs beside them


def test_the_report_binds_to_the_verdicts_and_captures_it_judged(tmp_path: Path) -> None:
    folder = copied(tmp_path)
    store_folder(folder)
    (folder / bundle.CAPTURES).mkdir(exist_ok=True)
    judged = [f"{store.STORE}/verdict.{HEX}.json", f"{bundle.CAPTURES}/capture.{HEX}.json"]
    judged.append(f"{bundle.CAPTURES}/run.{HEX}.json")
    for name in judged:
        (folder / name).write_text("{}\n", encoding="utf-8", newline="\n")
    first = store.write(bundle.load(tmp_path, entry()), [])
    r = store.report(bundle.load(tmp_path, entry()), [])
    assert set(judged) <= set(r.judged)
    assert first.relative_to(folder).as_posix() not in r.judged  # a report does not judge itself
    for name in judged:
        assert r.judged[name] == hashlib.sha256((folder / name).read_bytes()).hexdigest()
    (folder / judged[1]).write_text("[]\n", encoding="utf-8", newline="\n")
    again = store.report(bundle.load(tmp_path, entry()), [])
    assert again.inputsHash != r.inputsHash  # an edited capture moves the report
