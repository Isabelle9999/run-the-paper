import json
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from rtp import cli, hash
from rtp.bench_test import EARLIER, put
from rtp.capture import graph
from rtp.cli_test import (
    AT,
    OWN,
    PROVED,
    STRUCTURAL,
    VARIANT,
    Answer,
    benched,
    judge,
    runner_sandbox,
    sandbox,
    stored,
)
from rtp.gates import store
from rtp.run import child as runner

VARIED: dict[str, object] = {
    "outcome": "variant",
    "assignment": VARIANT.assignment,
    "tolerance": OWN,
}


def unreachable(monkeypatch: pytest.MonkeyPatch) -> list[object]:
    """lake and the sandbox, each call recorded and none answered"""
    ran: list[object] = []
    monkeypatch.setattr(cli, "lake", ran.append)
    monkeypatch.setattr(cli, "sandbox", ran.append)
    return ran


def conformed(folder: Path, monkeypatch: pytest.MonkeyPatch, over: dict[str, object]) -> Path:
    """the capture `rtp conform` commits for `pkg/t.py::f` with this verdict, and its path"""
    monkeypatch.setattr(cli, "lake", judge([], benched(folder, over)))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.main(["conform", "rtp:grpo", "pkg/t.py::f"]) == 0
    (p,) = (folder / "captures").glob("capture.*.json")
    return p


def test_bench_reads_a_committed_record_and_its_verdicts_without_lean_or_the_sandbox(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    conformed(folder, monkeypatch, STRUCTURAL)
    before = {p: p.read_bytes() for p in folder.rglob("*") if p.is_file()}
    pinned = {"outcome": "structural", "clause": "rtp:grpo:c1", "node": 1, "tolerances": [PROVED]}
    put(tmp_path, mutant=pinned)
    ran = unreachable(monkeypatch)
    capsys.readouterr()
    assert cli.main(["bench"]) == 0
    said = f"structural rtp:grpo:c1 node 1 {hash.canonical(PROVED)}"
    assert capsys.readouterr().out.splitlines()[1:] == [
        f"mutant {said} == {said} (committed)",
        "1 cases, 0 differ",
    ]
    assert ran == []
    assert {p: p.read_bytes() for p in folder.rglob("*") if p.is_file()} == before


def test_bench_reads_the_committed_suite_of_the_assignment_a_case_is_judged_at(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """without rtp_vectors, the suite committed beside the record; unreadable, a mismatch"""
    folder = stored(tmp_path, monkeypatch)
    at = {"rtp:grpo:v:lengthNorm": "none"}
    tol = {**OWN, "id": hash.hash_of(AT), "width": str(cli.width(AT))}
    printed = benched(folder, {"at": at, "vectorsHash": hash.hash_of(AT), "tolerance": tol})
    text = hash.canonical(AT.model_dump(mode="json")) + "\n"
    monkeypatch.setattr(cli, "lake", judge([], printed, vectors=lambda _: (0, text, "")))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.main(["conform", "rtp:grpo", "pkg/t.py::f", "--at", "lengthNorm=none"]) == 0
    put(tmp_path, ok={"at": at, "tolerances": [tol]})
    ran = unreachable(monkeypatch)
    capsys.readouterr()
    assert cli.bench([]) == 0
    said = f"consistent {hash.canonical(tol)} at lengthNorm=none"
    assert capsys.readouterr().out.splitlines()[1:] == [
        f"ok   {said} == {said} (committed)",
        "1 cases, 0 differ",
    ]
    assert ran == []
    other = (AT.model_copy(update={"specHash": f"{i:064x}"}) for i in range(64))
    decoy = next(d for d in other if hash.hash_of(d) < hash.hash_of(AT))  # read first, of no spec
    decoy_text = hash.canonical(decoy.model_dump(mode="json")) + "\n"
    (folder / f"vectors.{hash.hash_of(decoy)}.json").write_text(decoy_text, encoding="utf-8")
    assert cli.bench([]) == 0
    assert capsys.readouterr().out.splitlines()[1] == f"ok   {said} == {said} (committed)"
    p = folder / f"vectors.{hash.hash_of(AT)}.json"
    p.write_text("{}\n", encoding="utf-8")
    assert cli.bench([]) == 1
    out = capsys.readouterr().out.splitlines()
    assert out[1] == f"rtp capture: {p.name} is no suite: not a semver version: ''"
    assert out[2].endswith("!= failed: exit 1 (fresh)")
    assert ran == []


def test_bench_reads_a_committed_run_record_for_a_black_case(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    black: dict[str, object] = {"mode": "black", "captureHash": None}
    monkeypatch.setattr(cli, "lake", judge([], benched(folder, black)))
    monkeypatch.setattr(cli, "sandbox", runner_sandbox([]))
    assert cli.conform("rtp:grpo", "pkg/t.py::f", {"logp": "x"}, "binary32", [], True) == 0
    put(tmp_path, EARLIER, black={"mode": "black", "format": "binary32", "ports": {"logp": "x"}})
    ran = unreachable(monkeypatch)
    capsys.readouterr()
    assert cli.bench([]) == 0
    assert "black consistent == consistent (committed)" in capsys.readouterr().out
    assert ran == []


@pytest.mark.parametrize(
    "over",
    [{"lower": ["log_softmax"]}, {"ports": {"logp": "x"}}],
    ids=["lowering", "ports"],
)
def test_bench_runs_a_case_whose_record_is_not_committed(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    over: dict[str, object],
) -> None:
    folder = stored(tmp_path, monkeypatch)
    conformed(folder, monkeypatch, {})
    put(tmp_path, EARLIER, other=over)
    asked: list[dict[str, Any]] = []
    monkeypatch.setattr(cli, "sandbox", sandbox(asked))
    capsys.readouterr()
    assert cli.bench([]) == 0
    assert "other consistent == consistent (fresh)" in capsys.readouterr().out
    assert len(asked) == 1  # a fresh capture


def test_bench_fresh_runs_every_case_and_never_reads_a_committed_record(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    conformed(folder, monkeypatch, STRUCTURAL)  # what a fresh run no longer says
    before = {p: p.read_bytes() for p in folder.rglob("*") if p.is_file()}
    pinned = {"outcome": "structural", "clause": "rtp:grpo:c1", "node": 1, "tolerances": [PROVED]}
    put(tmp_path, mutant=pinned)
    monkeypatch.setattr(cli, "lake", judge([], benched(folder, {})))
    asked: list[dict[str, Any]] = []
    monkeypatch.setattr(cli, "sandbox", sandbox(asked))
    said = f"structural rtp:grpo:c1 node 1 {hash.canonical(PROVED)}"
    capsys.readouterr()
    assert cli.bench([]) == 0
    assert capsys.readouterr().out.splitlines()[1] == f"mutant {said} == {said} (committed)"
    assert asked == []
    read: list[object] = []
    monkeypatch.setattr(cli, "committed", lambda *a: read.append(a))
    assert cli.main(["bench", "--fresh"]) == 1
    row, last = capsys.readouterr().out.splitlines()[1:]
    assert row.startswith(f"mutant {said} != consistent ")
    assert row.endswith(" (fresh)")
    assert last == "1 cases, 1 differ"
    assert read == []
    assert len(asked) == 1  # a fresh capture
    assert {p: p.read_bytes() for p in folder.rglob("*") if p.is_file()} == before


def gone(folder: Path, rec: Path) -> str:
    for p in (folder / store.STORE).glob("verdict.*.json"):
        p.unlink()
    return f"no committed verdict names {rec.name}"


def suiteless(folder: Path, rec: Path) -> str:
    (folder / f"vectors.{hash.hash_of(VARIANT)}.json").unlink()
    return f"vectors.{hash.hash_of(VARIANT)}.json, the suite a variant of {rec.name} names,"


def runless(folder: Path, rec: Path) -> str:
    (p,) = (folder / "captures").glob("run.*.json")
    p.unlink()
    return f"{p.name}, the run {rec.name} is judged beside, is not committed"


def stray_verdict(folder: Path, _rec: Path) -> str:
    (folder / store.STORE / f"verdict.{'0' * 64}.json").write_text("{}\n", encoding="utf-8")
    return f"verdict.{'0' * 64}.json is no verdict: "


def stray_record(folder: Path, _rec: Path) -> str:
    (folder / "captures" / f"capture.{'0' * 64}.json").write_text("{}\n", encoding="utf-8")
    return f"capture.{'0' * 64}.json is no capture record: "


def twice(folder: Path, rec: Path) -> str:
    doc = graph.Capture.model_validate(json.loads(rec.read_text(encoding="utf-8")))
    other = doc.model_copy(
        update={"graphs": None, "rejection": graph.Rejection(operator="o", source="", reason="r")}
    )
    graph.write(folder, other)
    return "2 committed capture records are made on pkg/t.py::f"


def elsewhere(folder: Path, rec: Path) -> str:
    """the committed verdict judged at an assignment the case is not, under its own hash"""
    (p,) = (folder / store.STORE).glob("verdict.*.json")
    doc = json.loads(p.read_text(encoding="utf-8"))
    doc.update(outcome="consistent", assignment=None, at=dict(VARIANT.assignment))
    p.unlink()
    name = f"verdict.{hash.sha256(hash.canonical(doc))}.json"
    (p.parent / name).write_text(hash.canonical(doc) + "\n", encoding="utf-8")
    return f"a committed verdict of {rec.name} is judged at another assignment than the case"


def foreign(key: str, value: str, why: Callable[[Path], str]) -> Callable[[Path, Path], str]:
    """the committed verdict naming another `key`, under its own hash"""

    def spoil(folder: Path, rec: Path) -> str:
        (p,) = (folder / store.STORE).glob("verdict.*.json")
        doc = {**json.loads(p.read_text(encoding="utf-8")), key: value}
        p.unlink()
        name = f"verdict.{hash.sha256(hash.canonical(doc))}.json"
        (p.parent / name).write_text(hash.canonical(doc) + "\n", encoding="utf-8")
        return f"conformance/evidence: {why(rec)}"

    return spoil


@pytest.mark.parametrize(
    "spoil",
    [
        gone,
        suiteless,
        runless,
        stray_verdict,
        stray_record,
        twice,
        elsewhere,
        foreign("specHash", "d" * 64, lambda rec: f"captures/{rec.name} names another specHash"),
        foreign(
            "captureHash",
            "e" * 64,
            lambda rec: f"the capture hash {'e' * 64} is not the inputs hash {rec.name[8:-5]}",
        ),
    ],
    ids=[
        "no verdict",
        "no suite",
        "no run",
        "stray verdict",
        "stray record",
        "two records",
        "judged at an assignment",
        "foreign spec",
        "foreign capture",
    ],
)
def test_bench_refuses_committed_evidence_that_does_not_hold(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    spoil: Callable[[Path, Path], str],
) -> None:
    folder = stored(tmp_path, monkeypatch)
    rec = conformed(folder, monkeypatch, VARIED)
    put(tmp_path, EARLIER, v={"outcome": "variant", "assignments": [dict(VARIANT.assignment)]})
    ran = unreachable(monkeypatch)
    assert cli.bench([]) == 0  # the variant's suite read as committed
    why = spoil(folder, rec)
    capsys.readouterr()
    assert cli.bench([]) == 1
    out = capsys.readouterr().out.splitlines()
    assert out[1].startswith(f"v    variant lengthNorm=sequence != failed: {why}")
    assert out[2:] == ["1 cases, 1 differ"]
    assert ran == []


def test_bench_refuses_two_verdicts_of_one_record_that_contradict_each_other(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    put(tmp_path, EARLIER, ok={})
    monkeypatch.setattr(cli, "lake", judge([], benched(folder, {}, {})))
    monkeypatch.setattr(cli, "sandbox", sandbox([]))
    assert cli.bench([]) == 1
    out = capsys.readouterr().out.splitlines()
    assert out[1].startswith("ok   consistent != failed: conformance/contradiction: verdict.")
    assert " says consistent of the same captureHash " in out[1]
    assert out[2:] == ["1 cases, 1 differ"]


def test_bench_refuses_a_verdict_the_outcome_rule_refuses(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    folder = stored(tmp_path, monkeypatch)
    put(tmp_path, EARLIER, b={"mode": "black"})
    over: dict[str, object] = {
        "outcome": "structural",
        "mode": "black",
        "captureHash": None,
        "tolerance": PROVED,
    }
    monkeypatch.setattr(cli, "lake", judge([], benched(folder, over)))
    monkeypatch.setattr(cli, "sandbox", runner_sandbox([]))
    assert cli.bench([]) == 1
    why = "!= failed: conformance/outcome: a black verdict is structural"
    assert why in capsys.readouterr().out


def test_bench_counts_a_case_whose_fresh_run_cannot_start_as_a_mismatch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    put(tmp_path, EARLIER, ok={})
    monkeypatch.setattr(cli, "lake", lambda _: (1, "", "no native compiler"))
    assert cli.bench([]) == 1
    assert capsys.readouterr().out.splitlines()[1:] == [
        "rtp capture: rtp_conform adapter failed",
        "no native compiler",
        "ok   consistent != failed: exit 1 (fresh)",
        "1 cases, 1 differ",
    ]


def test_bench_counts_a_white_case_whose_run_beside_its_capture_fails_as_a_mismatch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    stored(tmp_path, monkeypatch)
    put(tmp_path, EARLIER, ok={})
    capture = sandbox([])

    def run(script: Path, request: str, keep: list[Path], root: Path) -> Answer:
        if script == Path(runner.__file__):
            raise OSError("the sandbox cannot contain the child: unshare failed")
        return capture(script, request, keep, root)

    monkeypatch.setattr(cli, "sandbox", run)
    assert cli.bench([]) == 1
    assert capsys.readouterr().out.splitlines()[1:] == [
        "rtp conform: the sandbox cannot contain the child: unshare failed",
        "ok   consistent != failed: exit 1 (fresh)",
        "1 cases, 1 differ",
    ]
