import sys
from pathlib import Path

import pytest

from rtp import check


def test_run_returns_code_and_output() -> None:
    code, out = check.run([sys.executable, "-c", "print('hi')"])
    assert code == 0
    assert "hi" in out


def test_run_gives_children_utf8_and_survives_bad_bytes(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("PYTHONUTF8", raising=False)
    assert check.run([sys.executable, "-c", "import sys; print(sys.flags.utf8_mode)"])[1] == "1\n"
    code, out = check.run([sys.executable, "-c", "import sys; sys.stdout.buffer.write(b'\\xff')"])
    assert code == 0
    assert out == "\ufffd"


def test_run_reports_a_missing_program() -> None:
    assert check.run(["rtp-no-such-program"]) == (127, "")


def test_main_stops_at_first_failing_gate(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    calls: list[str] = []

    def gate(name: str, ok: bool) -> object:
        def g() -> bool:
            calls.append(name)
            return ok

        return g

    monkeypatch.setattr(
        check, "GATES", [("a", gate("a", True)), ("b", gate("b", False)), ("c", gate("c", True))]
    )
    assert check.main() == 1
    out = capsys.readouterr().out.splitlines()
    assert calls == ["a", "b"]
    assert out[-3:] == ["PASS a", "FAIL b", "VERDICT FAIL"]


def test_main_passes_when_every_gate_passes(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(check, "GATES", [("a", lambda: True)])
    assert check.main() == 0
    assert capsys.readouterr().out.splitlines()[-1] == "VERDICT PASS"


def test_lean_build_rejects_warnings(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "x.lean:1:0: warning: unused\n"))
    assert check.lean_build() is False


def test_lean_build_fails_on_a_nonzero_exit(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (1, "error: build failed\n"))
    assert check.lean_build() is False


def test_lean_usage_needs_exit_two(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "usage: x\n"))
    assert check.lean_usage() is False
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (2, "usage: x\n"))
    assert check.lean_usage() is True


def test_python_gates_follow_the_exit_code(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, ""))
    assert check.lint() and check.types() and check.tests()
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (1, ""))
    assert not check.lint() and not check.types() and not check.tests()


def test_lean_build_passes_a_clean_log(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        check, "run", lambda _cmd, _cwd=None: (0, "Build completed successfully.\n")
    )
    assert check.lean_build() is True


def test_schema_current_detects_a_stale_file(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    assert check.schema_current() is False
    from rtp import cli

    cli.schema(tmp_path / "schema")
    assert check.schema_current() is True
    (tmp_path / "schema" / "spec.schema.json").write_text("{}", encoding="utf-8")
    assert check.schema_current() is False


def test_mutation_runs_every_step_and_stops_at_a_failure(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    (tmp_path / "src" / "rtp").mkdir(parents=True)
    seen: list[str] = []

    def fake(fail: str) -> object:
        def run(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
            step = cmd[3] if cmd[2] == "cosmic-ray" else cmd[2]
            seen.append(step)
            return (1 if step == fail else 0), ""

        return run

    monkeypatch.setattr(check, "run", fake("baseline"))
    assert check.mutation() is False
    assert seen == ["init", "baseline"]
    seen.clear()
    monkeypatch.setattr(check, "run", fake("none"))
    assert check.mutation() is True
    assert seen == ["init", "baseline", "exec", "cr-report", "cr-rate"]


def test_mutation_restores_a_mutant_left_in_place(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(check, "ROOT", tmp_path)
    module = tmp_path / "src" / "rtp" / "gates" / "schema.py"
    module.parent.mkdir(parents=True)
    module.write_bytes(b"x = 1\n")

    def mutant_left(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        if cmd[3:4] == ["exec"]:
            module.write_bytes(b"x = 2\n")
        return 0, ""

    monkeypatch.setattr(check, "run", mutant_left)
    assert check.mutation() is False
    assert module.read_bytes() == b"x = 1\n"

    def interrupted(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        if cmd[3:4] == ["exec"]:
            module.write_bytes(b"x = 3\n")
            raise KeyboardInterrupt
        return 0, ""

    monkeypatch.setattr(check, "run", interrupted)
    with pytest.raises(KeyboardInterrupt):
        check.mutation()
    assert module.read_bytes() == b"x = 1\n"
