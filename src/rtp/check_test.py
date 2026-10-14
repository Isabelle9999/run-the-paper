import shutil
import sys
from pathlib import Path

import pytest

from rtp import check


def test_run_returns_code_and_output() -> None:
    code, out = check.run([sys.executable, "-c", "print('hi')"])
    assert code == 0
    assert "hi" in out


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


def test_lean_build_needs_lake(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda _name: None)
    assert check.lean_build() is False


def test_lean_build_rejects_warnings(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda _name: "/usr/bin/lake")
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, "x.lean:1:0: warning: unused\n"))
    assert check.lean_build() is False


def test_lean_build_fails_on_a_nonzero_exit(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda _name: "/usr/bin/lake")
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
    monkeypatch.setattr(shutil, "which", lambda _name: "/usr/bin/lake")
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
    seen: list[str] = []

    def fake(cmd: list[str], _cwd: Path | None = None) -> tuple[int, str]:
        seen.append(cmd[2])
        return (1 if cmd[2] == "cr-rate" else 0), ""

    monkeypatch.setattr(check, "run", fake)
    assert check.mutation() is False
    assert seen == ["cosmic-ray", "cosmic-ray", "cosmic-ray", "cr-report", "cr-rate"]
    monkeypatch.setattr(check, "run", lambda _cmd, _cwd=None: (0, ""))
    assert check.mutation() is True
