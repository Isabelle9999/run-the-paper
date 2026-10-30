from pathlib import Path

import pytest

from rtp import cli


def test_no_args_prints_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main([]) == 2
    out = capsys.readouterr().out
    assert out.startswith("usage: rtp <")
    assert all(name in out for name in cli.COMMANDS)


def test_unknown_command_is_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["nope"]) == 2
    assert "usage:" in capsys.readouterr().out


def test_unimplemented_command_names_what_is_missing(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["export"]) == 2
    assert "the spec exporter is missing" in capsys.readouterr().out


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
