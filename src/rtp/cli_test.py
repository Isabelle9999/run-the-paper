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


def test_known_command_names_what_is_missing(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["schema"]) == 2
    assert "the contract is missing" in capsys.readouterr().out
