import json
import subprocess
import tomllib
from pathlib import Path

import pytest

from rtp import cli, contract, hash
from rtp.contract_test import spec


def test_no_args_prints_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main([]) == 2
    out = capsys.readouterr().out
    assert out.startswith("usage: rtp <")
    assert all(name in out for name in cli.COMMANDS)


def test_unknown_command_is_usage(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["nope"]) == 2
    assert "usage:" in capsys.readouterr().out


def test_unimplemented_command_names_what_is_missing(capsys: pytest.CaptureFixture[str]) -> None:
    assert cli.main(["vectors"]) == 2
    assert "the vector suite is missing" in capsys.readouterr().out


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
