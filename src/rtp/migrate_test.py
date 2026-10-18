import json
from pathlib import Path

import pytest

from rtp import contract, migrate

MINIMAL = Path(__file__).resolve().parents[2] / "schema" / "fixtures" / "minimal.json"


def minimal() -> dict[str, object]:
    doc: dict[str, object] = json.loads(MINIMAL.read_text(encoding="utf-8"))["value"]
    return doc


def test_current_major_loads_unchanged(tmp_path: Path) -> None:
    spec = migrate.load(json.dumps(minimal()), contract.Spec)
    assert spec.id == "rtp:min"
    path = tmp_path / "spec.json"
    path.write_text(json.dumps(minimal()), encoding="utf-8")
    assert migrate.load(path, contract.Spec) == spec


def test_newer_major_is_refused() -> None:
    doc = minimal()
    doc["schemaVersion"] = "2.0.0"
    with pytest.raises(ValueError, match="not readable"):
        migrate.load(json.dumps(doc), contract.Spec)


def test_older_major_without_a_migration_is_refused() -> None:
    doc = minimal()
    doc["schemaVersion"] = "0.9.0"
    with pytest.raises(ValueError, match="no migration"):
        migrate.load(json.dumps(doc), contract.Spec)


def test_previous_major_walks_the_chain(monkeypatch: pytest.MonkeyPatch) -> None:
    def step(doc: dict[str, object]) -> dict[str, object]:
        doc["title"] = "migrated"
        return doc

    monkeypatch.setattr(migrate, "MIGRATIONS", [(0, 1, step)])
    doc = minimal()
    doc["schemaVersion"] = "0.9.0"
    spec = migrate.load(json.dumps(doc), contract.Spec)
    assert spec.title == "migrated"
    assert spec.schemaVersion == "1.0.0"


def test_previous_major_skips_unrelated_steps(monkeypatch: pytest.MonkeyPatch) -> None:
    def step(doc: dict[str, object]) -> dict[str, object]:
        doc["title"] = "migrated"
        return doc

    def other(_doc: dict[str, object]) -> dict[str, object]:
        raise AssertionError("ran a migration from another major")

    monkeypatch.setattr(migrate, "MIGRATIONS", [(7, 8, other), (0, 1, step)])
    doc = minimal()
    doc["schemaVersion"] = "0.9.0"
    assert migrate.load(json.dumps(doc), contract.Spec).title == "migrated"


def test_repeated_keys_are_refused_at_every_depth() -> None:
    text = json.dumps(minimal())
    top = text.replace('"title":', '"title": "x", "title":', 1)
    nested = text.replace('"declaration":', '"declaration": "x", "declaration":', 1)
    for doc in [top, nested]:
        assert doc != text
        with pytest.raises(ValueError, match="repeats a key"):
            migrate.load(doc, contract.Spec)


def test_bad_versions_and_non_objects_are_refused() -> None:
    with pytest.raises(ValueError, match="not a semver"):
        migrate.major("latest")
    with pytest.raises(TypeError, match="JSON object"):
        migrate.load("[]", contract.Spec)
