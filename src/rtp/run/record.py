"""The run record: what a target gave on every case of a suite, the document black mode judges
and the one a white capture of the same target is judged beside.

The child writes per case the entries that came back, each the exact rational of its float, an
entry that is not finite as such, or the reason the call raised, and once the reason when the
target did not load; `record` turns that into a `Run`. No entry is rounded or widened: a value is
the float the target computed, read exactly, and a case with no such value has none. Like a
capture, a run is no entry of `contract.MODELS`: it states what the code gave, not a verdict.
"""

from pathlib import Path
from typing import Any, Literal, Self

from pydantic import Field, model_validator

from rtp import contract, hash

Format = Literal["binary32", "binary64"]


class Output(contract.Base):
    """One case's output: its entries, that an entry is not finite, or why the call raised."""

    value: contract.Tensor | None = Field(default=None, exclude_if=lambda v: v is None)
    notFinite: str | None = Field(default=None, exclude_if=lambda v: v is None)
    reason: str | None = Field(default=None, exclude_if=lambda v: v is None)

    @model_validator(mode="after")
    def one_of_three(self) -> Self:
        if [self.value, self.notFinite, self.reason].count(None) != 2:
            raise ValueError("an output is a value, a non-finite entry or a reason")
        return self


class Run(contract.Base):
    """One target run on every case of a spec's default suite."""

    schemaVersion: contract.Version
    specHash: contract.Hex64
    vectorsHash: contract.Hex64
    target: contract.Target
    format: Format
    ports: dict[contract.Name, str]
    outputs: list[Output] | None
    reason: str | None

    @model_validator(mode="after")
    def outputs_or_a_reason(self) -> Self:
        if (self.outputs is None) == (self.reason is None):
            raise ValueError("a run holds outputs or the reason it has none")
        return self


def output(raw: dict[str, Any]) -> Output:
    """one case of the child's result"""
    if "reason" in raw:
        return Output(reason=raw["reason"])
    for i, x in enumerate(raw["data"]):
        if isinstance(x, dict):
            return Output(notFinite=f"entry {i} is {x['other']}")
    return Output(value=contract.Tensor(shape=raw["shape"], data=raw["data"]))


def record(
    spec: contract.Spec,
    suite: contract.Vectors,
    target: contract.Target,
    raw: dict[str, Any],
    fmt: str,
    ports: dict[str, str],
) -> Run:
    """The child's result as a run of `target` against `suite`, one output per case of the suite."""
    if suite.specHash != hash.hash_of(spec):
        raise ValueError("the suite names another spec")
    outputs = None
    if "reason" not in raw:
        outputs = [output(r) for r in raw["outputs"]]
        if len(outputs) != len(suite.cases):
            raise ValueError(f"{len(outputs)} outputs for {len(suite.cases)} cases")
    return Run.model_validate(
        {
            "schemaVersion": contract.SCHEMA_VERSION,
            "specHash": suite.specHash,
            "vectorsHash": hash.hash_of(suite),
            "target": target,
            "format": fmt,
            "ports": ports,
            "outputs": outputs,
            "reason": raw.get("reason"),
        }
    )


def write(folder: Path, run: Run) -> Path:
    """The run's canonical text and one newline, as `captures/run.<hash>.json`."""
    path = folder / "captures" / f"run.{hash.hash_of(run)}.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    text = hash.canonical(run.model_dump(mode="json")) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")
    return path
