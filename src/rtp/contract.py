"""The contract: Spec, Vectors, Verdict and Card, as pydantic models.

Every artifact carries `schemaVersion`. Numbers are rationals written as
strings; a float anywhere is a validation error. Ids are
`rtp:<spec>` for a spec and `rtp:<spec>:<part>` for its clauses, variants
and properties. Produced only by the Lean executables and the registered
generators; every reader validates through these models.
"""

import json
import re
from fractions import Fraction
from typing import Annotated, Literal, Self

from pydantic import AfterValidator, BaseModel, ConfigDict, Field, model_validator

SCHEMA_VERSION = "1.0.0"


def lowest_terms(s: str) -> str:
    """One string per number: `1/2`, never `2/4`, `-0` or `3/1`; equal values hash alike."""
    if str(Fraction(s)) != s:
        raise ValueError(f"{s} is not in lowest terms; write {Fraction(s)}")
    return s


Rat = Annotated[
    str, Field(pattern=r"^-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?$"), AfterValidator(lowest_terms)
]
Hex64 = Annotated[str, Field(pattern=r"^[0-9a-f]{64}$")]
SpecId = Annotated[str, Field(pattern=r"^rtp:[a-z0-9]+(-[a-z0-9]+)*$")]
PartId = Annotated[
    str, Field(pattern=r"^rtp:[a-z0-9]+(-[a-z0-9]+)*:(c[0-9]+|p[0-9]+|v:[a-z][a-zA-Z0-9]*)$")
]
Name = Annotated[str, Field(pattern=r"^[a-z][a-zA-Z0-9]*$")]

TEMPLATE = r"\{(clause|variant|prop):[^}]*\}"

Evidence = Literal["paper_supported", "inferred", "ambiguous", "unresolved", "delegated"]
Outcome = Literal["consistent", "numerical", "structural", "variant", "unsupported"]


class Base(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)


class PaperRef(Base):
    title: str
    url: str
    version: str


class Port(Base):
    name: Name
    shape: list[str | int]
    role: Literal["input", "parameter", "output", "state"]


class Signature(Base):
    inputs: list[Port]
    parameters: list[Port]
    outputs: list[Port]


class Variant(Base):
    id: PartId
    options: list[str] = Field(min_length=2)
    default: str | None
    reason: Literal["ambiguous", "stated", "implementation"]

    @model_validator(mode="after")
    def options_distinct_and_default_known(self) -> Self:
        if len(set(self.options)) != len(self.options):
            raise ValueError("variant options repeat")
        if self.default is not None and self.default not in self.options:
            raise ValueError("variant default is not an option")
        return self


class Source(Base):
    locator: str
    quoteHash: Hex64


class Clause(Base):
    id: PartId
    kind: Literal["definition", "equation", "constraint", "step", "hyperparameter"]
    text: str
    source: Source
    evidence: Evidence
    lean: str | None
    variants: list[PartId]

    @model_validator(mode="after")
    def evidence_matches_fields(self) -> Self:
        if self.evidence in ("ambiguous", "inferred") and not self.variants:
            raise ValueError(f"{self.evidence} clause names no variant")
        if self.evidence == "unresolved" and self.lean is not None:
            raise ValueError("unresolved clause claims a lean realization")
        return self


class Property(Base):
    id: PartId
    statement: str
    status: Literal["proved", "stated", "refuted"]
    axioms: list[str]
    lean: str | None

    @model_validator(mode="after")
    def proved_needs_lean(self) -> Self:
        if self.status == "proved" and self.lean is None:
            raise ValueError("proved property names no lean theorem")
        return self


class Versions(Base):
    lean: str
    torchlean: str
    floatlib: str
    rtp: str


class LeanRef(Base):
    module: str
    declaration: str
    axioms: list[str]


class Spec(Base):
    schemaVersion: str
    id: SpecId
    family: Name
    title: str
    papers: list[PaperRef]
    versions: Versions
    signature: Signature
    variants: list[Variant]
    clauses: list[Clause]
    properties: list[Property]
    lean: LeanRef

    @model_validator(mode="after")
    def parts_belong_and_resolve(self) -> Self:
        parts = (
            [v.id for v in self.variants]
            + [c.id for c in self.clauses]
            + [p.id for p in self.properties]
        )
        if len(set(parts)) != len(parts):
            raise ValueError("part ids repeat")
        for part in parts:
            if not part.startswith(self.id + ":"):
                raise ValueError(f"{part} does not belong to {self.id}")
        known = {v.id for v in self.variants}
        for c in self.clauses:
            for v in c.variants:
                if v not in known:
                    raise ValueError(f"{c.id} names unknown variant {v}")
        return self


class Tensor(Base):
    shape: list[int]
    data: list[Rat]

    @model_validator(mode="after")
    def data_fills_shape(self) -> Self:
        n = 1
        for d in self.shape:
            n *= d
        if len(self.data) != n:
            raise ValueError(f"shape {self.shape} needs {n} entries, got {len(self.data)}")
        return self


class Enclosure(Base):
    shape: list[int]
    lo: list[Rat]
    hi: list[Rat]

    @model_validator(mode="after")
    def bounds_fill_shape_and_order(self) -> Self:
        n = 1
        for d in self.shape:
            n *= d
        if len(self.lo) != n or len(self.hi) != n:
            raise ValueError(f"shape {self.shape} needs {n} bounds")
        for lo, hi in zip(self.lo, self.hi, strict=True):
            if Fraction(lo) > Fraction(hi):
                raise ValueError(f"enclosure [{lo}, {hi}] is empty")
        return self


class Case(Base):
    inputs: dict[Name, Tensor]
    outputs: dict[Name, Enclosure]


class Generator(Base):
    grid: str
    singular: list[str]
    seed: int


class Vectors(Base):
    schemaVersion: str
    specHash: Hex64
    assignment: dict[PartId, str]
    format: Literal["exact", "binary32", "binary64"]
    cases: list[Case]
    generator: Generator
    engine: Literal["lean_exact", "lean_interval"]


class Target(Base):
    repository: str
    commit: str
    entry: str
    framework: str
    version: str


class Localization(Base):
    node: int
    clause: PartId
    code: str


class Tolerance(Base):
    source: Literal["proved_bound", "enclosure"]
    id: str


class Verdict(Base):
    schemaVersion: str
    specHash: Hex64
    vectorsHash: Hex64 | None
    target: Target
    mode: Literal["white", "black"]
    outcome: Outcome
    assignment: dict[PartId, str] | None
    localization: Localization | None
    tolerance: Tolerance
    inputsHash: Hex64
    captureHash: Hex64 | None

    @model_validator(mode="after")
    def outcome_matches_fields(self) -> Self:
        if self.mode == "black" and (self.captureHash is not None or self.localization is not None):
            raise ValueError("a black-box verdict has no capture and no localization")
        if self.mode == "white" and self.captureHash is None:
            raise ValueError("a white-box verdict names its capture")
        if self.outcome == "structural" and self.mode == "white" and self.localization is None:
            raise ValueError("a white-box structural verdict is localized")
        if self.outcome == "variant" and not self.assignment:
            raise ValueError("a variant verdict names the assignment the code matches")
        if self.outcome != "variant" and self.assignment is not None:
            raise ValueError("only a variant verdict carries an assignment")
        return self


class Card(Base):
    schemaVersion: str
    specHash: Hex64
    summary: str
    variantNotes: dict[PartId, str]
    readingGuide: str
    proseStatus: Literal["unreviewed", "human-reviewed"]
    reviewHash: Hex64 | None

    @model_validator(mode="after")
    def prose_has_no_digits_and_review_has_hash(self) -> Self:
        for text in [self.summary, self.readingGuide, *self.variantNotes.values()]:
            if re.search(r"[0-9]", re.sub(TEMPLATE, "", text)):
                raise ValueError("card prose contains a literal digit; use a template")
        if (self.proseStatus == "human-reviewed") != (self.reviewHash is not None):
            raise ValueError(
                "human-reviewed prose carries the reviewed hash, unreviewed prose none"
            )
        return self


def level(v: Vectors) -> Literal["certified", "enclosed"]:
    """The level of a vector suite, computed from its engine, never stored."""
    return "certified" if v.engine == "lean_exact" else "enclosed"


MODELS: dict[str, type[Base]] = {"spec": Spec, "vectors": Vectors, "verdict": Verdict, "card": Card}


def json_schema(name: str) -> str:
    """The JSON Schema of one artifact model, as deterministic text."""
    return json.dumps(MODELS[name].model_json_schema(), indent=2, sort_keys=True) + "\n"
