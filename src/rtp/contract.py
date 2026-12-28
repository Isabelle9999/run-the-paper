"""The contract: Spec, Vectors, Verdict and Card, as pydantic models.

Every artifact carries a semver `schemaVersion` and has a canonical form, so
it hashes. Numbers are rationals written as strings, numerator and
denominator of at most 4300 digits each (the most a string converts to an
integer by default); a float anywhere is a validation error, and integers stay
within +-(2^53 - 1). Validation is strict: no value is coerced to another
type. Ids are `rtp:<spec>` for a spec and `rtp:<spec>:c<k>`, `:p<k>` and
`:v:<name>` for its clauses, properties and variants; each field takes ids of
one kind. Produced only by the Lean executables and the registered
generators; every reader validates through these models.
"""

import json
import re
import unicodedata
from fractions import Fraction
from typing import Annotated, Literal, Self

from pydantic import AfterValidator, BaseModel, ConfigDict, Field, model_validator

from rtp import hash

SCHEMA_VERSION = "1.7.0"


def lowest_terms(s: str) -> str:
    """One string per number: `1/2`, never `2/4`, `-0` or `3/1`; equal values hash alike."""
    if str(Fraction(s)) != s:
        raise ValueError(f"{s} is not in lowest terms; write {Fraction(s)}")
    return s


Rat = Annotated[
    str,
    Field(pattern=r"^-?(0|[1-9][0-9]{0,4299})(/[1-9][0-9]{0,4299})?$"),
    AfterValidator(lowest_terms),
]
Hex64 = Annotated[str, Field(pattern=r"^[0-9a-f]{64}$")]
Nat = Annotated[int, Field(ge=0, le=hash.LIMIT)]
Version = Annotated[str, Field(pattern=r"^(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)$")]
SPEC = r"rtp:[a-z0-9]+(-[a-z0-9]+)*"
CLAUSE = SPEC + r":c[0-9]+"
PROP = SPEC + r":p[0-9]+"
VARIANT = SPEC + r":v:[a-z][a-zA-Z0-9]*"
SpecId = Annotated[str, Field(pattern=f"^{SPEC}$")]
ClauseId = Annotated[str, Field(pattern=f"^{CLAUSE}$")]
PropId = Annotated[str, Field(pattern=f"^{PROP}$")]
VariantId = Annotated[str, Field(pattern=f"^{VARIANT}$")]
Name = Annotated[str, Field(pattern=r"^[a-z][a-zA-Z0-9]*$")]
LeanName = Annotated[str, Field(pattern=r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}  # the kernel's standard three
Closed = Field(json_schema_extra={"additionalProperties": False})  # the schema refuses other keys
ByVariant = Annotated[dict[VariantId, str], Closed]

TEMPLATE = rf"\{{(clause:{CLAUSE}|variant:{VARIANT}|prop:{PROP})\}}"

Evidence = Literal["paper_supported", "inferred", "ambiguous", "unresolved", "delegated"]
Outcome = Literal["consistent", "numerical", "structural", "variant", "unsupported"]


class Base(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)


class Artifact(Base):
    schemaVersion: Version

    @model_validator(mode="after")
    def has_a_canonical_form(self) -> Self:
        hash.canonical(self.model_dump(mode="json"))  # every valid artifact hashes
        return self


class PaperRef(Base):
    title: str
    url: str
    version: str


class Port(Base):
    name: Name
    shape: list[str | Nat]
    role: Literal["input", "parameter", "output", "state"]


class Signature(Base):
    inputs: list[Port]
    parameters: list[Port]
    outputs: list[Port]

    @model_validator(mode="after")
    def names_unique_and_roles_match(self) -> Self:
        for ports, roles in [
            (self.inputs, {"input", "state"}),
            (self.parameters, {"parameter"}),
            (self.outputs, {"output", "state"}),
        ]:
            for p in ports:
                if p.role not in roles:
                    raise ValueError(f"port {p.name} has role {p.role} in the wrong list")
        for ports in (self.inputs + self.parameters, self.outputs):
            names = [p.name for p in ports]
            if len(set(names)) != len(names):
                raise ValueError("port names repeat")
        return self


class Variant(Base):
    id: VariantId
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
    id: ClauseId
    kind: Literal["definition", "equation", "constraint", "step", "hyperparameter"]
    text: str
    source: Source
    evidence: Evidence
    lean: str | None
    variants: list[VariantId]

    @model_validator(mode="after")
    def evidence_matches_fields(self) -> Self:
        if self.evidence in ("ambiguous", "inferred") and not self.variants:
            raise ValueError(f"{self.evidence} clause names no variant")
        if self.evidence == "unresolved" and self.lean is not None:
            raise ValueError("unresolved clause claims a lean realization")
        return self


class Property(Base):
    id: PropId
    statement: str
    status: Literal["proved", "stated", "refuted"]
    axioms: list[str]
    lean: str | None

    @model_validator(mode="after")
    def proved_needs_lean(self) -> Self:
        if self.status == "proved" and self.lean is None:
            raise ValueError("proved property names no lean theorem")
        if self.status != "stated" and not set(self.axioms) <= AXIOMS:
            raise ValueError(
                f"{self.status} property uses axioms beyond the standard three: {self.axioms}"
            )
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
    # module text digest, from 1.1.0
    source: Hex64 | None = Field(default=None, exclude_if=lambda s: s is None)

    @model_validator(mode="after")
    def standard_axioms(self) -> Self:
        if not set(self.axioms) <= AXIOMS:
            raise ValueError(f"definition uses axioms beyond the standard three: {self.axioms}")
        return self


class Spec(Artifact):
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
    shape: list[Nat]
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
    shape: list[Nat]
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
    inputs: Annotated[dict[Name, Tensor], Closed]
    outputs: Annotated[dict[Name, Enclosure], Closed]


class Generator(Base):
    grid: str
    singular: list[str]
    seed: Nat


class Vectors(Artifact):
    specHash: Hex64
    assignment: ByVariant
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
    node: Nat
    # none when no clause is placed, from 1.2.0
    clause: ClauseId | None = Field(default=None, exclude_if=lambda s: s is None)
    # clauses computed inside the clause with no value the map checks, from 1.7.0
    alternatives: list[ClauseId] | None = Field(default=None, exclude_if=lambda s: s is None)
    code: str


class Tolerance(Base):
    source: Literal["proved_bound", "enclosure"]
    id: str
    # the theorem an enclosure's comparison rests on and the suite's widest enclosure, from 1.4.0
    theorem: LeanName | None = Field(default=None, exclude_if=lambda s: s is None)
    width: Rat | None = Field(default=None, exclude_if=lambda s: s is None)


class Verdict(Artifact):
    specHash: Hex64
    vectorsHash: Hex64 | None
    target: Target
    mode: Literal["white", "black"]
    outcome: Outcome
    assignment: ByVariant | None
    localization: Localization | None
    tolerance: Tolerance | None
    inputsHash: Hex64
    captureHash: Hex64 | None
    # why nothing is judged, from 1.1.0
    reason: str | None = Field(default=None, exclude_if=lambda s: s is None)
    # the run of the target a white capture is judged beside, from 1.3.0
    runHash: Hex64 | None = Field(default=None, exclude_if=lambda s: s is None)
    # the assignment judged at in place of the default, its suite the verdict's, from 1.6.0
    at: ByVariant | None = Field(default=None, exclude_if=lambda s: s is None)

    @model_validator(mode="after")
    def outcome_matches_fields(self) -> Self:
        if self.at is not None and (not self.at or self.outcome == "variant"):
            raise ValueError("a verdict judged at an assignment names it, and is no variant")
        if (self.outcome == "unsupported") != (self.reason is not None):
            raise ValueError("an unsupported verdict names its reason, and only it")
        if (self.outcome == "unsupported") != (self.tolerance is None):
            raise ValueError("every verdict but an unsupported one names its tolerance")
        if self.mode == "black" and (self.captureHash is not None or self.localization is not None):
            raise ValueError("a black-box verdict has no capture and no localization")
        if self.mode == "white" and self.captureHash is None:
            raise ValueError("a white-box verdict names its capture")
        if self.outcome == "structural" and self.mode == "white" and self.localization is None:
            raise ValueError("a white-box structural verdict is localized")
        if self.outcome != "structural" and self.localization is not None:
            raise ValueError("only a structural verdict is localized")
        if self.outcome == "variant" and not self.assignment:
            raise ValueError("a variant verdict names the assignment the code matches")
        if self.outcome != "variant" and self.assignment is not None:
            raise ValueError("only a variant verdict carries an assignment")
        if self.mode == "black" and self.runHash is not None:
            raise ValueError("a black-box verdict is its run's, and names no other")
        since = semver(self.schemaVersion)
        if self.mode == "white" and self.runHash is None and since >= (1, 3, 0):
            raise ValueError("a white-box verdict names the run its capture is judged beside")
        if self.tolerance is not None:
            holds(self.tolerance, since)
        return self


def semver(version: str) -> tuple[int, ...]:
    """a version as it is compared"""
    return tuple(int(x) for x in version.split("."))


def holds(t: Tolerance, since: tuple[int, ...]) -> None:
    """a tolerance names what its source needs, or raises"""
    if t.source == "proved_bound" and (t.theorem, t.width) != (None, None):
        raise ValueError("a proved bound is the theorem its id names, with no width")
    if t.source == "enclosure" and (t.theorem is None) != (t.width is None):
        raise ValueError("an enclosure names its theorem and its width together")
    if t.source == "enclosure" and t.width is None and since >= (1, 4, 0):
        raise ValueError("an enclosure names the theorem it rests on, and its width")


class BenchCase(Artifact):
    """One target of `rtp conform` and the verdicts a run of it is expected to print."""

    spec: SpecId
    target: str
    commit: str
    mode: Literal["white", "black"]
    format: Literal["binary32", "binary64"]
    ports: dict[Name, str]
    lower: list[Literal["log_softmax"]]
    outcome: Outcome
    clause: ClauseId | None
    assignments: list[ByVariant]
    source: Annotated[str, Field(pattern=r"^(reference|mutant|scicoqa:[0-9a-f]{8})$")]
    # required of an unsupported case from 1.5.0
    reason: str | None = Field(default=None, exclude_if=lambda s: s is None)
    # the node of a white structural verdict, from 1.5.0
    node: Nat | None = Field(default=None, exclude_if=lambda s: s is None)
    # the alternatives of a white structural verdict, from 1.7.0
    alternatives: list[ClauseId] | None = Field(default=None, exclude_if=lambda s: s is None)
    # one per expected verdict, none of an unsupported one, from 1.5.0
    tolerances: list[Tolerance] | None = Field(default=None, exclude_if=lambda s: s is None)
    # the assignment judged at in place of the default, from 1.6.0
    at: ByVariant | None = Field(default=None, exclude_if=lambda s: s is None)

    @model_validator(mode="after")
    def expects_what_a_verdict_says(self) -> Self:
        if self.at is not None and (not self.at or self.outcome == "variant"):
            raise ValueError("a case judged at an assignment names it, and is no variant")
        since = semver(self.schemaVersion)
        unsupported = self.outcome == "unsupported"
        if (self.reason is not None and not unsupported) or (
            unsupported and self.reason is None and since >= (1, 5, 0)
        ):
            raise ValueError("an unsupported case names the reason it expects, and only it")
        localized = self.outcome == "structural" and self.mode == "white"
        if (self.clause is not None) != localized:
            raise ValueError("a case names a clause exactly when it is white and structural")
        if (self.node is not None and self.clause is None) or (
            self.clause is not None and self.node is None and since >= (1, 5, 0)
        ):
            raise ValueError("a case names a node exactly when it names a clause")
        if self.alternatives is not None and (self.node is None or not self.alternatives):
            raise ValueError("a case names alternatives, at least one, only beside its node")
        if self.mode == "black" and self.outcome == "structural":
            raise ValueError("a black case is never structural: no verdict over a run can be")
        if self.outcome != "variant" and self.assignments:
            raise ValueError("only a variant case names assignments")
        if self.outcome == "variant" and not all(self.assignments or [{}]):
            raise ValueError("a variant case names every assignment it expects, none empty")
        seen = [hash.canonical(a) for a in self.assignments]
        if len(set(seen)) != len(seen):
            raise ValueError("an assignment repeats")
        ids = [k for a in [*self.assignments, self.at or {}] for k in a]
        ids += [self.clause] if self.clause else []
        ids += self.alternatives or []
        if not all(i.startswith(self.spec + ":") for i in ids):
            raise ValueError(f"a clause or a variant is not of {self.spec}")
        if self.mode == "black" and self.lower:
            raise ValueError("a black case runs the code, so it lowers nothing")
        n = 0 if unsupported else len(self.assignments or [{}])
        if (self.tolerances is None and since >= (1, 5, 0)) or (
            self.tolerances is not None and len(self.tolerances) != n
        ):
            raise ValueError(
                "a case names one tolerance per verdict it expects, none if unsupported"
            )
        for t in self.tolerances or []:
            holds(t, since)
        return self


class Card(Artifact):
    specHash: Hex64
    summary: str
    variantNotes: ByVariant
    readingGuide: str
    proseStatus: Literal["unreviewed", "human-reviewed"]
    reviewHash: Hex64 | None

    @model_validator(mode="after")
    def prose_has_no_numbers_and_review_has_hash(self) -> Self:
        for text in [self.summary, self.readingGuide, *self.variantNotes.values()]:
            rest = re.sub(TEMPLATE, "", text)
            if re.search(r"\{(clause|variant|prop):", rest):
                raise ValueError("card template is malformed; a template holds one id of its kind")
            if any(unicodedata.category(ch).startswith("N") for ch in rest):
                raise ValueError("card prose contains a literal number; use a template")
        if (self.proseStatus == "human-reviewed") != (self.reviewHash is not None):
            raise ValueError(
                "human-reviewed prose carries the reviewed hash, unreviewed prose none"
            )
        return self


class SpecEntry(Base):
    """One entry of `specs.json`: where a spec's definition lives and what it cites."""

    id: SpecId
    family: Name
    title: str
    module: LeanName
    declaration: LeanName
    papers: list[PaperRef]
    tags: list[Name]


def specs(text: str) -> list[SpecEntry]:
    """The entries of `specs.json`, a JSON list, each id once, each a module of `RunThePaper.Spec`,
    the modules the Lean rules test reads."""
    doc = json.loads(text)
    if not isinstance(doc, list):
        raise TypeError("specs.json is a JSON list")
    entries = [SpecEntry.model_validate(e) for e in doc]
    ids = [e.id for e in entries]
    if len(set(ids)) != len(ids):
        raise ValueError("specs.json lists a spec id twice")
    for e in entries:
        if not e.module.startswith("RunThePaper.Spec."):
            raise ValueError(f"{e.id} is not a module of RunThePaper.Spec: {e.module}")
    return entries


def level(v: Vectors) -> Literal["certified", "enclosed"]:
    """The level of a vector suite, computed from its engine, never stored."""
    return "certified" if v.engine == "lean_exact" else "enclosed"


MODELS: dict[str, type[Artifact]] = {
    "spec": Spec,
    "vectors": Vectors,
    "verdict": Verdict,
    "card": Card,
}
SCHEMAS: dict[str, type[Artifact]] = {**MODELS, "case": BenchCase}  # a case is no artifact kind


def json_schema(name: str) -> str:
    """The JSON Schema of one model of `SCHEMAS`, as deterministic text."""
    return json.dumps(SCHEMAS[name].model_json_schema(), indent=2, sort_keys=True) + "\n"
