"""The vector checker: one suite against one implementation, with no Lean in the room.

The client reads the suite the file name hashes to, feeds every case's inputs to a function and
says per case whether what came back lies in the enclosure the suite holds and how wide that
enclosure is. The comparison is exact: a rational of the suite and a float of the implementation
both become a `Fraction`, so no bound is widened by the reading of it. A suite of format `exact`
feeds rationals as `Fraction` entries, `binary32` and `binary64` feed floats, and an adapter turns
the nested rows into whatever the function takes. An array library takes no `Fraction` as a
number, so an adapter for one reads each entry as a float first:
`lambda r: numpy.asarray(r, dtype=float)`. A report is no verdict: it names no target and no
tolerance, and a case outside its enclosure is a failing case, nothing more; it locates no clause,
and the clauses the summary line names are the ones the suite's assignment deviates on.
"""

import math
import sys
from collections.abc import Callable, Mapping
from fractions import Fraction
from pathlib import Path
from typing import Literal, NamedTuple, Protocol, runtime_checkable

from rtp import contract, hash, migrate

Status = Literal["inside", "outside", "unjudged"]


@runtime_checkable
class Scalar(Protocol):
    """one number of an array library, which gives it with `item`"""

    def item(self) -> object: ...


@runtime_checkable
class Rows(Protocol):
    """a value with a first axis: a list, a tuple, an array, a tensor"""

    def __len__(self) -> int: ...
    def __getitem__(self, i: int, /) -> object: ...


class Out(NamedTuple):
    """one output of one case against its enclosure"""

    name: str
    inside: bool
    width: Fraction
    reason: str | None


class Judged(NamedTuple):
    """one case of a run: which it is and how it came out"""

    case: int
    singular: str | None
    status: Status
    width: Fraction
    reason: str | None


class Report(NamedTuple):
    """a whole run: every case and the code the caller exits with"""

    cases: list[Judged]
    code: int


def say(line: str) -> None:
    """one line of a report, on standard output; `print` belongs to the commands"""
    sys.stdout.write(line + "\n")


def load(path: str | Path) -> contract.Vectors:
    """One suite, through the contract, refused under a name that is not its content hash."""
    p = Path(path)
    v = migrate.load(p, contract.Vectors)
    name = f"vectors.{hash.hash_of(v)}.json"
    if p.name != name:
        raise ValueError(f"{p.name} holds the suite {name}")
    return v


def value(x: str, fmt: str) -> Fraction | float:
    """one number of a case, in the arithmetic the suite's format names"""
    return Fraction(x) if fmt == "exact" else float(Fraction(x))


def rows(shape: list[int], data: list[Fraction | float]) -> object:
    """the entries of a tensor as nested rows, row-major, a bare number at shape `[]`"""
    if not shape:
        return data[0]
    k = math.prod(shape[1:])
    return [rows(shape[1:], data[i * k : (i + 1) * k]) for i in range(shape[0])]


def same(x: object) -> object:
    """the adapter of a caller who gave none: the nested rows themselves"""
    return x


def inputs(case: contract.Case, fmt: str) -> dict[str, object]:
    """every input port of a case as nested rows, by the port's name"""
    return {n: rows(t.shape, [value(x, fmt) for x in t.data]) for n, t in case.inputs.items()}


def num(x: object) -> Fraction | None:
    """one entry of what a function gave, exactly, and none when it is no number"""
    if isinstance(x, Fraction | int | float):
        return Fraction(x)
    if isinstance(x, Scalar):
        return num(x.item())
    return None


def entries(got: object, shape: list[int]) -> list[Fraction] | None:
    """Every entry of a value of the expected shape, row-major.

    None when the value has another shape along some axis or holds what is no number, so a
    function that gives a transposed array fails its case instead of being read as another one.
    """
    if not shape:
        x = num(got)
        return None if x is None else [x]
    if not isinstance(got, Rows) or len(got) != shape[0]:
        return None
    out: list[Fraction] = []
    for i in range(shape[0]):
        more = entries(got[i], shape[1:])
        if more is None:
            return None
        out += more
    return out


def width(e: contract.Enclosure) -> Fraction:
    """the widest bound of one enclosure, and zero when it holds none"""
    return max(
        (Fraction(hi) - Fraction(lo) for lo, hi in zip(e.lo, e.hi, strict=True)),
        default=Fraction(0),
    )


def named(case: contract.Case, got: object) -> dict[str, object]:
    """what a function gave, by output name; a case with one output takes the value itself"""
    if isinstance(got, Mapping):
        return {str(k): v for k, v in got.items()}
    return {next(iter(case.outputs)): got} if len(case.outputs) == 1 else {}


def judge(case: contract.Case, got: object) -> list[Out]:
    """Every output of one case against its enclosure, in exact arithmetic.

    One entry per output port of the case: whether every entry of it is inside, the widest
    enclosure of that output, and the first entry outside, or what came back instead of a value.
    """
    by_name = named(case, got)
    out = []
    for name, e in case.outputs.items():
        if name not in by_name:
            out.append(Out(name, False, width(e), "nothing came back under this name"))
            continue
        xs = entries(by_name[name], e.shape)
        if xs is None:
            out.append(Out(name, False, width(e), f"no value of shape {e.shape}"))
            continue
        first = next(
            (
                f"entry {i} is {x}, outside [{lo}, {hi}]"
                for i, (x, lo, hi) in enumerate(zip(xs, e.lo, e.hi, strict=True))
                if not Fraction(lo) <= x <= Fraction(hi)
            ),
            None,
        )
        out.append(Out(name, first is None, width(e), first))
    return out


def singular(v: contract.Vectors, i: int) -> str | None:
    """the name the generator gives a case, when the case is one of its singular inputs.

    The drawn cases come first and the singular ones last, in the order the generator names them.
    """
    k = len(v.cases) - len(v.generator.singular)
    return v.generator.singular[i - k] if 0 <= i - k < len(v.generator.singular) else None


def deviations(v: contract.Vectors, s: contract.Spec) -> list[str]:
    """The clauses of the variants this assignment reads against the spec's default.

    A property of the suite, not of a failing case: the default assignment deviates on nothing.
    """
    on = {x.id: x.default for x in s.variants if x.id in v.assignment}
    off = {i for i, d in on.items() if v.assignment[i] != d}
    return [c.id for c in s.clauses if off & set(c.variants)]


def reading(suite: Path, v: contract.Vectors, at: str | Path | None) -> contract.Spec | None:
    """The spec a suite names, from the path the caller gave or from beside the suite.

    None when no spec document sits where the suite was read from; a document that is not the
    spec the suite names is refused, since its clauses are then another method's.
    """
    p = Path(at) if at is not None else suite.parent / f"spec.{v.specHash}.json"
    if at is None and not p.is_file():
        return None
    s = migrate.load(p, contract.Spec)
    if hash.hash_of(s) != v.specHash:
        raise ValueError(f"{p.name} is not the spec {v.specHash} the suite names")
    return s


def attempt(
    case: contract.Case, fn: Callable[..., object], make: Callable[[object], object], fmt: str
) -> list[Out] | str:
    """one case judged, or why the function gave nothing to judge"""
    try:
        outs = judge(case, fn(**{n: make(x) for n, x in inputs(case, fmt).items()}))
    except Exception as x:  # what a target's code does is not this client's to trust
        return f"{type(x).__name__}: {x}"
    return outs


def run(
    path: str | Path,
    fn: Callable[..., object],
    *,
    adapt: Callable[[object], object] | None = None,
    spec: str | Path | None = None,
) -> Report:
    """One suite against one implementation: every case fed, judged and summed up.

    The function is called with one keyword argument per input port, through the adapter when the
    caller gave one, and gives one value per output port by name, or the value itself when the
    case has one output. A case the suite leaves without an expected output is counted unjudged;
    only a singular case may be, so a drawn one fails the run. Every failing case prints; the
    summary line prints after them, ending with the clauses of the variants this assignment reads
    against the spec's default when the spec document is there to read and the assignment
    deviates, and the code is nonzero when a case is outside, when a drawn case has no output, or
    when no case has an output to judge.
    """
    p = Path(path)
    v = load(p)
    s = reading(p, v, spec)
    clauses = [] if s is None else deviations(v, s)
    make = same if adapt is None else adapt
    judged: list[Judged] = []
    for i, c in enumerate(v.cases):
        name = singular(v, i)
        if not c.outputs:
            judged.append(Judged(i, name, "unjudged", Fraction(0), None))
            continue
        got = attempt(c, fn, make, v.format)
        if isinstance(got, str):
            judged.append(Judged(i, name, "outside", Fraction(0), got))
            continue
        bad = [o for o in got if not o.inside]
        why = "; ".join(f"{o.name}: {o.reason}" for o in bad)
        judged.append(
            Judged(i, name, "outside" if bad else "inside", max(o.width for o in got), why or None)
        )
    for j in judged:
        if j.status == "outside":
            at = f"case {j.case}" + (f" {j.singular}" if j.singular else "")
            say(f"{at}: {j.reason}")
        elif j.status == "unjudged" and j.singular is None:
            say(f"case {j.case} has no expected output")
    blank = any(j.status == "unjudged" and j.singular is None for j in judged)
    outside = sum(1 for j in judged if j.status == "outside")
    unjudged = sum(1 for j in judged if j.status == "unjudged")
    pairs = ",".join(f"{i.rpartition(':')[2]}={o}" for i, o in v.assignment.items())
    off = f" deviates on clauses {' '.join(clauses)}" if clauses else ""
    say(
        f"{p.name} {pairs} {contract.level(v)} judged {len(judged) - unjudged}"
        f" unjudged {unjudged} outside {outside} width {max((j.width for j in judged), default=0)}"
        f"{off}"
    )
    if unjudged == len(judged):
        say("no case of this suite has an expected output")
        return Report(judged, 1)
    return Report(judged, 1 if outside or blank else 0)
