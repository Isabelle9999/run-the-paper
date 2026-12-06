"""The capture document: a target's graphs in the IR the conformance checker evaluates.

The child writes what `torch.export` produced, node by node, with the adapter's answer for each;
`lower` turns that into IR nodes. A node the adapter accepts keeps the adapter's kind; a node it
refuses is lowered when the table in `lower_graph` writes it as IR kinds with the same value over
the reals, and anything else makes the whole capture a rejection naming the ATen overload and its
source line. Nothing is approximated: a lowering is an equal expression, and the evaluator rounds
every node outward, so the enclosure of the expression holds every correctly rounded result of
the operator it replaces. Like the gate report, a capture is no entry of `contract.MODELS`: it
states what the code computes, not a verdict about it.
"""

import hashlib
import math
import re
import struct
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any, Literal, Self

from pydantic import Field, model_validator

from rtp import contract, hash

Format = Literal["binary32", "binary64"]
DTYPES = {"binary32": "torch.float32", "binary64": "torch.float64"}
PLAIN = ("exp", "log", "sqrt", "abs", "inv", "relu", "tanh", "sigmoid", "sin", "cos", "reshape")
BINARY = ("add", "sub", "mul_elem", "max_elem", "min_elem")
Kind = Literal[
    "input",
    "const",
    "broadcast_to",
    "reshape",
    "softmax",
    "reduce_sum",
    "reduce_mean",
    "add",
    "sub",
    "mul_elem",
    "max_elem",
    "min_elem",
    "exp",
    "log",
    "sqrt",
    "abs",
    "inv",
    "relu",
    "tanh",
    "sigmoid",
    "sin",
    "cos",
]
ATTRS = {
    "input": {"port"},
    "const": {"value"},
    "softmax": {"axis"},
    "reduce_sum": {"axes", "keepdim"},
    "reduce_mean": {"axes", "keepdim"},
}
LOG_SOFTMAX = ("aten.log_softmax.int", "aten._log_softmax.default")
COMMIT = re.compile(r"^([0-9a-f]{40}|[0-9a-f]{64})$")
MODULE = re.compile(r"^[A-Za-z_]\w*(\.[A-Za-z_]\w*)*$")
NAME = re.compile(r"^[A-Za-z_]\w*$")


def target(text: str, root: Path, version: str) -> contract.Target:
    """A target as the capture records it.

    `<file.py>::<function>` is a file under `root`: repository is its path, commit `sha256:` and
    the SHA-256 of its bytes. `<path-or-url>@<commit>::<module>:<function>` is a git repository at
    a full commit, and the entry is `<module>:<function>`. Anything else is refused.
    """
    left, sep, entry = text.rpartition("::")
    module, colon, fn = entry.rpartition(":")
    if not sep or not NAME.match(fn) or (colon and not MODULE.match(module)):
        raise ValueError(f"{text}: a target is <file.py>::<function> or <repo>@<commit>::<m>:<f>")
    if colon:
        repo, _, commit = left.rpartition("@")
        if not repo or not COMMIT.match(commit):
            raise ValueError(f"{text}: a repository target names a full commit hash")
        return contract.Target(
            repository=repo, commit=commit, entry=entry, framework="torch", version=version
        )
    path = root / left
    if not left.endswith(".py") or not path.is_file():
        raise ValueError(f"{text}: {left} is no Python file")
    return contract.Target(
        repository=Path(left).as_posix(),
        commit="sha256:" + hashlib.sha256(path.read_bytes()).hexdigest(),
        entry=fn,
        framework="torch",
        version=version,
    )


def absent() -> Any:
    """a field a node has only when its kind needs it"""
    return Field(default=None, exclude_if=lambda v: v is None)


class Node(contract.Base):
    """One IR node: its kind, the nodes it reads, its shape, and the code it came from."""

    id: contract.Nat
    kind: Kind
    parents: list[contract.Nat]
    shape: list[contract.Nat]
    aten: str
    source: str
    axes: list[contract.Nat] | None = absent()
    keepdim: bool | None = absent()
    axis: contract.Nat | None = absent()
    port: contract.Name | None = absent()
    value: contract.Tensor | None = absent()

    @model_validator(mode="after")
    def fits_its_kind(self) -> Self:
        has = {
            k for k in ("axes", "keepdim", "axis", "port", "value") if getattr(self, k) is not None
        }
        if has != ATTRS.get(self.kind, set()):
            raise ValueError(f"a {self.kind} node carries {sorted(has)}")
        if self.value is not None and self.value.shape != self.shape:
            raise ValueError("a constant's value has the node's shape")
        if any(p >= self.id for p in self.parents):
            raise ValueError("a node reads only nodes before it")
        return self


class Graph(contract.Base):
    """The graph of one shape of the suite: its input shapes, nodes, input nodes and output."""

    shapes: dict[contract.Name, list[contract.Nat]]
    nodes: list[Node]
    inputs: dict[contract.Name, contract.Nat]
    output: contract.Nat

    @model_validator(mode="after")
    def nodes_are_positions(self) -> Self:
        if [n.id for n in self.nodes] != list(range(len(self.nodes))):
            raise ValueError("node ids are their positions")
        if self.output >= len(self.nodes):
            raise ValueError("the output is a node of the graph")
        ports = sorted((n.port, n.id) for n in self.nodes if n.port is not None)
        if ports != sorted(self.inputs.items()):
            raise ValueError("every port is one input node")
        return self


class Rejection(contract.Base):
    """Why there is no graph: the operator or step refused, where it is, and the reason."""

    operator: str
    source: str
    reason: str


class Capture(contract.Base):
    """One target captured against one spec and its default suite."""

    schemaVersion: contract.Version
    specHash: contract.Hex64
    vectorsHash: contract.Hex64
    target: contract.Target
    format: Format
    lowered: list[Literal["log_softmax"]]
    ports: dict[contract.Name, str]
    graphs: list[Graph] | None
    rejection: Rejection | None

    @model_validator(mode="after")
    def graphs_or_a_rejection(self) -> Self:
        if (self.graphs is None) == (self.rejection is None) or self.graphs == []:
            raise ValueError("a capture holds graphs or a rejection")
        if any(set(g.inputs) != set(self.ports) for g in self.graphs or []):
            raise ValueError("every graph has one input node per port")
        return self


class Refused(Exception):
    """a node no rule lowers"""


def number(a: object) -> Fraction:
    """a scalar argument of a node: an integer, or the exact rational of a float"""
    if isinstance(a, dict) and "float" in a:
        return Fraction(a["float"])
    if isinstance(a, int) and not isinstance(a, bool):
        return Fraction(a)
    raise Refused(f"{a} is neither a tensor of the graph nor a number")


def rounded(x: Fraction, fmt: str) -> str:
    """a scalar of the code in the format, the value the tensor library's kernels compute with"""
    f = float(x)
    if fmt == "binary32":
        try:
            f = struct.unpack("<f", struct.pack("<f", f))[0]
        except OverflowError as e:
            raise Refused(f"the scalar {x} overflows binary32") from e
    return str(Fraction(f))


def fits(src: list[int], dst: list[int]) -> bool:
    """whether `src` broadcasts to `dst`"""
    return len(src) <= len(dst) and all(
        a in (1, b) for a, b in zip(src[::-1], dst[::-1], strict=False)
    )


def arg(r: dict[str, Any], i: int, key: str, default: object = None) -> Any:
    """argument `i` of a raw node, or its keyword `key`"""
    return r["args"][i] if len(r["args"]) > i else r["kwargs"].get(key, default)


def lower_graph(g: dict[str, Any], fmt: str, lowered: list[str]) -> Graph | Rejection:
    """One graph of the child's result as IR nodes, or the rejection of its first refused node."""
    nodes: list[Node] = []
    ids: dict[str, int] = {}
    out: list[int] = []

    def emit(r: dict[str, Any], kind: str, parents: list[int], shape: list[int], **at: Any) -> int:
        aten = "" if r["op"] == "placeholder" else r["target"]
        n = {"id": len(nodes), "kind": kind, "parents": parents, "shape": shape, "aten": aten}
        nodes.append(Node.model_validate({**n, "source": r["source"], **at}))
        return len(nodes) - 1

    def ref(a: object) -> int:
        if not isinstance(a, dict) or a.get("node") not in ids:
            raise Refused(f"{a} is no tensor of the graph")
        return ids[a["node"]]

    def widen(r: dict[str, Any], i: int, shape: list[int]) -> int:
        """an operand broadcast to `shape`, a node even where it is the identity, so a graph
        is one graph at every shape"""
        if not fits(nodes[i].shape, shape):
            raise Refused(f"shape {nodes[i].shape} does not broadcast to {shape}")
        return emit(r, "broadcast_to", [i], shape)

    def operand(r: dict[str, Any], a: object) -> int:
        """a tensor or a scalar operand, as a node of the output's shape"""
        if isinstance(a, dict) and "node" in a:
            return widen(r, ref(a), r["shape"])
        v = contract.Tensor(shape=[], data=[rounded(number(a), fmt)])
        return widen(r, emit(r, "const", [], [], value=v), r["shape"])

    def binary(kind: str, first: int = 0, second: int = 1) -> Callable[[dict[str, Any]], int]:
        def rule(r: dict[str, Any]) -> int:
            if arg(r, 2, "alpha", 1) != 1:
                raise Refused(r["refusal"])
            a, b = operand(r, r["args"][first]), operand(r, r["args"][second])
            return emit(r, kind, [a, b], r["shape"])

        return rule

    def div(r: dict[str, Any]) -> int:
        inv = emit(r, "inv", [operand(r, r["args"][1])], r["shape"])
        return emit(r, "mul_elem", [operand(r, r["args"][0]), inv], r["shape"])

    def neg(r: dict[str, Any]) -> int:
        return emit(r, "sub", [operand(r, 0), operand(r, r["args"][0])], r["shape"])

    def clamp(r: dict[str, Any]) -> int:
        x = operand(r, r["args"][0])
        for kind, bound in (("max_elem", arg(r, 1, "min")), ("min_elem", arg(r, 2, "max"))):
            if bound is not None:
                x = emit(r, kind, [x, operand(r, bound)], r["shape"])
        return x

    def reshape(r: dict[str, Any]) -> int:
        return emit(r, "reshape", [ref(r["args"][0])], r["shape"])

    def spread(r: dict[str, Any]) -> int:
        """`std` and `var`: the sum of squared deviations over the degrees of freedom left, the
        count summed in the graph, so its constants are the same at every shape"""
        x = ref(r["args"][0])
        xs, dim, c = nodes[x].shape, arg(r, 1, "dim"), r["kwargs"].get("correction")
        axes = sorted({d % len(xs) for d in (range(len(xs)) if dim is None else dim)})
        c = Fraction(1) if c is None else number(c)
        k = math.prod(xs[a] for a in axes) - c
        if k <= 0:
            raise Refused(f"the correction leaves {k} degrees of freedom")
        keep = [1 if i in axes else s for i, s in enumerate(xs)]
        m = emit(r, "reduce_mean", [x], keep, axes=axes, keepdim=True)
        d = emit(r, "sub", [x, widen(r, m, xs)], xs)
        keepdim = bool(r["kwargs"].get("keepdim", False))
        sq = emit(r, "mul_elem", [d, d], xs)
        s = emit(r, "reduce_sum", [sq], r["shape"], axes=axes, keepdim=keepdim)

        def const(q: Fraction) -> int:
            return emit(r, "const", [], [], value=contract.Tensor(shape=[], data=[str(q)]))

        ones = widen(r, const(Fraction(1)), xs)
        n = emit(r, "reduce_sum", [ones], r["shape"], axes=axes, keepdim=keepdim)
        dof = emit(r, "sub", [n, widen(r, const(c), r["shape"])], r["shape"])
        v = emit(r, "mul_elem", [s, emit(r, "inv", [dof], r["shape"])], r["shape"])
        return emit(r, "sqrt", [v], r["shape"]) if r["target"].startswith("aten.std.") else v

    rules: dict[str, Callable[[dict[str, Any]], int]] = {
        "aten.add.Tensor": binary("add"),
        "aten.sub.Tensor": binary("sub"),
        "aten.rsub.Scalar": binary("sub", 1, 0),
        "aten.mul.Tensor": binary("mul_elem"),
        "aten.div.Tensor": div,
        "aten.neg.default": neg,
        "aten.clamp.default": clamp,
        "aten.unsqueeze.default": reshape,
        "aten.squeeze.dim": reshape,
        "aten.squeeze.dims": reshape,
        "aten.squeeze.default": reshape,
        "aten.std.correction": spread,
        "aten.var.correction": spread,
    }

    def accepted(r: dict[str, Any]) -> int:
        k = r["kind"]
        kind = "reshape" if k["kind"] == "flatten" else k["kind"]
        if kind in BINARY:
            return binary(kind)(r)
        at = {"axes": k["axes"], "keepdim": k["keepdim"]} if kind.startswith("reduce_") else {}
        if kind == "softmax":
            at = {"axis": k["axis"]}
        if kind in PLAIN or at:
            return emit(r, kind, [ref(r["args"][0])], r["shape"], **at)
        raise Refused(f"the adapter's kind {kind} needs a payload or shape rule a capture lacks")

    def node(r: dict[str, Any]) -> None:
        if r["op"] == "output":
            out.extend(ref(a) for a in r["args"][0])
        elif r["dtype"] != DTYPES[fmt]:
            raise Refused(f"{r['dtype']} is not the format's {DTYPES[fmt]}")
        elif r["op"] == "placeholder" and r.get("port"):
            ids[r["name"]] = emit(r, "input", [], r["shape"], port=r["port"])
        elif r["op"] == "placeholder" and r.get("value"):
            v = contract.Tensor.model_validate(r["value"])
            ids[r["name"]] = emit(r, "const", [], r["shape"], value=v)
        elif r["op"] != "call_function":
            raise Refused(f"a {r['op']} node is neither a port, a constant nor an operator")
        elif r["kind"] is not None:
            ids[r["name"]] = accepted(r)
        elif r["target"] in rules:
            ids[r["name"]] = rules[r["target"]](r)
        elif r["target"] in LOG_SOFTMAX and "log_softmax" not in lowered:
            raise Refused("log_softmax is lowered to log of softmax only with --lower log_softmax")
        else:
            raise Refused(r["refusal"])

    for r in g["nodes"]:
        try:
            node(r)
        except Refused as e:
            return Rejection(operator=r["target"], source=r["source"], reason=str(e))
    if len(out) != 1:
        return Rejection(
            operator="output", source="", reason=f"the function gives {len(out)} values"
        )
    inputs = {n.port: n.id for n in nodes if n.port is not None}
    return Graph(shapes=g["shapes"], nodes=nodes, inputs=inputs, output=out[0])


def lower(raw: dict[str, Any], fmt: str, lowered: list[str]) -> list[Graph] | Rejection:
    """The child's result as IR graphs, one per shape of the suite, or the first rejection."""
    if "rejection" in raw:
        return Rejection.model_validate(raw["rejection"])
    graphs = []
    for g in raw["graphs"]:
        x = lower_graph(g, fmt, lowered)
        if isinstance(x, Rejection):
            return x
        graphs.append(x)
    return graphs


def write(folder: Path, capture: Capture) -> Path:
    """The capture's canonical text and one newline, as `captures/capture.<hash>.json`."""
    path = folder / "captures" / f"capture.{hash.hash_of(capture)}.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    text = hash.canonical(capture.model_dump(mode="json")) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")
    return path
