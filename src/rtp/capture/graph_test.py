import hashlib
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from pydantic import ValidationError

from rtp import contract, hash
from rtp.capture import graph
from rtp.contract_test import H

C40 = "a" * 40


def ref(name: str) -> dict[str, str]:
    return {"node": name}


def op(
    name: str,
    target: str,
    *args: object,
    shape: tuple[int, ...] = (2,),
    kind: dict[str, Any] | None = None,
    **more: Any,
) -> dict[str, Any]:
    """one call node as the child writes it, refused by the adapter unless it has a kind"""
    return {
        "name": name,
        "op": "call_function",
        "target": target,
        "args": list(args),
        "kwargs": {},
        "shape": list(shape),
        "dtype": "torch.float64",
        "source": "t.py:3",
        "kind": kind,
        "refusal": None if kind else f"NotImplementedError: unsupported PyTorch op: {target}",
        **more,
    }


def port(name: str, shape: tuple[int, ...] = (2,), dtype: str = "torch.float64") -> dict[str, Any]:
    return {**op(name, name, shape=shape, port=name), "op": "placeholder", "dtype": dtype}


def output(*names: str) -> dict[str, Any]:
    return {**op("output", "output", [ref(n) for n in names]), "op": "output", "dtype": None}


def raw(*nodes: dict[str, Any], **shapes: list[int]) -> dict[str, Any]:
    """the child's result: one graph of these nodes"""
    return {"graphs": [{"shapes": shapes or {"x": [2]}, "nodes": list(nodes)}]}


def lowered(r: dict[str, Any], fmt: str = "binary64", lower: tuple[str, ...] = ()) -> graph.Graph:
    g = graph.lower(r, fmt, list(lower))
    assert isinstance(g, list), g
    return g[0]


def rejected(r: dict[str, Any], fmt: str = "binary64") -> graph.Rejection:
    g = graph.lower(r, fmt, [])
    assert isinstance(g, graph.Rejection), g
    return g


def kinds(g: graph.Graph) -> list[str]:
    return [n.kind for n in g.nodes]


def test_a_file_target_is_its_path_and_the_hash_of_its_bytes(tmp_path: Path) -> None:
    (tmp_path / "pkg").mkdir()
    (tmp_path / "pkg" / "t.py").write_bytes(b"def f(x):\n    return x\n")
    t = graph.target("pkg/t.py::f", tmp_path, "2.14.1")
    digest = hashlib.sha256(b"def f(x):\n    return x\n").hexdigest()
    assert t == contract.Target(
        repository="pkg/t.py",
        commit=f"sha256:{digest}",
        entry="f",
        framework="torch",
        version="2.14.1",
    )


def test_a_repository_target_is_its_source_commit_module_and_function(tmp_path: Path) -> None:
    t = graph.target(f"https://example.org/r.git@{C40}::pkg.loss:grpo_loss", tmp_path, "2")
    assert (t.repository, t.commit, t.entry) == (
        "https://example.org/r.git",
        C40,
        "pkg.loss:grpo_loss",
    )
    t = graph.target(f"../r@{'b' * 64}::m:f", tmp_path, "2")
    assert (t.repository, t.commit, t.entry) == ("../r", "b" * 64, "m:f")
    for short in ("main", "abc123", "A" * 40):  # a branch, a short hash: a name that can move
        with pytest.raises(ValueError, match="full commit"):
            graph.target(f"r@{short}::m:f", tmp_path, "2")
    with pytest.raises(ValueError, match="full commit"):
        graph.target("r::m:f", tmp_path, "2")


def test_a_target_without_a_function_is_refused(tmp_path: Path) -> None:
    (tmp_path / "t.py").write_text("def f(x):\n    return x\n", encoding="utf-8")
    (tmp_path / "t.txt").write_text("f\n", encoding="utf-8")
    for text in ("t.py", "t.py::", "t.py::1f", f"r@{C40}::m:", f"r@{C40}::m.:f", f"r@{C40}::"):
        with pytest.raises(ValueError, match="a target is"):
            graph.target(text, tmp_path, "2")
    for text in ("t.txt::f", "missing.py::f"):
        with pytest.raises(ValueError, match="is no Python file"):
            graph.target(text, tmp_path, "2")


def test_a_node_the_adapter_accepts_keeps_the_adapter_s_kind() -> None:
    g = lowered(
        raw(
            port("x", (2, 3)),
            op("e", "aten.exp.default", ref("x"), shape=(2, 3), kind={"kind": "exp"}),
            op(
                "s",
                "aten.softmax.int",
                ref("e"),
                -1,
                shape=(2, 3),
                kind={"kind": "softmax", "axis": 1},
            ),
            op(
                "f",
                "aten.flatten.using_ints",
                ref("s"),
                shape=(6,),
                kind={"kind": "flatten", "value_shape": [2, 3]},
            ),
            op(
                "r",
                "aten.sum.dim_IntList",
                ref("f"),
                [0],
                shape=(),
                kind={"kind": "reduce_sum", "axes": [0], "keepdim": False},
            ),
            output("r"),
            x=[2, 3],
        )
    )
    assert kinds(g) == ["input", "exp", "softmax", "reshape", "reduce_sum"]
    assert [n.parents for n in g.nodes] == [[], [0], [1], [2], [3]]
    assert (g.nodes[2].axis, g.nodes[4].axes, g.nodes[4].keepdim) == (1, [0], False)
    assert [n.shape for n in g.nodes] == [[2, 3], [2, 3], [2, 3], [6], []]
    assert (g.nodes[1].aten, g.nodes[1].source) == ("aten.exp.default", "t.py:3")
    assert (g.inputs, g.output, g.shapes) == ({"x": 0}, 4, {"x": [2, 3]})
    assert "axes" not in g.nodes[1].model_dump(mode="json")  # a kind's attributes, no others
    r = rejected(
        raw(
            port("x"),
            op("m", "aten.matmul.default", ref("x"), ref("x"), kind={"kind": "matmul"}),
            output("m"),
        )
    )
    assert (r.operator, r.reason) == (
        "aten.matmul.default",
        "the adapter's kind matmul needs a payload or shape rule a capture lacks",
    )


TWO = {"x": [2], "y": [2]}
LOWERED = [
    (
        [port("y"), op("d", "aten.div.Tensor", ref("x"), ref("y"))],
        TWO,
        ["input", "input", "broadcast_to", "inv", "broadcast_to", "mul_elem"],
        [[], [], [1], [2], [0], [4, 3]],
    ),
    (
        [op("d", "aten.div.Tensor", ref("x"), {"float": "2"})],
        None,
        ["input", "const", "broadcast_to", "inv", "broadcast_to", "mul_elem"],
        [[], [], [1], [2], [0], [4, 3]],
    ),
    (
        [op("d", "aten.neg.default", ref("x"))],
        None,
        ["input", "const", "broadcast_to", "broadcast_to", "sub"],
        [[], [], [1], [0], [2, 3]],
    ),
    (
        [op("d", "aten.rsub.Scalar", ref("x"), 1)],
        None,
        ["input", "const", "broadcast_to", "broadcast_to", "sub"],
        [[], [], [1], [0], [2, 3]],
    ),
    (
        [op("d", "aten.clamp.default", ref("x"), {"float": "4/5"}, {"float": "6/5"})],
        None,
        [
            "input",
            "broadcast_to",
            "const",
            "broadcast_to",
            "max_elem",
            "const",
            "broadcast_to",
            "min_elem",
        ],
        [[], [0], [], [2], [1, 3], [], [5], [4, 6]],
    ),
    (
        [op("d", "aten.add.Tensor", ref("x"), {"float": "1/2"})],
        None,
        ["input", "broadcast_to", "const", "broadcast_to", "add"],
        [[], [0], [], [2], [1, 3]],
    ),
    (
        [op("d", "aten.mul.Tensor", ref("x"), 2)],
        None,
        ["input", "broadcast_to", "const", "broadcast_to", "mul_elem"],
        [[], [0], [], [2], [1, 3]],
    ),
    (
        [op("d", "aten.unsqueeze.default", ref("x"), -1, shape=(2, 1))],
        None,
        ["input", "reshape"],
        [[], [0]],
    ),
    ([op("d", "aten.squeeze.dim", ref("x"), -1)], {"x": [2, 1]}, ["input", "reshape"], [[], [0]]),
    (
        [op("d", "aten.std.correction", ref("x"), shape=())],
        {"x": [3]},
        [
            "input",
            "reduce_mean",
            "broadcast_to",
            "sub",
            "mul_elem",
            "reduce_sum",
            "const",
            "broadcast_to",
            "reduce_sum",
            "const",
            "broadcast_to",
            "sub",
            "inv",
            "mul_elem",
            "sqrt",
        ],
        [[], [0], [1], [0, 2], [3, 3], [4], [], [6], [7], [], [9], [8, 10], [11], [5, 12], [13]],
    ),
    (
        [
            port("y", (2, 3)),
            op("d", "aten.add.Tensor", ref("x"), ref("y"), shape=(2, 3), kind={"kind": "add"}),
        ],
        {"x": [2, 1], "y": [2, 3]},
        ["input", "input", "broadcast_to", "broadcast_to", "add"],
        [[], [], [0], [1], [2, 3]],
    ),
]
IDS = [
    "div by a tensor",
    "div by a scalar",
    "neg",
    "rsub",
    "clamp",
    "add of a scalar",
    "mul by a scalar",
    "unsqueeze",
    "squeeze",
    "std",
    "operands of two shapes",
]


@pytest.mark.parametrize(("nodes", "shapes", "want", "parents"), LOWERED, ids=IDS)
def test_a_refused_operator_is_lowered_to_ir_kinds(
    nodes: list[dict[str, Any]],
    shapes: dict[str, list[int]] | None,
    want: list[str],
    parents: list[list[int]],
) -> None:
    shapes = shapes or {"x": [2]}
    ports = [port(p, tuple(s)) for p, s in shapes.items() if p not in {n["name"] for n in nodes}]
    g = lowered(raw(*ports, *nodes, output("d"), **shapes))
    assert kinds(g) == want
    assert [n.parents for n in g.nodes] == parents
    assert all(n.aten == nodes[-1]["target"] for n in g.nodes if n.kind != "input")  # the code
    assert g.nodes[g.output].shape == nodes[-1]["shape"]


def test_lowering_writes_the_exact_constants_of_each_rule() -> None:
    g = lowered(
        raw(
            port("x", (3,)),
            op(
                "d",
                "aten.var.correction",
                ref("x"),
                [0],
                shape=(1,),
                kwargs={"correction": 0, "keepdim": True},
            ),
            output("d"),
            x=[3],
        )
    )
    assert kinds(g)[-1] == "mul_elem"  # var has no root
    assert [n.value.data for n in g.nodes if n.value] == [["1"], ["0"]]  # a count, no correction
    assert (g.nodes[5].axes, g.nodes[5].keepdim, g.nodes[5].shape) == ([0], True, [1])
    assert (g.nodes[8].kind, g.nodes[8].axes, g.nodes[8].shape) == ("reduce_sum", [0], [1])
    kw = {"correction": 0, "keepdim": True}
    var = op("d", "aten.var.correction", ref("x"), [0], shape=(1,), kwargs=kw)
    wider = raw(port("x", (5,)), var, output("d"), x=[5])
    assert [n.value for n in lowered(wider).nodes] == [n.value for n in g.nodes]  # one graph
    g = lowered(
        raw(port("x"), op("d", "aten.clamp.default", ref("x"), None, {"float": "6/5"}), output("d"))
    )
    assert kinds(g) == ["input", "broadcast_to", "const", "broadcast_to", "min_elem"]
    assert g.nodes[2].value == contract.Tensor(shape=[], data=[str(Fraction(1.2))])  # rounded
    g = lowered(raw(port("x"), op("d", "aten.neg.default", ref("x")), output("d")))
    assert g.nodes[1].value == contract.Tensor(shape=[], data=["0"])


def test_log_softmax_is_refused_by_name_unless_lowered() -> None:
    r = rejected(raw(port("x"), op("l", "aten.log_softmax.int", ref("x"), -1), output("l")))
    assert r.operator == "aten.log_softmax.int"
    assert r.reason == "log_softmax is lowered to log of softmax only with --lower log_softmax"
    decomposed = raw(
        port("x"),
        op("s", "aten.softmax.int", ref("x"), -1, kind={"kind": "softmax", "axis": 0}),
        op("l", "aten.log.default", ref("s"), kind={"kind": "log"}),
        output("l"),
    )
    assert kinds(lowered(decomposed, lower=("log_softmax",))) == ["input", "softmax", "log"]


def test_an_operator_no_rule_lowers_is_refused_with_its_source() -> None:
    r = rejected(
        raw(port("x"), op("g", "aten.gather.default", ref("x"), -1, ref("x")), output("g"))
    )
    assert r == graph.Rejection(
        operator="aten.gather.default",
        source="t.py:3",
        reason="NotImplementedError: unsupported PyTorch op: aten.gather.default",
    )


REFUSED = [
    (
        op(
            "d",
            "aten.sub.Tensor",
            ref("x"),
            ref("x"),
            refusal="torch.sub with alpha != 1",
            kwargs={"alpha": 2},
        ),
        "torch.sub with alpha != 1",
    ),
    (
        op("d", "aten.add.Tensor", ref("x"), {"other": "torch.float32"}),
        "is neither a tensor of the graph nor a number",
    ),
    (op("d", "aten.add.Tensor", ref("x"), True), "is neither a tensor of the graph nor a number"),
    (op("d", "aten.add.Tensor", ref("x"), ref("nowhere")), "is no tensor of the graph"),
    (
        op("d", "aten.add.Tensor", ref("x"), ref("x"), shape=(3,)),
        "shape [2] does not broadcast to [3]",
    ),
    (
        op("d", "aten.std.correction", ref("x"), shape=(), kwargs={"correction": {"float": "2"}}),
        "leaves 0 degrees of freedom",
    ),
    (
        {**op("d", "aten.exp.default", ref("x")), "op": "call_method"},
        "a call_method node is neither",
    ),
    ({**port("d"), "port": None}, "a placeholder node is neither"),
]


@pytest.mark.parametrize(("node", "why"), REFUSED)
def test_a_rejection_names_the_first_node_no_rule_lowers(node: dict[str, Any], why: str) -> None:
    r = rejected(raw(port("x"), node, output("d")))
    assert (r.operator, r.source) == (node["target"], "t.py:3")
    assert why in r.reason


def test_a_function_gives_one_value() -> None:
    r = rejected(raw(port("x"), output("x", "x")))
    assert r == graph.Rejection(operator="output", source="", reason="the function gives 2 values")


def test_a_constant_is_the_exact_rational_of_its_float() -> None:
    lifted = {
        **port("w"),
        "port": None,
        "value": {"shape": [2], "data": ["3602879701896397/36028797018963968", "-1"]},
    }
    nodes = [
        port("x"),
        lifted,
        op("d", "aten.mul.Tensor", ref("x"), {"float": "3602879701896397/36028797018963968"}),
        output("d"),
    ]
    g = lowered(raw(*nodes))
    assert g.nodes[1].kind == "const"
    assert g.nodes[1].value == contract.Tensor(shape=[2], data=lifted["value"]["data"])
    assert g.nodes[1].aten == ""  # a lifted constant is no operator
    assert g.nodes[2].kind == "broadcast_to"  # every operand is widened, the identity too
    assert g.nodes[3].value == contract.Tensor(
        shape=[], data=["3602879701896397/36028797018963968"]
    )
    single = [{**n, "dtype": "torch.float32"} if n["dtype"] else n for n in nodes]
    g = lowered(raw(*single), "binary32")  # the scalar 0.1 as the kernel takes it: float32(0.1)
    assert g.nodes[3].value == contract.Tensor(shape=[], data=["13421773/134217728"])
    r = rejected(
        raw(*[{**n, "args": [ref("x"), 1e39]} if n["name"] == "d" else n for n in single]),
        "binary32",
    )
    assert (
        "is neither a tensor" in r.reason
    )  # a float literal reaches the parent only as a rational
    huge = {"float": str(10**39)}
    r = rejected(
        raw(*[{**n, "args": [ref("x"), huge]} if n["name"] == "d" else n for n in single]),
        "binary32",
    )
    assert r.reason == f"the scalar {10**39} overflows binary32"


def test_a_dtype_other_than_the_format_is_refused() -> None:
    r = rejected(raw(port("x", dtype="torch.float32"), output("x")))
    assert (r.operator, r.reason) == ("x", "torch.float32 is not the format's torch.float64")
    nodes = [
        port("x"),
        {**op("c", "aten.gt.Scalar", ref("x"), 0), "dtype": "torch.bool"},
        output("c"),
    ]
    assert rejected(raw(*nodes)).reason == "torch.bool is not the format's torch.float64"
    assert lowered(raw(port("x", dtype="torch.float32"), output("x")), "binary32").inputs == {
        "x": 0
    }


def test_a_child_rejection_is_the_capture_s_rejection() -> None:
    why = {"operator": "signature", "source": "t.py", "reason": "parameter x has no port"}
    assert graph.lower({"rejection": why}, "binary64", []) == graph.Rejection(**why)
    two = {"graphs": raw(port("x"), output("x"))["graphs"] * 2}
    assert graph.lower(two, "binary64", []) == [lowered(two)] * 2
    bad = {"graphs": [*two["graphs"], *raw(port("x"), output("x", "x"))["graphs"]]}
    assert isinstance(graph.lower(bad, "binary64", []), graph.Rejection)  # the first refusal


def capture(**over: object) -> graph.Capture:
    g = lowered(
        raw(port("x"), op("e", "aten.exp.default", ref("x"), kind={"kind": "exp"}), output("e"))
    )
    doc = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "vectorsHash": H,
        "target": {
            "repository": "t.py",
            "commit": "sha256:" + H,
            "entry": "f",
            "framework": "torch",
            "version": "2.14.1",
        },
        "format": "binary64",
        "lowered": [],
        "ports": {"x": "x"},
        "graphs": [g.model_dump(mode="json")],
        "rejection": None,
    }
    return graph.Capture.model_validate({**doc, **over})


def test_a_capture_is_named_by_its_hash_under_captures(tmp_path: Path) -> None:
    c = capture()
    p = graph.write(tmp_path, c)
    assert p == tmp_path / "captures" / f"capture.{hash.hash_of(c)}.json"
    assert p.read_bytes() == (hash.canonical(c.model_dump(mode="json")) + "\n").encode()
    assert graph.Capture.model_validate_json(p.read_text(encoding="utf-8")) == c
    assert graph.write(tmp_path, c) == p  # again: the same name, the same bytes


def test_the_capture_models_refuse_what_their_rules_refuse() -> None:
    graphs = capture().graphs
    assert graphs
    g = graphs[0].model_dump(mode="json")
    why = {"operator": "o", "source": "s", "reason": "r"}
    bad: list[dict[str, Any]] = [
        {"graphs": None},  # neither
        {"rejection": why},  # both
        {"graphs": []},
        {"ports": {"y": "y"}},
        {"lowered": ["exp"]},
        {"format": "exact"},
        {"graphs": [{**g, "output": 2}]},
        {"graphs": [{**g, "inputs": {"x": 1}}]},
        {"graphs": [{**g, "nodes": g["nodes"][::-1]}]},
        {"graphs": [{**g, "nodes": [{**g["nodes"][0], "axis": 0}, g["nodes"][1]]}]},
        {"graphs": [{**g, "nodes": [g["nodes"][0], {**g["nodes"][1], "parents": [1]}]}]},
        {
            "graphs": [
                {
                    **g,
                    "nodes": [
                        {
                            **g["nodes"][0],
                            "kind": "const",
                            "port": None,
                            "value": {"shape": [], "data": ["1"]},
                        },
                        g["nodes"][1],
                    ],
                }
            ]
        },
    ]
    for over in bad:
        with pytest.raises(ValidationError):
            capture(**over)
    assert capture(graphs=None, rejection=why).rejection == graph.Rejection(**why)
