import io
import json
import math
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from rtp.capture import child

ADAPTER = """
def _lower_kind(node, model=None):
    if str(node.target) == "aten.add.Tensor":
        return {"kind": "add", "eps": 0.5}
    raise NotImplementedError(f"unsupported PyTorch op: {node.target}")
"""
TARGET = """
def f(a, b, scale=2):
    print("the target prints")
    return a + b
"""


class Tensor:
    """a stand-in tensor: its entries, shape and dtype"""

    def __init__(self, data: list[float], shape: list[int], dtype: str = "torch.float64") -> None:
        self.data, self.shape, self.dtype = data, shape, dtype

    def reshape(self, shape: list[int]) -> "Tensor":
        return Tensor(self.data, list(shape), self.dtype)

    def flatten(self) -> "Tensor":
        return self

    def tolist(self) -> list[float]:
        return self.data

    def __add__(self, other: "Tensor") -> "Tensor":
        return Tensor([x + y for x, y in zip(self.data, other.data, strict=True)], self.shape)


class Node:
    """a stand-in graph node"""

    def __init__(self, name: str, op: str, target: object, *args: object, **meta: object) -> None:
        self.name, self.op, self.target, self.args = name, op, target, args
        self.kwargs = {"alpha": 1, "opts": {"k": 0.5}} if op == "call_function" else {}
        self.meta = meta


class Op:
    """an operator overload, which prints as its name"""

    def __init__(self, name: str) -> None:
        self.name = name

    def __str__(self) -> str:
        return self.name


def spec(kind: str, name: str = "", target: str | None = None) -> SimpleNamespace:
    return SimpleNamespace(
        kind=SimpleNamespace(name=kind), arg=SimpleNamespace(name=name), target=target
    )


class Module:
    """the stand-in of `nn.Module`: calling one runs its forward"""

    forward: Callable[..., object]

    def __call__(self, *xs: object) -> object:
        return self.forward(*xs)


def standin(
    file: Path,
    seen: list[Any],
    outputs: str = "USER_OUTPUT",
    traced: Callable[[Any], object] = lambda y: y,
) -> SimpleNamespace:
    """a stand-in torch whose export runs the module and gives a fixed program per shape, whose
    module gives what `traced` makes of the module's result"""

    def export(model: Module, xs: tuple[Tensor, ...], strict: bool) -> SimpleNamespace:
        assert strict  # the strict tracer keeps the target's frames in a node's trace
        y = model(*xs)
        seen.append(("export", [x.shape for x in xs], [x.data for x in xs], [x.dtype for x in xs]))
        args = [Node(f"args_{i}", "placeholder", f"args_{i}", val=x) for i, x in enumerate(xs)]
        lifted = Node("c", "placeholder", "c", val=Tensor([0.1], [1]))
        trace = f'  File "/elsewhere.py", line 9, in g\n  File "{file}", line 4, in f\n    a + b'
        add = Node("add", "call_function", Op("aten.add.Tensor"), *args, val=y, stack_trace=trace)
        literals = (add, 0.5, float("inf"), None, True, "s", [1, 2], Op("torch.float32"))
        gather = Node("g", "call_function", Op("aten.gather.default"), *literals, val=y)
        out = Node("output", "output", "output", (gather,))
        ep = SimpleNamespace(
            graph=SimpleNamespace(nodes=[*args, lifted, add, gather, out]),
            graph_signature=SimpleNamespace(
                input_specs=[
                    *(spec("USER_INPUT", n.name) for n in args),
                    spec("CONSTANT_TENSOR", "c", "k"),
                ],
                output_specs=[spec(outputs)],
            ),
            state_dict={},
            constants={"k": Tensor([0.1], [1])},
        )
        ep.run_decompositions = lambda table: decompose(table, ep)
        ep.module = lambda: lambda *_: traced(y)
        return ep

    def decompose(table: dict[object, Callable[..., object]], ep: object) -> object:
        ((op, fn),) = table.items()
        seen.append(("decompose", op, fn(Tensor([1.0], [1]), -1)))
        return ep

    def tensor(data: list[float], dtype: str) -> Tensor:
        return Tensor(data, [len(data)], dtype)

    return SimpleNamespace(
        fx=SimpleNamespace(Node=Node),
        nn=SimpleNamespace(Module=Module),
        export=SimpleNamespace(export=export),
        ops=SimpleNamespace(
            aten=SimpleNamespace(log_softmax=SimpleNamespace(int="log_softmax.int"))
        ),
        tensor=tensor,
        float32="torch.float32",
        float64="torch.float64",
        log=lambda x: ("log", x),
        softmax=lambda _x, dim, dtype: ("softmax", dim, dtype),
    )


def request(tmp_path: Path, target: str = TARGET, **over: object) -> dict[str, Any]:
    (tmp_path / "pkg").mkdir(exist_ok=True)
    (tmp_path / "pkg" / "t.py").write_text(target, encoding="utf-8")
    (tmp_path / "adapter.py").write_text(ADAPTER, encoding="utf-8")
    one = {"x": {"shape": [1], "data": ["1/2"]}, "y": {"shape": [1], "data": ["-3"]}}
    two = {"x": {"shape": [2], "data": ["1", "2"]}, "y": {"shape": [2], "data": ["0", "1/4"]}}
    req = {
        "file": str(tmp_path / "pkg" / "t.py"),
        "function": "f",
        "root": str(tmp_path),
        "ports": {"x": "a", "y": "b"},
        "format": "binary64",
        "graphs": [{"case": 1, "inputs": one}, {"case": 2, "inputs": two}],
        "later": [[], []],
        "lower": [],
        "adapter": str(tmp_path / "adapter.py"),
    }
    return {**req, **over}


def capture(
    monkeypatch: pytest.MonkeyPatch, req: dict[str, Any], seen: list[Any], **standins: Any
) -> dict[str, Any]:
    """the child's result for one request, its audit hook recorded and not installed"""
    monkeypatch.setattr(sys, "addaudithook", lambda h: seen.append(("hook", h)))
    monkeypatch.setattr(sys, "path", list(sys.path))
    out = io.StringIO()
    torch = standin(Path(req["file"]), seen, **standins)
    assert child.main(torch, io.StringIO(json.dumps(req)), out) == 0
    result: dict[str, Any] = json.loads(out.getvalue())
    return result


def test_the_child_exports_each_shape_and_records_every_node(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    seen: list[Any] = []
    result = capture(monkeypatch, request(tmp_path), seen)
    assert [s for s in seen if s[0] == "export"] == [
        ("export", [[1], [1]], [[0.5], [-3.0]], ["torch.float64"] * 2),
        ("export", [[2], [2]], [[1.0, 2.0], [0.0, 0.25]], ["torch.float64"] * 2),
    ]
    graphs = result["graphs"]
    assert [g["shapes"] for g in graphs] == [{"x": [1], "y": [1]}, {"x": [2], "y": [2]}]
    a, b, c, add, gather, out = graphs[0]["nodes"]
    assert (a["port"], b["port"], a["shape"], a["dtype"]) == ("x", "y", [1], "torch.float64")
    assert c["value"] == {"shape": [1], "data": ["3602879701896397/36028797018963968"]}  # 0.1
    assert "port" not in c
    assert "value" not in a
    assert add["kind"] == {"kind": "add", "eps": {"float": "1/2"}}
    assert add["args"] == [{"node": "args_0"}, {"node": "args_1"}]
    assert add["kwargs"] == {"alpha": 1, "opts": {"k": {"float": "1/2"}}}
    assert add["source"] == "pkg/t.py:4"  # the innermost frame in the target's file
    assert (add["target"], add["refusal"], gather["source"]) == ("aten.add.Tensor", None, "")
    assert gather["kind"] is None
    assert gather["refusal"] == "NotImplementedError: unsupported PyTorch op: aten.gather.default"
    assert gather["args"] == [
        {"node": "add"},
        {"float": "1/2"},
        {"other": "inf"},
        None,
        True,
        "s",
        [1, 2],
        {"other": "torch.float32"},
    ]
    assert (out["op"], out["args"], out["kind"], out["shape"]) == (
        "output",
        [[{"node": "g"}]],
        None,
        None,
    )
    assert capsys.readouterr().err == "the target prints\n" * 4  # traced and called, per shape


def test_a_node_s_source_is_its_innermost_frame_in_the_target(tmp_path: Path) -> None:
    """Traces as torch.export writes them: the non-strict one holds only the wrapper's frame."""
    file = str(tmp_path / "benchmark" / "reference.py")
    node = SimpleNamespace(meta={})
    assert child.source(node, file, str(tmp_path)) == ""  # a node with no trace
    loose = 'File "/tmp/rtp-probe/trace_probe.py", line 13, in forward\n    return m.grpo_loss(*xs)'
    node.meta["stack_trace"] = loose
    assert child.source(node, file, str(tmp_path)) == ""
    node.meta["stack_trace"] = (
        f'  File "{child.__file__}", line 152, in forward\n'
        "    return fn(**{q: xs[i] for i, q in enumerate(order)})\n"
        f'  File "{file}", line 26, in grpo_loss\n'
        "    mean = reward.mean()\n"
        "           ^^^^^^^^^^^^^\n"
    )
    assert child.source(node, file, str(tmp_path)) == "benchmark/reference.py:26"


def test_the_child_refuses_sockets_and_processes_once_the_target_is_loaded(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen: list[Any] = []
    real = child.load

    def load(name: str, path: str) -> object:
        seen.append(("load", name))
        return real(name, path)

    monkeypatch.setattr(child, "load", load)
    capture(monkeypatch, request(tmp_path), seen)
    assert seen[:3] == [("load", "adapter"), ("hook", child.guard), ("load", "target")]
    for event in (
        "socket.connect",
        "socket.__new__",
        "subprocess.Popen",
        "os.system",
        "os.exec",
        "os.spawn",
        "os.posix_spawn",
        "os.fork",
        "os.forkpty",
        "ctypes.dlopen",
    ):
        with pytest.raises(PermissionError, match=f"refuses {event}"):
            child.guard(event, ())
    child.guard("open", ())  # reading a file is no event the sandbox refuses
    code = (
        "import socket, subprocess, sys\n"
        "from rtp.capture import child\n"
        "sys.addaudithook(child.guard)\n"
        "for f in (socket.socket, lambda: subprocess.run([sys.executable, '-c', ''])):\n"
        "    try:\n"
        "        f()\n"
        "    except PermissionError as e:\n"
        "        print(e)\n"
    )
    p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=False)
    assert p.stdout.splitlines() == [
        "the capture sandbox refuses socket.__new__",
        "the capture sandbox refuses subprocess.Popen",
    ]


def test_a_port_the_function_does_not_take_is_an_unsupported_signature(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    result = capture(monkeypatch, request(tmp_path, ports={"x": "a", "y": "c"}), [])
    assert result == {
        "rejection": {
            "operator": "signature",
            "source": "pkg/t.py",
            "reason": "port y names no parameter c; parameter b has no port",
        }
    }


def test_the_child_records_why_a_target_cannot_be_exported(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    failing = [
        ("raise ValueError('no')\n", "t.py", "load", "ValueError: no"),  # raises on load
        ("x = 1\n", "t.py", "load", "AttributeError: module 'target' has no attribute 'f'"),
        (TARGET, "t.txt", "load", "ImportError: no module at"),  # not a module
        ("def f(a, b):\n    return a.missing\n", "t.py", "torch.export", "AttributeError:"),
    ]
    for target, file, operator, why in failing:
        req = request(tmp_path, target)
        (tmp_path / "pkg" / file).write_text(target, encoding="utf-8")
        req["file"] = str(tmp_path / "pkg" / file)
        r = capture(monkeypatch, req, [])["rejection"]
        assert (r["operator"], r["source"]) == (operator, f"pkg/{file}")
        assert r["reason"].startswith(why)


def test_the_child_refuses_an_export_that_mutates_state(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    r = capture(monkeypatch, request(tmp_path), [], outputs="BUFFER_MUTATION")["rejection"]
    assert (r["operator"], r["reason"]) == ("torch.export", "the export mutates an input or state")


def test_the_child_refuses_an_export_that_does_not_compute_what_the_function_does(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """a program that differs from the call in one entry, its dtype, its shape or one bit, as a
    target that asks whether it is traced gives"""
    why = "the exported graph does not compute what the function does on the inputs of case 1"
    drifts: list[Callable[[Any], object]] = [
        lambda y: Tensor([v + 1 for v in y.data], y.shape),
        lambda y: Tensor(y.data, y.shape, "torch.float32"),
        lambda y: Tensor(y.data, [*y.shape, 1]),
        lambda y: Tensor([math.nextafter(v, math.inf) for v in y.data], y.shape),
        lambda y: (y,),
    ]
    rejected = {"operator": "torch.export", "source": "pkg/t.py", "reason": why}
    for traced in drifts:
        seen: list[Any] = []
        assert capture(monkeypatch, request(tmp_path), seen, traced=traced) == {
            "rejection": rejected
        }
        assert len([s for s in seen if s[0] == "export"]) == 1  # the first shape stops it
    copy = capture(monkeypatch, request(tmp_path), [], traced=lambda y: Tensor([*y.data], y.shape))
    assert len(copy["graphs"]) == 2  # equal in every bit, though not the same tensor


def test_the_child_decomposes_log_softmax_only_when_asked(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen: list[Any] = []
    capture(monkeypatch, request(tmp_path), seen)
    assert not [s for s in seen if s[0] == "decompose"]
    result = capture(monkeypatch, request(tmp_path, lower=["log_softmax"]), seen)
    done = [s for s in seen if s[0] == "decompose"]
    softmax = ("softmax", -1, None)
    assert done == [("decompose", "log_softmax.int", ("log", softmax))] * 2  # log of softmax
    assert len(result["graphs"]) == 2


PROBE = """
def f(a, b):
    print("the target prints")
    return b if a.tolist() == [7.0] else a + b
"""


def test_the_child_compares_the_export_with_the_call_on_every_later_case_of_a_shape(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """a probe whose own call is wrong only on a later case of a shape, against a program that
    adds whatever its inputs: that case is named, every case before it agrees"""
    monkeypatch.setattr(sys, "addaudithook", lambda _: None)
    monkeypatch.setattr(sys, "path", list(sys.path))

    def case(k: int, x: str, y: str) -> dict[str, Any]:
        ins = {"x": {"shape": [1], "data": [x]}, "y": {"shape": [1], "data": [y]}}
        return {"case": k, "inputs": ins}

    wide = {"x": {"shape": [2], "data": ["3", "7"]}, "y": {"shape": [2], "data": ["1", "1"]}}
    later = [[case(2, "1/4", "1"), case(4, "-2", "1/8")], [{"case": 3, "inputs": wide}]]
    seen: list[Any] = []
    torch = standin(tmp_path / "pkg" / "t.py", seen)
    real = torch.export.export

    def export(model: Module, xs: tuple[Tensor, ...], strict: bool) -> SimpleNamespace:
        ep: SimpleNamespace = real(model, xs, strict)
        ep.module = lambda: lambda a, b: a + b  # the program, on any inputs
        return ep

    torch.export.export = export

    def run(req: dict[str, Any]) -> dict[str, Any]:
        out = io.StringIO()
        assert child.main(torch, io.StringIO(json.dumps(req)), out) == 0
        result: dict[str, Any] = json.loads(out.getvalue())
        return result

    agreed = run(request(tmp_path, PROBE, later=later))
    assert [g["shapes"] for g in agreed["graphs"]] == [{"x": [1], "y": [1]}, {"x": [2], "y": [2]}]
    assert capsys.readouterr().err == "the target prints\n" * 7  # traced, then called per case
    wrong = [[*later[0], case(5, "7", "1"), case(6, "1", "1")], later[1]]
    why = "the exported graph does not compute what the function does on the inputs of case 5"
    assert run(request(tmp_path, PROBE, later=wrong)) == {
        "rejection": {"operator": "torch.export", "source": "pkg/t.py", "reason": why}
    }
    assert capsys.readouterr().err == "the target prints\n" * 5  # case 6 and the wide shape never
    assert len([s for s in seen if s[0] == "export"]) == 3
    first = request(tmp_path, PROBE, later=[[], []])
    first["graphs"][1] = {"case": 4, "inputs": case(4, "7", "1")["inputs"]}
    why = "the exported graph does not compute what the function does on the inputs of case 4"
    assert run(first)["rejection"]["reason"] == why  # the first case of a shape, by its number
    unpaired = request(tmp_path, PROBE, later=later[:1])  # a shape without its later cases
    assert run(unpaired)["rejection"]["reason"].startswith("ValueError: zip()")


def test_a_request_without_its_later_cases_is_no_capture(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """the every-case comparison is never skipped: the child stops, writing no result"""
    req = request(tmp_path)
    del req["later"]
    out = io.StringIO()
    monkeypatch.setattr(sys, "addaudithook", lambda _: None)
    monkeypatch.setattr(sys, "path", list(sys.path))
    with pytest.raises(KeyError, match="later"):
        child.main(standin(Path(req["file"]), []), io.StringIO(json.dumps(req)), out)
    assert out.getvalue() == ""
