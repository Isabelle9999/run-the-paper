"""The capture child, run in the sandbox with its request on stdin and its result written to the
descriptor its argument names, so that what the target writes to stdout is no result.

It imports nothing of `rtp`, so it runs with the standard library and torch alone. Before the
target is loaded it installs an audit hook that refuses sockets, new processes, forks and native
libraries where Python raises an audit event for them; the sandbox's namespaces contain the rest,
such as `_posixsubprocess.fork_exec`, which raises none. It exports the target
function once per shape of the request with `torch.export` in strict mode, whose trace keeps the
target's own frames, refuses an export whose program gives on the shape's inputs, or on the inputs
of any later case of the shape, a result that differs in a bit from the function's own call, naming
the case, the later cases a list per shape the request must carry, offers every node to the tensor
library's adapter on its own, and
writes per graph every node with its arguments, shape, dtype, source line in the target and the
adapter's answer, and every lifted constant with its values as exact rationals. A target that does
not load, does not take the ports, or does not export is written as the reason.
"""

import contextlib
import importlib
import importlib.util
import inspect
import json
import math
import os
import struct
import sys
from fractions import Fraction
from types import ModuleType
from typing import IO, Any

REFUSED = (  # a socket, a new process, a fork that outlives the timeout, native code
    "socket.",
    "subprocess.Popen",
    "os.system",
    "os.exec",
    "os.spawn",
    "os.posix_spawn",
    "os.fork",
    "os.forkpty",
    "ctypes.dlopen",
)
DTYPES = {"binary32": "float32", "binary64": "float64"}


def guard(event: str, _args: tuple[object, ...]) -> None:
    """the audit hook: a socket, a new process, a fork or a native library is refused"""
    if event.startswith(REFUSED):
        raise PermissionError(f"the capture sandbox refuses {event}")


def load(name: str, path: str) -> ModuleType:
    """a module from its file"""
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"no module at {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def enc(torch: Any, x: object) -> object:
    """an argument as JSON: a node by name, a float as its exact rational"""
    if isinstance(x, torch.fx.Node):
        return {"node": x.name}
    if isinstance(x, float):
        return {"float": str(Fraction(x))} if math.isfinite(x) else {"other": repr(x)}
    if x is None or isinstance(x, bool | int | str):
        return x
    if isinstance(x, list | tuple):
        return [enc(torch, y) for y in x]
    if isinstance(x, dict):
        return {str(k): enc(torch, v) for k, v in x.items()}
    return {"other": str(x)}


def bits(x: Any) -> object:
    """a result as its shape, dtype and the bytes of every entry, nested as it came back"""
    if isinstance(x, list | tuple):
        return [bits(y) for y in x]
    data = [struct.pack("<d", v) for v in x.flatten().tolist()]  # a float32 widens exactly
    return [[int(d) for d in x.shape], str(x.dtype), data]


def source(node: Any, file: str, root: str) -> str:
    """the innermost line of the target file in a node's stack, as `path:line`"""
    where = ""
    for line in (node.meta.get("stack_trace") or "").splitlines():
        head, _, rest = line.strip().partition('", line ')
        if head == f'File "{file}':
            where = f"{os.path.relpath(file, root).replace(os.sep, '/')}:{rest.split(',')[0]}"
    return where


def record(
    torch: Any, adapter: Any, model: object, node: Any, req: dict[str, Any]
) -> dict[str, Any]:
    """one node as the parent lowers it"""
    val = node.meta.get("val")
    shaped = hasattr(val, "shape")
    r: dict[str, Any] = {
        "name": node.name,
        "op": node.op,
        "target": str(node.target).replace("torch.ops.", ""),
        "args": enc(torch, node.args),
        "kwargs": enc(torch, dict(node.kwargs)),
        "shape": [int(d) for d in val.shape] if shaped else None,
        "dtype": str(val.dtype) if shaped else None,
        "source": source(node, req["file"], req["root"]),
        "kind": None,
        "refusal": None,
    }
    if node.op == "call_function":
        try:
            r["kind"] = enc(torch, adapter._lower_kind(node, model))
        except Exception as e:
            r["refusal"] = f"{type(e).__name__}: {e}"
    return r


def graph(torch: Any, adapter: Any, model: object, ep: Any, req: dict[str, Any]) -> list[Any]:
    """every node of one exported program, the ports and the lifted constants marked"""
    users = [s for s in ep.graph_signature.input_specs if s.kind.name == "USER_INPUT"]
    port = {s.arg.name: p for s, p in zip(users, req["order"], strict=True)}
    lifted = {**dict(ep.state_dict), **dict(getattr(ep, "constants", {}))}
    held = {s.arg.name: lifted[s.target] for s in ep.graph_signature.input_specs if s not in users}
    nodes = []
    for node in ep.graph.nodes:
        r = record(torch, adapter, model, node, req)
        if node.name in port:
            r["port"] = port[node.name]
        if node.name in held:
            t = held[node.name]
            data = [str(Fraction(v)) for v in t.flatten().tolist()]
            r["value"] = {"shape": [int(d) for d in t.shape], "data": data}
        nodes.append(r)
    return nodes


def run(torch: Any, req: dict[str, Any]) -> dict[str, Any]:
    """the result of one request: the graphs, or why there are none"""
    adapter = load("adapter", req["adapter"])
    rel = os.path.relpath(req["file"], req["root"]).replace(os.sep, "/")

    def reject(operator: str, reason: str) -> dict[str, Any]:
        return {"rejection": {"operator": operator, "source": rel, "reason": reason}}

    sys.addaudithook(guard)
    sys.path.insert(0, req["root"])
    try:
        fn = getattr(load("target", req["file"]), req["function"])
    except Exception as e:
        return reject("load", f"{type(e).__name__}: {e}")
    params = inspect.signature(fn).parameters
    names = {param: port for port, param in req["ports"].items()}
    missing = [f"port {p} names no parameter {q}" for q, p in names.items() if q not in params]
    missing += [
        f"parameter {q} has no port"
        for q, v in params.items()
        if q not in names and v.default is inspect.Parameter.empty
    ]
    if missing:
        return reject("signature", "; ".join(missing))
    order = [q for q in params if q in names]
    req = {**req, "order": [names[q] for q in order]}

    def forward(_self: object, *xs: object) -> object:
        return fn(**{q: xs[i] for i, q in enumerate(order)})

    def naive(x: object, dim: int, dtype: object = None) -> object:
        return torch.log(torch.softmax(x, dim, dtype))

    model = type("Target", (torch.nn.Module,), {"forward": forward})()
    dtype, graphs = getattr(torch, DTYPES[req["format"]]), []

    def tensors(g: dict[str, Any]) -> tuple[Any, ...]:
        return tuple(
            torch.tensor([float(Fraction(v)) for v in g[names[q]]["data"]], dtype=dtype).reshape(
                g[names[q]]["shape"]
            )
            for q in order
        )

    why = "the exported graph does not compute what the function does"
    later = req["later"]  # required, so no comparison is skipped
    try:
        for g, rest in zip(req["graphs"], later, strict=True):
            xs = tensors(g)
            ep = torch.export.export(model, xs, strict=True)
            if any(s.kind.name != "USER_OUTPUT" for s in ep.graph_signature.output_specs):
                return reject("torch.export", "the export mutates an input or state")
            if bits(ep.module()(*xs)) != bits(model(*xs)):  # before lowering, which may round
                return reject("torch.export", f"{why} on the case's inputs")
            for c in rest:  # every later judged case of the shape
                ys = tensors(c["inputs"])
                if bits(ep.module()(*ys)) != bits(model(*ys)):
                    return reject("torch.export", f"{why} on the inputs of case {c['case']}")
            if "log_softmax" in req["lower"]:
                ep = ep.run_decompositions({torch.ops.aten.log_softmax.int: naive})
            shapes = {names[q]: g[names[q]]["shape"] for q in order}
            graphs.append({"shapes": shapes, "nodes": graph(torch, adapter, model, ep, req)})
    except Exception as e:
        return reject("torch.export", f"{type(e).__name__}: {e}")
    return {"graphs": graphs}


def main(torch: Any, stdin: IO[str], out: IO[str]) -> int:
    """read the request, capture with the target's printing sent to stderr, write the result"""
    req = json.load(stdin)
    with contextlib.redirect_stdout(sys.stderr):
        result = run(torch, req)
    out.write(json.dumps(result) + "\n")
    return 0


if __name__ == "__main__":
    with os.fdopen(int(sys.argv[1]), "w", encoding="utf-8") as result:
        raise SystemExit(main(importlib.import_module("torch"), sys.stdin, result))
