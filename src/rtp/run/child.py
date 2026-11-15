"""The runner child, run in the sandbox with its request on stdin and its result written to the
descriptor its argument names, so that what the target writes to stdout is no result.

Like the capture child it imports nothing of `rtp`, and before the target is loaded it installs
an audit hook that refuses sockets, new processes, forks and native libraries where Python raises
an audit event for them, the sandbox's namespaces containing the rest. It calls the
target function once per case of the request, one keyword argument per mapped port, each a
tensor of the format's dtype, and
writes per case what came back: its shape and every entry as the exact rational of its float, an
entry that is not finite as such, or the reason the call raised. A target that does not load is
written as the reason, once.
"""

import contextlib
import importlib
import importlib.util
import json
import math
import os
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
        raise PermissionError(f"the runner sandbox refuses {event}")


def load(path: str) -> ModuleType:
    """the target module from its file"""
    spec = importlib.util.spec_from_file_location("target", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"no module at {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def entry(x: float) -> object:
    """one entry: its exact rational, or what it is when not finite"""
    return str(Fraction(x)) if math.isfinite(x) else {"other": repr(x)}


def call(torch: Any, fn: Any, case: dict[str, Any], req: dict[str, Any]) -> dict[str, Any]:
    """one case: what the function gave, or why it raised"""
    dtype = getattr(torch, DTYPES[req["format"]])
    try:
        kw = {
            param: torch.tensor(
                [float(Fraction(v)) for v in case[port]["data"]], dtype=dtype
            ).reshape(case[port]["shape"])
            for port, param in req["ports"].items()
        }
        y = fn(**kw)
        shape = [int(d) for d in y.shape]
        return {"shape": shape, "data": [entry(float(v)) for v in y.flatten().tolist()]}
    except Exception as e:
        return {"reason": f"{type(e).__name__}: {e}"}


def run(torch: Any, req: dict[str, Any]) -> dict[str, Any]:
    """the outputs of one request, or why the target did not load"""
    sys.addaudithook(guard)
    sys.path.insert(0, req["root"])
    try:
        fn = getattr(load(req["file"]), req["function"])
    except Exception as e:
        return {"reason": f"{type(e).__name__}: {e}"}
    return {"outputs": [call(torch, fn, c, req) for c in req["cases"]]}


def main(torch: Any, stdin: IO[str], out: IO[str]) -> int:
    """read the request, run with the target's printing sent to stderr, write the result"""
    req = json.load(stdin)
    with contextlib.redirect_stdout(sys.stderr):
        result = run(torch, req)
    out.write(json.dumps(result) + "\n")
    return 0


if __name__ == "__main__":
    with os.fdopen(int(sys.argv[1]), "w", encoding="utf-8") as result:
        raise SystemExit(main(importlib.import_module("torch"), sys.stdin, result))
