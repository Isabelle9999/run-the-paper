import io
import json
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from rtp.run import child

TARGET = """
def f(a, b):
    print("the target prints")
    return a + b


def odd(a, b):
    return type(a)([1.0, float("inf"), float("nan")], [3], a.dtype)


def bad(a, b):
    raise ValueError("no")


def seen(a, b):
    return type(a)([float(len(a.data))], [], a.dtype)
"""


class Tensor:
    """a stand-in tensor: its entries, shape and dtype"""

    def __init__(self, data: list[float], shape: list[int], dtype: str) -> None:
        self.data, self.shape, self.dtype = data, shape, dtype

    def reshape(self, shape: list[int]) -> "Tensor":
        return Tensor(self.data, list(shape), self.dtype)

    def flatten(self) -> "Tensor":
        return self

    def tolist(self) -> list[float]:
        return self.data

    def __add__(self, other: "Tensor") -> "Tensor":
        data = [x + y for x, y in zip(self.data, other.data, strict=True)]
        return Tensor(data, self.shape, self.dtype)


def standin(seen: list[Any]) -> SimpleNamespace:
    """a stand-in torch that records every tensor it makes"""

    def tensor(data: list[float], dtype: str) -> Tensor:
        seen.append(("tensor", data, dtype))
        return Tensor(data, [len(data)], dtype)

    return SimpleNamespace(tensor=tensor, float32="torch.float32", float64="torch.float64")


def request(tmp_path: Path, function: str = "f", **over: object) -> dict[str, Any]:
    (tmp_path / "pkg").mkdir(exist_ok=True)
    (tmp_path / "pkg" / "t.py").write_text(TARGET, encoding="utf-8")
    one = {"x": {"shape": [], "data": ["1/10"]}, "y": {"shape": [], "data": ["1/5"]}}
    two = {"x": {"shape": [2], "data": ["1", "-3/2"]}, "y": {"shape": [2], "data": ["0", "1/4"]}}
    req = {
        "file": str(tmp_path / "pkg" / "t.py"),
        "function": function,
        "root": str(tmp_path),
        "ports": {"x": "a", "y": "b"},
        "format": "binary64",
        "cases": [one, two],
    }
    return {**req, **over}


def result(monkeypatch: pytest.MonkeyPatch, req: dict[str, Any], seen: list[Any]) -> dict[str, Any]:
    """the child's result for one request, its audit hook recorded and not installed"""
    monkeypatch.setattr(sys, "addaudithook", lambda h: seen.append(("hook", h)))
    monkeypatch.setattr(sys, "path", list(sys.path))
    out = io.StringIO()
    assert child.main(standin(seen), io.StringIO(json.dumps(req)), out) == 0
    r: dict[str, Any] = json.loads(out.getvalue())
    return r


def test_the_child_feeds_each_case_in_the_record_s_format(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    for fmt, dtype in (("binary64", "torch.float64"), ("binary32", "torch.float32")):
        seen: list[Any] = []
        r = result(monkeypatch, request(tmp_path, format=fmt), seen)
        assert [s for s in seen if s[0] == "tensor"] == [
            ("tensor", [0.1], dtype),
            ("tensor", [0.2], dtype),
            ("tensor", [1.0, -1.5], dtype),
            ("tensor", [0.0, 0.25], dtype),
        ]
        assert [o["shape"] for o in r["outputs"]] == [[], [2]]  # the ports' shapes, reshaped
    assert capsys.readouterr().err == "the target prints\n" * 4  # the result alone on stdout
    r = result(monkeypatch, request(tmp_path, "seen"), [])  # each case its own entries
    assert r == {"outputs": [{"shape": [], "data": ["1"]}, {"shape": [], "data": ["2"]}]}


def test_the_runner_child_refuses_sockets_and_processes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen: list[Any] = []
    real = child.load

    def load(path: str) -> object:
        seen.append(("load", path))
        return real(path)

    monkeypatch.setattr(child, "load", load)
    req = request(tmp_path)
    result(monkeypatch, req, seen)
    assert seen[:2] == [("hook", child.guard), ("load", req["file"])]  # the hook comes first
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
        "from rtp.run import child\n"
        "sys.addaudithook(child.guard)\n"
        "for f in (socket.socket, lambda: subprocess.run([sys.executable, '-c', ''])):\n"
        "    try:\n"
        "        f()\n"
        "    except PermissionError as e:\n"
        "        print(e)\n"
    )
    p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=False)
    assert p.stdout.splitlines() == [
        "the runner sandbox refuses socket.__new__",
        "the runner sandbox refuses subprocess.Popen",
    ]
