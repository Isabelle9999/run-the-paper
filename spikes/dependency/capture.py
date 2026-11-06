"""Spike: which operators of three small functions the tensor library's graph adapter accepts.

Run from the repository root after the build of the modules `Replay.lean` imports:
`uv run --group capture python spikes/dependency/capture.py`. For each function: its user inputs,
every operator `torch.export` produces with the adapter's answer for it, and the adapter's verdict
on the whole function. Then `log_softmax` alone, as is and lowered two ways; each graph the adapter
accepts is evaluated by the library's importer and compared with PyTorch's output.
"""

import importlib.util
import json
import subprocess
import tempfile
from collections.abc import Callable
from pathlib import Path
from types import ModuleType

import torch
import torch.nn.functional as F
from torch import nn
from torch._decomp import get_decompositions

T = torch.Tensor

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
REPLAY = HERE / "Replay.lean"
KERNEL = LEAN / ".lake/packages/TorchLean/.lake/build/lib/libtorchlean_tensor_cpu.so"  # linux


def lean(*args: str) -> str:
    """`Replay.lean` through the interpreter, with the C kernel loaded for `Float` tensors."""
    cmd = ["lake", "env", "lean", f"--load-dynlib={KERNEL}", "--run", str(REPLAY), *args]
    return subprocess.run(cmd, cwd=LEAN, capture_output=True, text=True, check=True).stdout


def load_adapter(tmp: Path) -> ModuleType:
    path = tmp / "adapter.py"
    path.write_text(lean("adapter"), encoding="utf-8")
    spec = importlib.util.spec_from_file_location("adapter", path)
    assert spec is not None
    assert spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def first(e: BaseException) -> str:
    return f"{type(e).__name__}: {str(e).splitlines()[0] if str(e) else ''}"


class GrpoLoss(nn.Module):
    """per-token clipped loss with group-normalized advantages, as libraries write it"""

    def forward(self, logits: T, ids: T, old: T, reward: T, mask: T) -> T:
        logp = F.log_softmax(logits, dim=-1).gather(-1, ids.unsqueeze(-1)).squeeze(-1)
        adv = ((reward - reward.mean()) / (reward.std() + 1e-4))[:, None]
        ratio = torch.exp(logp - old)
        loss = -torch.minimum(ratio * adv, torch.clamp(ratio, 0.8, 1.2) * adv)
        return ((loss * mask).sum(-1) / mask.sum(-1)).mean()


class RmsNorm(nn.Module):
    def __init__(self) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(4))

    def forward(self, x: T) -> T:
        return x * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + 1e-6) * self.weight


class AdamWStep(nn.Module):
    """one decoupled-decay step at step one, returning the new parameter and moments"""

    def forward(self, p: T, g: T, m: T, v: T) -> tuple[T, T, T]:
        m = 0.9 * m + 0.1 * g
        v = 0.999 * v + 0.001 * g * g
        update = (m / 0.1) / ((v / 0.001).sqrt() + 1e-8)
        return p - 0.001 * (update + 0.01 * p), m, v


class LogSoftmax(nn.Module):
    def forward(self, x: T) -> T:
        return F.log_softmax(x, dim=-1)


def grid(*shape: int) -> torch.Tensor:
    return torch.arange(torch.Size(shape).numel(), dtype=torch.float32).reshape(shape) / 7


def verdict(adapter: ModuleType, model: nn.Module, example: torch.Tensor, out: Path) -> str:
    try:
        payload = adapter.export_torchlean_graph_json(model, example, str(out), True)
    except Exception as e:
        return "refused, " + first(e)
    return f"accepted, {len(payload['nodes'])} nodes"


def table(adapter: ModuleType, name: str, model: nn.Module, args: tuple[torch.Tensor, ...]) -> None:
    ep = torch.export.export(model, args)
    users = [s for s in ep.graph_signature.input_specs if s.kind.name == "USER_INPUT"]
    print(f"{name}: {len(users)} user inputs")
    answers: dict[str, list[str]] = {}
    for node in ep.graph.nodes:
        if node.op == "call_function":
            try:
                answer = "accepted as " + adapter._lower_kind(node, model)["kind"]
            except Exception as e:
                answer = "refused, " + first(e)
            answers.setdefault(str(node.target), []).append(answer)
    for target, seen in answers.items():
        refused = [a for a in seen if a.startswith("refused")]
        if not refused:
            print(f"  {target}: {seen[0]}")
        else:
            print(f"  {target}: {len(refused)} of {len(seen)} {refused[0]}")
    with tempfile.TemporaryDirectory() as tmp:
        print(f"  adapter: {verdict(adapter, model, args[0], Path(tmp) / 'g.json')}")


def naive(x: T, dim: int, _dtype: torch.dtype | None = None) -> T:
    return torch.log(torch.softmax(x, dim))


def lowered(adapter: ModuleType, name: str, decomp: dict[object, Callable[..., T]] | None) -> None:
    """`log_softmax` alone, its operators replaced by `decomp` before the adapter sees them"""
    x = torch.tensor([[0.5, -1.0, 2.0], [3.0, 0.0, -0.25]])
    model: nn.Module = LogSoftmax()
    if decomp is not None:
        model = torch.export.export(model, (x,)).run_decompositions(decomp).module()
    ops = [str(n.target) for n in torch.export.export(model, (x,)).graph.nodes]
    print(f"log_softmax, {name}: {', '.join(o for o in ops if o.startswith('aten.'))}")
    with tempfile.TemporaryDirectory() as tmp:
        graph, data = Path(tmp) / "g.json", Path(tmp) / "x.json"
        answer = verdict(adapter, model, x, graph)
        print(f"  adapter: {answer}")
        if not answer.startswith("accepted"):
            return
        data.write_text(json.dumps(x.tolist()), encoding="utf-8")
        print(f"  library evaluator (Float): {lean('replay', str(graph), str(data)).strip()}")
        want = [[round(v, 6) for v in r] for r in F.log_softmax(x.double(), dim=-1).tolist()]
        print(f"  pytorch log_softmax (float64): {want}")


def main() -> None:
    print(f"torch {torch.__version__.split('+')[0]}")
    with tempfile.TemporaryDirectory() as tmp:
        adapter = load_adapter(Path(tmp))
        ids = torch.zeros(2, 3, dtype=torch.long)
        table(
            adapter, "grpo_loss", GrpoLoss(), (grid(2, 3, 5), ids, grid(2, 3), grid(2), grid(2, 3))
        )
        table(adapter, "rms_norm", RmsNorm(), (grid(2, 4),))
        table(adapter, "adamw_step", AdamWStep(), (grid(4), grid(4), grid(4), grid(4)))
        aten = torch.ops.aten
        lowered(adapter, "as written", None)
        lowered(adapter, "log of softmax", {aten.log_softmax.int: naive})
        shipped = torch.export.default_decompositions()  # log_softmax to _log_softmax
        shipped.update(get_decompositions([aten._log_softmax.default]))
        lowered(adapter, "the decomposition pytorch ships", shipped)


if __name__ == "__main__":
    main()
