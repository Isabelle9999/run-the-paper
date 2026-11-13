"""The GRPO reference with a `log_softmax` in its graph that changes no value.

`logp` gains the log-softmax of itself over a vocabulary of one, which is zero, so the objective is
the reference's. The operator is there to be refused by name when the capture does not lower it,
and judged as `log` of `softmax` when it does.
"""

import torch

EPS = 0.2
BETA = 0.04


def grpo_loss(
    logp: torch.Tensor,
    logpOld: torch.Tensor,
    logpRef: torch.Tensor,
    reward: torch.Tensor,
    mask: torch.Tensor,
) -> torch.Tensor:
    logp = logp + torch.log_softmax(logp.unsqueeze(-1), -1).squeeze(-1)
    mean = reward.mean()
    std = ((reward - mean) * (reward - mean)).mean().sqrt()
    adv = ((reward - mean) / std)[:, None]
    ratio = torch.exp(logp - logpOld)[None]
    surrogate = torch.minimum(ratio * adv, torch.clamp(ratio, 1 - EPS, 1 + EPS) * adv)
    d = logpRef - logp
    kl = torch.exp(d) - d - 1
    term = surrogate - BETA * kl
    per_output = (term * mask).sum(-1) / mask.sum(-1)
    return per_output.mean()
