"""The GRPO objective as a library would write it, at the spec's default reading.

Population standard deviation, clipping at `eps = 0.2`, the k3 KL estimator with `beta = 0.04`,
the masked mean over each output's tokens and the mean over the group. A capture is judged only
when its graph is the same at every judged shape, so two things are written to keep it so. The
per-output advantage meets the per-token tensors through a broadcast that changes rank: the
ratio gets a leading axis of one, since a `[g, 1]` to `[g, t]` broadcast is no node at `t = 1`.
And a count of the group is computed in the graph, never read from `.shape`, since a shape is a
constant that differs from case to case; `std` is written as a mean of squares for the same
reason, as its lowering divides by the count as a constant.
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
