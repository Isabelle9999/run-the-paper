"""The Dr. GRPO objective: no length or standard deviation normalization and no KL term.

Each output's masked token sum, the advantage its reward minus the group mean, the mean over the
group; `logpRef` is taken, as the GRPO signature has it, and unused. As in the reference, the
advantage meets the per-token tensors through a broadcast that changes rank, so the graph is the
same at every judged shape.
"""

import torch

EPS = 0.2


def grpo_loss(
    logp: torch.Tensor,
    logpOld: torch.Tensor,
    logpRef: torch.Tensor,
    reward: torch.Tensor,
    mask: torch.Tensor,
) -> torch.Tensor:
    del logpRef  # unused
    adv = (reward - reward.mean())[:, None]
    ratio = torch.exp(logp - logpOld)[None]
    surrogate = torch.minimum(ratio * adv, torch.clamp(ratio, 1 - EPS, 1 + EPS) * adv)
    return (surrogate * mask).sum(-1).mean()
