"""The PPO-clip objective as a library would write it, at the spec's default reading.

The clipping `eps = 0.2`, the coefficient `c1 = 1`, the advantages as given and the value loss
unclipped, so `valueOld` is taken, as the signature has it, and unused. Each clause's value is a
node of the graph, so a separation localizes at it: the ratio clipped below, then above, the
surrogate, the squared error of the value, `c1` times it, each sample's term and the batch mean.
"""

import torch

EPS = 0.2
C1 = 1


def ppo_objective(
    advantage: torch.Tensor,
    ratio: torch.Tensor,
    value: torch.Tensor,
    valueOld: torch.Tensor,
    returns: torch.Tensor,
) -> torch.Tensor:
    del valueOld  # unused
    low = torch.clamp(ratio, min=1 - EPS)
    clipped = torch.clamp(low, max=1 + EPS)
    surrogate = torch.minimum(ratio * advantage, clipped * advantage)
    d = value - returns
    scaled = C1 * (d * d)
    return (surrogate - scaled).mean()
