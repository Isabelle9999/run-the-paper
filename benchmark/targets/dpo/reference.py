"""The DPO loss as a library would write it, at the spec's default reading.

The coefficient `beta = 0.1`, the reference's log ratio kept in the margin and no label
smoothing, the loss of every pair. Each clause's value is a node of the graph, so a separation
localizes at it: the margin, `beta` times the margin, the logistic function of it, written as
`1 / (1 + exp(-x))`, and the pair's loss.
"""

import torch

BETA = 0.1


def dpo_loss(
    logpChosen: torch.Tensor,
    logpRejected: torch.Tensor,
    refChosen: torch.Tensor,
    refRejected: torch.Tensor,
) -> torch.Tensor:
    h = (logpChosen - logpRejected) - (refChosen - refRejected)
    scaled = BETA * h
    s = 1 / (1 + torch.exp(-scaled))
    return -torch.log(s)
