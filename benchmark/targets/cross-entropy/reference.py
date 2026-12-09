"""The label-smoothed cross-entropy as a library would write it, at the spec's default reading.

Smoothing `eps = 0.1` toward the uniform distribution over all classes, and the mean over the
batch. Each clause's value is a node of the graph, so a separation localizes at it: the softmax,
the uniform distribution, the mass `eps * u`, the smoothed target, each row's loss and the batch
mean. The softmax and its log are separate nodes. A capture is judged only when its graph is the
same at every judged shape, so the count of the classes is computed in the graph, never read from
`.shape`, since a shape is a constant that differs from case to case.
"""

import torch

EPS = 0.1


def cross_entropy(logits: torch.Tensor, target: torch.Tensor) -> torch.Tensor:
    p = torch.softmax(logits, -1)
    ones = target * 0 + 1
    u = ones / ones.sum(-1, keepdim=True)
    mass = EPS * u
    q = (1 - EPS) * target + mass
    row = -(q * torch.log(p)).sum(-1)
    return row.mean()
