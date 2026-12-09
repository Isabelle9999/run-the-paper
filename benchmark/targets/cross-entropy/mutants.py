"""The cross-entropy reference with one mutation each: `c<k>` breaks `rtp:cross-entropy:c<k>`.

Each mutation separates from the spec on a judged case and from every option of every variant,
so its verdict is structural at the clause it breaks. `loss` is the reference's body with the
mutation chosen by `k`; the graph stays the same at every judged shape as the reference's does,
and a count is computed in the graph, never read from `.shape`.
"""

import torch

EPS = 0.1
T = torch.Tensor


def loss(logits: T, target: T, k: int) -> T:
    p = torch.softmax(logits, 0 if k == 1 else -1)
    ones = target * 0 + 1
    count = ones.sum(-1, keepdim=True)
    u = ones / (count + 1 if k == 3 else count)
    eps = 0.2 if k == 4 else EPS
    mass = eps * u
    q = target + mass if k == 2 else (1 - eps) * target + mass
    row = -(q * (p if k == 5 else torch.log(p))).sum(-1)
    if k == 6:
        return row.sum() / ((row * 0 + 1).sum() + 1)
    return row.mean()


def c1(logits: T, target: T) -> T:
    """rtp:cross-entropy:c1, the softmax: over the batch, not the classes"""
    return loss(logits, target, 1)


def c2(logits: T, target: T) -> T:
    """rtp:cross-entropy:c2, the smoothed target: the target is not scaled by 1 - eps"""
    return loss(logits, target, 2)


def c3(logits: T, target: T) -> T:
    """rtp:cross-entropy:c3, the uniform distribution: one over the classes plus one"""
    return loss(logits, target, 3)


def c4(logits: T, target: T) -> T:
    """rtp:cross-entropy:c4, the smoothing: 0.2"""
    return loss(logits, target, 4)


def c5(logits: T, target: T) -> T:
    """rtp:cross-entropy:c5, the loss of a row: the probabilities in place of their logarithms"""
    return loss(logits, target, 5)


def c6(logits: T, target: T) -> T:
    """rtp:cross-entropy:c6, the reduction: the batch sum over the batch size plus one"""
    return loss(logits, target, 6)
