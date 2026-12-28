"""The cross-entropy reference with its log-softmax written out, probing localization.

`loss` is the reference's body with the log of the softmax computed as the logits less the log of
the sum of their exponentials, so no node holds the softmax; `k` chooses the change, `0` for none.
Written this way the code is still the spec's, so a fault elsewhere is still named at the clause
it breaks, not at the softmax the graph has no node for. A fault inside the softmax brings the same
observations as one in the loss of a row that consumes it, so it is named at the loss of a row
with the softmax among its alternatives.
"""

import torch

EPS = 0.1
T = torch.Tensor


def loss(logits: T, target: T, k: int) -> T:
    z = torch.exp(logits).sum(-1, keepdim=True)
    logp = logits - torch.log(z * 2 if k == 1 else z)
    ones = target * 0 + 1
    u = ones / ones.sum(-1, keepdim=True)
    mass = EPS * u
    q = (1 - EPS) * target + mass
    s = (q * logp).sum(-1)
    row = s if k == 5 else -s
    return row.mean()


def log_softmax(logits: T, target: T) -> T:
    """the spec's loss, the log of the softmax written out"""
    return loss(logits, target, 0)


def log_softmax_unsigned(logits: T, target: T) -> T:
    """rtp:cross-entropy:c5, the loss of a row: its sign dropped"""
    return loss(logits, target, 5)


def log_softmax_halved(logits: T, target: T) -> T:
    """rtp:cross-entropy:c1, the softmax: its normalizer doubled, every probability halved"""
    return loss(logits, target, 1)
