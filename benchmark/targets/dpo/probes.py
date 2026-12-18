"""The DPO reference with its margin written as eq. 7 writes it, probing localization.

`loss` is the reference's body with `beta` applied to each log ratio, `beta (pc - rc) -
beta (pr - rr)`, so no node holds the unscaled margin; `k` chooses the change, `0` for none.
Written this way the code is still the spec's, so a fault elsewhere is still named at the clause
it breaks, not at the margin the graph has no node for.
"""

import torch

BETA = 0.1
T = torch.Tensor


def loss(pc: T, pr: T, rc: T, rr: T, k: int) -> T:
    scaled = BETA * (pc - rc) - BETA * (pr - rr)
    s = 1 / (1 + torch.exp(-scaled))
    return -torch.log(1 - s if k == 3 else s)


def scaled_apart(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """the spec's loss, each log ratio scaled by beta"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 0)


def scaled_apart_one_minus(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """rtp:dpo:c3, the loss of a pair: the log of one minus the logistic function"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 3)
