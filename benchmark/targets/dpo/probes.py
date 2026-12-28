"""The DPO reference with its margin written as eq. 7 writes it, or as a softplus, probing
localization.

`loss` is the reference's body with `beta` applied to each log ratio, `beta (pc - rc) -
beta (pr - rr)`, so no node holds the unscaled margin; `k` chooses the change, `0` for none.
Written this way the code is still the spec's, so a fault elsewhere is still named at the clause
it breaks, not at the margin the graph has no node for.

`softplus` is the loss as the log of one plus the exponential of the negated scaled margin, so no
node holds the logistic function; `k` chooses the change, `0` for none. A fault inside the
logistic function brings the same observations as one in the loss that consumes it, so it is
named at the loss with the logistic function among its alternatives.
"""

import torch

BETA = 0.1
T = torch.Tensor


def loss(pc: T, pr: T, rc: T, rr: T, k: int) -> T:
    scaled = BETA * (pc - rc) - BETA * (pr - rr)
    s = 1 / (1 + torch.exp(-scaled))
    return -torch.log(1 - s if k == 3 else s)


def softplus(pc: T, pr: T, rc: T, rr: T, k: int) -> T:
    h = (pc - rc) - (pr - rr)
    return torch.log(1 + torch.exp(-(2 * BETA if k == 2 else BETA) * h))


def scaled_apart(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """the spec's loss, each log ratio scaled by beta"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 0)


def scaled_apart_one_minus(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """rtp:dpo:c3, the loss of a pair: the log of one minus the logistic function"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 3)


def softplus_form(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """the spec's loss, written as a softplus of the negated scaled margin"""
    return softplus(logpChosen, logpRejected, refChosen, refRejected, 0)


def softplus_steep(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """rtp:dpo:c2, the logistic function: twice as steep"""
    return softplus(logpChosen, logpRejected, refChosen, refRejected, 2)
