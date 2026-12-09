"""The DPO reference with one mutation each: `c<k>` breaks clause `rtp:dpo:c<k>`.

Each mutation separates from the spec on a judged case and from every option of every variant,
so its verdict is structural at the clause it breaks. `loss` is the reference's body with the
mutation chosen by `k`.
"""

import torch

BETA = 0.1
T = torch.Tensor


def loss(pc: T, pr: T, rc: T, rr: T, k: int) -> T:
    h = (pc - pr) + (rc - rr) if k == 1 else (pc - pr) - (rc - rr)
    scaled = (0.2 if k == 4 else BETA) * h
    s = 1 / (1 + torch.exp(scaled if k == 2 else -scaled))
    return -torch.log(1 - s if k == 3 else s)


def c1(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """rtp:dpo:c1, the margin: the reference's log ratio added, not subtracted"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 1)


def c2(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """rtp:dpo:c2, the logistic function: of the negated value"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 2)


def c3(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """rtp:dpo:c3, the loss of a pair: the log of one minus the logistic function"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 3)


def c4(logpChosen: T, logpRejected: T, refChosen: T, refRejected: T) -> T:
    """rtp:dpo:c4, the coefficient: 0.2"""
    return loss(logpChosen, logpRejected, refChosen, refRejected, 4)
