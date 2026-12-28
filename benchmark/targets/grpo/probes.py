"""The GRPO reference changed to probe one decision of the classifier each.

`objective` is the reference's body with the change chosen by `k`, `0` for none; the graph stays
the same at every judged shape as the reference's does, and a count of the group is computed in
the graph, never read from `.shape`. Two probes leave the reference's value over the reals: one
is off by one in every float execution, the other only widens its enclosure. The others read a
wrong port or a wrong constant inside one clause's sub-computation; one factors beta out of the
token term, so no node holds the scaled estimate, and the fault of its coefficient is named at the
token term with the coefficient among its alternatives.
"""

import torch

EPS = 0.2
BETA = 0.04
T = torch.Tensor


def objective(logp: T, logpOld: T, logpRef: T, reward: T, mask: T, k: int) -> T:
    mean = reward.mean()
    std = ((reward - mean) * (reward - mean)).mean().sqrt()
    adv = ((reward - mean) / std)[:, None]
    ratio = torch.exp(logp - logpRef if k == 1 else logp - logpOld)[None]
    high = 1.3 if k == 3 else 1 + EPS
    surrogate = torch.minimum(ratio * adv, torch.clamp(ratio, 1 - EPS, high) * adv)
    d = logpOld - logp if k == 2 else logpRef - logp
    kl = torch.exp(d) - d - (0 if k == 4 else 1)
    term = (surrogate / BETA - kl * 2) * BETA if k == 5 else surrogate - BETA * kl
    per_output = (term * mask).sum(-1) / mask.sum(-1)
    return per_output.mean()


def off_by_one(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """exact over the reals, one off in every execution: `b + 1` rounds to `b`"""
    o = objective(logp, logpOld, logpRef, reward, mask, 0)
    b = 2.0**60
    return o + (((0 * o + b) + 1) - b) - 1


def self_sub(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """exact over the reals and in every execution, its enclosure wider"""
    o = objective(logp, logpOld, logpRef, reward, mask, 0)
    return o + (o - o)


def ratio_ref(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c4, the importance ratio: it reads logpRef for logpOld"""
    return objective(logp, logpOld, logpRef, reward, mask, 1)


def kl_old(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c7, the KL estimate: it reads logpOld for logpRef"""
    return objective(logp, logpOld, logpRef, reward, mask, 2)


def upper(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c6, the clipping epsilon: the upper bound 1.3, the lower 1 - 0.2"""
    return objective(logp, logpOld, logpRef, reward, mask, 3)


def kl_zero(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c7, the KL estimate: its constant 0 in place of 1"""
    return objective(logp, logpOld, logpRef, reward, mask, 4)


def beta_factored(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c9, the KL coefficient: beta factored out of the token term, the estimate taken
    twice inside it"""
    return objective(logp, logpOld, logpRef, reward, mask, 5)
