"""The GRPO reference with one mutation each: `c<k>` breaks clause `rtp:grpo:c<k>`.

Each mutation separates from the spec on a judged case and from every option of every variant,
so its verdict is structural at the clause it breaks. `objective` is the reference's body with the
mutation chosen by `k`; the graph stays the same at every judged shape as the reference's does,
and a count of the group is computed in the graph, never read from `.shape`.
"""

import torch

EPS = 0.2
BETA = 0.04
T = torch.Tensor


def objective(logp: T, logpOld: T, logpRef: T, reward: T, mask: T, k: int) -> T:
    mean = reward.sum() / ((reward * 0 + 1).sum() + 1) if k == 1 else reward.mean()
    var = ((reward - mean) * (reward - mean)).mean()
    std = var if k == 2 else var.sqrt()
    adv = ((reward - mean) / (std + 1 if k == 3 else std))[:, None]
    ratio = torch.exp(logpOld - logp if k == 4 else logp - logpOld)[None]
    eps = 0.3 if k == 6 else EPS
    pick = torch.maximum if k == 5 else torch.minimum
    surrogate = pick(ratio * adv, torch.clamp(ratio, 1 - eps, 1 + eps) * adv)
    d = logpRef - logp
    kl = logp - logpRef if k == 7 else torch.exp(d) - d - 1
    beta = 0.1 if k == 9 else BETA
    term = surrogate + beta * kl if k == 8 else surrogate - beta * kl
    total = (term * mask).sum(-1)
    if k == 10:
        lengths = mask.sum(-1)  # the count of the group, from the lengths
        per_output = total / (lengths / lengths).sum()
    elif k == 12:
        per_output = total / mask.sum()
    else:
        per_output = total / mask.sum(-1)
    return per_output.sum() if k == 11 else per_output.mean()


def c1(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c1, the group mean: it divides by g + 1"""
    return objective(logp, logpOld, logpRef, reward, mask, 1)


def c2(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c2, the group standard deviation: the variance replaces it"""
    return objective(logp, logpOld, logpRef, reward, mask, 2)


def c3(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c3, the advantage: it divides by the standard deviation plus one"""
    return objective(logp, logpOld, logpRef, reward, mask, 3)


def c4(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c4, the importance ratio: it is inverted"""
    return objective(logp, logpOld, logpRef, reward, mask, 4)


def c5(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c5, the clipped surrogate: maximum in place of minimum"""
    return objective(logp, logpOld, logpRef, reward, mask, 5)


def c6(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c6, the clipping epsilon: 0.3"""
    return objective(logp, logpOld, logpRef, reward, mask, 6)


def c7(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c7, the KL estimator: k1, the log ratio, in place of k3"""
    return objective(logp, logpOld, logpRef, reward, mask, 7)


def c8(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c8, the KL term: added to the surrogate, not subtracted"""
    return objective(logp, logpOld, logpRef, reward, mask, 8)


def c9(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c9, the KL coefficient: 0.1"""
    return objective(logp, logpOld, logpRef, reward, mask, 9)


def c10(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c10, the mean over an output's tokens: its sum is divided by g"""
    return objective(logp, logpOld, logpRef, reward, mask, 10)


def c11(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c11, the mean over the group: the sum over the group"""
    return objective(logp, logpOld, logpRef, reward, mask, 11)


def c12(logp: T, logpOld: T, logpRef: T, reward: T, mask: T) -> T:
    """rtp:grpo:c12, an output's length: the mask's sum over the whole group"""
    return objective(logp, logpOld, logpRef, reward, mask, 12)
