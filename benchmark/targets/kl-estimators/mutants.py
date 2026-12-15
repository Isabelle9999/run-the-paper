"""The KL estimator reference with one mutation each: `c<k>` breaks `rtp:kl-estimators:c<k>`.

Each mutation separates from the spec on a judged case and from every option of every variant,
so its verdict is structural at the clause it breaks. `estimate` is the reference's body with the
mutation chosen by `k`. `c2` breaks `k1` and is judged at estimator 1, `c3` breaks `k2` and is
judged at estimator 2, since the default reading computes neither; `c5` adds `k2` to `k3`, so each
estimator it computes is right and the estimate is none of them. `c6` reads the estimator `k2`,
which is an option of the estimator variant, so its verdict is that variant, not structural.
"""

import torch

T = torch.Tensor


def estimate(logp: T, logpRef: T, k: int) -> T:
    if k == 2:
        return logpRef - logp
    d = logp - logpRef if k == 1 else logpRef - logp
    if k == 3:
        return d * d
    half = 0.5 * (d * d)
    if k == 6:
        return half
    k3 = (torch.exp(d) - 1) + d if k == 4 else (torch.exp(d) - 1) - d
    return k3 + half if k == 5 else k3


def c1(logp: T, logpRef: T) -> T:
    """rtp:kl-estimators:c1, the log ratio: the policy's less the reference's"""
    return estimate(logp, logpRef, 1)


def c2(logp: T, logpRef: T) -> T:
    """rtp:kl-estimators:c2, k1: the log ratio, not negated"""
    return estimate(logp, logpRef, 2)


def c3(logp: T, logpRef: T) -> T:
    """rtp:kl-estimators:c3, k2: the square of the log ratio, not halved"""
    return estimate(logp, logpRef, 3)


def c4(logp: T, logpRef: T) -> T:
    """rtp:kl-estimators:c4, k3: the ratio less one plus the log ratio"""
    return estimate(logp, logpRef, 4)


def c5(logp: T, logpRef: T) -> T:
    """rtp:kl-estimators:c5, the estimate: k2 and k3 added"""
    return estimate(logp, logpRef, 5)


def c6(logp: T, logpRef: T) -> T:
    """rtp:kl-estimators:c6, the estimator: k2"""
    return estimate(logp, logpRef, 6)
