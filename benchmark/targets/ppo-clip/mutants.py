"""The PPO-clip reference with one mutation each: `c<k>` breaks clause `rtp:ppo-clip:c<k>`.

Each mutation separates from the spec on a judged case and from every option of every variant,
so its verdict is structural at the clause it breaks. `objective` is the reference's body with the
mutation chosen by `k`. The advantage the spec reads at its default is the input itself, so the
mutation of `c5` reads the returns in its place. At the paper's coefficient of one the
coefficient's entry equals the value loss it scales, so the fault of `c8` is named at the clause
consuming it with `c8` among its alternatives; judged at a coefficient of one half it is `c8`.
"""

import torch

EPS = 0.2
C1 = 1
T = torch.Tensor


def objective(a: T, r: T, v: T, vo: T, rt: T, k: int) -> T:
    eps = 0.25 if k == 3 else EPS
    low = torch.clamp(r, min=1 - eps)
    clipped = torch.clamp(low, max=1 + (2 * eps if k == 1 else eps))
    adv = rt if k == 5 else a
    pick = torch.maximum if k == 2 else torch.minimum
    surrogate = pick(r * adv, clipped * adv)
    d = (vo if k == 6 else v) - rt
    scaled = (2 if k == 8 else C1) * (d * d)
    term = surrogate + scaled if k == 7 else surrogate - scaled
    return term.sum() if k == 4 else term.mean()


def c1(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c1, the clipped ratio: clipped above at 1 + 2 eps"""
    return objective(advantage, ratio, value, valueOld, returns, 1)


def c2(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c2, the surrogate: the larger of the two terms"""
    return objective(advantage, ratio, value, valueOld, returns, 2)


def c3(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c3, the clipping eps: 0.25"""
    return objective(advantage, ratio, value, valueOld, returns, 3)


def c4(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c4, the average over the batch: the sum"""
    return objective(advantage, ratio, value, valueOld, returns, 4)


def c5(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c5, the advantage: the returns in its place"""
    return objective(advantage, ratio, value, valueOld, returns, 5)


def c6(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c6, the value loss: the error of the old value"""
    return objective(advantage, ratio, value, valueOld, returns, 6)


def c7(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c7, the sample's term: the value loss added"""
    return objective(advantage, ratio, value, valueOld, returns, 7)


def c8(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c8, the value coefficient: 2"""
    return objective(advantage, ratio, value, valueOld, returns, 8)
