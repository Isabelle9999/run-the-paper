"""The PPO-clip reference with its clip factored another way, probing localization.

`objective` is the reference's body with the clip written upper bound first, so no node holds the
ratio clipped below alone, the value of the clause map's half of the clip; `shifted_objective`
clips it as `1 + clamp(r - 1, -eps, eps)`, so no node holds either the half or the clipped ratio,
and the surrogate consumes the half only through the clip. `k` chooses the change, `0` for none.
Clipped either way the code is still the spec's, so a fault elsewhere is still named at the clause
it breaks, not at the half of the clip the graph has no node for.
"""

import torch

EPS = 0.2
C1 = 1
T = torch.Tensor


def objective(a: T, r: T, v: T, vo: T, rt: T, k: int) -> T:
    high = torch.clamp(r, max=1 + EPS)
    clipped = torch.clamp(high, min=1 - EPS)
    surrogate = torch.minimum(r * a, clipped * a)
    d = (vo if k == 6 else v) - rt
    scaled = C1 * (d * d)
    return (surrogate - scaled).mean()


def shifted_objective(a: T, r: T, v: T, vo: T, rt: T, k: int) -> T:
    shift = torch.clamp(r - 1, min=-EPS, max=EPS)
    surrogate = torch.minimum(r * a, a + shift * a)
    d = (vo if k == 6 else v) - rt
    scaled = C1 * (d * d)
    return (surrogate - scaled).mean()


def upper_first(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """the spec's objective, the ratio clipped above, then below"""
    return objective(advantage, ratio, value, valueOld, returns, 0)


def upper_first_old_value(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c6, the value loss: the error of the old value"""
    return objective(advantage, ratio, value, valueOld, returns, 6)


def shifted(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """the spec's objective, the ratio's shift from 1 clipped"""
    return shifted_objective(advantage, ratio, value, valueOld, returns, 0)


def shifted_old_value(advantage: T, ratio: T, value: T, valueOld: T, returns: T) -> T:
    """rtp:ppo-clip:c6, the value loss: the error of the old value, the shift clipped"""
    return shifted_objective(advantage, ratio, value, valueOld, returns, 6)
