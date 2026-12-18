# source: https://github.com/volcengine/verl
# commit acaee214fc1a9af4802718effb02e6995a30dfab, path verl/trainer/ppo/core_algos.py,
# lines 2222-2257
# sha256 acef8c2d2e49688f9d81746d9cae713bf2b8ce38b39c61bc90bb80d553f340f6
# file sha256 04cf63ca8d4b0b9c7d314b4c49026dc7d5fc19c90f10c3f50f105d7c92ea3491
# change: the excerpt is upstream.txt beside this file, run with runpy, wrapped as k1, k2 and k3,
# each passing its own name as the estimator; the clamps of k3 are kept

import runpy
from pathlib import Path

kl_penalty_forward = runpy.run_path(str(Path(__file__).with_name("upstream.txt")))[
    "kl_penalty_forward"
]


def k1(logp, logpRef):
    return kl_penalty_forward(logp, logpRef, "k1")


def k2(logp, logpRef):
    return kl_penalty_forward(logp, logpRef, "k2")


def k3(logp, logpRef):
    return kl_penalty_forward(logp, logpRef, "k3")
