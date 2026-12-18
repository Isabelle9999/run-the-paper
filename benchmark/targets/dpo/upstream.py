# source: https://github.com/eric-mitchell/direct-preference-optimization
# commit f8b8c0f49dc92a430bae41585f9d467d3618fe2f, path trainers.py, lines 45-87
# sha256 53d52af643ed6e8fad69b699af1da5511e72f2d2ae9803360e0cbdfec3ce8249
# file sha256 73e636951b7a96c2d41268992c45af6fdc45381aa151ef35770f4fb4e47f7d06
# change: the excerpt is upstream.txt beside this file, run with runpy, wrapped as dpo_loss,
# which passes beta 0.1 and returns the losses

import runpy
from pathlib import Path

preference_loss = runpy.run_path(str(Path(__file__).with_name("upstream.txt")))["preference_loss"]


def dpo_loss(logpChosen, logpRejected, refChosen, refRejected):
    return preference_loss(logpChosen, logpRejected, refChosen, refRejected, beta=0.1)[0]
