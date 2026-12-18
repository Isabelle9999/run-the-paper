# source: https://github.com/vwxyzjn/cleanrl
# commit fe8d8a03c41a7ef5b523e2e354bd01c363e786bb, path cleanrl/ppo.py, lines 259-282
# sha256 7808b5f3698ab59670dd36aa968cca907f62f60584a81b85a603dd797efce3fb
# file sha256 4347d7786ee53c243537a3b9cdee2a5dd0fff9ca8683837f8915a5ea240c13af
# change: the excerpt is upstream.txt beside this file, run with runpy, wrapped as ppo_loss of
# the advantages, ratio, new and old values and returns, with clip_coef, clip_vloss and norm_adv
# at the defaults of ppo.py:57-61 and every row of the batch selected; it returns the negated
# loss of ppo.py:285 at vf_coef = 0.5 (ppo.py:65) without the entropy term, since the spec is
# the objective the paper maximizes

import runpy
from pathlib import Path

ppo_loss = runpy.run_path(str(Path(__file__).with_name("upstream.txt")))["ppo_loss"]
