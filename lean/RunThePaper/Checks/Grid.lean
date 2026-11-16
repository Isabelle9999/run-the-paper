import RunThePaper.Spec.GRPO

/-!
# Checks of the grid

The cases the GRPO grid draws and the singular cases it declares are pinned as JSON: a change to
the draw, to a port's shape or value set, or to the seed changes this output and fails the build.
-/

open Lean RunThePaper.GRPO RunThePaper.Vectors

/--
info: [{"logp":{"data":["0","-1"],"shape":[2,1]},"logpOld":{"data":["-2","0"],"shape":[2,1]},"logpRef":{"data":["0","-2"],"shape":[2,1]},"mask":{"data":["1","1"],"shape":[2,1]},"reward":{"data":["3","0"],"shape":[2]}},{"logp":{"data":["-2","-2","-1/2","-1"],"shape":[2,2]},"logpOld":{"data":["-1","-2","-1","-1/2"],"shape":[2,2]},"logpRef":{"data":["0","-1","-1/2","-1"],"shape":[2,2]},"mask":{"data":["1","1","1","1"],"shape":[2,2]},"reward":{"data":["3","1"],"shape":[2]}},{"logp":{"data":["-1","0","-2"],"shape":[3,1]},"logpOld":{"data":["-1/2","-1/2","-1/2"],"shape":[3,1]},"logpRef":{"data":["-1/2","0","-2"],"shape":[3,1]},"mask":{"data":["1","1","1"],"shape":[3,1]},"reward":{"data":["2","0","3"],"shape":[3]}},{"logp":{"data":["-2","0","-1","0","-2","-1/2"],"shape":[3,2]},"logpOld":{"data":["0","-2","-2","-2","0","-1"],"shape":[3,2]},"logpRef":{"data":["0","0","-1/2","0","0","0"],"shape":[3,2]},"mask":{"data":["1","1","1","1","1","1"],"shape":[3,2]},"reward":{"data":["3","0","2"],"shape":[3]}}]
-/
#guard_msgs in
#eval IO.println (Json.arr ((cases vectors.grid).map Case.json).toArray).compress

/--
info: {"advantage past the clip":{"logp":{"data":["0","0","0","0"],"shape":[4,1]},"logpOld":{"data":["-1/2","-1/2","-1/2","-1/2"],"shape":[4,1]},"logpRef":{"data":["0","0","0","0"],"shape":[4,1]},"mask":{"data":["1","1","1","1"],"shape":[4,1]},"reward":{"data":["0","0","0","4"],"shape":[4]}},"equal rewards":{"logp":{"data":["-1","-1","-1","-1"],"shape":[2,2]},"logpOld":{"data":["-1","-2","-1","-2"],"shape":[2,2]},"logpRef":{"data":["-2","-1","-2","-1"],"shape":[2,2]},"mask":{"data":["1","1","1","1"],"shape":[2,2]},"reward":{"data":["1","1"],"shape":[2]}},"extreme ratios":{"logp":{"data":["0","0","0","0"],"shape":[2,2]},"logpOld":{"data":["-10","10","-10","10"],"shape":[2,2]},"logpRef":{"data":["-10","10","-10","10"],"shape":[2,2]},"mask":{"data":["1","1","1","1"],"shape":[2,2]},"reward":{"data":["0","3"],"shape":[2]}},"one token":{"logp":{"data":["-1","-2"],"shape":[2,1]},"logpOld":{"data":["-2","-1"],"shape":[2,1]},"logpRef":{"data":["0","-1"],"shape":[2,1]},"mask":{"data":["1","1"],"shape":[2,1]},"reward":{"data":["1","2"],"shape":[2]}},"partial mask":{"logp":{"data":["-1","-1","-1","-1"],"shape":[2,2]},"logpOld":{"data":["-1","-2","-1","-2"],"shape":[2,2]},"logpRef":{"data":["-2","-1","-2","-1"],"shape":[2,2]},"mask":{"data":["1","0","1","1"],"shape":[2,2]},"reward":{"data":["1","2"],"shape":[2]}},"zero mask":{"logp":{"data":["-1","-1","-1","-1"],"shape":[2,2]},"logpOld":{"data":["-1","-2","-1","-2"],"shape":[2,2]},"logpRef":{"data":["-2","-1","-2","-1"],"shape":[2,2]},"mask":{"data":["0","0","0","0"],"shape":[2,2]},"reward":{"data":["1","2"],"shape":[2]}}}
-/
#guard_msgs in
#eval IO.println (Json.mkObj (vectors.singular.map fun (n, c) => (n, Case.json c))).compress
