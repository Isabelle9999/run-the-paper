# Families

A structural verdict names the clause where the separation is first explained, then, after
`or`, its alternatives: the clauses the code computes inside it with no value the clause
map can check, any of which may hold the fault.

## Group relative policy optimization (`rtp:grpo`)

- clauses: 13; paper_supported 9, inferred 2, ambiguous 1, unresolved 1
- properties: 4; proved 4
- suites: 8; lean_interval (enclosed)
- conformed: 22 targets
  - `benchmark/targets/grpo/drgrpo.py::grpo_loss`: black variant clip=1/5,kl=none,lengthNorm=false,stdNorm=false,stdSample=false; black variant clip=1/5,kl=none,lengthNorm=false,stdNorm=false,stdSample=true; white variant clip=1/5,kl=none,lengthNorm=false,stdNorm=false,stdSample=false; white variant clip=1/5,kl=none,lengthNorm=false,stdNorm=false,stdSample=true
  - `benchmark/targets/grpo/log_softmax.py::grpo_loss`: white consistent; white unsupported
  - `benchmark/targets/grpo/mutants.py::c1`: black unsupported; white structural rtp:grpo:c1
  - `benchmark/targets/grpo/mutants.py::c10`: white structural rtp:grpo:c10
  - `benchmark/targets/grpo/mutants.py::c11`: white structural rtp:grpo:c11
  - `benchmark/targets/grpo/mutants.py::c12`: white structural rtp:grpo:c12
  - `benchmark/targets/grpo/mutants.py::c2`: white structural rtp:grpo:c2
  - `benchmark/targets/grpo/mutants.py::c3`: white structural rtp:grpo:c3
  - `benchmark/targets/grpo/mutants.py::c4`: white structural rtp:grpo:c4
  - `benchmark/targets/grpo/mutants.py::c5`: white structural rtp:grpo:c5
  - `benchmark/targets/grpo/mutants.py::c6`: white structural rtp:grpo:c6
  - `benchmark/targets/grpo/mutants.py::c7`: white structural rtp:grpo:c7
  - `benchmark/targets/grpo/mutants.py::c8`: white structural rtp:grpo:c8
  - `benchmark/targets/grpo/mutants.py::c9`: white structural rtp:grpo:c9
  - `benchmark/targets/grpo/probes.py::beta_factored`: white structural rtp:grpo:c8 or rtp:grpo:c9
  - `benchmark/targets/grpo/probes.py::kl_old`: white structural rtp:grpo:c7
  - `benchmark/targets/grpo/probes.py::kl_zero`: white structural rtp:grpo:c7
  - `benchmark/targets/grpo/probes.py::off_by_one`: black unsupported; white unsupported
  - `benchmark/targets/grpo/probes.py::ratio_ref`: white structural rtp:grpo:c4
  - `benchmark/targets/grpo/probes.py::self_sub`: white consistent
  - `benchmark/targets/grpo/probes.py::upper`: white structural rtp:grpo:c6
  - `benchmark/targets/grpo/reference.py::grpo_loss`: black consistent; black unsupported; white consistent

## Direct preference optimization (`rtp:dpo`)

- clauses: 4; paper_supported 3, delegated 1
- properties: 2; proved 2
- suites: 4; lean_interval (enclosed)
- conformed: 10 targets
  - `benchmark/targets/dpo/mutants.py::c1`: white structural rtp:dpo:c1
  - `benchmark/targets/dpo/mutants.py::c2`: white structural rtp:dpo:c2
  - `benchmark/targets/dpo/mutants.py::c3`: white structural rtp:dpo:c3
  - `benchmark/targets/dpo/mutants.py::c4`: white structural rtp:dpo:c4
  - `benchmark/targets/dpo/probes.py::scaled_apart`: white consistent
  - `benchmark/targets/dpo/probes.py::scaled_apart_one_minus`: white structural rtp:dpo:c3 or rtp:dpo:c1
  - `benchmark/targets/dpo/probes.py::softplus_form`: white consistent
  - `benchmark/targets/dpo/probes.py::softplus_steep`: white structural rtp:dpo:c3 or rtp:dpo:c4 or rtp:dpo:c2
  - `benchmark/targets/dpo/reference.py::dpo_loss`: black consistent; white consistent
  - `benchmark/targets/dpo/upstream.py::dpo_loss`: black consistent; white unsupported

## Proximal policy optimization with the clipped surrogate (`rtp:ppo-clip`)

- clauses: 8; paper_supported 8
- properties: 2; proved 2
- suites: 8; lean_interval (enclosed)
- conformed: 14 targets
  - `benchmark/targets/ppo-clip/mutants.py::c1`: white structural rtp:ppo-clip:c1
  - `benchmark/targets/ppo-clip/mutants.py::c2`: white structural rtp:ppo-clip:c2
  - `benchmark/targets/ppo-clip/mutants.py::c3`: white structural rtp:ppo-clip:c3
  - `benchmark/targets/ppo-clip/mutants.py::c4`: white structural rtp:ppo-clip:c4 or rtp:ppo-clip:c8
  - `benchmark/targets/ppo-clip/mutants.py::c5`: white structural rtp:ppo-clip:c5
  - `benchmark/targets/ppo-clip/mutants.py::c6`: white structural rtp:ppo-clip:c6
  - `benchmark/targets/ppo-clip/mutants.py::c7`: white structural rtp:ppo-clip:c7 or rtp:ppo-clip:c8
  - `benchmark/targets/ppo-clip/mutants.py::c8`: white structural rtp:ppo-clip:c7 or rtp:ppo-clip:c8; white structural rtp:ppo-clip:c8 at clip=1/5,normAdv=false,valueClip=false,vfCoef=1/2
  - `benchmark/targets/ppo-clip/probes.py::shifted`: white consistent
  - `benchmark/targets/ppo-clip/probes.py::shifted_old_value`: white structural rtp:ppo-clip:c6
  - `benchmark/targets/ppo-clip/probes.py::upper_first`: white consistent
  - `benchmark/targets/ppo-clip/probes.py::upper_first_old_value`: white structural rtp:ppo-clip:c6
  - `benchmark/targets/ppo-clip/reference.py::ppo_objective`: black consistent; white consistent
  - `benchmark/targets/ppo-clip/upstream.py::ppo_loss`: black variant clip=1/5,normAdv=true,valueClip=true,vfCoef=1/4; white unsupported

## Per-token estimators of the KL divergence (`rtp:kl-estimators`)

- clauses: 6; paper_supported 6
- properties: 4; proved 3, refuted 1
- suites: 6; lean_interval (enclosed)
- conformed: 10 targets
  - `benchmark/targets/kl-estimators/mutants.py::c1`: white structural rtp:kl-estimators:c1
  - `benchmark/targets/kl-estimators/mutants.py::c2`: white structural rtp:kl-estimators:c2 at clamp=false,estimator=1
  - `benchmark/targets/kl-estimators/mutants.py::c3`: white structural rtp:kl-estimators:c3 at clamp=false,estimator=2
  - `benchmark/targets/kl-estimators/mutants.py::c4`: white structural rtp:kl-estimators:c4
  - `benchmark/targets/kl-estimators/mutants.py::c5`: white structural rtp:kl-estimators:c5
  - `benchmark/targets/kl-estimators/mutants.py::c6`: white variant clamp=false,estimator=2; white variant clamp=true,estimator=2
  - `benchmark/targets/kl-estimators/reference.py::kl_estimate`: black consistent; white consistent
  - `benchmark/targets/kl-estimators/upstream.py::k1`: black variant clamp=false,estimator=1; black variant clamp=true,estimator=1; white variant clamp=false,estimator=1; white variant clamp=true,estimator=1
  - `benchmark/targets/kl-estimators/upstream.py::k2`: black variant clamp=false,estimator=2; black variant clamp=true,estimator=2; white unsupported
  - `benchmark/targets/kl-estimators/upstream.py::k3`: black variant clamp=true,estimator=3; white variant clamp=true,estimator=3

## Cross-entropy with label smoothing (`rtp:cross-entropy`)

- clauses: 6; paper_supported 5, inferred 1
- properties: 2; proved 2
- suites: 4; lean_interval (enclosed)
- conformed: 11 targets
  - `benchmark/targets/cross-entropy/mutants.py::c1`: white structural rtp:cross-entropy:c1
  - `benchmark/targets/cross-entropy/mutants.py::c2`: white structural rtp:cross-entropy:c2
  - `benchmark/targets/cross-entropy/mutants.py::c3`: white structural rtp:cross-entropy:c3
  - `benchmark/targets/cross-entropy/mutants.py::c4`: white structural rtp:cross-entropy:c4
  - `benchmark/targets/cross-entropy/mutants.py::c5`: white structural rtp:cross-entropy:c5
  - `benchmark/targets/cross-entropy/mutants.py::c6`: white structural rtp:cross-entropy:c6
  - `benchmark/targets/cross-entropy/probes.py::log_softmax`: white consistent
  - `benchmark/targets/cross-entropy/probes.py::log_softmax_halved`: white structural rtp:cross-entropy:c5 or rtp:cross-entropy:c1
  - `benchmark/targets/cross-entropy/probes.py::log_softmax_unsigned`: white structural rtp:cross-entropy:c5 or rtp:cross-entropy:c1
  - `benchmark/targets/cross-entropy/reference.py::cross_entropy`: black consistent; white consistent
  - `benchmark/targets/cross-entropy/torch_ce.py::cross_entropy`: black consistent; white unsupported; white unsupported
