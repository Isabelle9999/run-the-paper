## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`. A white verdict names too the run record of the same
target its capture was judged beside, written by the same `rtp conform`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.0e12bc84` beside `run.eebb41cd`, `verdict.30a8faad` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c2`: `capture.0ffd036a` beside
  `run.ba224d7d`, `verdict.4a016cdd` (white structural at `rtp:grpo:c2`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.bc233c08`
  beside `run.1dd336cf`, `verdict.b897ff6a` and `verdict.91f3c312` (white variant), with the
  suites they name, `vectors.8e7c9ac9` and `vectors.53c55d39`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.b27343f8` beside `run.b06f7309`, `verdict.404de539` (white unsupported, naming
  `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.eebb41cd`, `verdict.aaa2c158` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/probes.py::beta_factored`:
  `capture.52720b93` beside `run.8428b648`, `verdict.add72581` (white structural at
  `rtp:grpo:c8` with `rtp:grpo:c9` among its alternatives, the KL coefficient the code computes
  with no node of its own).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.7d14a1b3`,
  `verdict.19342636` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.1dd336cf`, `verdict.32ba8ff1` and `verdict.f15f002e` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.7f5f0f00`, `verdict.af618e9c` (black unsupported, no proved bound at binary32).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --at
  lengthNorm=false,stdNorm=false,kl=none`: `capture.1303f783` beside `run.87fa20f6`,
  `verdict.ff0f8917` (white consistent, judged at that assignment, on its suite
  `vectors.8e7c9ac9`, the committed suite of that assignment). This run alone is not committed
  under `artifacts/grpo/`, whose verdicts the family notes list.

A consistent or variant verdict's tolerance is the enclosure of the suite it names under
`RunThePaper.Conform.within_sound`, with that suite's widest enclosure as its width; a structural
one is `RunThePaper.Conform.apart_sound`.

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
