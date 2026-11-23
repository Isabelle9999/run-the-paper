## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`. A white verdict names too the run record of the same
target its capture was judged beside, written by the same `rtp conform`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.2c638d6f` beside `run.1b869915`, `verdict.3bbd6a72` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c2`: `capture.e9712cd8` beside
  `run.40ce0c4d`, `verdict.61c2d21a` (white structural at `rtp:grpo:c2`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.0573ca48`
  beside `run.0e8bf765`, `verdict.f26acd42` and `verdict.2ffe1209` (white variant), with the
  suites they name, `vectors.f21f8eb3` and `vectors.026d70ea`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.b587d555` beside `run.1834688f`, `verdict.0d44f147` (white unsupported, naming
  `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.1b869915`, `verdict.663f957f` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.ed2b575f`,
  `verdict.846878cf` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.0e8bf765`, `verdict.284d5ccc` and `verdict.3f0a5eee` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.247b41ea`, `verdict.2408d70f` (black unsupported, no proved bound at binary32).

A consistent or variant verdict's tolerance is the enclosure of the suite it names under
`RunThePaper.Conform.within_sound`, with that suite's widest enclosure as its width; a structural
one is `RunThePaper.Conform.apart_sound`.

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
