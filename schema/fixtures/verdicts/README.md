## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`. A white verdict names too the run record of the same
target its capture was judged beside, written by the same `rtp conform`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.5f5a29d1` beside `run.09a6f1f0`, `verdict.bb9a4e62` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c2`: `capture.6c6eef9b` beside
  `run.008f0cdf`, `verdict.42ecea98` (white structural at `rtp:grpo:c2`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.08768ccf`
  beside `run.0750209e`, `verdict.2692774f` and `verdict.cd6dd884` (white variant), with the
  suites they name, `vectors.c3958d4f` and `vectors.b6be1dab`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.00f9b70a` beside `run.660d9073`, `verdict.aacd4dd2` (white unsupported, naming
  `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.09a6f1f0`, `verdict.1bdf82cf` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.c598d9c6`,
  `verdict.c89469aa` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.0750209e`, `verdict.9d12e818` and `verdict.238af238` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.d69f87af`, `verdict.7d4656a6` (black unsupported, no proved bound at binary32).

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
