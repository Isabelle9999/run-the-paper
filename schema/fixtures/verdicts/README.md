## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.fbfd5619`, `verdict.237f787b` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c2`: `capture.ebc792b7`,
  `verdict.d7ed47ca` (white structural at `rtp:grpo:c2`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.42da0ca6`,
  `verdict.12d7ce6e` and `verdict.495abfd0` (white variant), with the suites they name,
  `vectors.9b567819` and `vectors.e732145b`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.faf73053`, `verdict.8250d39c` (white unsupported, naming `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.b675d53c`, `verdict.6504be42` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.f93ec4df`,
  `verdict.55825d14` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.6905893a`, `verdict.41626403` and `verdict.f8bf92bd` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.384b4e7e`, `verdict.766fb611` (black unsupported, no proved bound at binary32).

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
