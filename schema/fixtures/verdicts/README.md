## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.afacfdf0`, `verdict.4ce3e512` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c2`: `capture.c91c0234`,
  `verdict.8903814b` (white structural at `rtp:grpo:c2`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.d35bda95`,
  `verdict.992f96ef` and `verdict.e2e94bc9` (white variant), with the suites they name,
  `vectors.2f17080f` and `vectors.d7710886`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.82b00c00`, `verdict.f30bacb8` (white unsupported, naming `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.efb57fac`, `verdict.53e88036` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.f72da25d`,
  `verdict.4658a9c0` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.469879e8`, `verdict.4abbd5da` and `verdict.63dce08b` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.3b9b5aeb`, `verdict.9b7ee088` (black unsupported, no proved bound at binary32).

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
