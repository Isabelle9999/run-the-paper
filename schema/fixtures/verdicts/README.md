## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.3dbc7cfc`, `verdict.b6c29824` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1`: `capture.2a171fed`,
  `verdict.a968723b` (white structural at `rtp:grpo:c1`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.9efd4396`,
  `verdict.b9e31244` and `verdict.aafb5a6f` (white variant), with the suites they name,
  `vectors.12488c68` and `vectors.8298ef9a`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.721dbf2f`, `verdict.cade5ead` (white unsupported, naming `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.7374ae45`, `verdict.1391a8b0` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.6ff44403`,
  `verdict.27e76622` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.54ce1000`, `verdict.e8b8606f` and `verdict.d9e9426a` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.aeb94b99`, `verdict.a11730c3` (black unsupported, no proved bound at binary32).

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
