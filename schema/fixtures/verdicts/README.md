## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. The white verdicts and their captures are the
committed ones of `artifacts/grpo/`; the black ones were written there and moved here.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1`: `capture.44660b61`,
  `verdict.22583026` (white structural at `rtp:grpo:c1`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.5853856b`,
  `verdict.0e295889` and `verdict.deac5374` (white variant), with the suites they name,
  `vectors.12488c68` and `vectors.8298ef9a`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.630e3fee`, `verdict.27ce2761` (white unsupported, naming `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.52138eb1`, `verdict.917bcf0e` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.fa87bfcf`,
  `verdict.cd78ec1c` (black structural).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.d1168e42`, `verdict.37de91d2` and `verdict.65279fea` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.2132cdf3`, `verdict.97af5506` (black unsupported, no proved bound at binary32).

`rtp_conform` prints no `numerical` verdict in either mode, and no white `consistent` verdict for
any target here: the reference's own capture is `unsupported` at binary64, for want of a proved
bound on its IEEE execution. Their tests relabel one of these verdicts first.
