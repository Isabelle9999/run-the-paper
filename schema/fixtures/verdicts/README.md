## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`. A white verdict names too the run record of the same
target its capture was judged beside, written by the same `rtp conform`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.701c403c` beside `run.32fff49b`, `verdict.e0baed51` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c2`: `capture.a874169b` beside
  `run.c4fd433f`, `verdict.1a8f7c86` (white structural at `rtp:grpo:c2`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.7756500a`
  beside `run.58bc6d4c`, `verdict.9605785e` and `verdict.ae32941b` (white variant), with the
  suites they name, `vectors.b75c63b0` and `vectors.26869370`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.37c46297` beside `run.0dd0a4a2`, `verdict.5e8e3ac7` (white unsupported, naming
  `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.32fff49b`, `verdict.b2d4aa53` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.564303a8`,
  `verdict.eced9fea` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.58bc6d4c`, `verdict.b713a871` and `verdict.14b45e3c` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.ea9f0b0e`, `verdict.b6a0fb6d` (black unsupported, no proved bound at binary32).

A consistent or variant verdict's tolerance is the enclosure of the suite it names under
`RunThePaper.Conform.within_sound`, with that suite's widest enclosure as its width; a structural
one is `RunThePaper.Conform.apart_sound`.

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
