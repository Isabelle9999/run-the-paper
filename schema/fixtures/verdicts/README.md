## Verdict fixtures

Every verdict, capture and run record here was written by `uv run rtp conform` on a target of
`benchmark/targets/grpo/`, and the spec, the suites and `latest.json` are the committed ones of
`artifacts/grpo/`. Nothing here is written by hand. Every verdict and its capture or run record
is a committed one of `artifacts/grpo/`. A white verdict names too the run record of the same
target its capture was judged beside, written by the same `rtp conform`.

- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss`:
  `capture.0d196636` beside `run.33b586b0`, `verdict.05b86517` (white consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c2`: `capture.a11c64c7` beside
  `run.b21a0246`, `verdict.47b5c23d` (white structural at `rtp:grpo:c2`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss`: `capture.f9d49fed`
  beside `run.abdcf71b`, `verdict.bb4c3898` and `verdict.a0ade6ee` (white variant), with the
  suites they name, `vectors.0781e324` and `vectors.016dba79`.
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/log_softmax.py::grpo_loss`:
  `capture.607fa814` beside `run.6522309e`, `verdict.c3fd139d` (white unsupported, naming
  `aten.log_softmax.int`).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black`:
  `run.33b586b0`, `verdict.f1df3b8f` (black consistent).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/mutants.py::c1 --black`: `run.3a3716b6`,
  `verdict.af32dda0` (black unsupported, its values outside the suite and the spec's IEEE
  enclosure).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --black`:
  `run.abdcf71b`, `verdict.c08c0fe5` and `verdict.e8b38a80` (black variant).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/reference.py::grpo_loss --black --format
  binary32`: `run.d271d0d1`, `verdict.f8310cff` (black unsupported, no proved bound at binary32).
- `uv run rtp conform rtp:grpo benchmark/targets/grpo/drgrpo.py::grpo_loss --at
  lengthNorm=false,stdNorm=false,kl=none`: `capture.59f76b4b` beside `run.448b939f`,
  `verdict.3419292a` (white consistent, judged at that assignment, on its suite
  `vectors.0781e324`, the committed suite of that assignment). This run alone is not committed
  under `artifacts/grpo/`, whose verdicts the family notes list.

A consistent or variant verdict's tolerance is the enclosure of the suite it names under
`RunThePaper.Conform.within_sound`, with that suite's widest enclosure as its width; a structural
one is `RunThePaper.Conform.apart_sound`.

`rtp_conform` prints no `numerical` verdict in either mode: no theorem bounds the distance of an
execution from the spec at a format. Its tests relabel one of these verdicts first. Nor does it
print a black `structural` one, which the gate refuses: without a graph a numerical and a
structural difference look alike.
