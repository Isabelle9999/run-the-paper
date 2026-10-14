# run-the-paper

Every ML method as a spec you can run, prove with, compare and build on.

## About

A paper states a method in equations. Its code, and every later
implementation, is supposed to compute those equations. This repository
turns the method into a *spec*: a typed Lean 4 definition over tensors,
with the paper's choices recorded as explicit variants and each clause
traced to the paper, exported as an artifact. From the artifact come vector
suites with proved enclosures, verdicts that judge an implementation
against the paper rather than against another implementation, and
properties proved about the method itself. The verdict is a computation,
never a model's opinion.

## Status

Scaffold. The contract, canonical hashing and the check command exist; no
spec is exported yet.

## Build and check

```powershell
uv sync --frozen
cd lean; lake build; cd ..
uv run check
```

`uv run check` runs lint, types, tests with coverage, the Lean build with
warnings as errors, the schema freshness check and the mutation score on
the substrate. It is the merge criterion.

## License

Apache-2.0. See `LICENSE` and `THIRD_PARTY_NOTICES.md`.
