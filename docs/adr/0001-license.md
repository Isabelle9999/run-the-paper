# ADR 0001: License

## Status

Accepted.

## Decision

The repository is licensed under Apache-2.0.

## Reasons

- Specs are meant to be adopted by libraries and benchmarks; Apache-2.0
  is the license those projects already carry or accept, and its patent
  grant removes one reason not to depend on a spec.
- The Lean dependencies are MIT and Apache-2.0; nothing here needs a
  copyleft term.
- Vector suites and verdicts are data; CC-BY would fit data alone, but one
  license for code and data keeps reuse simple.

## Consequences

- `LICENSE` is the plain Apache-2.0 text; `THIRD_PARTY_NOTICES.md` lists
  every direct dependency and dataset with its license.
- Contributions are accepted under the same license.
