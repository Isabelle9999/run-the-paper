# ADR 0002: Two toolchains, Lean and Python

## Status

Accepted.

## Decision

Lean 4 for everything that decides what a method computes or what a verdict
says; Python 3.12 through uv for everything that runs other people's code
and glues the artifacts together. No Node, no TypeScript.

## Reasons

- The spec, its enclosures and its proofs must live where the kernel can
  check them: Lean, on the typed-tensor and verified-float libraries the
  package depends on.
- The code being judged is Python; capturing a graph, running a target and
  packaging a pytest plugin are Python jobs, and a third toolchain would add
  a lockfile, a linter and a failure mode for nothing.
- Each toolchain is pinned: `lean/lean-toolchain` follows the pinned Lean
  dependency; `.python-version`, `pyproject.toml` and `uv.lock` pin Python
  and every package exactly.

## Consequences

- One check command, `uv run check`, runs both toolchains' gates.
- Lean never imports Python output as trusted: a captured graph is data
  the Lean side validates and evaluates.
- Mutation testing runs on Windows as well as Linux, so the tool must not
  need `fork`: cosmic-ray, whose local distributor runs on both.
