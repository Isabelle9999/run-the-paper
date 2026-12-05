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

The spec machinery and the first spec, GRPO, exist, with the two evaluation
engines and the vector suites they write:

```powershell
uv run rtp export [<id>]    # artifacts/<name>/spec.<hash>.json, named by latest.json
uv run rtp vectors [<id>]   # artifacts/<name>/vectors.<hash>.json, one suite per assignment
uv run rtp gate [<id>]      # every gate over a spec's artifacts, as a report in its store
```

`uv run rtp vectors` writes one suite per variant assignment, the default
assignment and each single-variant deviation from it: every case's inputs
as rationals and its output as an enclosure, bound to the hash of the spec
document the suite was made from, with `latest.json` naming the default
assignment's suite. GRPO's six suites are committed under `artifacts/grpo/`,
and a reference implementation in plain Python lies inside every judged
case of each of them. A failing default suite names no clause, since
outputs alone do not say which clause an implementation reads otherwise;
each deviation suite's summary line names the clauses its assignment
reads differently from the default, so the deviation suite a mutant
passes names the clauses it departs on. Naming the clause of a failure
is left to conformance, which reads the graph. Conformance and cards come
next.

The client `rtp.vectors.check.run` judges one suite against one function
and needs no Lean. The function takes one keyword argument per input port,
as nested lists unless an adapter is given (`adapt=lambda r:
numpy.asarray(r, dtype=float)`), and returns the output. `run` prints
every case outside its enclosure and a summary line, and returns a report
whose `code` is nonzero when a case is outside; raise it as the exit status:

```powershell
uv run python -c "from rtp.vectors.check import run; from m import fn; raise SystemExit(run('artifacts/grpo/vectors.<hash>.json', fn).code)"
```
`docs/ARCHITECTURE.md` describes the layers.

## Build and check

uv 0.12.24 is required (`pyproject.toml` sets `required-version`; uv
refuses to run the project at any other version; `uv self update 0.12.24`
installs it).

```powershell
uv sync --frozen
cd lean; lake build; cd ..
uv run check
```

`uv run check` is the merge criterion. It runs these gates in order and
stops at the first failure:

| Gate | What fails it |
|---|---|
| `lock` | `uv.lock` out of date with `pyproject.toml` |
| `lint` | a ruff finding or unformatted code |
| `types` | a mypy error in strict mode |
| `tests` | a failing test, a warning, or branch coverage below 100% |
| `schema` | a committed JSON Schema that differs from a fresh export |
| `policy` | trailing whitespace, a missing final newline, a conflict marker, an open-question marker, a heading not written `## Title`, a file over 500 kB, anything tracked under `private/`, a dependency not pinned with `==`, a `.gitattributes` without `* text=auto eol=lf`, a commit since the base branch that is not one line `area: what changed` (not checked, with a notice, when no base branch exists) |
| `secrets` | a credential in any commit of the history or in a file about to be committed, found by gitleaks |
| `licenses` | a runtime dependency without an allowed SPDX license |
| `audit` | a known vulnerability in any locked dependency, found by pip-audit; a local build such as `torch==2.14.1+cpu` is audited as its public version |
| `spelling` | a typo found by typos |
| `workflows` | an actionlint or ShellCheck finding in `.github/workflows` (ShellCheck comes with the dev dependencies), or a zizmor finding in `.github`: template injection, persisted credentials, excessive permissions, an action not pinned to a commit; with `GH_TOKEN` set, also zizmor's online audits (known-vulnerable or impostor action commits) |
| `lean-imports` | a module the library root never imports, so never builds |
| `lean-build` | a failed build; a warning from any job, deprecations included; anything a job of this package logs; a `PANIC`, or a warning no job logged; a trace lake would not read; a dependency's info output, such as compiler messages about its native code, is shown, not judged |
| `lean-check` | a declaration the kernel rejects when every module, library and executables, is replayed; leanchecker runs with one worker thread, so it replays one module at a time and its memory is that of the largest module, not the sum over all of them |
| `lean-axioms` | a declaration of the library or an executable depending on an axiom other than `propext`, `Classical.choice` and `Quot.sound` |
| `lean-usage` | an executable that does not print its usage and exit 2 |
| `lean-lint` | a finding of Batteries' environment linters (`lake lint`) |
| `export` | a committed spec document, vector suite or `latest.json` that differs from what a fresh `rtp export` and `rtp vectors` of `specs.json` write, one they write that is not committed, or a committed file neither writes |
| `gates` | a finding of any gate on a committed artifact: a document its model refuses, a part that does not belong or resolve, an axiom a record claims beyond the kernel's three or a pin this repository does not hold, a name or a hash that does not bind, a suite case whose enclosure is empty or misses its shape, whose ports are not the signature's at one size per dimension, or an exact suite that widens or is not at format exact, or a committed gate report that is not the one a fresh run writes; the corpus report names the coverage values no spec carries yet and fails nothing |
| `mutation` | more than 20% of the substrate's mutants surviving its tests, or a mutant not tested; four workers, each a clone of the committed tree, test mutants in parallel, so uncommitted changes are refused |
| `mutation-1` … `mutation-4` | the same for one of four groups of the substrate's modules, balanced by mutant count; run only when named |

`uv run check nanoda`, run only when named, has a second kernel, nanoda,
check every module root as lean4export writes it, one root at a time, both
at pinned commits; it needs cargo and runs on Linux. Each export is written
to a file and then checked, so the two steps never hold memory at once, and
each step prints its time and peak memory.

`uv run check lint types` runs only the named gates; `uv run check --skip
mutation` runs all the others. gitleaks and actionlint are fetched once into
`.tools/` at pinned versions and checked against their SHA-256 on every run.
They are pinned for x86-64 Linux and 64-bit Windows only; on any other
platform the `secrets` and `workflows` gates fail and name the platform.

Every check CI runs is a gate, so `uv run check` on a machine runs what CI
runs. CI shows one check per gate group, each on a fresh runner that runs
nothing but `uv run check` with its gates: `lock`, `lint`, `types`, `tests`,
`schema`, `policy`, `secrets`, `licenses`, `audit`, `spelling`, `workflows`,
`lean-imports`, `lean` (the six gates that build Lean: `lean-build`,
`lean-check`, `lean-axioms`, `lean-usage`, `lean-lint`, `export`),
`mutation 1` to `mutation 4` (one group each, so each finishes well inside
the job's time limit), `other gates` (every gate the others do not name, so a new gate
runs in CI as soon as it exists), and `windows` (every gate but mutation and
the six that build Lean, on Windows: the typed-tensor library the specs build
on does not support native Windows). Only the `workflows` check is given
`GH_TOKEN`, for zizmor's online audits. Before its gates a check installs uv
at the version `pyproject.toml` requires and, for `lean`, Lean through elan at
a pinned release checked against its SHA-256, then Mathlib's prebuilt cache
(`lake exe cache get`). CI runs on every pull request, every push to main and on
demand. Dependabot proposes grouped updates weekly, a
week after each release.

## License

Apache-2.0. See `LICENSE` and `THIRD_PARTY_NOTICES.md`.
