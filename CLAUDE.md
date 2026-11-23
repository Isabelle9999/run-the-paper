# CLAUDE.md

This file provides guidance to Claude Code when working with code in this
repository. Claude Code loads it at the start of every session; read it in
full before anything else. The task you are given is self-contained: there are no planning
documents in this repository to look for, and none to ask for. If a
precondition in your task does not hold, stop and report instead of working
around it.

## Project

**run-the-paper — every ML method as a spec you can run.** Turn the method
of a machine-learning paper into a checkable object: a typed Lean 4
definition with its variants and its clauses traced to the paper, exported
as an artifact that executes on any input, judges any implementation
against the paper, and carries proofs about the method.

The vehicle is a *spec*: a typed JSON artifact derived from a Lean 4
definition over typed tensors. The same definition that Lean checks is the
one that produces the vectors, the verdicts and the properties, so there is
no second description of the method that can drift from the mathematics. A
language model is allowed to draft clause text and to dress a spec
(summaries, variant notes, method cards); it is never allowed to decide
what a method computes, what a number is, or what a verdict says.

The system is deliberately optimized for **sound verdicts and traceability,
not coverage**. When a choice is between judging more code and judging it
with a proved tolerance, choose the proved tolerance. Prose belongs in
`Card`, never in `Spec`; performance work belongs behind a gate-checked
artifact, not inside the evaluator.

The engineering rule is the least amount of files and the least amount of
code that does the job completely. Two toolchains: Lean 4 (pinned in
`lean/lean-toolchain` to the toolchain of the TorchLean commit pinned in
`lean/lakefile.toml`) and Python 3.12 through uv (pinned in
`.python-version`, `pyproject.toml` and `uv.lock`). No Node, no TypeScript.
Prefer a function to a framework, a file to a package, and deleting to
adding.

## behavior
do not guess silently. state assumptions before acting.
if anything is ambiguous, ask instead of choosing.
if a simpler solution exists, say so before implementing.
if the request seems wrong or overcomplicated, say so.
do not act certain when uncertain.
report what you read in full vs sampled, with line counts. never call a sampled file read.

## code style
minimum code to solve the problem. no extra features.
no abstractions for one-time use.
short names.
no decorative dividers. no emoji.
comments: plain lowercase, a word or two, no full sentences.
no all-caps in comments or output.
match existing style when editing existing code.

## scope and diffs
only change what the task requires.
touch as few files as possible. create only files actually needed.
broad rewrites vs. targeted fix work follow exactly to instructions.
do not refactor, reformat, or fix neighboring issues unless asked. mention them separately.
preserve existing structure unless changing it is required.

## reading code
read surrounding code before editing.
identify local conventions before introducing new patterns.
before defining anything new, search for an existing equivalent and show the raw search output.
name the existing artifact in this repo whose shape you are mirroring.
if nothing in the repo resembles your new definition, treat that as a design defect until proved otherwise.
precedence for design decisions: this repo first, then established libraries (Lean core, TorchLean, FloatLib, Mathlib), then papers. never lift a shape from a paper into this codebase without checking how this codebase already expresses it.
if context is missing, say so.

## Repository layout

```
CLAUDE.md  README.md  LICENSE  THIRD_PARTY_NOTICES.md
.gitignore  .gitattributes  .python-version  pyproject.toml  uv.lock  cosmic-ray.toml  .mcp.json
.github/workflows/ci.yml  .github/dependabot.yml
lean/            Lake package RunThePaper (requires TorchLean at a pinned commit)
  RunThePaper/Spec/       one method family per file: definitions over typed tensors, variants, clauses
  RunThePaper/Artifact/   clause, variant and property records, the environment extension, export
  RunThePaper/Vectors/    input grids, singular inputs, enclosure evaluation
  RunThePaper/Conform/    captured-graph evaluation, classification, localization, variant inference
  RunThePaper/Checks/     build-time checks of the artifact machinery (#guard_msgs)
  RtpExport, RtpVectors, RtpConform   the rtp_export, rtp_vectors and rtp_conform executables
src/rtp/
  contract.py  hash.py  migrate.py   the substrate: schemas (pydantic), canonical JSON + SHA-256, schema versions
  gates/                             mechanical checks; tamper and fuzz tests beside them
  capture/  run/  card/              pipeline stages: graph capture, black-box runner, method cards
  cli.py  check.py                   command-line entry; the check command
  *_test.py                          tests live next to the code they test
specs.json       one entry per spec: id, family, module, declaration, paper references, coverage tags
artifacts/       generated, content-addressed: specs, vectors, verdicts, cards, with latest.json
schema/          JSON Schemas (generated), fixtures with expected hashes, reserved.json
benchmark/       frozen cases with expected verdicts; evidence, never edited to pass
spikes/          throwaway experiments, deleted before the first release
docs/            adr/ (architecture decision records), ARCHITECTURE.md
private/         git-ignored; nothing in it is ever committed
```

Dependency direction: `lean → src`. Inside `src/rtp`, `contract.py`,
`hash.py`, `migrate.py` and `gates/` import nothing else from `rtp` (a test
enforces it); `capture/`, `run/` and `card/` import the substrate and
nothing from each other.

## The contract (architectural guide, not a naming requirement)

Every artifact is `Spec × Card`, bound by a content hash:

```python
# src/rtp/contract.py (pydantic); produced ONLY by lake exe rtp_export, rtp_vectors, rtp_conform and the card generator
Spec = {
  schemaVersion, id, family, title, papers[], versions,   # Lean, TorchLean, FloatLib, rtp
  signature,            # inputs, parameters, outputs: name, symbolic shape, role
  variants[],           # id = rtp:<spec>:v:<name>, options, default, reason: ambiguous | stated | implementation
  clauses[],            # id = rtp:<spec>:c<k>, kind, text, source (locator + quote hash), evidence, lean, variants
  properties[],         # id = rtp:<spec>:p<k>, statement, status: proved | stated | refuted, axioms
  lean,                 # module, declaration, axioms of the definition
}
Vectors = {
  schemaVersion, specHash, assignment,   # one option per variant
  format,               # exact | binary32 | binary64
  cases[],              # inputs and expected outputs as rationals; outputs are enclosures [lo, hi]
  generator,            # grid, singular inputs, seed
  engine,               # lean_exact | lean_interval; level computed from the engine and the widths
}
Verdict = {
  schemaVersion, specHash, vectorsHash | null,
  target,               # repository, commit, entry point, framework, version
  mode,                 # white (graph captured) | black (outputs only)
  outcome,              # consistent | numerical | structural | variant | unsupported
  assignment | null,    # the variant assignment the code matches, for `variant`
  localization | null,  # graph node, clause id, code reference
  tolerance,            # source: proved-bound | enclosure, with its id
  inputsHash, captureHash,
}
Card = {
  schemaVersion, specHash,    # the card generator and every reader refuse a mismatch
  summary, variantNotes, readingGuide,
  proseStatus,                # unreviewed | human-reviewed, with reviewHash
}
```

On the Lean side the spec is a definition over typed tensors whose clauses
are declared next to it, and the artifact is read from the elaborator, not
written by the author:

```lean
/-- The GRPO family: one definition, the variants as parameters. -/
structure GRPO.Variants where
  lengthNorm : Bool      -- token mean per sequence (paper) or none
  stdNorm : Bool         -- advantage divided by the group standard deviation
  clip : Option ℚ

def grpoLoss (v : GRPO.Variants) (logp logpOld : Tensor α [g, t]) (reward : Tensor α [g])
    (mask : Tensor α [g, t]) : Tensor α [] := ...

rtp_clause grpoLoss "advantage" (source := eq 3) (evidence := paper_supported) (variants := [stdNorm]) => ...
rtp_clause grpoLoss "token mean" (source := eq 4) (evidence := ambiguous) (variants := [lengthNorm]) => ...
rtp_property grpoLoss "reduces to the stated loss when every variant is the paper's" := by ...
#guard_msgs in #print axioms grpoLoss_reduces
-- export: lake exe rtp_export grpo
```

Treat these as the architectural guide. Field names may change as the
implementation teaches us more; the ownership boundary may not: anything
that decides *what the method computes or what a verdict is* lives in
`Spec`, `Vectors` or `Verdict` and is produced by Lean or a registered
runner; anything that decides *how it reads* lives in `Card`. `rtp_*`
commands write into a persistent environment extension keyed by
declaration; nothing is written to disk during elaboration, so cached
builds still export.

## Clause granularity

One clause is one statement of the paper that the definition realizes: an
equation, a constraint, a named step of an algorithm, a hyperparameter the
paper fixes. A clause names its source locator (section, equation or
algorithm line) and its evidence status: `paper_supported` when the text
states it, `inferred` when the definition had to decide something the
paper leaves silent, `ambiguous` when the paper admits more than one
reading, `unresolved` when nothing in the paper settles it, `delegated`
when an outside standard fixes it. Every `ambiguous` or `inferred` clause
names the variant parameter that records the choice. Do not merge several
equations into one clause to save annotations; do not split one equation
to mirror helper definitions.

## Nothing invented

Every number in an artifact is a rational written as a string; floats
never appear in an artifact. Every output in a vector suite is an
enclosure computed by a registered engine with its level recorded. A
verdict's tolerance is a proved bound or an enclosure width, never a
setting; the tolerance names its source. The model never emits a number,
a clause's evidence status, a verdict, or a variant assignment. Where a
method is not computable exactly (a transcendental), the enclosure engine
widens and the level says so; a verdict over a widened enclosure is still
sound, only less sharp.

## Lean rules

- `warningAsError` and `autoImplicit false` are set in the lakefile.
  `warningAsError` does not cover warnings emitted while the header is
  processed, such as deprecated-module imports, so `uv run check` and CI
  build the library and the executables once with `--wfail`: a warning
  from any job fails, deprecations included, as does any `PANIC` line and
  any `warning:` line no job logged. Anything a job of this package logs
  above trace level fails (read from its trace file). A dependency's info
  output, such as what this machine's compiler prints about the native code
  it builds, is shown, not judged (the fix belongs to the dependency).
- Every function is total; `partial` is not used.
- Every property theorem is followed by `#guard_msgs in #print axioms
  <name>` with the expected axiom list in the guard.
- Spec modules contain no `axiom`, `unsafe`, `partial`, `implemented_by`,
  `extern` or `debug.skipKernelTC`, and nothing that defines or runs a
  metaprogram (`#eval`, `run_cmd`, `run_tac`, `elab`, `macro`, `syntax`,
  an elaborator attribute): each can pass off what the kernel did not
  check as checked. `src/rtp/lean_rules_test.py` refuses them outside
  comments.
- `uv run check` replays every module through the kernel (`leanchecker`)
  and fails if any declaration of the library or an executable depends on
  an axiom other than `propext`, `Classical.choice` and `Quot.sound`
  (`axiom-audit`, pinned by commit, run once per module root).
- TorchLean and FloatLib are pinned by commit in `lean/lakefile.toml` and
  upgraded only through the scheduled bump PR; the toolchain follows
  TorchLean's pin.
- An executable function, its relational specification and the theorem
  relating them land in the same commit.
- Use the Lean language-server tools (`lean_goal`, `lean_diagnostic_messages`,
  `lean_hover_info`, `lean_multi_attempt`) for proof work instead of
  `lake build` loops. If those tools are not in your tool palette, stop and
  report before any proof work.

## Rules during the build

- Every PR that adds a producer adds the gate that checks what it
  produces. A verdict kind with no gate covering it is incomplete.
- Every new spec family ships six things: the Lean definition with its
  variants, its clauses and properties with the axioms guard, its
  `specs.json` entry, its vector suite, a conformance run against at least
  one implementation, and its card.
- Every new verdict outcome or evidence status ships four things: the
  schema entry, the gate rule, a fixture, and a tamper test.
- Tamper tests accompany every gate finding code: alter the artifact,
  assert the gate fails with the expected finding.
- Schema versions are semver (`SCHEMA_VERSION` in `src/rtp/contract.py`).
  An additive change bumps the minor; a breaking change bumps the major,
  ships a migration in `src/rtp/migrate.py` and re-gates every artifact.
  Every change regenerates `schema/*.schema.json`; every reader goes
  through `load`.
- Fixtures, artifacts and benchmark cases are evidence: never edit them to
  make a test pass. Never exclude a failing case, never add a fixture that
  sidesteps the broken path, never change a benchmark's expected verdict.
- Keep PRs layered and reviewable: contract → spec → gate → vectors →
  conform → card.
- Nothing under `private/` is ever staged or committed.
- Code that was not written in this repository (a target repository, model
  output) runs only inside the sandbox the runner provides and never
  during `lake build`.
- Build in dependency order `lean → src`. `uv run check` green is the merge
  criterion.
- Before reporting, run the gates named in your task and iterate until they
  are green; paste their raw output.

## "Consistent" is not "correct"

A `consistent` verdict says the implementation agrees with the spec on the
judged inputs within a proved tolerance, at the variant assignment named;
it does not say the method works, that the paper's claims hold, or that
other inputs agree. A `structural` verdict names the first graph node where
enclosures separate and the clause it realizes; it does not say which side
is right. `variant` says the code matches the paper under a reading the
paper leaves open. Never describe a verdict as "verified correct" in code,
docs, cards or the README.

## Build / run / verify

```powershell
uv sync --frozen; cd lean; lake exe cache get; cd ..   # once
cd lean; lake build; cd ..          # spec check; warnings are errors
uv run rtp schema                   # regenerate schema/*.schema.json
uv run rtp export <id>              # lake exe rtp_export → artifacts/<id>/spec.<hash>.json + latest.json; no <id>: every spec
uv run rtp vectors <id>             # lake exe rtp_vectors → vector suites per variant assignment
uv run rtp capture <target>         # torch.export → torchlean.ir.v1 JSON for one entry point of a target repository
uv run rtp conform <id> <target>    # lake exe rtp_conform → verdict, localization, variant assignment
uv run rtp gate <id>                # every gate → artifacts/<id>/verdicts/<hash>.json; no <id>: every spec
uv run rtp card <id>                # method card (offline fixtures by default; --llm calls the model)
uv run rtp bench                    # the frozen benchmark: every case, expected vs observed verdict
uv run ruff check .; uv run ruff format --check .; uv run mypy; uv run pytest
uv run check                        # every gate (README lists them); `uv run check <gate> ...` or `--skip <gate>`
```

There is no separate "spec" test runner: `lake build` is the definition
check, `uv run rtp gate` is the artifact check, and the tamper and fuzz
tests are the check of the checks. To elaborate one Lean file in
isolation: `cd lean; lake env lean RunThePaper/Spec/GRPO.lean`.
`#rtp_entries <decl>` prints the clauses, variants and properties a
declaration recorded; the check modules pin them under `#guard_msgs`. A
spec `<id>` is the `id` of its entry in `specs.json`.

## Architecture

Four layers, kept deliberately small:

- **Spec (Lean).** Definitions over TorchLean's typed, scalar-polymorphic
  tensors; `rtp_*` commands record clauses, variants and properties into
  an environment extension; `rtp_export` reads it back with axioms and
  versions; `rtp_vectors` evaluates the definition on grids and singular
  inputs under FloatLib enclosures; `rtp_conform` evaluates a captured
  graph under the same enclosures and classifies. Read
  `lean/RunThePaper/Artifact/*.lean` before assuming what is supported.
- **Substrate (`src/rtp/contract.py`, `hash.py`, `migrate.py`,
  `gates/`).** Schemas, canonical JSON + SHA-256, gates, verdict store,
  migrations. Gates are mechanical: they compare artifacts to artifacts and
  never ask a model.
- **Pipeline (`src/rtp/capture`, `run`, `card`).** Graph capture through
  TorchLean's generated adapter, the black-box runner that feeds the same
  inputs to a target and records outputs, the card generator through a
  cached model adapter with an offline fixture mode.
- **Clients.** The vector checker (`rtp.vectors.check`, no Lean needed),
  the pytest plugin and the CI action that run a vector suite against an
  implementation, the method card page, the benchmark runner. Every client
  reads the artifact, recomputes its hash, and refuses a mismatch.

## Public surface: don't expose the model

A user-facing artifact never contains a model-authored number, evidence
status, verdict or variant assignment. Every prose field carries
`proseStatus`; a card shows `unreviewed` until a human marks review against
the current hash. When writing summaries or variant notes, reach for
`{clause:ID}`, `{variant:ID}` and `{prop:ID}` templates: the words are
yours, the mathematics is the template's.

## Repository text

This repository will be public. Commit messages say specifically what changed
(`area: what changed`); PR descriptions are content only. No TODO comments:
an open question is reported in the session, not left in code. No
identifiers from any planning process in code, comments, commits, PRs or
docs. Public text names no companies, organizations, other projects, papers
or people; the exceptions are tools, dependencies and data the repository
runs or downloads, the specifications implemented, theorem names, and
license notices, which live only in `THIRD_PARTY_NOTICES.md`. Borrowed
designs are described plainly, neither credited nor claimed. Adapted MIT,
BSD or CC BY material carries its notice there. Markdown headings use
`## Title` with a space and no closing hashes.

## Specs

Specs live in `lean/RunThePaper/Spec/`, with metadata in `specs.json`.
Each Lean file states one method family in spec style (one definition,
variants as parameters, every input a typed tensor), declares its clauses
with sources and evidence status, states its properties with the axioms
guard, and names the grids and singular inputs its vectors use. New specs
mirror the closest existing one: `GRPO` for sequence losses with group
statistics, `DPO` for pairwise preference losses, `AdamW` for optimizer
steps as state updates, `RMSNorm` for normalization with an epsilon
placement variant, `RoPE` for positional encodings, `Attention` for
masked softmax families.

## Session protocol

- Read this file in full first. Work only inside this repository directory
  (or the worktree you were started in); no background shells, no
  sub-agents.
- Your task is one commit. Give the HOW with `file:line` references to what
  you read, say which files you read in full and which you sampled, use
  evidenced methods only (APIs named in the task or already in the tree);
  if a method is novel, say so and stop for confirmation.
- Build missing infrastructure rather than working around it. Re-read a
  source file before revising it. If an instruction is unclear or a
  precondition fails, stop and report instead of guessing.
- Never stage anything under `private/`; run code you did not write only
  through the sandbox.
- Finish every run with: the raw output of the gates named in the task, the
  verification commands from the task and their observed output, a commit
  message ready to paste, for the last commit of a branch a PR description,
  and a design note of at most ten lines (what this commit adds, the one
  decision worth knowing, which file to read first). The human commits,
  pushes, and opens the PR.

## Unattended lanes

Most work runs in unattended lane sessions: a runner outside this
repository gives a session one task, runs the fast gate on its result and
commits it. In a lane session these rules take the place of the ones above
that ask a person to decide or to commit:

- Read this file in full first; the task the runner gives is the whole task.
- Decide instead of asking or stopping. Where a choice is open, take the
  option that keeps every check strict and every rule in this file, and
  write it on its own line starting with `DECIDED:`, with the reason.
- Answer `BLOCKED:` only when the work needs a file the task does not list or
  a change to an existing test the task does not allow, or cannot be done
  here at all (a tool, an access or a file that does not exist).
- Do not commit, push, reset or switch branches: the runner commits with the
  task's subject when its own run of the fast gate passes.
- Never weaken a check to pass it, and never edit the gate scripts or
  anything outside this repository.
