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
is left to conformance, which reads the graph. Cards come next.

`docs/families.md` states each family's clauses by evidence, its
properties by status, its suites and the targets it is conformed against,
as its committed artifacts hold them; a test holds the file to them.

Conformance judges an implementation against a spec. A target is a file of
this repository, `<file.py>::<function>`, or a repository at a full commit,
`<path-or-url>@<commit>::<module>:<function>`. The target runs in Linux
namespaces on an empty root onto which only the interpreter, its packages,
the system's libraries and the target's own folder are bound back, every
mount read-only but its own temporary folder, no network, and its result on
a pipe of its own; where the kernel cannot make
them, nothing runs and the command exits 1. A verdict is about the code as
it ran; code written to deceive its own capture is outside what it claims:

```powershell
uv sync --group capture                         # torch
uv run rtp capture <id> <target>                # artifacts/<name>/captures/capture.<hash>.json
uv run rtp conform <id> <target>                # the capture and a run, then verdicts/verdict.<hash>.json
uv run rtp conform <id> <target> --black        # captures/run.<hash>.json, then a black verdict
uv run rtp conform <id> <target> --at v=o,...   # judged at that assignment, on its suite
```

`--ports port=param,...` maps a port to a parameter of another name,
`--format binary32|binary64` sets the format the inputs are fed in, and
`--lower log_softmax` writes `log_softmax` as `log` of `softmax` instead of
rejecting it. `--at variant=option,...` judges at that assignment of the
variants instead of the default one, on its own suite, and each verdict names
it under `at`: it says nothing of the default reading. `rtp capture` exports the function with `torch.export` once per
shape of the default suite and writes its graphs in the tensor library's IR,
or the one operator that stopped it; `rtp conform --black` calls the function
on every case instead and records what it gave. `rtp conform` then runs
`lake exe rtp_conform` on the capture or the run record and writes every
verdict it prints, by its hash, beside the gate's reports: `consistent`,
`structural` with the node whose replacement by the clause's
value brings the output into accord and that clause, or, when none does, the
clause and the first node that separates from it, and beside that clause
its alternatives, the clauses the code computes inside it with no value the
clause map can check, any of which may hold the fault, since the clause is
only where the separation is first explained, `variant` with the
assignment the code matches, or
`unsupported` with its reason, among them an output that meets the spec only
at the IEEE carrier, for which no theorem bounds the comparison, so
`numerical` is not emitted. A verdict says the code agrees with the spec
on the judged inputs within the tolerance it names, not that the method
works; a white verdict judges the graph `torch.export` traced, which the
capture checks bit for bit against the function's own call on every judged
case of each shape. `rtp conform` also runs the function as a black box, in
a sandbox process of its own, and passes that run record beside the
capture: a white verdict names it, and is `unsupported` unless every output
the run recorded lies in the captured graph's enclosure at the format on
every judged case. Both check the captured graph against the code's own
outputs, which catches real divergence, such as a lowering that differs
from the eager kernel; neither checks good faith. The sandbox protects the
repository, the checker, the artifacts, the user's files, terminal and
network from the target, but the target runs in the processes that write
its capture and its run record, so code that detects it is judged can
return any values, and no check in its own process can prevent that. A
verdict is about the code as it runs and assumes the code does not act
against the judge. A target sits in a folder of its own inside its
repository; one at the top folder is refused.

The conformance runs of GRPO's benchmark targets, `benchmark/targets/grpo/`,
are committed under `artifacts/grpo/`. In white mode the reference
`reference.py::grpo_loss` is `consistent`; each of the twelve mutants
`mutants.py::c1` to `::c12` is `structural` at the clause it breaks,
`rtp:grpo:c1` to `rtp:grpo:c12`; the Dr. GRPO target `drgrpo.py::grpo_loss`
is a `variant` at `lengthNorm=false, stdNorm=false, kl=none`, once for each
reading of `stdSample`, which it never reads; and `log_softmax.py::grpo_loss`
is `unsupported`, naming `aten.log_softmax.int`, without
`--lower log_softmax` and `consistent` with it. In black mode the reference
is `consistent` in binary64 and `unsupported` in binary32 for want of a bound
on that execution, `mutants.py::c1` is `unsupported` and the Dr. GRPO target a
`variant`. Black mode is never `structural`: values outside the suite's
enclosure and outside the spec's IEEE evaluation at the format say they
differ, and without a graph a structural difference and a numerical one look
alike, so such a run is `unsupported`, naming why. A target that raised on
a judged case is `unsupported`. The export check makes every committed
capture and run record of a file target again, runs `rtp_conform` on each
again and fails on a verdict it no longer prints.

The benchmark freezes what those runs are expected to say, apart from the
runs themselves: one case per target and options under `benchmark/cases/`,
pinned by `benchmark/manifest.json`:

```powershell
uv run rtp bench            # every case judged, expected against observed
uv run rtp bench --fresh    # every case captured or run and judged again; no committed record read
uv run rtp bench --freeze   # benchmark/manifest.json from the case files; runs no case
```

`rtp bench` reads a case whose record is committed under `captures/` (the
record of its mode that names the spec, the default suite, the target, the
format, the ports and the lowering a fresh run names) from that record, the
committed verdicts that name it, the committed run a white verdict is judged
beside and the committed suite each variant names,
with neither Lean nor the sandbox. Such a read only checks the committed
verdicts against the conformance rules: a verdict is held to a fresh run
only by the `export` check, which makes each such record and its verdicts
again, or by `--fresh`. A case with no committed record, or every case under
`--fresh`, is captured or run
as `rtp conform` would, judged by `rtp_conform` in a temporary folder, and
a variant is refused whose tolerance does not name the suite `rtp_vectors`
writes for its assignment. Either way every verdict is held to the
conformance gate's evidence, outcome, assignment, localization, tolerance and
contradiction rules over the records it names, nothing is
written under `artifacts/`, and one row per case is printed:
its name, the verdicts it
expects (the outcome, the clause and the node a white structural verdict is
localized at, each assignment a variant matches, the reason an unsupported
verdict names, in full, and each judged verdict's tolerance in canonical
form), `==` or `!=`, and the verdicts observed, with the mode or target
commit when it is not the case's, or the step that failed, and `(committed)`
or `(fresh)`, where the observed verdicts came from. It exits 1 when any case differs, and before any case runs when a
case file is not its canonical case or the manifest does not pin exactly
the case files by their digests. A case is evidence: it changes only in a
commit that says why and names the digest it replaces, with the manifest
written again by `--freeze`.

`uv run python benchmark/import/scicoqa.py` imports the executable subset of
the public discrepancy dataset `UKPLab/scicoqa`, downloaded by hand into
`private/scicoqa/` and never committed: a row whose human finding is a
computable change of a method a spec states, with a curated entry point and
expectation in `benchmark/import/scicoqa.json`, becomes a case expecting the
code to depart from the paper; every other row is printed with each reason
it is not one, and then the subset's size and the file's digest.
`docs/adr/0008-benchmark-subset.md` gives the rules and the record: 0 of the
real file's 92 rows, since no row's paper is one a spec cites.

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
| `export` | a committed spec document, vector suite or `latest.json` that differs from what a fresh `rtp export` and `rtp vectors` of `specs.json` write, one they write that is not committed, or a committed file neither writes, but for the gate's reports and what `rtp conform` captured under `captures/` |
| `gates` | a finding of any gate on a committed artifact: a document its model refuses, a part that does not belong or resolve, an axiom a record claims beyond the kernel's three or a pin this repository does not hold, a name or a hash that does not bind, a suite case whose enclosure is empty or misses its shape, whose ports are not the signature's at one size per dimension, or an exact suite that widens or is not at format exact, a verdict whose capture or run record is not under `captures/` for its mode, does not hash to its name or names another spec, suite or target, a file of `captures/` that is no capture or run record a verdict names, a judged outcome with no suite, on a record that rejects or on a run whose target raised on a judged case, a black `structural` one, an unsupported one without a reason or with a tolerance, a variant that leaves a variant open or sits at the default assignment, a localization at a node the capture's graphs lack or with another node's code, alternatives that are no clause of the spec, repeat, include the clause or stand without one, a `consistent` tolerance that is not the suite's enclosure, a `consistent` or `variant` enclosure that does not rest on `within_sound` or whose width is not the widest enclosure of the suite it names, a `structural` one that is not `apart_sound` or a `numerical` one that is not the theorem of a property the spec proves, or a committed gate report that is not the one a fresh run writes; the corpus report names the coverage values no spec carries yet and fails nothing |
| `bench` | a frozen benchmark case whose `rtp bench` verdicts differ from what it expects, a case file that is not its canonical case, or a manifest that does not pin exactly the case files by their digests; it runs `rtp bench` with the `capture` group synced, so it needs torch, and a Lean build only for a case whose record is not committed |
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
