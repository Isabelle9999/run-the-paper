# Architecture

## Layers

- Spec, in Lean (`lean/`): definitions over typed tensors, the records
  declared next to them, the executables that read them back.
- Substrate, in Python (`src/rtp/contract.py`, `hash.py`, `migrate.py`):
  the schemas, the canonical form and its SHA-256, schema versions.
- Pipeline and clients, in Python: the `rtp` command, the gates of
  `uv run check`, and later the runners and readers of artifacts.

Lean decides what a method computes; Python moves the result around and
checks it, and never decides it.

## A spec

`lean/RunThePaper/Spec/<Family>.lean` states one method family: a
structure of variants and the value of it that is the paper's reading, one
definition over tensors that takes it, the
definitions it is built from, the theorems about it, and the `rtp_*`
commands that record its variants, clauses and properties. Every theorem a
property names is followed by `#guard_msgs in #print axioms`.
`lean/RunThePaper/Checks/<Family>.lean` pins the records with
`#guard_msgs in #rtp_entries`, so a change to any of them fails the build.
`specs.json` names the module and the definition under a spec id.

## The artifact machinery

- `Artifact/Records.lean`: the records and the enumerations, spelled as the
  contract's strings.
- `Artifact/Extension.lean`: the persistent environment extension, keyed by
  definition; each module's records keep their order, and the exporter reads
  only the spec module's.
- `Artifact/Sha256.lean`: SHA-256 for clause quotes, FIPS 180-4's definitions
  on 32-bit vectors, and the proof that the digest is the hash value they give;
  the constants, the UTF-8 encoding and the hex digits are outside the proof.
- `Artifact/Commands.lean`: the commands, the rules every record is checked
  against when it is added and when it is exported, the signature of a
  definition, and the records as the artifact writes them.
- `Artifact/Export.lean`: the `Spec` of an entry, the version pins, and
  `rtp_export`'s import of the spec module at run time.

## Export

`uv run rtp export <id>` builds the spec's module, runs
`lake exe rtp_export <id>`, loads the JSON through `migrate.load` into the
`Spec` model, and writes its canonical form to
`artifacts/<name>/spec.<hash>.json`, with `latest.json` naming it and the
spec's earlier artifact removed. The spec's `lean.source` is the SHA-256 of
the module's text, so an edit to the module, a definition's body included,
changes the spec's hash, and the export removes the suites of the earlier
text; code of the tensor library and FloatLib is pinned by `versions`. The
executable imports the module rather than linking it, so it links neither
the tensor library nor its native code.

## Vectors

- `Vectors/Grid.lean`: what a spec declares for its vectors next to the
  definition (`rtp_vectors_inputs`): the grid, one size list per symbolic
  dimension and the rationals each port's entries are drawn from under a
  seed, the singular inputs the paper leaves open, and the definition
  applied to one case at an assignment of its variants.
- `Vectors/Exact.lean`: the rational engine. A value is a rational the
  arithmetic determines or nothing; a transcendental and a division by zero
  leave nothing, so a definition that uses one has no exact suite rather
  than a widened one. Its level is `certified`.
- `Vectors/Enclosed.lean`: the enclosure engine, over the enclosure
  library's intervals of rationals, with `exp`, `log` and `sqrt` at the
  degree and the dyadic precision stated there, every bound widened one
  step outward. Its level is `enclosed`. Both engines state `Encloses`, what
  a value of the carrier claims about the real value, with one theorem per
  operation.

`lake exe rtp_vectors <spec> [<assignment>]` links the spec modules rather
than importing them, prints the suite of the assignment
`name=option[,name=option]` names or, with no argument, the default
assignment's suite and then one per single-variant deviation, one `Vectors`
document per line. A suite is bound to the spec document `latest.json`
names: the executable checks the hash the document's file name says against
the digest of its text, refuses the spec when the module's source digest the
document records is not the digest of that module's text now, so a module
edited since its export writes no suite, takes the variants and their
defaults and the signature's input ports from that document, and refuses a
case that does not name those ports. Every suite it prints is the enclosed engine's: a
linked spec carries `Sound`, the proof that its enclosed evaluation encloses
its evaluation over the reals, so `enclosedSuite_encloses` covers every
bound, and the exact engine, which has no theorem over a whole suite, writes
no committed suite. `uv run rtp vectors [<id>]` loads every line through
its model, writes each as `artifacts/<name>/vectors.<hash>.json` with the
spec's earlier suites removed, names the default assignment's suite in
`latest.json`, and prints each suite's assignment, engine, number of cases
and widest enclosure. An export removes the suites it no longer binds.

The repository commits every suite `uv run rtp vectors` writes with no
argument: for each spec, the default assignment's suite and one per
single-variant deviation, so GRPO has six. `latest.json` names the spec
document and the default assignment's suite. The `export` gate runs the
export and then the suites on the tree cleared of its files, so every file
the run leaves is one it wrote, and refuses a written file that is not
committed or differs, and a committed one the run did not write; the gate's
reports under `verdicts/` and the captures and run records under
`captures/` are exempt. `src/rtp/vectors/grpo_test.py` holds
a reference implementation of the objective over floats, which lies inside
every judged case of every suite, and one mutant per reading, which fails the
default suite and passes the suite of its own reading.

## Conformance

`uv run rtp conform <id> <target>` judges one implementation against a spec.
A target is `<file.py>::<function>` or
`<path-or-url>@<commit>::<module>:<function>`, the same as for
`uv run rtp capture`; `--ports port=param,...` maps a port to a parameter of
another name and `--format binary32|binary64` sets the format the inputs are
fed in.

- Capture (white mode). The function is exported with `torch.export` in the
  sandbox of ADR 0006, once per shape of the default suite's judged cases,
  offered node by node to the tensor library's adapter and lowered to its IR,
  `log_softmax` as `log` of `softmax` only with `--lower log_softmax`. The
  capture, `captures/capture.<hash>.json`, names the spec, the default suite,
  the target with its framework and version, and either its graphs or the one
  rejection that stopped it.
- Run (black mode, `--black`). The function is called in the same sandbox
  on every case of the default suite, and the run record,
  `captures/run.<hash>.json`, holds each output as the exact rationals of its
  floats, or the reason there is none. In white mode the function is run so
  too, and the white verdict is `unsupported` unless that run's outputs lie
  in the graph's enclosure: a check of the graph against the code's own
  outputs, not of good faith, since the target runs in the process that
  writes each record (ADR 0006).
- Judgment. The spec's module is built and `lake exe rtp_conform <id>
  <record>` evaluates the graph node by node under the two carriers of
  ADR 0007: the enclosure engine, and IEEE arithmetic in the capture's format
  with every node rounded outward. A run's values are points at both. The
  outcome is decided in order: `unsupported` with its reason (a rejection, a
  port the spec does not have, a kind the evaluator does not evaluate, a run
  with no outputs or one whose target raised on a judged case), and no
  tolerance; `consistent` when on every judged case
  the output's enclosure at both carriers, over the reals and in every
  execution of the format, meets the suite's enclosure and is no wider, the
  tolerance that suite under `within_sound` (the output within twice the
  suite's width of the spec's value), with the width it used, the suite's
  widest enclosure; `unsupported`, no proved bound for the IEEE execution
  at the format, when it meets only the spec evaluated at the same IEEE
  carrier, since no theorem bounds that comparison (`Ieee.eval_contains`
  bounds the graph's evaluation, not its distance from the spec), so
  `numerical` is not emitted; `variant`, once per other assignment of the
  variants whose suite encloses it as `consistent` requires, with that
  assignment and that suite under `within_sound` at that suite's width;
  `unsupported`, no proved bound, naming the
  assignment, when no other suite encloses it and it meets the spec at the
  IEEE carrier at another assignment; `structural` when on some judged case an enclosure
  of the output at either carrier is disjoint from the suite's, the tolerance
  `apart_sound` (disjoint enclosures hold different values), for a graph only: a run, with no graph to tell a
  numerical difference from a structural one, is `unsupported` there; and
  otherwise `unsupported`, the graph's enclosure too wide to judge at its
  output. An enclosure with no bounds, an overflow, is never disjoint.
- Localization. A white `structural` verdict names the first entry of the
  clause map declared next to the definition (`rtp_clause_map`) that no node
  of the graph realizes and no realized entry consumes, directly or through
  other entries (a realized consumer
  shows the code computes the entry's value factored another way), passing
  over an entry with candidates, none of whose probe swaps brings a separated
  case into accord, when a later entry's swap brings the output into accord
  (the separation is first explained at that later entry; a fault inside the
  passed entry's other form is named there too, since the later entry's
  probe repairs it as well), and among
  the nodes of that entry's shape that realize nothing and descend from the
  realizers of the entries it uses (of those some node realizes), the one
  whose value, replaced by the clause's probe, brings the output into
  accord with the spec: the node that changed. The verdict carries the node,
  the clause and the code the node came from. When no replacement does, a
  node that reads another port than the clause does among them, the verdict
  names the clause and its first separated node, the first such node apart
  from the clause's probe. A structural verdict always names its clause:
  where none is placed the verdict is `unsupported`, the separating node
  covered by no clause, and the gate refuses a white `structural` verdict
  that names none. A black verdict has no graph, so it is not localized.
- Alternatives (schema 1.7.0). Beside its clause a structural verdict names,
  in the map's order, the entries the clause's entry consumes, directly or
  through others, that no node shows: no node realizes them, or every node
  that realizes one also realizes an entry it consumes, its value that
  entry's on every judged case, as a factor whose value at the assignment is
  one. The clause is where the separation is first explained; the
  alternatives are the clauses computed inside it with no value the map can
  check, any of which may hold the fault, since a fault inside one brings the
  same observations as a fault in the clause. The field is left out when
  there are none, as for code that computes every consumed entry on a node
  of its own. The gate refuses alternatives that are no clause of the spec,
  repeat, include the clause, or stand without one.
- Judging at an assignment (`--at variant=option,...`). The other variants
  stay at their defaults, and the assignment may not be the default one. The
  suite of that assignment, as `rtp_vectors` writes it, takes the default
  suite's place: the target is captured and run on its cases, it is written
  beside the spec as `vectors.<hash>.json`, and `lake exe rtp_conform <id>
  <record> ... <assignment>` binds the records to it and judges by the rules
  above with that assignment wherever they read the default, localization
  too, searching no other assignment, so no verdict is a `variant`. Each
  verdict names the assignment under `at` (schema 1.6.0) and that suite as
  its `vectorsHash`. Such a verdict says the target agrees with, or separates
  from, the spec at that reading on that reading's suite, and nothing of the
  default reading. It is how a clause is named whose entry equals the entry
  it consumes at the defaults, such as a factor whose paper value is one:
  there the fault shows, but at the consumer, with the factor's clause among
  its alternatives; at a reading where the two differ it is the clause.

Every line `rtp_conform` prints is loaded as a `Verdict` and written to
`verdicts/verdict.<hash>.json` beside the gate's reports; nothing is written
when a step fails. The verdict's `inputsHash` is the digest of the capture or
run record it judged, which stays under `captures/`, so the evidence of a
verdict is in the repository beside it. An export that changes the spec's
hash removes the verdicts, captures and run records of the earlier one.

The benchmark targets under `benchmark/targets/grpo/` are GRPO written as a
library would write it: `reference.py`, `mutants.py` with one function `c<k>`
per clause it breaks, `drgrpo.py` without length or standard deviation
normalization and without the KL term, and `log_softmax.py`, the reference
with a `log_softmax` that changes no value. Their committed runs are the
evidence of the conformance checker. A capture is judged only when its graph
is the same at every judged shape, so each target keeps it so: the advantage
meets the per-token tensors through a broadcast that changes rank, and no
count is read from a shape. The `export` check runs `lake exe rtp_conform`
again on every committed capture and run record, after the fresh export and
suite run, and fails when the verdicts it prints are not exactly the
committed verdicts whose inputs hash names the record, or when no committed
verdict names a record. Each capture and run record of a file target is first
made again. A capture must come back byte for byte. A run record may not: the
same code on another processor can differ in an output's last digits, since
floating point is not bitwise reproducible across processors. A fresh run whose
digits differ is judged in the committed record's place and must print exactly
the committed verdicts but for the hashes that name the run; the check prints
the cases that differ.

## Benchmark

A committed verdict is evidence only while what it is expected to say is
frozen apart from it. `benchmark/cases/<name>.json` is one
`contract.BenchCase`, its canonical text and one newline: the spec, the
target as `rtp conform` takes it and the commit its verdicts record, the
mode, the format, the ports and the lowering, and what the verdicts are
expected to say, the outcome, the clause and the node for a white
structural case only, the distinct assignments for a variant case only, the
reason for an unsupported case only, one tolerance per expected verdict in
the order of the assignments and none for an unsupported case, and the
source of the case (`reference`, `mutant`, or a row of the public
discrepancy dataset). The node, the reason and the tolerances are required
from schema 1.5.0, so a case of an earlier minor validates and is judged as
written. From schema 1.6.0 a case may name the assignment it is judged at
(`at`), passed as `rtp conform --at` passes it; its record is the one made
on that assignment's suite, and every verdict must name the same `at`;
`schema/case.schema.json` is its schema, though a case is no kind
`latest.json` names. A clause or a variant of another
spec, and a black case that lowers, are refused. `benchmark/manifest.json`
pins every case file by the digest `rtp_conform` takes of a record, the
SHA-256 of its text without the final newline, and is written only by
`rtp bench --freeze`.

`uv run rtp bench` reads the manifest and the cases first and stops on any
problem: a case file the manifest does not name, a name with no file, a
digest that differs, a file that is not its canonical case. Then each case,
in file name order, is judged. Where the record a fresh run of it is made on
is committed, a file of `captures/` of its mode naming the spec, the default
suite, the target, the format, the ports and the lowering, its verdicts are
the committed verdicts whose inputs hash names that record, a white
verdict's run is the committed run record its run hash names, and each
variant's suite is the committed suite its tolerance names; a second such
record, a file of `captures/` or `verdicts/` that does not read, no verdict
naming the record, a run or a variant suite not committed fails the case. Lean and
the sandbox are not needed there, so the check runs on Windows, and the
`export` check, which makes every committed record and its verdicts again,
is what holds them to a fresh run; `rtp bench --fresh` reads no committed
record and so holds every case to one. Where no record is committed, or
under `--fresh`, the case is
captured or run through the same steps as `rtp conform`, a capture beside a
black run of its target, the records written
into a temporary folder and judged there by `rtp_conform`, so a run leaves
`artifacts/` as it was; the suite of each variant verdict is asked of
`rtp_vectors` and refused, as `rtp conform` refuses it, unless it is the
suite the verdict's tolerance names, and it is not written. Either way each
verdict is held to the six rules the conformance gate applies to a verdict:
evidence, outcome, assignment, localization, tolerance and contradiction,
the outcome rule refusing every black structural verdict. A
case matches when the summaries of the verdicts printed, the outcome, the
localization's clause and the assignment as `name=option`, the whole reason
where the case is unsupported, the localization's node with its alternatives
and the tolerance in canonical form where the case pins them, with the mode or the target commit where it
is not the case's, equal the expected ones in any order, so an unsupported
case matches no failure but the one it names; a failed step is a summary of
its own and never matches. Each row ends with `(committed)` where its
observed verdicts were read from committed records and `(fresh)` where they
were made by this run.

## Gates

`src/rtp/gates/` holds one module per gate, each a function from one spec's
folder, as `bundle.load` read it (its top-level documents and the verdicts of
its store), to findings: a code, the file the finding
is in, and what is wrong. `schema` reads every document with its model
through `migrate.load`, `structure` checks that the spec declares a clause
and that the parts belong and resolve, `provenance` judges what a spec
claims about the kernel's axioms and about the spec and the declaration its
entry names, and re-reads the version pins from the three
files the exporter read them from, `binding` rehashes every document and
every name, and `vectors` checks every case of a suite: each enclosure
ordered and filling its shape, the case's ports the signature's inputs and
parameters (and all of its outputs or none) at one size per symbolic
dimension, and an exact suite at format exact with points only.
`conformance` reads every verdict with the capture or run record it names: the
record is under `captures/` for the verdict's mode, hashes to that name, and
is of the verdict's spec, suite and target, and every file of `captures/` is
such a record that a verdict names; a judged outcome names its suite
and was not judged on a record that rejects, a black one is never
`structural`, an unsupported one names its
reason and no tolerance; a variant pins every variant at an assignment other
than the default; a localization is a node of every graph of the capture,
with that node's code; `consistent` is the suite's enclosure, `structural`
`apart_sound`, a `variant` the enclosure of the committed suite of its own
assignment, every enclosure under `within_sound` with the width recomputed
from the suite it names, and `numerical` is refused: no
theorem bounds the IEEE comparison, and `rtp_conform` prints none. `corpus` is the
seventh and reads the whole corpus at once: one report per coverage value no
spec carries yet.

`uv run rtp gate [<id>]` runs the six per-spec gates in that order, prints
each finding with the repair hint `store.hint` gives for its code, and
writes the run to `artifacts/<name>/verdicts/gate.<hash>.json`: the report
names every top-level file of the folder, every verdict of its store and
every file of `captures/` by the hash of what it holds, and
is itself named by the hash of that list, so a run over an edited artifact
is a different file. The corpus report prints after the findings and fails
nothing. A judged spec with a finding exits 1. The `gates` check runs it
over every spec, puts each store back as it was, and fails on a committed
report a fresh run does not write.

## Checks

`uv run check` runs every gate; README lists them. The Lean gates run on
Linux: the build with warnings as errors, a kernel replay of every module,
the axiom audit, the executables' usage, Batteries' linters, and the
export. `uv run check nanoda` runs a second kernel over each module root's
exported environment, outside the default set.
