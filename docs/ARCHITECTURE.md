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
spec's earlier artifact removed. The
executable imports the module rather than linking it, so it links neither
the tensor library nor its native code.

## Gates

`src/rtp/gates/` holds one module per gate, each a function from one spec's
folder, as `bundle.load` read it, to findings: a code, the file the finding
is in, and what is wrong. `schema` reads every document with its model
through `migrate.load`, `structure` checks that the spec declares a clause
and that the parts belong and resolve, `provenance` judges what a spec
claims about the kernel's axioms and about the spec and the declaration its
entry names, and re-reads the version pins from the three
files the exporter read them from, `binding` rehashes every document and
every name. `corpus` is the fifth and reads the whole corpus at once: one
report per coverage value no spec carries yet.

`uv run rtp gate [<id>]` runs the four per-spec gates in that order, prints
each finding with the repair hint `store.hint` gives for its code, and
writes the run to `artifacts/<name>/verdicts/gate.<hash>.json`: the report
names every top-level file of the folder by the hash of what it holds, and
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
