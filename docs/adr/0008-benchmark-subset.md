# ADR 0008: The executable subset of the discrepancy dataset

## Status

Accepted.

## Decision

The benchmark takes cases from the public discrepancy dataset `UKPLab/scicoqa`
only where a human found that a repository's code departs from its paper in
a way a spec of this repository can judge: a computable change of a method
in a family `specs.json` has. Such a row becomes a case under
`benchmark/cases/scicoqa-<id>.json` whose expectation is that human finding;
every other row is printed with each reason it is none. The subset's size is
what the import prints, measured on the downloaded file, not a number this
repository states.

The import is `benchmark/import/scicoqa.py`, which runs `rtp.bench.scicoqa`.
The dataset is downloaded by hand into `private/scicoqa/` and never
committed. Only the real file, `scicoqa-real.jsonl`, is read: its rows are
discrepancies people found and reported. The synthetic and pooled files are
not read, since their discrepancies are injected into code or pooled from
models' answers and carry no human finding.

## Rules

- Only the human fields of a row are read: its id, the paper's and the
  code's urls, plain and versioned, and the discrepancy's type and category.
  The fields a model wrote, its descriptions, its validity judgments and the
  files and sections it found relevant, are never read, so no case's
  expectation comes from a model.
- The paper is a paper a spec cites. An arXiv paper is compared by its
  identifier, its version and its abs or pdf form dropped; any other url is
  compared without its scheme. Either of the row's two paper urls may match.
- The type is one a spec can judge: `Difference` or `Code Omission`, the
  `KINDS` of `src/rtp/bench.py`. A `Paper Omission` is excluded: the paper
  does not state what the code computes, so no clause of a spec can realize
  it.
- The category is one of the method's computation: `Algorithm`, `Loss` or
  `Model`, its `COMPUTED`. A `Data`, `Evaluation` or `Training` discrepancy
  changes what is fed to the method, how it is scored or how it is run, not
  what it computes. A row with no type or no category is excluded, since its
  finding is not classified.
- Both are allow-lists of the values the real file holds that these rules
  admit, so a type or a category the file does not hold yet is excluded
  until a person reads it and adds it: `type <t> is not one a spec can
  judge`, `category <c> is not the method's computation`.
- The code is pinned at a full commit: the versioned code url is the code
  url, `/tree/` and 40 hexadecimal digits. A case judges one commit.
- Each row in the subset has a curated entry in
  `benchmark/import/scicoqa.json`: the spec, the entry point as
  `<module>:<function>`, the mode, format, ports and lowerings, and the
  expected outcome with its clause and assignments. The dataset names no
  entry point and no outcome a verdict could be compared with, so a person
  writes both, and the curated spec must cite the row's paper.
- Only an expectation of departure is taken. A curated outcome other than
  `structural` or `variant` exits 1, since the ground truth is that the code
  departs from the paper: `consistent` and `numerical` say it agrees, and
  `unsupported` says only that the tool could not judge it. A `variant` is
  kept, since a difference can be exactly a reading a spec records as a
  variant.
- The import never overwrites a case file whose text differs, and writes no
  file when any row is refused. It first reads the frozen cases as
  `rtp bench` does and exits 1 on any case or manifest problem, so an edited
  case is never pinned again by an import; when it writes a case it adds
  that case's pin to the manifest and changes no other. A line of the dataset that is not a row, with the human
  fields as strings or null and an id of its own, exits 1.

## Record

Run on the downloaded real file:

```powershell
uv run python benchmark/import/scicoqa.py private/scicoqa/scicoqa-real.jsonl
```

The file has 92 rows, SHA-256
`3513c313bd498bd91b050b8c0daca7c026e94febb61a180a1d7801acbb52eb2b`. The
subset is 0 of 92 rows: no row's paper is one `specs.json` cites, so every
row is excluded for its paper first, and no curated entry exists. The
printed lines, verbatim:

```text
3f098eb0 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
25ee1fd2 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
183bd763 excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
9a6bc557 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
63197a77 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
61926641 excluded: its paper is no paper of a spec in specs.json; no discrepancy type; no category; no curated entry point and expectation
7cd4b3d7 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
7c8468c8 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
e6dfa9fa excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
c9a26055 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
567e0837 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
ac9ca85f excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
80872023 excluded: its paper is no paper of a spec in specs.json; no discrepancy type; no category; no curated entry point and expectation
78911e70 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
0b8b9b43 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
cb60217c excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
a6c0db18 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
41c16fd1 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
96d7973b excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
1dd22bb4 excluded: its paper is no paper of a spec in specs.json; Data: not a change of the method's computation; no curated entry point and expectation
b55880a0 excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
cb60b416 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
cb3be166 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
a9deb3ea excluded: its paper is no paper of a spec in specs.json; Evaluation: not a change of the method's computation; no curated entry point and expectation
8e4dfba9 excluded: its paper is no paper of a spec in specs.json; Evaluation: not a change of the method's computation; no curated entry point and expectation
9069a833 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
a17a3073 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
55432721 excluded: its paper is no paper of a spec in specs.json; no discrepancy type; no category; no curated entry point and expectation
3c206242 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
47339aed excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
1ffbe3cb excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
c5dec3b3 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
b881aa62 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
644c25cf excluded: its paper is no paper of a spec in specs.json; Data: not a change of the method's computation; no curated entry point and expectation
881beca2 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
ec7b02db excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
fec5862c excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Data: not a change of the method's computation; no curated entry point and expectation
7e9f9955 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
810540d2 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
4b9f947a excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
dfccf929 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
073fb272 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
b1b5cc6e excluded: its paper is no paper of a spec in specs.json; Evaluation: not a change of the method's computation; no curated entry point and expectation
f234a0ee excluded: its paper is no paper of a spec in specs.json; Evaluation: not a change of the method's computation; no curated entry point and expectation
ef57fd41 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Evaluation: not a change of the method's computation; no curated entry point and expectation
4ddcad80 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
22fbb9d2 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Training: not a change of the method's computation; no curated entry point and expectation
8fbac23a excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
106ad0b9 excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
f2b47a1a excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
34ddeb91 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Data: not a change of the method's computation; no curated entry point and expectation
a950db48 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
d586de2b excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
ecdd2970 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
530cb4ff excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
fbdbe39a excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Data: not a change of the method's computation; no curated entry point and expectation
f3debb36 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
7a9a3f93 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
3bdc7c6f excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
f9a805be excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
a1e977d5 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
5a92be86 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Training: not a change of the method's computation; no curated entry point and expectation
aa357802 excluded: its paper is no paper of a spec in specs.json; Data: not a change of the method's computation; no curated entry point and expectation
866db454 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
66841ab0 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
36c92030 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
90c14330 excluded: its paper is no paper of a spec in specs.json; Data: not a change of the method's computation; no curated entry point and expectation
03255952 excluded: its paper is no paper of a spec in specs.json; Data: not a change of the method's computation; no curated entry point and expectation
84acd23b excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
b019c5d8 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Training: not a change of the method's computation; no curated entry point and expectation
b2baef99 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
29a1eeb5 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
3c7fd06f excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
77ce66a1 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
ecc908bc excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
5a1bb334 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Evaluation: not a change of the method's computation; no curated entry point and expectation
6a50c278 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Evaluation: not a change of the method's computation; no curated entry point and expectation
5cfb9a3a excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Evaluation: not a change of the method's computation; no curated entry point and expectation
780371f1 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
51a0c305 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
d1c77c19 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
ffb14e4c excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
743a1998 excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
120335b4 excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
09062f79 excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
03a374de excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Data: not a change of the method's computation; no curated entry point and expectation
e85ad122 excluded: its paper is no paper of a spec in specs.json; Data: not a change of the method's computation; no curated entry point and expectation
71f50403 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Evaluation: not a change of the method's computation; no curated entry point and expectation
417ffbee excluded: its paper is no paper of a spec in specs.json; no curated entry point and expectation
02922e82 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; no curated entry point and expectation
2c296ba3 excluded: its paper is no paper of a spec in specs.json; Paper Omission: the paper does not state what the code computes, so no clause can; Training: not a change of the method's computation; no curated entry point and expectation
6b3125af excluded: its paper is no paper of a spec in specs.json; Training: not a change of the method's computation; no curated entry point and expectation
subset 0 of 92 rows, scicoqa-real.jsonl sha256 3513c313bd498bd91b050b8c0daca7c026e94febb61a180a1d7801acbb52eb2b
```

## Consequences

- The benchmark holds no case from the dataset until a family whose paper
  the dataset covers is specified, or a spec cites such a paper, and a
  person curates the row's entry point and expectation. Running the import
  again then measures the new subset.
- A dataset case only ever runs fresh. Its target is a repository at a
  commit, and the `export` check refuses to commit a record of a repository
  target, since it does not make one again; so `rtp bench` finds no committed
  record of it and clones, captures or runs it in the sandbox and judges it
  through `rtp_conform` and `rtp_vectors`, which needs Lean. Where Lean is
  not built that step fails, and the case does not match.
- This record excerpts the dataset, as a case derived from it would, so the
  dataset's CC-BY-4.0 notice is in `THIRD_PARTY_NOTICES.md` under `## Data`.
  A test fails when a committed file other than the notices names the
  dataset, is a `benchmark/cases/scicoqa-*.json` or holds a case from it,
  and that section lacks the dataset's url, its licence's name or url, this
  record's path or the case files' pattern.
- A curated expectation is a person's reading of the row's finding, not the
  model's, and a frozen case records it under the manifest like every other
  case.
