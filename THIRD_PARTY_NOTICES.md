# Third-party notices

Tools, dependencies and data this repository runs or downloads, with their
licenses. Adapted material carries its notice here as well.

## Toolchains

- Lean 4 and Lake, Apache-2.0; elan, which CI installs them with, MIT or Apache-2.0.
- Python, PSF-2.0; uv, Apache-2.0 or MIT.

## Lean dependencies

- axiom-audit, Apache-2.0.
- TorchLean, MIT, Copyright (c) 2026 TorchLean.
- FloatLib, MIT, Copyright (c) 2026 FloatLib.
- Required by those two, at the revisions `lean/lake-manifest.json` locks: Mathlib,
  Batteries, Aesop, Qq, ProofWidgets, importGraph, LeanSearchClient, plausible,
  doc-gen4 and BibtexQuery, Apache-2.0; UnicodeBasic, Apache-2.0, whose C tables and
  data files are under the Unicode license, Copyright © 1991-2023 Unicode, Inc.; Cli,
  MIT, Copyright (c) 2021 mhuisi; MD4Lean, MIT, Copyright (c) 2024 Jz Pan, which
  bundles MD4C, MIT, Copyright © 2016-2024 Martin Mitáš; leansqlite, Apache-2.0, which
  bundles the SQLite 3.51.1 source, public domain. On Linux the executables link
  leansqlite's C code, SQLite included; UnicodeBasic's C code is linked into every
  executable only on Windows, where this package does not build.

On Linux `rtp_vectors` and `rtp_conform` link TorchLean's native objects,
since they link the tensor library rather than importing it, `rtp_conform`
for the graph adapter it prints: the packed host tensor primitives,
the stubs that stand in for an unlinked GPU library, and the allocator its
own build steps build at the revision `lean/lake-manifest.json` locks,
which uses mimalloc, MIT, Copyright (c) 2018-2026 Microsoft Research, Daan
Leijen, as the Lean toolchain ships it.

Each Lean dependency added later is listed here with its license and
copyright notice as its source states them.

## Python dependencies

- pydantic and pydantic-core, MIT; the packages they need: annotated-types and
  typing-inspection, MIT; typing-extensions, PSF-2.0.
- ruff, MIT. mypy, MIT. pytest, MIT. pytest-cov, MIT. coverage, Apache-2.0.
- cosmic-ray, MIT. typos, MIT or Apache-2.0. hypothesis, MPL-2.0. jsonschema and
  its type stubs, MIT and Apache-2.0. zizmor, MIT. pip-audit, Apache-2.0.
  shellcheck-py, MIT, which ships ShellCheck, GPL-3.0.
- In the non-default `capture` group: torch, from PyTorch's CPU index, whose
  package states Apache-2.0 AND Apache-2.0 WITH LLVM-exception AND BSD-2-Clause AND
  BSD-3-Clause AND BSL-1.0 AND MIT; the packages it needs: sympy and mpmath, BSD;
  networkx, jinja2, markupsafe and fsspec, BSD-3-Clause; setuptools and filelock,
  MIT; typing-extensions, PSF-2.0.

## Tools the language-server configuration runs

- lean-lsp-mcp, MIT, run through uvx at the version `.mcp.json` pins.

## Tools the check command downloads

- actionlint, MIT. gitleaks, MIT.

## Data

- SciCoQA, the discrepancy dataset `UKPLab/scicoqa`,
  https://huggingface.co/datasets/UKPLab/scicoqa, curated by Tim Baumgärtner and
  Iryna Gurevych, Ubiquitous Knowledge Processing Lab, Technical University of
  Darmstadt, licensed CC-BY-4.0, the Creative Commons Attribution 4.0
  International license, https://creativecommons.org/licenses/by/4.0/. The
  licensor offers the dataset as-is and as-available and makes no
  representations or warranties of any kind concerning it, express, implied,
  statutory or other. This repository excerpts the dataset, modified:
  `docs/adr/0008-benchmark-subset.md` lists the id of every row of its real
  split, with the row's discrepancy type and category restated as the reasons
  it is excluded, and each `benchmark/cases/scicoqa-*.json` turns one row's id
  and human finding into a benchmark case. The dataset itself is downloaded by
  hand and not committed.

## Adapted code

- `benchmark/targets/dpo/upstream.txt`, loaded by `benchmark/targets/dpo/upstream.py`:
  lines 45-87 of `trainers.py` of
  https://github.com/eric-mitchell/direct-preference-optimization at commit
  f8b8c0f49dc92a430bae41585f9d467d3618fe2f, licensed Apache-2.0,
  https://www.apache.org/licenses/LICENSE-2.0. Modified: the lines are extracted
  unchanged, imports are added, and the function is wrapped as `dpo_loss`.
- `benchmark/targets/ppo-clip/upstream.txt`, loaded by
  `benchmark/targets/ppo-clip/upstream.py`: lines 259-282 of `cleanrl/ppo.py` of
  https://github.com/vwxyzjn/cleanrl at commit
  fe8d8a03c41a7ef5b523e2e354bd01c363e786bb, licensed MIT, Copyright (c) 2019 CleanRL
  developers; the notice is carried in the file. Modified: the lines are extracted
  unchanged, imports are added, and they are wrapped as `ppo_loss`, whose return
  negates the loss of `ppo.py:285` at `vf_coef = 0.5`, without the entropy term.
- `benchmark/targets/kl-estimators/upstream.txt`, loaded by
  `benchmark/targets/kl-estimators/upstream.py`: lines 2222-2257 of
  `verl/trainer/ppo/core_algos.py` of https://github.com/volcengine/verl at commit
  acaee214fc1a9af4802718effb02e6995a30dfab, licensed Apache-2.0,
  https://www.apache.org/licenses/LICENSE-2.0, Copyright 2024 Bytedance Ltd. and/or its
  affiliates, Copyright 2022 The HuggingFace Team; the notice is carried in the file.
  Modified: the lines are extracted unchanged, an import is added, and the function is
  wrapped as `k1`, `k2` and `k3`.
