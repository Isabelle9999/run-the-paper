"""The import of the executable subset of the discrepancy dataset `UKPLab/scicoqa`.

The dataset is downloaded by hand into `private/scicoqa/` and never committed; the curated entry
point and expectation per discrepancy id are `benchmark/import/scicoqa.json`. Prints one line per
row, excluded with its reasons or included as its case file, then the subset's size and the
dataset's digest.

usage: uv run python benchmark/import/scicoqa.py [<dataset.jsonl>]
"""

import sys
from pathlib import Path

from rtp import bench

ROOT = Path(__file__).resolve().parents[2]
USAGE = "usage: uv run python benchmark/import/scicoqa.py [<dataset.jsonl>]\n"


def main(argv: list[str]) -> int:
    if len(argv) > 1:
        sys.stdout.write(USAGE)
        return 2
    path = Path(argv[0]) if argv else ROOT / "private/scicoqa/scicoqa-real.jsonl"
    code, lines = bench.scicoqa(ROOT, path)
    sys.stdout.write("".join(f"{x}\n" for x in lines))
    return code


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
