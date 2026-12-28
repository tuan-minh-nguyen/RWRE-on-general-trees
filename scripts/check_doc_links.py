#!/usr/bin/env python3
"""Every link from README.md and docs/ into the repository must resolve.

The documents point at Lean modules, at scripts and at lines of the manuscript.
This script fails if

* a linked file does not exist;
* a link to a line of `paper/main.tex` does not lead to the beginning of a
  section, an assumption, a definition, a result or a proof, or of a passage that
  is recorded in `docs/statements.json`, since the line numbers change when the
  manuscript is edited.

Links to other web sites are not checked.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LINK = re.compile(r"\]\(([^)\s]+)\)")
ANCHOR = re.compile(
    r"^\s*\\begin\{(theorem|lemma|proposition|corollary|assumption|definition|proof)\}"
    r"|^\s*\\(sub)?section\b")


def anchors() -> set[int]:
    """The lines of the manuscript that may be linked."""
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8").split("\n")
    end = next(i for i, line in enumerate(tex, 1) if line.startswith(r"\end{document}"))
    lines = {i for i, line in enumerate(tex, 1) if i < end and ANCHOR.search(line)}
    record = json.loads((ROOT / "docs" / "statements.json").read_text(encoding="utf-8"))
    return lines | {item["paper"]["first_line"] for item in record["statements"]}


def main() -> int:
    allowed = anchors()
    broken: list[str] = []
    checked = 0
    for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
        name = path.relative_to(ROOT)
        for target in LINK.findall(path.read_text(encoding="utf-8")):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            checked += 1
            file, _, fragment = target.partition("#")
            linked = (path.parent / file).resolve()
            if not linked.exists():
                broken.append(f"{name}: {target}: no such file")
            elif linked.name == "main.tex" and fragment:
                line = int(fragment.removeprefix("L")) if re.fullmatch(r"L\d+", fragment) else 0
                if line not in allowed:
                    broken.append(f"{name}: {target}: this line of the manuscript is not the "
                                  "beginning of a statement or a proof")
    if broken:
        print("DOC LINK GUARD FAILED", file=sys.stderr)
        for item in sorted(set(broken)):
            print(f"  {item}", file=sys.stderr)
        return 1
    print(f"DOC LINK GUARD OK ({checked} repository links)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
