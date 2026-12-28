#!/usr/bin/env python3
"""Search the Lean sources for constructions that this repository does not use.

The script searches the code, without the comments, for

* placeholders and unchecked declarations: `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `debug.skipKernelTC`, ...;
* changed resource limits: `maxHeartbeats`, `maxRecDepth`;
* new notation, macros, coercions and commands that run code, which could change
  the meaning of the text of a statement;
* attributes other than those in the list `ATTRIBUTES`, options other than those
  of the linters, and string literals.

This is a search for words, which helps against accidents.  What the theorems say
and that they are proved is checked with Lean: see `scripts/axioms.lean`,
`scripts/check_all.sh` (second pass of the kernel) and
`scripts/check_statements.py` (the statements after elaboration).

    python3 scripts/check_sources.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIBRARIES = ["RWRETrees", "StatementCheck"]
ATTRIBUTES = {"elab_as_elim", "expose", "ext", "reducible", "refl", "simp", "to_additive", "trans"}


def word(*names: str) -> str:
    """The names as separate words, also inside of a line."""
    return r"(?<![\w.'«])(?:" + "|".join(names) + r")(?![\w'»])"


FORBIDDEN = {
    "a placeholder or an unchecked declaration":
        word("sorry", "admit", "sorryAx", "axiom", "native_decide", "unsafe", "implemented_by",
             "extern", "csimp", "opaque", "ofReduceBool", "ofReduceNat", "trustCompiler")
        + r"|skipKernelTC",
    "a changed resource limit": r"\b(?:maxHeartbeats|maxRecDepth|maxSize)\b",
    "an option that is not a linter option": r"\bset_option\b(?!\s+linter\.)",
    "new syntax or a command that runs code":
        word("notation3?", "infix[lr]?", "prefix", "postfix", "macro", "macro_rules", "syntax",
             "elab", "elab_rules", "term_elab", "command_elab", "declare_syntax_cat",
             "binder_predicate", "unif_hint", "simproc", "initialize", "builtin_initialize",
             "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab", "export")
        + r"|\battribute\b(?!\s*\[simp\])|\bscoped\s*\[|(?<![\w'.])#[a-z]\w*",
    "a coercion": r"\bCoe(?:Fun|Sort|T|TC|Out|Head|Tail|HTCT|HTC|OTC|Dep)?\b",
    "a string literal": r'"',
}


def without_comments(text: str) -> str:
    """Replace the comments by spaces. Block comments can be nested."""
    out: list[str] = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise SystemExit("source guard: an unfinished comment")
    return "".join(out)


def problems_in(code: str) -> list[tuple[int, str]]:
    """The forbidden constructions with their line numbers."""
    lines = code.split("\n")
    problems = []
    for number, line in enumerate(lines, 1):
        for what, pattern in FORBIDDEN.items():
            if re.search(pattern, line):
                problems.append((number, f"{what}: {line.strip()}"))
    for match in re.finditer(r"@\[([^\]]*)\]", code):
        for attribute in match.group(1).split(","):
            if attribute.strip() not in ATTRIBUTES:
                number = code.count("\n", 0, match.start()) + 1
                problems.append((number, f"the attribute {attribute.strip()}"))
    return sorted(problems)


def main() -> int:
    files = sorted(path for name in LIBRARIES
                   for path in [ROOT / f"{name}.lean", *(ROOT / name).rglob("*.lean")])
    problems = [f"{path.relative_to(ROOT)}:{number}: {problem}" for path in files
                for number, problem in
                problems_in(without_comments(path.read_text(encoding="utf-8")))]
    if problems:
        print("SOURCE GUARD FAILED", file=sys.stderr)
        for problem in problems:
            print("  " + problem, file=sys.stderr)
        return 1
    print(f"SOURCE GUARD OK ({len(files)} files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
