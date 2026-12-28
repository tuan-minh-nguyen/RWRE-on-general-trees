#!/usr/bin/env python3
"""Check that the statements that were compared have not changed.

`docs/statements.json` is a record of the texts to which the comparison in
`docs/STATEMENT.md` applies.  It contains

* for every definition, assumption, lemma, proposition and theorem of the paper that
  was compared with Lean, its LaTeX text in `paper/main.tex` and the line numbers;
* the text of the corresponding definitions and restatements in `StatementCheck/`, and
  the imports, the opened namespaces and the variables of these files;
* for every definition and every restatement the SHA-256 digest of the expression that
  Lean computes from the text (printed by `scripts/print_statements.lean`), and the
  versions of Lean and Mathlib.

The script fails if one of these is different now, because the comparison then no
longer applies, and if a definition in `StatementCheck/Definitions.lean` or a
restatement does not belong to a passage of the paper.  It also checks that the Lean
code quoted in `docs/STATEMENT.md` consists of complete statements and definitions of
this repository.  It does not compare the mathematics.  Build `StatementCheck` first.

    python3 scripts/check_statements.py             # compare with the current files
    python3 scripts/check_statements.py --record    # after a new comparison
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
RECORD = ROOT / "docs" / "statements.json"
DOCUMENT = ROOT / "docs" / "STATEMENT.md"
DEFINITIONS = "StatementCheck/Definitions.lean"
THEOREMS = "StatementCheck/Theorems.lean"
LEMMAS = "StatementCheck/Lemmas.lean"
EXAMPLES = "StatementCheck/Examples.lean"
FILES = (DEFINITIONS, THEOREMS, LEMMAS, EXAMPLES)

# The definitions and the other passages of the text: name, the first line, the last line (the
# first match at or after the first line), and the definitions and theorems in StatementCheck/.
PASSAGES: list[tuple[str, str, str, list[str]]] = [
    ("The tree, the parent and the distance to the root",
     r"^Let \$\\Tcal=\(V,E\)\$ be an infinite locally finite", r"^Let \$\\Ncal_v\$",
     ["IsParent", "parent", "edge", "edgeDist"]),
    ("Environments and random environments",
     r"^For \$n\\in\\N\$, let \$\\Delta_n=", r"^A random environment is specified",
     ["IsEnvironment", "IsRandomEnvironment"]),
    ("The quenched law and the annealed law",
     r"^For each fixed environment \$\\omega\$ and fixed vertex", r"\\textbf\{annealed law\}",
     ["IsQuenchedLaw", "quenchedLaw", "exists_annealedLaw"]),
    ("Cutsets", r"^In order to characterise the growth of trees", r"cutset",
     ["IsRay", "Separates", "IsCutset", "cutsetInf"]),
    ("The branching-ruin number (1)", r"^A parameter we will use is a quantity",
     r"^Where the infimum is taken over all cutsets", ["branchingRuinNumber"]),
    ("The branching number (2)", r"^The branching-ruin number can be viewed", r"\\end\{equation\}",
     ["branchingNumber", "binaryTree_example"]),
    ("The polynomial growth exponent (3)", r"^Let \$M_n\$ be the number of vertices",
     r"\\end\{equation\}", ["levelCard", "growthExponent", "growthExponent_eq_sub_one"]),
    ("The abscissa of convergence", r"^Note that \$\\text\{br\}_r\(\\Tcal\)\\le",
     r"\\mathcal\{M\}\(s\)", ["abscissa_of_convergence"]),
    ("The boundary and its dimensions", r"^Let \$\\partial \\Tcal\$ stand for the boundary of",
     r"^We notice that \$\{\\rm br\}_r\(\\Tcal\)\$ and", []),
    ("Recurrence and transience", r"^We say that the process \$\\X\$ is \\textit\{a\.s\. recurrent\}",
     r"^\$\\omega\$\. The concept of strong transience",
     ["IsRecurrent", "IsTransient", "returnTime", "IsPositiveRecurrent", "IsNullRecurrent",
      "IsStronglyTransient", "IsWeaklyTransient"]),
    ("The random variables A_e (4)", r"^For each edge \$e=\\\{v\^\{-1\}, v\\\}\\in E,\$ let",
     r"\\end\{align\}", ["ratio"]),
    ("The independence on a ray", r"^Notice that on any infinite ray", r"are independent",
     ["independent_on_ray"]),
    ("The exponents of the moments", r"^For each \$x\\in\\mathbb R\$, we set",
     r"\\overline\{q\} := \\sup",
     ["logMoment", "upperPhi", "lowerPhi", "upperQ", "lowerQ"]),
    ("The remark after Corollary 1.2", r"^Under \\eqref\{assump\.1\}, the cumulant generating function",
     r"\\varphi\(x\)<\\infty\$", ["log_moment_tendsto_zero"]),
    ("The random variables B_e and the tree without leaves",
     r"^To study further phase transitions", r"^In \$\\Tcal_\\infty\$, for each \$k\\ge1\$",
     ["logRatio", "remaining", "coreVertices", "coreDepth", "coreChildCard", "minChildCard",
      "maxChildCard"]),
    ("The example after Theorem 1.4", r"^We stress that the phase transition between recurrence",
     r"^which satisfies Assumption", ["example_after_theorem_1_4", "exists_example_after_theorem_1_4"]),
    ("The edge-reinforced random walk (8)", r"^Let \$\(\\delta\(v\)\)_\{v\\in V\}\$ be a collection",
     r"^where \$\\mathcal\{G\}_n=", ["traversals", "IsEdgeReinforcedWalk",
                                      "exists_isEdgeReinforcedWalk"]),
    ("The vertex-reinforced jump process",
     r"^Let \$\(\\ell_v\)_\{v\\in V\}\$ be a collection of positive real numbers",
     r"^We assume that \$\\br\(\\Tcal\)<\\infty\$",
     ["localTime", "jumpTime", "IsJumpProcess", "IsVertexReinforcedJumpProcess",
      "exists_isVertexReinforcedJumpProcess", "vertexReinforcedJumpProcess_transition_law"]),
    ("The paths from the root and the order of the edges",
     r"^For each edge \$e=\\\{v\^\{-1\},v\\\}\\in E\$, we denote by either", r"\\Pcal_e",
     ["IsAncestor"]),
    ("The conductances (9)", r"^For each unoriented edge \$e\\in E\$", r"given by \\eqref\{def\.A\}",
     ["conductance", "conductanceEnv"]),
    ("The strength of a flow and the Lyapunov function (10)",
     r"^ For an undirected edge \$e=\\\{v\^\{-1\},v\\\}\\in E\$, we write", r"\\end\{equation\}",
     ["flowAt", "strength", "lyapunov"]),
    ("The metric on the boundary and the Hausdorff dimension",
     r"^Recall that the boundary \$\\partial\\Tcal\$ is the set",
     r"^\$\$\\dim_\{\\mathcal H\}\(\\partial\\Tcal\)=\{\\rm br\}_r",
     ["IsBoundaryDist", "hausdorff_dimension"]),
    ("The upper Minkowski dimension", r"^The upper \\textit\{Minkowski dimension\}",
     r"^where \$\$N_\{\\eps\}", ["coveringNumber", "upperMinkowskiDimension"]),
    ("Hitting probabilities and the Doob transform (18)",
     r"^Let \$W\$ be a subset of \$V\$ and let \$\\tau_W", r"^The corresponding probability measure",
     ["hitProb", "hitProb_eq_sum", "doobTransform"]),
    ("Percolations and clusters", r"^For each edge \$e\\in E\$, we assign a Bernoulli",
     r"^For \$x,y\\in V\$, we write \$x\\le y\$", ["cluster", "IsMeet"]),
    ("Adapted conductances", r"^For each \$e=\\\{u\^\{-1\},u\\\}\\in E\$, let \$\$\\widehat",
     r"adapted conductances", ["adaptedConductance"]),
    ("The sums (21) and (22)", r"^Let \$\(Y_j\)_\{j\\ge1\}\$ be independent real-valued",
     r"^Let \$D\[0,1\]\$ be the space", ["psi", "partialSum", "rescaledSum"]),
    ("The function I (25)", r"^For \$y\\in\\R\$, let$", r"\\end\{equation\}", ["rateFunction"]),
    ("The tree with the vertices at the levels of a geometric sequence",
     r"^Let \$n_0\\ge 2\$ be a fixed integer", r"^which is the distance from \$\\sigma\$ to the root",
     ["PowerVertex", "powerGraph"]),
    ("The hypotheses and the uniform random variables of Lemma 4.6",
     r"^Assume that \$\\br_r\(\\Tcal\)>\\underline q\$ and", r"^Let \$\(U_u\)_\{u\\in V", []),
    ("The time change of the vertex-reinforced jump process",
     r"^Let \$\$D\(t\)=\\sum_\{v\\in V\}", r"^Define \$\$\\widetilde\{Z\}_t",
     ["clock", "clock_eq_integral", "BeforeExplosion"]),
    ("The inverse Gaussian distribution", r"^We say a random variable \$\\xi\$ is inverse Gaussian",
     r"f_\{\\xi\}\(x\)", ["inverseGaussianLaw"]),
    ("The abscissa of convergence of a Dirichlet series", r"^For each  \$s\\in \\mathbb C\$ and a sequence",
     r"^the abscissa of convergence", []),
]

# The assumption, Definitions 1 and 2, and the results: name, the kind of the environment, a text
# in it, and the definitions and theorems in StatementCheck/.
RESULTS: list[tuple[str, str, str, list[str]]] = [
    ("Theorem 1.1", "theorem", r"\label{thm:main}", ["theorem_1_1"]),
    ("Corollary 1.2", "corollary", r"\label{cor:main}", ["corollary_1_2", "simpleRandomWalk_example"]),
    ("Assumption 1.3", "assumption", r"\label{assum}",
     ["MeanCondition", "MomentCondition", "VarianceCondition", "CoreVarianceCondition"]),
    ("Theorem 1.4", "theorem", r"\label{thm.1}",
     ["GrowthCondition", "DepthCondition", "theorem_1_4_a", "theorem_1_4_b", "halfLine_example"]),
    ("Theorem 1.5", "theorem", r"\label{thm.ERRW}",
     ["theorem_1_5", "exists_reinforcement_parameters"]),
    ("Theorem 1.6", "theorem", r"\label{thm.VJRP}", ["theorem_1_6", "exists_initial_values"]),
    ("Proposition 2.1", "proposition", r"\label{rwc}", ["proposition_2_1"]),
    ("Definition 1", "definition", r"\label{def:1}", ["IsFlow"]),
    ("Proposition 2.2", "proposition", r"\label{lem.Lyapunov}", ["proposition_2_2"]),
    ("Proposition 2.3", "proposition", r"\label{energy.bound}", ["proposition_2_3"]),
    ("Proposition 2.4", "proposition", r"\label{ener.mtd}", ["proposition_2_4"]),
    ("Proposition 2.5", "proposition", r"\label{brr.def2}", ["proposition_2_5"]),
    ("Proposition 2.6", "proposition", r"\label{h.trans}", ["proposition_2_6"]),
    ("Proposition 2.7", "proposition", r"\label{strong.trans}", ["proposition_2_7"]),
    ("Definition 2", "definition", r"is called quasi-independent if",
     ["IsQuasiIndependent", "isQuasiIndependent_iff_cond"]),
    ("Lemma 3.1", "lemma", r"\label{lem:qp}",
     ["lemma_3_1", "isTransient_conductanceEnv_iff", "lemma_3_1_of_isTransient"]),
    ("Proposition 3.2", "proposition", r"\label{quasi.subtree}", ["proposition_3_2"]),
    ("Proposition 4.1", "proposition", r"\label{thm:Wn}", ["proposition_4_1"]),
    ("Proposition 4.2", "proposition", r"\label{thm:Wn.lower}", ["proposition_4_2"]),
    ("Theorem 4.3", "theorem", r"\label{thm:path.laplace}", ["theorem_4_3"]),
    ("Proposition 4.4", "proposition", r"\label{kappa.lem}", ["proposition_4_4"]),
    ("Lemma 4.5", "lemma", r"\label{eq:branch}", ["lemma_4_5"]),
    ("Lemma 4.6", "lemma", r"\label{lem:block.lower}", ["lemma_4_6"]),
    ("Proposition 5.1", "proposition", r"\label{lem.conduct}", ["proposition_5_1"]),
    ("Lemma 5.2", "lemma", r"\label{hitting.lem}", ["lemma_5_2"]),
    ("Lemma 6.1", "lemma", r"\label{ERRW.lem}",
     ["dirichletLaw", "lemma_6_1", "exists_dirichletEnvironment"]),
    ("Lemma 7.1", "lemma", r"\label{VRJP.nonexplosion}", ["lemma_7_1"]),
    ("Lemma 7.2", "lemma", r"\label{lem.IG}",
     ["mixtureRate", "IsMixture", "lemma_7_2", "exists_isMixture"]),
    ("Lemma A.1", "lemma", r"\label{abscissa}", ["lemma_A_1"]),
    ("Proposition B.1", "proposition", r"\label{Mink.dim}", ["proposition_B_1"]),
    ("Lemma B.2", "lemma", r"\label{br.ineq}", ["lemma_B_2"]),
    ("Lemma C.1", "lemma", r"\label{zetasum}", ["lemma_C_1"]),
]

# Theorems in the files with the restatements that are steps of their proofs.
AUXILIARY = {"coe_toReal_of_grp_lt_top", "coe_threshold", "errwParam_eq", "summable_exampleVariance",
             "frequently_le_mul_exampleVariance"}

DECLARATION = re.compile(r"^(?:noncomputable )?(?P<kind>def|abbrev|structure|theorem) (?P<name>\w+)")


def tex_lines() -> list[str]:
    """The lines of the manuscript up to the end of the document."""
    lines = TEX.read_text(encoding="utf-8").split("\n")
    return lines[:next(i for i, line in enumerate(lines) if line.startswith(r"\end{document}"))]


def passage(lines: list[str], start: int, end: int) -> dict:
    return {"file": "paper/main.tex", "first_line": start + 1, "last_line": end + 1,
            "text": "\n".join(lines[start:end + 1])}


def extract_passage(lines: list[str], first: str, last: str, name: str) -> dict:
    """The lines from the only match of `first` to the next match of `last`."""
    starts = [i for i, line in enumerate(lines) if re.search(first, line)]
    if len(starts) != 1:
        raise SystemExit(f"statement-check: {name}: {len(starts)} places in paper/main.tex "
                         "look like this passage, expected exactly one")
    end = next((i for i in range(starts[0], len(lines)) if re.search(last, lines[i])), None)
    if end is None:
        raise SystemExit(f"statement-check: {name}: the end of the passage was not found")
    return passage(lines, starts[0], end)


def extract_result(lines: list[str], kind: str, text: str, name: str) -> dict:
    """The environment that contains the text."""
    places = [i for i, line in enumerate(lines) if text in line]
    if len(places) != 1:
        raise SystemExit(f"statement-check: {name}: the text {text} occurs {len(places)} times")
    start = next(i for i in range(places[0], -1, -1) if f"\\begin{{{kind}}}" in lines[i])
    end = next(i for i in range(places[0], len(lines)) if f"\\end{{{kind}}}" in lines[i])
    return passage(lines, start, end)


def without_comments(text: str) -> str:
    """Replace the comments by spaces. Block comments can be nested."""
    out: list[str] = []
    depth = 0
    for match in re.finditer(r"/-|-/|--[^\n]*|\n|.", text):
        token = match.group(0)
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        elif not depth and not token.startswith("--"):
            out.append(token)
            continue
        out.append("\n" if token == "\n" else " " * len(token))
    return "".join(out)


def declarations(path: str) -> dict[str, dict]:
    """The definitions of a file with their text, and the theorems with their statements.

    A statement ends at the `:=` before its proof, the first one outside of all brackets. A
    definition ends before the next empty line.
    """
    text = (ROOT / path).read_text(encoding="utf-8")
    code = without_comments(text)
    found: dict[str, dict] = {}
    for match in re.finditer(DECLARATION.pattern, code, re.M):
        start = match.start()
        if match.group("kind") == "theorem":
            depth, end = 0, None
            for token in re.finditer(r"[(\[{⟨⟦]|[)\]}⟩⟧]|:=", code[start:]):
                if token.group(0) == ":=":
                    if depth == 0:
                        end = start + token.end()
                        break
                else:
                    depth += 1 if token.group(0) in "([{⟨⟦" else -1
        else:
            blank = code.find("\n\n", start)
            end = len(code) if blank < 0 else blank
        found[match.group("name")] = {"file": path, "name": match.group("name"),
                                      "kind": match.group("kind"), "text": text[start:end].rstrip()}
    return found


def context(path: str) -> str:
    """The commands of a file that determine the meaning of the names and of the notation."""
    lines = without_comments((ROOT / path).read_text(encoding="utf-8")).split("\n")
    command = re.compile(r"(?:public |meta |all |noncomputable |@\[expose\] )*(?:import|open|variable|"
                         r"universe|namespace|section|end|include|omit|set_option|local|scoped)\b")
    out = []
    for i, line in enumerate(lines):
        if command.match(line):
            end = next((j for j in range(i + 1, len(lines)) if not lines[j].startswith(" ")),
                       len(lines))
            out += [part.rstrip() for part in lines[i:end] if part.strip()]
    return "\n".join(out)


def versions() -> dict[str, str]:
    """The versions of Lean and of the libraries."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    return {"lean": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
            **{package["name"]: package["rev"] for package in manifest["packages"]}}


def elaborated() -> dict[str, str]:
    """The digests of the statements and definitions after elaboration by Lean."""
    run = subprocess.run(["lake", "env", "lean", "scripts/print_statements.lean"], cwd=ROOT,
                         capture_output=True, text=True, encoding="utf-8", check=False)
    if run.returncode != 0:
        raise SystemExit("statement-check: scripts/print_statements.lean failed:\n"
                         + run.stdout[-2000:] + run.stderr[-2000:])
    digests = {}
    for line in run.stdout.splitlines():
        if line.startswith(("statement StatementCheck.", "definition StatementCheck.")):
            _, name, code = line.split(" ", 2)
            digests[name.removeprefix("StatementCheck.")] = \
                hashlib.sha256(code.encode("utf-8")).hexdigest()
    return digests


def current() -> list[dict]:
    lines = tex_lines()
    items = [(name, extract_passage(lines, first, last, name), lean)
             for name, first, last, lean in PASSAGES]
    items += [(name, extract_result(lines, kind, text, name), lean)
              for name, kind, text, lean in RESULTS]
    known = {name: entry for path in FILES for name, entry in declarations(path).items()}
    listed = [name for _, _, lean in items for name in lean]
    if len(listed) != len(set(listed)):
        raise SystemExit("statement-check: a Lean declaration belongs to two passages")
    missing = sorted(set(known) - set(listed) - AUXILIARY)
    if missing:
        raise SystemExit("statement-check: these declarations do not belong to a passage of the "
                         f"paper: {', '.join(missing)}")
    unknown = sorted((set(listed) | AUXILIARY) - set(known))
    if unknown:
        raise SystemExit(f"statement-check: there are no such declarations: {', '.join(unknown)}")
    digests = elaborated()
    result = []
    for name, paper, lean in items:
        entries = []
        for declaration in lean:
            if declaration not in digests:
                raise SystemExit(f"statement-check: Lean does not know {declaration}")
            entries.append({**known[declaration], "elaborated": digests[declaration]})
        result.append({"name": name, "paper": paper, "lean": entries})
    return sorted(result, key=lambda item: item["paper"]["first_line"])


def quoted_declarations() -> tuple[int, list[str]]:
    """Compare the Lean code in the document with the sources."""
    library = "\n\n".join(path.read_text(encoding="utf-8")
                          for name in ("RWRETrees", "StatementCheck")
                          for path in sorted((ROOT / name).rglob("*.lean")))
    library = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", library, flags=re.M)
    blocks = re.findall(r"^```lean\n(.*?)^```", DOCUMENT.read_text(encoding="utf-8"), re.S | re.M)
    quoted = [code for block in blocks for code in block.strip().split("\n\n")]
    changed = [code.split("\n")[0] for code in quoted
               if not any("\n" + code + end in library for end in (" := by\n", " :=\n", "\n\n"))]
    return len(quoted), [f"docs/STATEMENT.md quotes Lean code that is not a complete statement or "
                         f"definition: {line}" for line in changed]


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", action="store_true",
                        help="store the current texts; only after a new comparison")
    args = parser.parse_args()
    items = current()
    contexts = {path: context(path) for path in FILES}
    if args.record:
        RECORD.write_text(json.dumps({"versions": versions(), "context": contexts,
                                      "statements": items}, indent=2, ensure_ascii=False) + "\n",
                          encoding="utf-8")
        print(f"recorded {len(items)} passages in {RECORD.relative_to(ROOT)}")
        return 0

    record = json.loads(RECORD.read_text(encoding="utf-8"))
    recorded = record["statements"]
    failures = []
    if record["versions"] != versions():
        failures.append("the version of Lean or of a library has changed since the comparison")
    for path, text in contexts.items():
        if record["context"].get(path) != text:
            failures.append(f"{path}: the imports, the opened namespaces or the variables have "
                            "changed since the comparison")
    if [item["name"] for item in recorded] != [item["name"] for item in items]:
        failures.append("the list of passages is different from the recorded one")
    for old, new in zip(recorded, items):
        name = new["name"]
        if old["paper"]["text"] != new["paper"]["text"]:
            failures.append(f"{name}: the text in paper/main.tex has changed since the comparison")
        elif old["paper"] != new["paper"]:
            failures.append(f"{name}: the text is unchanged but has moved to lines "
                            f"{new['paper']['first_line']}-{new['paper']['last_line']}; update the "
                            "links and run this script with --record")
        if [lean["name"] for lean in old["lean"]] != [lean["name"] for lean in new["lean"]]:
            failures.append(f"{name}: a Lean definition or restatement was added or removed")
            continue
        for old_lean, new_lean in zip(old["lean"], new["lean"]):
            if old_lean["elaborated"] != new_lean["elaborated"]:
                failures.append(f"{name}: the meaning of the Lean declaration {new_lean['name']} "
                                "has changed since the comparison")
            elif old_lean["text"] != new_lean["text"]:
                failures.append(f"{name}: the text of the Lean declaration {new_lean['name']} has "
                                "changed since the comparison")
    quoted, changed = quoted_declarations()
    failures += changed
    if quoted == 0:
        failures.append("docs/STATEMENT.md quotes no Lean code")
    if failures:
        for failure in failures:
            print(f"statement-check: {failure}", file=sys.stderr)
        print("Compare the statements again, update docs/STATEMENT.md, and record the new texts "
              "with --record.", file=sys.stderr)
        return 1
    kinds = [lean["kind"] for item in items for lean in item["lean"]]
    print(f"STATEMENT TEXTS OK ({len(items)} passages of the paper, {kinds.count('theorem')} Lean "
          f"theorems and {len(kinds) - kinds.count('theorem')} Lean definitions are those that were "
          f"compared, {quoted} quoted declarations are current)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
