#!/usr/bin/env bash
# The Lean verification: builds the library and runs the guards of this
# repository. Exits with a non-zero status at the first failure.
#
#     bash scripts/check_all.sh
#
# The comparison of the statements with the paper has its own script,
# scripts/check_statements.sh.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== build the library, with warnings as errors =="
lake build --wfail RWRETrees StatementCheck

echo
echo "== search for placeholders, changed limits and new syntax =="
python3 -I scripts/check_sources.py

echo
echo "== the roots reach every module =="
python3 -I scripts/check_library_root.py

echo
echo "== axioms =="
lake env lean scripts/axioms.lean

echo
echo "== second pass of the kernel over all proofs =="
bash scripts/kernel_replay.sh RWRETrees StatementCheck

echo
echo "== the proof graph of the manuscript =="
python3 -I scripts/build_proof_graph.py

echo
echo "== the documents =="
python3 -I scripts/check_doc_links.py
python3 -I scripts/check_markdown_math.py
python3 -I scripts/check_declarations.py

echo
echo "ALL CHECKS PASSED"
