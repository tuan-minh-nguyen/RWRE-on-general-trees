#!/usr/bin/env bash
# The statement check. The comparison of the Lean statements with the paper is a
# reading of the two texts, which is recorded in docs/STATEMENT.md. This script
# does not repeat the comparison. It checks that it applies to the current files:
#
# * the restatements in StatementCheck/ are proved from the theorems of the
#   library, use no definition of this repository in their statements, and use
#   only the standard axioms;
# * the text of the paper and of the restatements, the meaning that Lean gives to
#   the restatements, and the versions of Lean and Mathlib are the recorded ones.
#
# The kernel is run a second time only over the files in StatementCheck/. For the
# proofs of the library see scripts/check_all.sh.
#
#     bash scripts/check_statements.sh
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== build the restatements, with warnings as errors =="
lake build --wfail StatementCheck

echo
echo "== search for placeholders, changed limits and new syntax =="
python3 -I scripts/check_sources.py

echo
echo "== the restatements follow from the library =="
lake env lean scripts/statement_check.lean

echo
echo "== second pass of the kernel over the restatements =="
bash scripts/kernel_replay.sh StatementCheck

echo
echo "== the compared texts and their meaning are unchanged =="
python3 -I scripts/check_statements.py

echo
echo "STATEMENT CHECK PASSED"
