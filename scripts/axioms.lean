import Lean
import RWRETrees
import StatementCheck

/-! The axiom scan, run by `scripts/check_all.sh`.

Starting from the constants of this repository, we visit every constant that occurs in their types,
values and constructors, down to the axioms. The scan fails if it meets an axiom other than
`propext`, `Classical.choice` and `Quot.sound`; in particular it finds every `sorry`. It does not use
the lists of axioms that are stored in the compiled files. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let moduleNames := env.header.moduleNames
  let mut todo : Array Name := #[]
  let mut theorems := 0
  for (c, info) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    let root := moduleNames[i.toNat]!.getRoot
    unless root == `RWRETrees || root == `StatementCheck do continue
    todo := todo.push c
    if info matches .thmInfo _ then theorems := theorems + 1
  let constants := todo.size
  if constants == 0 then throwError "the scan found no constants"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throwError m!"the constant {c} was not found"
    if info matches .axiomInfo _ then axioms := axioms.push c
    for d in info.getUsedConstantsAsSet do
      unless seen.contains d do todo := todo.push d
  let bad := axioms.filter fun a ↦ !standard.contains a
  unless bad.isEmpty do throwError m!"other axioms are used: {bad}"
  logInfo m!"AXIOMS OK ({constants} constants, {theorems} of them theorems; \
    {seen.size} constants visited; axioms: {axioms})"
#print axioms StatementCheck.theorem_1_1
#print axioms StatementCheck.corollary_1_2
#print axioms StatementCheck.theorem_1_4_a
#print axioms StatementCheck.theorem_1_4_b
#print axioms StatementCheck.theorem_1_5
#print axioms StatementCheck.theorem_1_6
