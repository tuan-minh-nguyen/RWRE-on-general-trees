import Lean
import RWRETrees
import StatementCheck

/-! Checks of the restatements in `StatementCheck/`, run by `scripts/check_statements.sh`.

The definitions in `StatementCheck/Definitions.lean` are written in terms of Mathlib: every constant that
occurs in them is declared in this file, in Mathlib or in the core library of Lean.

For each restatement of a theorem, lemma or proposition of the paper:

* every constant that occurs in the statement is declared in `StatementCheck/Definitions.lean`, in Mathlib
  or in the core library of Lean; in particular no definition of the library `RWRETrees` occurs in it;
* the corresponding theorem of the library occurs in its proof, or in the proof of an auxiliary lemma
  of `StatementCheck/` that is used in it;
* the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

That the statement says the same as the paper is not checked here, see `docs/STATEMENT.md`. -/

open Lean Elab Command

/-- The restatements and the theorems of the library from which they are obtained. -/
def restatements : List (Name × List Name) :=
  [(`StatementCheck.theorem_1_1, [`RWRETrees.IsRandomEnv.criterion]),
   (`StatementCheck.corollary_1_2, [`RWRETrees.IsRandomEnv.sharp_criterion]),
   (`StatementCheck.theorem_1_4_a, [`RWRETrees.AsymptoticDrift.recurrence_transience]),
   (`StatementCheck.theorem_1_4_b, [`RWRETrees.AsymptoticDrift.strong_weak_transience]),
   (`StatementCheck.theorem_1_5, [`RWRETrees.IsERRW.recurrence_transience]),
   (`StatementCheck.theorem_1_6, [`RWRETrees.IsVRJP.recurrence_transience]),
   (`StatementCheck.proposition_2_1, [`RWRETrees.Env.hasConductance_cond]),
   (`StatementCheck.proposition_2_2, [`RWRETrees.Env.isTransient_iff_exists_flow]),
   (`StatementCheck.hausdorff_dimension, [`RWRETrees.RootedTree.dimH_eq_brr]),
   (`StatementCheck.proposition_2_3, [`RWRETrees.RootedTree.Flow.le_energy]),
   (`StatementCheck.proposition_2_4, [`RWRETrees.RootedTree.le_brr_of_bddAbove]),
   (`StatementCheck.proposition_2_5, [`RWRETrees.RootedTree.brr_eq_iSup_flow]),
   (`StatementCheck.proposition_2_6, [`RWRETrees.Env.cond_law_eq_doob_law]),
   (`StatementCheck.proposition_2_7, [`RWRETrees.Env.isStronglyTransient_iff]),
   (`StatementCheck.lemma_3_1, [`RWRETrees.Percolation.measure_infinite_cluster_pos]),
   (`StatementCheck.isTransient_conductanceEnv_iff,
      [`RWRETrees.Env.HasConductance.isTransient_iff_exists_flow]),
   (`StatementCheck.lemma_3_1_of_isTransient, [`StatementCheck.lemma_3_1]),
   (`StatementCheck.proposition_3_2, [`RWRETrees.Percolation.isQuasiIndependent,
      `RWRETrees.Percolation.ae_finite_cluster, `RWRETrees.Percolation.exists_event_subtree]),
   (`StatementCheck.proposition_4_1, [`RWRETrees.measure_sup_rescaled_le]),
   (`StatementCheck.proposition_4_2, [`RWRETrees.le_measure_sup_rescaled]),
   (`StatementCheck.theorem_4_3, [`RWRETrees.BoundedPsi.path_laplace]),
   (`StatementCheck.proposition_4_4, [`RWRETrees.lintegral_kappa_le]),
   (`StatementCheck.lemma_4_5, [`RWRETrees.RootedTree.br_power]),
   (`StatementCheck.lemma_4_6, [`RWRETrees.IsRandomEnv.block_lower]),
   (`StatementCheck.proposition_5_1, [`RWRETrees.AsymptoticDrift.ae_cond_bounds]),
   (`StatementCheck.lemma_5_2, [`RWRETrees.AsymptoticDrift.ae_tendsto_hitRoot]),
   (`StatementCheck.lemma_6_1, [`RWRETrees.IsERRW.map_eq_annealedLaw]),
   (`StatementCheck.lemma_7_1, [`RWRETrees.IsVRJP.nonexplosive]),
   (`StatementCheck.clock_eq_integral, [`RWRETrees.IsJumpPath.clock_eq_integral]),
   (`StatementCheck.lemma_7_2, [`RWRETrees.IsVRJP.finiteDim_eq]),
   (`StatementCheck.lemma_A_1, [`RWRETrees.dirichletConverges_of_abscissa_lt,
      `RWRETrees.not_dirichletConverges_of_lt_abscissa]),
   (`StatementCheck.proposition_B_1, [`RWRETrees.RootedTree.upperMinkowskiDim_eq_grp]),
   (`StatementCheck.lemma_B_2, [`RWRETrees.RootedTree.brr_le_liminf, `RWRETrees.RootedTree.liminf_le_grp,
      `RWRETrees.RootedTree.grp_le_limsup]),
   (`StatementCheck.growthExponent_eq_sub_one, [`RWRETrees.RootedTree.grp_add_one_eq]),
   (`StatementCheck.lemma_C_1, [`RWRETrees.isEquivalent_tsum_add_rpow_neg]),
   (`StatementCheck.exists_annealedLaw, [`RWRETrees.annealedLaw_apply]),
   (`StatementCheck.independent_on_ray, [`RWRETrees.IsRandomEnv.iIndepFun_ratio]),
   (`StatementCheck.log_moment_tendsto_zero, []),
   (`StatementCheck.abscissa_of_convergence, [`RWRETrees.RootedTree.abscissa_levelCard]),
   (`StatementCheck.hitProb_eq_sum, [`RWRETrees.Env.hit_eq_sum]),
   (`StatementCheck.isQuasiIndependent_iff_cond, []),
   (`StatementCheck.exists_isEdgeReinforcedWalk, [`RWRETrees.exists_isERRW]),
   (`StatementCheck.exists_isVertexReinforcedJumpProcess, [`RWRETrees.exists_isVRJP]),
   (`StatementCheck.exists_isMixture, [`RWRETrees.exists_isMixedJumpProcess]),
   (`StatementCheck.exists_dirichletEnvironment, [`RWRETrees.exists_isDirichletEnv]),
   (`StatementCheck.vertexReinforcedJumpProcess_transition_law,
      [`RWRETrees.IsVRJP.tendsto_condProb_div]),
   (`StatementCheck.exists_reinforcement_parameters, []),
   (`StatementCheck.exists_initial_values, []),
   (`StatementCheck.simpleRandomWalk_example, []),
   (`StatementCheck.example_after_theorem_1_4, []),
   (`StatementCheck.exists_example_after_theorem_1_4, []),
   (`StatementCheck.halfLine_example, []),
   (`StatementCheck.binaryTree_example, [])]

/-- The module in which the constant is declared. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The constants in the proof of `r`, and those in the proofs of the auxiliary lemmas. -/
partial def usedConstants (env : Environment) (r : Name) (seen : NameSet := {}) : NameSet :=
  match env.find? r with
  | some (.thmInfo info) => info.value.getUsedConstants.foldl (init := seen) fun seen c ↦
      if seen.contains c then seen
      else if (moduleOf env c).getRoot == `StatementCheck then usedConstants env c (seen.insert c)
      else seen.insert c
  | _ => seen

/-- The constant is declared in Mathlib, in Lean or in the file with the definitions. -/
def isAllowed (env : Environment) (c : Name) : Bool :=
  moduleOf env c == `StatementCheck.Definitions ||
    [`Init, `Std, `Mathlib].contains (moduleOf env c).getRoot

run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array MessageData := #[]
  -- the definitions
  let some i := env.header.moduleNames.idxOf? `StatementCheck.Definitions
    | throwError "there is no module StatementCheck.Definitions"
  let mut definitions := 0
  for c in env.header.moduleData[i]!.constNames do
    let some info := env.find? c | continue
    definitions := definitions + 1
    for d in info.getUsedConstantsAsSet do
      unless isAllowed env d do
        failures := failures.push m!"the definition {c} contains {d}, which is declared neither in \
          Lean nor in Mathlib"
  if definitions == 0 then throwError "there are no definitions"
  -- the restatements
  for (r, ts) in restatements do
    match env.find? r with
    | some (.thmInfo info) =>
      for c in info.type.getUsedConstants do
        unless isAllowed env c do
          failures := failures.push m!"{r}: the statement contains {c}, which is declared neither in \
            Lean, nor in Mathlib, nor in StatementCheck/Definitions.lean"
      let used := usedConstants env r
      for t in ts do
        unless used.contains t do failures := failures.push m!"{r}: the proof does not use {t}"
      for a in ← liftCoreM (collectAxioms r) do
        unless standard.contains a do failures := failures.push m!"{r}: uses the axiom {a}"
    | _ => failures := failures.push m!"{r}: no such theorem"
  if failures.isEmpty then
    logInfo m!"RESTATEMENTS OK ({restatements.length} statements in terms of Mathlib and \
      StatementCheck/Definitions.lean, proved from the library, standard axioms)"
  else
    throwError MessageData.joinSep failures.toList "\n"
