module

public import StatementCheck.Drift

/-! # The half-line

The half-line is the graph `ℕ` in which `n` and `n + 1` are adjacent. It is an infinite locally finite tree
with `br_r(𝒯) = gr_p(𝒯) = 0` and `br(𝒯) = 1`, and it satisfies the conditions (6) and (7). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

/-- The half-line as a rooted tree with the root `0`. -/
def halfLine : RootedTree ℕ where
  root := 0
  parent n := n - 1
  level n := n
  children n := {n + 1}
  parent_root := rfl
  level_root := rfl
  level_parent_add_one {v} hv := by
    have : 0 < v := Nat.pos_of_ne_zero hv
    omega
  mem_children {v w} := by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Nat.succ_ne_zero v, rfl⟩
    · rintro ⟨hw, h⟩
      have : 0 < w := Nat.pos_of_ne_zero hw
      omega

theorem represents_halfLine : Represents halfLine (SimpleGraph.hasse ℕ) := fun u v ↦ by
  rw [SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq, Nat.covBy_iff_add_one_eq, RootedTree.mem_nbrs]
  change u + 1 = v ∨ v + 1 = u ↔ (v ≠ 0 ∧ u = v - 1) ∨ u ∈ ({v + 1} : Finset ℕ)
  rw [Finset.mem_singleton]
  omega

/-- Each vertex of the half-line has finitely many neighbours. -/
@[reducible] noncomputable def locallyFinite_hasse : (SimpleGraph.hasse ℕ).LocallyFinite := fun v ↦
  Fintype.ofFinset (halfLine.nbrs v) fun u ↦ by
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm]
    exact (represents_halfLine u v).symm

theorem levelCard_halfLine (n : ℕ) : halfLine.levelCard n = 1 := by
  have h1 : halfLine.levelSet n = {n} := by
    ext v
    rw [RootedTree.mem_levelSet, Finset.mem_singleton]
    rfl
  rw [RootedTree.levelCard, h1, Finset.card_singleton]

theorem grp_halfLine : halfLine.grp = 0 := by
  rw [RootedTree.grp]
  have h1 : (fun n : ℕ ↦ ((Real.log ((∑ k ∈ Icc 1 n, (halfLine.levelCard k : ℝ)) / n) /
      Real.log n : ℝ) : EReal)) = fun _ ↦ 0 := by
    funext n
    simp only [levelCard_halfLine, Nat.cast_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_self (by exact_mod_cast hn.ne'), Real.log_one, zero_div]
      rfl
  rw [h1]
  exact limsup_const 0

theorem brr_halfLine : halfLine.brr = 0 := by
  have h1 := halfLine.brr_le_grp
  rw [grp_halfLine] at h1
  exact le_antisymm (by exact_mod_cast h1) zero_le

theorem br_halfLine : halfLine.br = 1 := by
  refine le_antisymm ?_ halfLine.one_le_br
  rw [RootedTree.br]
  refine iSup_le fun γ ↦ iSup_le fun hγ ↦ iSup_le fun h ↦ ?_
  by_contra hcon
  have hγ1 : 1 < γ := by
    rw [not_le] at hcon
    have h1 : ENNReal.ofReal 1 < ENNReal.ofReal γ := by simpa using hcon
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h1
  -- the weight of the only edge at the level `n` tends to zero
  refine h.ne' (le_antisymm ?_ zero_le)
  have h1 : ∀ n : ℕ, halfLine.minCut (halfLine.expWeight γ) ≤ ENNReal.ofReal ((1 / γ) ^ (n + 1)) :=
    fun n ↦ by
      refine (RootedTree.minCut_le_levelSet n _).trans (le_of_eq ?_)
      have h2 : ∀ v ∈ halfLine.levelSet (n + 1), halfLine.expWeight γ v =
          ENNReal.ofReal ((1 / γ) ^ (n + 1)) := fun v hv ↦ by
        rw [RootedTree.expWeight, (halfLine.mem_levelSet).1 hv, one_div, inv_pow]
      have h3 : #(halfLine.levelSet (n + 1)) = 1 := levelCard_halfLine (n + 1)
      rw [Finset.sum_congr rfl h2, Finset.sum_const, h3, one_smul]
  have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / γ) ^ (n + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hγ1)).comp (tendsto_add_atTop_nat 1))
  exact ge_of_tendsto' h2 h1

/-- The half-line has no leaves except possibly the root. -/
theorem core_halfLine : halfLine.core = Set.univ := by
  rw [RootedTree.core_eq_compl_iUnion_removed]
  have h1 : ∀ n, halfLine.removed n = ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
      have h2 := hv.2 (v + 1) (Finset.mem_singleton_self _)
      rw [ih] at h2
      exact h2
  simp [h1]

theorem card_coreChildren_halfLine (v : ℕ) : #(halfLine.coreChildren v) = 1 := by
  have h1 : halfLine.coreChildren v = {v + 1} := by
    ext w
    rw [RootedTree.mem_coreChildren, core_halfLine]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
  rw [h1, Finset.card_singleton]

theorem image_card_coreChildren_halfLine (k : ℕ) :
    (fun v ↦ #(halfLine.coreChildren v)) '' halfLine.coreLevel (k - 1) = {1} := by
  simp only [card_coreChildren_halfLine]
  have h1 := halfLine.coreLevel_nonempty (k - 1)
  exact (Finset.coe_nonempty.2 h1).image_const 1

/-- **The half-line** satisfies the conditions (6) and (7), and `br_r(𝒯) = gr_p(𝒯) = 0` and `br(𝒯) = 1`. -/
theorem halfLine_conditions : (SimpleGraph.hasse ℕ).IsTree ∧
    branchingNumber (SimpleGraph.hasse ℕ) 0 = 1 ∧ branchingRuinNumber (SimpleGraph.hasse ℕ) 0 = 0 ∧
      growthExponent (SimpleGraph.hasse ℕ) 0 = 0 ∧ GrowthCondition (SimpleGraph.hasse ℕ) 0 ∧
        DepthCondition (SimpleGraph.hasse ℕ) 0 := by
  have h := represents_halfLine
  refine ⟨h.isTree, h.branchingNumber_eq.trans br_halfLine, h.branchingRuinNumber_eq.trans brr_halfLine,
    h.growthExponent_eq.trans grp_halfLine, ⟨0, ?_, ?_⟩, ?_⟩
  · have h1 : ∀ k, minChildCard (SimpleGraph.hasse ℕ) 0 k = 1 := fun k ↦ by
      refine (h.minChildCard_eq k).trans ?_
      rw [RootedTree.minChildren, image_card_coreChildren_halfLine, csInf_singleton]
    simp only [h1, Nat.cast_one, Real.log_one, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds
  · have h1 : ∀ k, maxChildCard (SimpleGraph.hasse ℕ) 0 k = 1 := fun k ↦ by
      refine (h.maxChildCard_eq k).trans ?_
      rw [RootedTree.maxChildren, image_card_coreChildren_halfLine, csSup_singleton]
    simp only [h1, Nat.cast_one, Real.log_one, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : ∀ v : {v // (SimpleGraph.hasse ℕ).dist 0 v = n},
        Real.log (1 + coreDepth (SimpleGraph.hasse ℕ) 0 v) / Real.log (1 + n) = 1 := fun v ↦ by
      have h2 : coreDepth (SimpleGraph.hasse ℕ) 0 v = n := by
        refine (h.coreDepth_eq (v : ℕ)).trans ?_
        rw [RootedTree.coreAnc_of_mem_core (by rw [core_halfLine]; trivial), ← h.dist_root]
        exact v.2
      have h3 : 0 < Real.log (1 + n) := Real.log_pos (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      rw [h2, div_self h3.ne']
    have h4 : Nonempty {v // (SimpleGraph.hasse ℕ).dist 0 v = n} := ⟨⟨n, h.dist_root n⟩⟩
    simp only [h1]
    exact (ciInf_const).symm

end StatementCheck
