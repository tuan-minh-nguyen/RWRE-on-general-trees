module

public import StatementCheck.Trees

/-! # The binary tree

The vertices of the binary tree are the finite words in two letters. The root is the empty word, and the
children of the word `u` are the words `b u`, where `b` is a letter. For this tree `br(𝒯) = 2` and
`br_r(𝒯) = ∞`. This is used in `Examples.lean`. -/

@[expose] public section

open Filter Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

/-- The binary tree as a rooted tree. -/
def binaryTree : RootedTree (List Bool) where
  root := []
  parent := List.tail
  level := List.length
  children v := {true :: v, false :: v}
  parent_root := rfl
  level_root := rfl
  level_parent_add_one {v} hv := by
    cases v with
    | nil => exact absurd rfl hv
    | cons b v => simp
  mem_children {v w} := by
    constructor
    · intro h
      rcases Finset.mem_insert.1 h with rfl | h
      · exact ⟨by simp, rfl⟩
      · rw [Finset.mem_singleton.1 h]
        exact ⟨by simp, rfl⟩
    · rintro ⟨h1, rfl⟩
      cases w with
      | nil => exact absurd rfl h1
      | cons b w => cases b <;> simp

/-- The binary tree as a graph: the words `u` and `b u` are neighbours. -/
def binaryGraph : SimpleGraph (List Bool) where
  Adj u v := (∃ b, v = b :: u) ∨ ∃ b, u = b :: v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨b, h⟩ | ⟨b, h⟩ <;> exact absurd (congrArg List.length h) (by simp)⟩

theorem represents_binaryTree : Represents binaryTree binaryGraph := by
  intro u v
  rw [RootedTree.mem_nbrs]
  change ((∃ b, v = b :: u) ∨ ∃ b, u = b :: v) ↔
    (v ≠ [] ∧ u = v.tail) ∨ u ∈ ({true :: v, false :: v} : Finset _)
  constructor
  · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inr (by cases b <;> simp)
  · rintro (⟨h1, rfl⟩ | h)
    · cases v with
      | nil => exact absurd rfl h1
      | cons b v => exact Or.inl ⟨b, rfl⟩
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact Or.inr ⟨true, rfl⟩
      · exact Or.inr ⟨false, Finset.mem_singleton.1 h⟩

/-- The flow that splits equally at each vertex. -/
noncomputable def binaryFlow : binaryTree.Flow where
  toFun v := (1 / 2 : ℝ) ^ v.length
  nonneg' v := by positivity
  node_law' v := by
    change ∑ w ∈ ({true :: v, false :: v} : Finset (List Bool)), (1 / 2 : ℝ) ^ w.length = _
    rw [Finset.sum_pair (by simp)]
    simp only [List.length_cons, pow_succ]
    ring

theorem binaryFlow_apply (v : List Bool) : binaryFlow v = (1 / 2 : ℝ) ^ v.length := rfl

theorem strength_binaryFlow : binaryFlow.strength = 1 := by
  change (1 / 2 : ℝ) ^ ([] : List Bool).length = 1
  simp

theorem card_levelSet_binaryTree (n : ℕ) : (#(binaryTree.levelSet n) : ℝ) = 2 ^ n := by
  have h1 := binaryFlow.sum_levelSet n
  have h2 : ∑ v ∈ binaryTree.levelSet n, binaryFlow v = ∑ v ∈ binaryTree.levelSet n, (1 / 2 : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [binaryFlow_apply, show v.length = n from (binaryTree.mem_levelSet).1 hv]
  rw [strength_binaryFlow, h2, Finset.sum_const, nsmul_eq_mul, one_div, inv_pow,
    mul_inv_eq_one₀ (by positivity)] at h1
  exact h1

/-- The branching number of the binary tree is `2`. -/
theorem br_binaryTree : binaryTree.br = 2 := by
  refine le_antisymm ?_ ?_
  · rw [RootedTree.br]
    refine iSup_le fun γ ↦ iSup_le fun hγ ↦ iSup_le fun h ↦ ?_
    by_contra hcon
    have hγ2 : 2 < γ := by
      rw [not_le] at hcon
      have h1 : ENNReal.ofReal 2 < ENNReal.ofReal γ := by simpa using hcon
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h1
    -- the total weight of the edges at the level `n` tends to zero
    refine h.ne' (le_antisymm ?_ zero_le)
    have h1 : ∀ n : ℕ, binaryTree.minCut (binaryTree.expWeight γ) ≤
        ENNReal.ofReal ((2 / γ) ^ (n + 1)) := fun n ↦ by
      refine (RootedTree.minCut_le_levelSet n _).trans (le_of_eq ?_)
      have h2 : ∀ v ∈ binaryTree.levelSet (n + 1), binaryTree.expWeight γ v =
          ENNReal.ofReal ((γ ^ (n + 1))⁻¹) := fun v hv ↦ by
        rw [RootedTree.expWeight, (binaryTree.mem_levelSet).1 hv]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), card_levelSet_binaryTree, div_pow]
      rfl
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 / γ) ^ (n + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one (by linarith)).2 hγ2)).comp (tendsto_add_atTop_nat 1))
    exact ge_of_tendsto' h2 h1
  · have h1 : 0 < binaryTree.minCut (binaryTree.expWeight 2) := by
      refine lt_of_lt_of_le ?_ (binaryFlow.strength_le_minCut fun e _ ↦ ?_)
      · rw [strength_binaryFlow]
        simp
      · rw [binaryFlow_apply, RootedTree.expWeight]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [one_div, inv_pow]
        rfl
    simpa using RootedTree.le_br (T := binaryTree) (by norm_num) h1

/-- The branching-ruin number of the binary tree is infinite. -/
theorem brr_binaryTree : binaryTree.brr = ⊤ := by
  have hr : ∀ lam : ℝ, 0 < lam → ENNReal.ofReal lam ≤ binaryTree.brr := by
    intro lam h0
    refine RootedTree.le_brr h0 ?_
    -- we have `c 2^(-n) ≤ n^(-λ)` for all `n ≥ 1`
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set a := Real.log 2 / lam with ha
    have ha0 : 0 < a := by positivity
    set c := Real.exp (lam * (1 + Real.log a)) with hc
    have hc0 : 0 < c := Real.exp_pos _
    refine lt_of_lt_of_le ?_ ((binaryFlow.smul c hc0.le).strength_le_minCut fun e he ↦ ?_)
    · rw [show (binaryFlow.smul c hc0.le).strength = c * binaryFlow.strength from rfl,
        strength_binaryFlow, mul_one]
      exact ENNReal.ofReal_pos.2 hc0
    · rw [RootedTree.Flow.smul_apply, binaryFlow_apply, RootedTree.powWeight]
      refine ENNReal.ofReal_le_ofReal ?_
      change c * (1 / 2) ^ e.length ≤ ((e.length : ℕ) : ℝ) ^ (-lam)
      have hn : (0 : ℝ) < e.length := by exact_mod_cast binaryTree.level_pos_iff.2 he
      have h1 : Real.log (a * e.length) ≤ a * e.length - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_mul ha0.ne' hn.ne'] at h1
      have h2 : ((1 : ℝ) / 2) ^ e.length = Real.exp (-(e.length * Real.log 2)) := by
        rw [Real.exp_neg, one_div, inv_pow, mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]
        simp
      rw [Real.rpow_def_of_pos hn, hc, h2, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : lam * a = Real.log 2 := by
        rw [ha]
        field_simp
      nlinarith [h1, h3, h0]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  rcases eq_or_ne r 0 with rfl | h
  · simp
  · simpa using hr r (by positivity)

end StatementCheck
