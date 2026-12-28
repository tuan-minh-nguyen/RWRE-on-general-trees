module

public import RWRETrees.Tree.Subtree

/-! # The subtree without finite branches

Let `𝒯_∞` be the subtree obtained from `𝒯` by recursively removing all leaves other than the root.

* `RootedTree.core T`: the vertex set `V_∞` of `𝒯_∞`, the set of vertices with infinitely many
  descendants.
* `RootedTree.removed T n`: the vertices removed in the first `n` steps of the recursion.
* `RootedTree.core_eq_compl_iUnion_removed`: the two descriptions of `V_∞` agree.
* `RootedTree.coreAnc T v`: the closest ancestor `v_*` of `v` in `V_∞`.
* `RootedTree.minChildren T k`, `RootedTree.maxChildren T k`: the numbers `d_k^-` and `d_k^+`.
* `RootedTree.brr_eq_of_tendsto`: the common limit in (6) is `br_r(𝒯)`.
-/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology

namespace RWRETrees.RootedTree

variable {V : Type*} (T : RootedTree V)

/-- The vertex set `V_∞`: the vertices with infinitely many descendants. -/
def core : Set V := {v | {w | T.IsAnc v w}.Infinite}

/-- The vertices that are removed in the first `n` steps, if in each step all leaves other than the
root are removed. -/
def removed : ℕ → Set V
  | 0 => ∅
  | n + 1 => {v | v ≠ T.root ∧ ∀ w ∈ T.children v, w ∈ removed n}

variable {T}

theorem mem_core {v : V} : v ∈ T.core ↔ {w | T.IsAnc v w}.Infinite := Iff.rfl

theorem removed_subset_succ (n : ℕ) : T.removed n ⊆ T.removed (n + 1) := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih => exact fun v hv ↦ ⟨hv.1, fun w hw ↦ ih (hv.2 w hw)⟩

theorem monotone_removed : Monotone T.removed := monotone_nat_of_le_succ removed_subset_succ

theorem setOf_isAnc_eq (v : V) :
    {w | T.IsAnc v w} = {v} ∪ ⋃ w ∈ T.children v, {x | T.IsAnc w x} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    by_cases h : v = x
    · exact Or.inl h.symm
    · exact Or.inr (hx.exists_mem_children h)
  · rintro (rfl | ⟨w, hw, hx⟩)
    · exact T.isAnc_refl _
    · exact (isAnc_of_mem_children hw).trans hx

theorem root_mem_core [Infinite V] : T.root ∈ T.core := by
  have : {w | T.IsAnc T.root w} = Set.univ := by
    ext w
    simp [T.root_isAnc w]
  rw [mem_core, this]
  exact Set.infinite_univ

theorem mem_core_of_isAnc {u v : V} (h : T.IsAnc u v) (hv : v ∈ T.core) : u ∈ T.core :=
  hv.mono fun _ hw ↦ h.trans hw

theorem isSubtree_core [Infinite V] : T.IsSubtree T.core :=
  ⟨root_mem_core, fun v hv ↦ mem_core_of_isAnc (T.parent_isAnc v) hv⟩

theorem exists_child_mem_core {v : V} (h : v ∈ T.core) : ∃ w ∈ T.children v, w ∈ T.core := by
  have h1 : {w | w ∈ Set.univ ∧ T.IsAnc v w}.Infinite := by simpa using mem_core.1 h
  obtain ⟨w, hw, hinf⟩ := T.exists_child_infinite h1
  exact ⟨w, hw, mem_core.2 (by simpa using hinf)⟩

theorem finite_of_mem_removed {n : ℕ} {v : V} (h : v ∈ T.removed n) : {w | T.IsAnc v w}.Finite := by
  induction n generalizing v with
  | zero => exact absurd h (Set.notMem_empty v)
  | succ n ih =>
    rw [setOf_isAnc_eq]
    exact (Set.finite_singleton v).union
      ((T.children v).finite_toSet.biUnion fun w hw ↦ ih (h.2 w hw))

/-- A vertex other than the root with finitely many descendants is removed after finitely many
steps. -/
theorem exists_mem_removed {v : V} (h : {w | T.IsAnc v w}.Finite) (hv : v ≠ T.root) :
    ∃ n, v ∈ T.removed n := by
  classical
  induction hc : h.toFinset.card using Nat.strong_induction_on generalizing v with
  | _ c ih =>
    have h1 : ∀ w ∈ T.children v, ∃ n, w ∈ T.removed n := by
      intro w hw
      have hsub : {x | T.IsAnc w x} ⊆ {x | T.IsAnc v x} := fun x hx ↦
        (isAnc_of_mem_children hw).trans hx
      have hfin := h.subset hsub
      refine ih _ ?_ hfin (ne_root_of_mem_children hw) rfl
      rw [← hc]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
        (Set.Finite.toFinset_subset_toFinset.2 hsub) |>.2 ⟨v, ?_, fun h2 ↦ ?_⟩)
      · exact h.mem_toFinset.2 (T.isAnc_refl v)
      · have h3 : T.IsAnc w v := hfin.mem_toFinset.1 h2
        have := h3.level_le
        rw [level_of_mem_children hw] at this
        omega
    choose! n hn using h1
    exact ⟨(T.children v).sup n + 1, hv, fun w hw ↦
      monotone_removed (Finset.le_sup hw) (hn w hw)⟩

/-- The set `V_∞` is what remains after removing recursively all leaves other than the root. -/
theorem core_eq_compl_iUnion_removed [Infinite V] : T.core = (⋃ n, T.removed n)ᶜ := by
  ext v
  rw [Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · rintro hv ⟨n, hn⟩
    exact hv (finite_of_mem_removed hn)
  · intro hv
    by_contra hfin
    rw [mem_core, Set.not_infinite] at hfin
    by_cases h : v = T.root
    · exact (h ▸ root_mem_core (T := T) : v ∈ T.core) hfin
    · exact hv (exists_mem_removed hfin h)

/-! ### The closest ancestor in `V_∞` -/

variable (T) in
open scoped Classical in
/-- The closest ancestor `v_*` of `v` that belongs to `V_∞`. -/
noncomputable def coreAnc (v : V) : V :=
  T.anc v (Nat.findGreatest (fun k ↦ T.anc v k ∈ T.core) (T.level v))

theorem coreAnc_isAnc (v : V) : T.IsAnc (T.coreAnc v) v := T.anc_isAnc _ _

theorem coreAnc_mem_core [Infinite V] (v : V) : T.coreAnc v ∈ T.core := by
  classical
  have h0 : T.anc v 0 ∈ T.core := by
    rw [T.anc_zero]
    exact root_mem_core
  exact Nat.findGreatest_spec (P := fun k ↦ T.anc v k ∈ T.core) (Nat.zero_le _) h0

/-- Each ancestor of `v` in `V_∞` is an ancestor of `v_*`. -/
theorem isAnc_coreAnc {u v : V} (hu : u ∈ T.core) (h : T.IsAnc u v) : T.IsAnc u (T.coreAnc v) := by
  classical
  have h1 : T.level u ≤ Nat.findGreatest (fun k ↦ T.anc v k ∈ T.core) (T.level v) :=
    Nat.le_findGreatest h.level_le (by rwa [h.anc_eq])
  refine h.of_level_le (coreAnc_isAnc v) ?_
  rw [coreAnc, T.level_anc (Nat.findGreatest_le _)]
  exact h1

theorem coreAnc_of_mem_core {v : V} (h : v ∈ T.core) : T.coreAnc v = v :=
  (coreAnc_isAnc v).antisymm (isAnc_coreAnc h (T.isAnc_refl v))

/-! ### The numbers of children in `𝒯_∞` -/

variable (T) in
open scoped Classical in
/-- The children of `v` in `𝒯_∞`. -/
noncomputable def coreChildren (v : V) : Finset V := (T.children v).filter (· ∈ T.core)

variable (T) in
open scoped Classical in
/-- The vertices of `𝒯_∞` at level `n`. -/
noncomputable def coreLevel (n : ℕ) : Finset V := (T.levelSet n).filter (· ∈ T.core)

theorem mem_coreChildren {v w : V} : w ∈ T.coreChildren v ↔ w ∈ T.children v ∧ w ∈ T.core := by
  classical
  exact Finset.mem_filter

theorem mem_coreLevel {n : ℕ} {v : V} : v ∈ T.coreLevel n ↔ T.level v = n ∧ v ∈ T.core := by
  classical
  rw [coreLevel, Finset.mem_filter, T.mem_levelSet]

theorem coreChildren_nonempty {v : V} (h : v ∈ T.core) : (T.coreChildren v).Nonempty := by
  obtain ⟨w, hw, hw'⟩ := exists_child_mem_core h
  exact ⟨w, mem_coreChildren.2 ⟨hw, hw'⟩⟩

theorem coreLevel_nonempty [Infinite V] (n : ℕ) : (T.coreLevel n).Nonempty := by
  obtain ⟨ξ⟩ : Nonempty T.Ray := inferInstance
  exact ⟨ξ n, mem_coreLevel.2 ⟨by simp, T.infinite_descendants_iff.2 ⟨ξ, by simp⟩⟩⟩

variable (T) in
/-- The minimal number `d_k^-` of children in `𝒯_∞` among the vertices of `𝒯_∞` at level `k - 1`. -/
noncomputable def minChildren (k : ℕ) : ℕ := sInf ((fun v ↦ #(T.coreChildren v)) '' T.coreLevel (k - 1))

variable (T) in
/-- The maximal number `d_k^+` of children in `𝒯_∞` among the vertices of `𝒯_∞` at level `k - 1`. -/
noncomputable def maxChildren (k : ℕ) : ℕ := sSup ((fun v ↦ #(T.coreChildren v)) '' T.coreLevel (k - 1))

theorem minChildren_le {v : V} (hv : v ∈ T.core) : T.minChildren (T.level v + 1) ≤ #(T.coreChildren v) :=
  Nat.sInf_le ⟨v, mem_coreLevel.2 ⟨rfl, hv⟩, rfl⟩

theorem le_maxChildren {v : V} (hv : v ∈ T.core) : #(T.coreChildren v) ≤ T.maxChildren (T.level v + 1) :=
  le_csSup ((T.coreLevel _).finite_toSet.image _).bddAbove ⟨v, mem_coreLevel.2 ⟨rfl, hv⟩, rfl⟩

theorem one_le_minChildren [Infinite V] (k : ℕ) : 1 ≤ T.minChildren k := by
  obtain ⟨v, hv, h⟩ := Nat.sInf_mem (s := (fun v ↦ #(T.coreChildren v)) '' T.coreLevel (k - 1))
    ((T.coreLevel_nonempty (k - 1)).to_set.image _)
  rw [minChildren, ← h]
  exact Finset.card_pos.2 (coreChildren_nonempty (mem_coreLevel.1 hv).2)

theorem minChildren_le_maxChildren [Infinite V] (k : ℕ) (hk : 1 ≤ k) :
    T.minChildren k ≤ T.maxChildren k := by
  obtain ⟨v, hv⟩ := T.coreLevel_nonempty (k - 1)
  have h := mem_coreLevel.1 hv
  have h1 := (minChildren_le h.2).trans (le_maxChildren h.2)
  rwa [h.1, Nat.sub_add_cancel hk] at h1

theorem one_le_maxChildren [Infinite V] {k : ℕ} (hk : 1 ≤ k) : 1 ≤ T.maxChildren k :=
  (one_le_minChildren k).trans (minChildren_le_maxChildren k hk)

/-! ### The common limit in (6) -/

theorem coreLevel_succ_subset [DecidableEq V] (n : ℕ) :
    T.coreLevel (n + 1) ⊆ (T.coreLevel n).biUnion T.coreChildren := by
  intro w hw
  rw [mem_coreLevel] at hw
  have hw0 : w ≠ T.root := T.level_pos_iff.1 (by omega)
  refine Finset.mem_biUnion.2 ⟨T.parent w, mem_coreLevel.2 ⟨by rw [T.level_parent]; omega,
    mem_core_of_isAnc (T.parent_isAnc w) hw.2⟩, mem_coreChildren.2 ⟨T.mem_children_parent hw0, hw.2⟩⟩

/-- The number of vertices of `𝒯_∞` at level `n` is at most `d_1^+ ⋯ d_n^+`. -/
theorem card_coreLevel_le (n : ℕ) : #(T.coreLevel n) ≤ ∏ k ∈ Icc 1 n, T.maxChildren k := by
  classical
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    refine (Finset.card_le_card (coreLevel_succ_subset n)).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (T.maxChildren (n + 1)) fun v hv ↦ ?_).trans ?_
    · rw [mem_coreLevel] at hv
      rw [← hv.1]
      exact le_maxChildren hv.2
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ih

/-- The edges of `𝒯_∞` at level `n` separate the root from infinity. -/
theorem separates_coreLevel {n : ℕ} (hn : 1 ≤ n) : T.Separates (T.coreLevel n) := by
  intro ξ
  refine ⟨n - 1, ?_⟩
  rw [Nat.sub_add_cancel hn, Finset.mem_coe, mem_coreLevel]
  exact ⟨by simp, mem_core.2 (T.infinite_descendants_iff.2 ⟨ξ, by simp⟩)⟩

theorem minCut_powWeight_le_maxChildren (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    T.minCut (T.powWeight lam) ≤
      ENNReal.ofReal ((∏ k ∈ Icc 1 n, (T.maxChildren k : ℝ)) * (n : ℝ) ^ (-lam)) := by
  refine (minCut_le_of_separates (separates_coreLevel hn) _).trans ?_
  rw [Finset.tsum_subtype' (T.coreLevel n) (T.powWeight lam)]
  have h1 : ∀ e ∈ T.coreLevel n, T.powWeight lam e = ENNReal.ofReal ((n : ℝ) ^ (-lam)) := fun e he ↦ by
    rw [powWeight, (mem_coreLevel.1 he).1]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast card_coreLevel_le n

variable (T) in
open scoped Classical in
/-- The proportions of the flow that splits equally among the children in `𝒯_∞`. -/
noncomputable def coreSplit (v : V) : ℝ :=
  if v ∈ T.core then (#(T.coreChildren (T.parent v)) : ℝ)⁻¹ else 0

theorem coreSplit_nonneg (v : V) : 0 ≤ T.coreSplit v := by
  classical
  rw [coreSplit]
  split_ifs <;> positivity

variable (T) in
/-- The unit flow that splits equally among the children in `𝒯_∞` at each vertex. -/
noncomputable def coreFlow [Infinite V] : T.Flow :=
  Flow.ofSplit T 1 zero_le_one T.coreSplit coreSplit_nonneg fun v hv ↦ by
    classical
    -- the vertex `v` belongs to `V_∞`
    have hvc : v ∈ T.core := by
      by_cases h0 : v = T.root
      · rw [h0]
        exact root_mem_core
      · by_contra hvc
        refine hv ?_
        rw [Finset.prod_eq_zero (T.self_mem_path h0) (if_neg hvc), mul_zero]
    have h1 : ∀ w ∈ T.children v, T.coreSplit w =
        if w ∈ T.core then (#(T.coreChildren v) : ℝ)⁻¹ else 0 := fun w hw ↦ by
      rw [coreSplit, parent_of_mem_children hw]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    change ∑ w ∈ T.coreChildren v, (#(T.coreChildren v) : ℝ)⁻¹ = 1
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (Finset.card_pos.2 (coreChildren_nonempty hvc)).ne'

theorem coreFlow_isUnit [Infinite V] : T.coreFlow.IsUnit := Flow.strength_ofSplit _ _ _ _ _

/-- The flow through an edge at level `n` is at most `(d_1^- ⋯ d_n^-)^(-1)`. -/
theorem coreFlow_le [Infinite V] (v : V) :
    T.coreFlow v ≤ (∏ k ∈ Icc 1 (T.level v), (T.minChildren k : ℝ))⁻¹ := by
  classical
  rw [coreFlow, Flow.ofSplit_apply, one_mul, T.prod_path_eq_prod_Icc, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod (fun k _ ↦ coreSplit_nonneg _) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have h0 : (0 : ℝ) < T.minChildren k := by exact_mod_cast one_le_minChildren (T := T) k
  rw [coreSplit]
  split_ifs with h
  · have h1 : T.level (T.parent (T.anc v k)) = k - 1 := by rw [T.level_parent, T.level_anc hk.2]
    have h2 := minChildren_le (mem_core_of_isAnc (T.parent_isAnc _) h)
    rw [h1, Nat.sub_add_cancel hk.1] at h2
    exact inv_anti₀ h0 (by exact_mod_cast h2)
  · positivity

/-- If `c ≤ n^(-λ) d_1^- ⋯ d_n^-` for all `n ≥ 1`, then `inf_π ∑_{e ∈ π} |e|^(-λ) ≥ c`. -/
theorem le_minCut_powWeight [Infinite V] {lam c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → c ≤ (∏ k ∈ Icc 1 n, (T.minChildren k : ℝ)) * (n : ℝ) ^ (-lam)) :
    ENNReal.ofReal c ≤ T.minCut (T.powWeight lam) := by
  have h1 : (T.coreFlow.smul c hc0).strength = c := by
    change c * T.coreFlow.strength = c
    rw [coreFlow_isUnit, mul_one]
  rw [← h1]
  refine Flow.strength_le_minCut _ fun e he ↦ ENNReal.ofReal_le_ofReal ?_
  rw [Flow.smul_apply]
  have hprod : 0 < ∏ k ∈ Icc 1 (T.level e), (T.minChildren k : ℝ) :=
    Finset.prod_pos fun k _ ↦ by exact_mod_cast one_le_minChildren (T := T) k
  calc c * T.coreFlow e
      ≤ c * (∏ k ∈ Icc 1 (T.level e), (T.minChildren k : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (coreFlow_le e) hc0
    _ ≤ (∏ k ∈ Icc 1 (T.level e), (T.minChildren k : ℝ)) * (T.level e : ℝ) ^ (-lam) *
        (∏ k ∈ Icc 1 (T.level e), (T.minChildren k : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (hc _ (T.level_pos_iff.2 he)) (inv_pos.2 hprod).le
    _ = (T.level e : ℝ) ^ (-lam) := by field_simp

/-- A product as a power of `n`. -/
theorem prod_mul_rpow_eq_exp {a : ℕ → ℝ} (ha : ∀ k, 1 ≤ k → 0 < a k) {n : ℕ} (hn : 2 ≤ n)
    (lam : ℝ) : (∏ k ∈ Icc 1 n, a k) * (n : ℝ) ^ (-lam) =
      Real.exp (((∑ k ∈ Icc 1 n, Real.log (a k)) / Real.log n - lam) * Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hprod : 0 < ∏ k ∈ Icc 1 n, a k := Finset.prod_pos fun k hk ↦ ha k (Finset.mem_Icc.1 hk).1
  rw [sub_mul, div_mul_cancel₀ _ hL.ne', Real.exp_sub, ← Real.log_prod fun k hk ↦
    (ha k (Finset.mem_Icc.1 hk).1).ne', Real.exp_log hprod, Real.rpow_def_of_pos hn0, div_eq_mul_inv,
    ← Real.exp_neg]
  congr 2
  ring

/-- **The common limit in (6) is `br_r(𝒯)`.** -/
theorem brr_eq_of_tendsto [Infinite V] {L : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop (𝓝 L))
    (h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop
      (𝓝 L)) : T.brr = ENNReal.ofReal L := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmin : ∀ k, 1 ≤ k → (0 : ℝ) < T.minChildren k := fun k _ ↦ by
    exact_mod_cast one_le_minChildren (T := T) k
  have hmax : ∀ k, 1 ≤ k → (0 : ℝ) < T.maxChildren k := fun k hk ↦ by
    exact_mod_cast one_le_maxChildren (T := T) hk
  refine le_antisymm ?_ ?_
  · -- upper bound
    by_contra! hlt
    obtain ⟨lam, hlam0, hlam1, hlam2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hlam : L < lam := by
      by_contra! hle
      exact absurd hlam1 (not_lt.2 (ENNReal.ofReal_le_ofReal hle))
    have h3 : Tendsto (fun n : ℕ ↦ (∏ k ∈ Icc 1 n, (T.maxChildren k : ℝ)) * (n : ℝ) ^ (-lam)) atTop
        (𝓝 0) := by
      refine Tendsto.congr' ?_ (Real.tendsto_exp_atBot.comp
        ((h2.sub_const lam).neg_mul_atTop (sub_neg.2 hlam) hlog))
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (prod_mul_rpow_eq_exp hmax hn lam).symm
    have h4 := ENNReal.tendsto_ofReal h3
    rw [ENNReal.ofReal_zero] at h4
    refine absurd (minCut_powWeight_pos hlam2) (not_lt.2 (ge_of_tendsto h4 ?_))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact minCut_powWeight_le_maxChildren lam hn
  · -- lower bound
    by_contra! hlt
    obtain ⟨lam, hlam0, hlam1, hlam2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hlam : lam < L := by
      by_contra! hle
      exact absurd hlam2 (not_lt.2 (ENNReal.ofReal_le_ofReal hle))
    have h3 : Tendsto (fun n : ℕ ↦ (∏ k ∈ Icc 1 n, (T.minChildren k : ℝ)) * (n : ℝ) ^ (-lam)) atTop
        atTop := by
      refine Tendsto.congr' ?_ (Real.tendsto_exp_atTop.comp
        ((h1.sub_const lam).pos_mul_atTop (sub_pos.2 hlam) hlog))
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (prod_mul_rpow_eq_exp hmin hn lam).symm
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h3.eventually_ge_atTop 1)
    have hne : (Icc 1 (n₀ + 1)).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
    set f : ℕ → ℝ := fun n ↦ (∏ k ∈ Icc 1 n, (T.minChildren k : ℝ)) * (n : ℝ) ^ (-lam) with hf
    have hfpos : ∀ n, 1 ≤ n → 0 < f n := fun n hn ↦ mul_pos
      (Finset.prod_pos fun k hk ↦ hmin k (Finset.mem_Icc.1 hk).1)
      (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    set c := min 1 ((Icc 1 (n₀ + 1)).inf' hne f) with hc
    have hc0 : 0 < c := lt_min zero_lt_one ((Finset.lt_inf'_iff _).2 fun n hn ↦
      hfpos n (Finset.mem_Icc.1 hn).1)
    have h4 := le_minCut_powWeight (T := T) (lam := lam) hc0.le fun n hn ↦ by
      rcases le_total n₀ n with h5 | h5
      · exact (min_le_left _ _).trans (hn₀ n h5)
      · exact (min_le_right _ _).trans
          (Finset.inf'_le f (Finset.mem_Icc.2 ⟨hn, by omega⟩))
    rw [minCut_powWeight_eq_zero hlam1] at h4
    exact absurd h4 (not_le.2 (ENNReal.ofReal_pos.2 hc0))

theorem brr_toReal_eq_of_tendsto [Infinite V] {L : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop (𝓝 L))
    (h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop
      (𝓝 L)) : T.brr.toReal = L := by
  have hL : 0 ≤ L := ge_of_tendsto' h1 fun n ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦
    Real.log_nonneg (by exact_mod_cast one_le_minChildren (T := T) k)) (Real.log_natCast_nonneg n)
  rw [brr_eq_of_tendsto h1 h2, ENNReal.toReal_ofReal hL]

end RWRETrees.RootedTree
