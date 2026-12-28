module

public import RWRETrees.Appendix.BoundaryMetric
public import RWRETrees.Tree.Growth
public import RWRETrees.Tree.Core

/-! # The upper Minkowski dimension of the boundary

This file contains Proposition B.1: if the tree has no leaves, then the upper Minkowski dimension of its
boundary is the polynomial growth exponent.

* `coverNumber X ε`: the minimal number `N_ε(X)` of sets of diameter at most `ε` that cover `X`.
* `upperMinkowskiDim X`: the upper Minkowski dimension `limsup_{ε ↓ 0} log N_ε(X) / log (1 / ε)`.
* `RootedTree.coverNumber_eq`: `N_ε(∂𝒯) = M_n` for `1 / n ≤ ε < 1 / (n - 1)`, `n ≥ 2`.
* `RootedTree.upperMinkowskiDim_eq_grp`: Proposition B.1.
-/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

/-- The minimal number `N_ε(X)` of sets of diameter at most `ε` needed to cover `X`. -/
noncomputable def coverNumber (X : Type*) [PseudoMetricSpace X] (ε : ℝ) : ℕ :=
  sInf {n | ∃ C : Fin n → Set X, (⋃ i, C i) = Set.univ ∧ ∀ i, Metric.ediam (C i) ≤ ENNReal.ofReal ε}

/-- The upper Minkowski dimension `limsup_{ε ↓ 0} log N_ε(X) / log (1 / ε)`. -/
noncomputable def upperMinkowskiDim (X : Type*) [PseudoMetricSpace X] : EReal :=
  limsup (fun ε : ℝ ↦ ((Real.log (coverNumber X ε) / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0)

namespace RootedTree

variable {V : Type*} {T : RootedTree V}

/-- The set `U_v` of all rays through the vertex `v`. -/
def raysThrough (T : RootedTree V) (v : V) : Set T.Ray := {ξ | ξ (T.level v) = v}

theorem ediam_le_ofReal_iff {C : Set T.Ray} {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.ediam C ≤ ENNReal.ofReal ε ↔ ∀ ξ ∈ C, ∀ η ∈ C, dist ξ η ≤ ε := by
  rw [Metric.ediam_le_iff]
  simp only [edist_dist, ENNReal.ofReal_le_ofReal_iff hε]

theorem ediam_raysThrough_le {v : V} (hv : v ≠ T.root) :
    Metric.ediam (T.raysThrough v) ≤ ENNReal.ofReal (T.level v : ℝ)⁻¹ := by
  rw [ediam_le_ofReal_iff (by positivity)]
  intro ξ (hξ : ξ _ = v) η (hη : η _ = v)
  exact Ray.dist_le_inv_of_eq (T.level_pos_iff.2 hv) (hξ.trans hη.symm)

/-- In a tree without leaves each vertex lies on a ray. -/
theorem exists_ray_of_no_leaves (h : ∀ v, (T.children v).Nonempty) (v : V) :
    (T.raysThrough v).Nonempty := by
  -- the vertex `v` has descendants at each level
  have h1 : ∀ n, ∃ w, T.IsAnc v w ∧ T.level w = T.level v + n := by
    intro n
    induction n with
    | zero => exact ⟨v, T.isAnc_refl v, rfl⟩
    | succ n ih =>
      obtain ⟨w, hw, hwl⟩ := ih
      obtain ⟨u, hu⟩ := h w
      exact ⟨u, hw.trans (isAnc_of_mem_children hu), by rw [level_of_mem_children hu, hwl]; rfl⟩
  choose w hw hwl using h1
  have h2 : {w | T.IsAnc v w}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := w) (fun m n hmn ↦ ?_) hw
    have := congrArg T.level hmn
    rw [hwl, hwl] at this
    omega
  obtain ⟨ξ, hξ⟩ := T.infinite_descendants_iff.1 h2
  exact ⟨ξ, hξ⟩

/-- The number `N_ε(∂𝒯)` is `M_n` for `1 / n ≤ ε < 1 / (n - 1)`, where `n ≥ 2`. -/
theorem coverNumber_eq (h : ∀ v, (T.children v).Nonempty) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε1 : (n : ℝ)⁻¹ ≤ ε) (hε2 : ε < ((n - 1 : ℕ) : ℝ)⁻¹) : coverNumber T.Ray ε = T.levelCard n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε0 : 0 ≤ ε := (inv_pos.2 hn0).le.trans hε1
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ?_ ?_)
  · -- the sets `U_v`, `|v| = n`, cover the boundary
    set e := (T.levelSet n).equivFin with he
    refine ⟨fun i ↦ T.raysThrough (e.symm i : V), ?_, fun i ↦ ?_⟩
    · refine Set.eq_univ_of_forall fun ξ ↦ Set.mem_iUnion.2 ?_
      refine ⟨e ⟨ξ n, T.mem_levelSet.2 (by simp)⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
      change ξ (T.level (ξ n)) = ξ n
      rw [ξ.level_apply]
    · have h1 : T.level (e.symm i : V) = n := T.mem_levelSet.1 (e.symm i).2
      refine (ediam_raysThrough_le (T.level_pos_iff.1 (by omega))).trans ?_
      rw [h1]
      exact ENNReal.ofReal_le_ofReal hε1
  · -- the set of the numbers is nonempty
    set e := (T.levelSet n).equivFin with he
    refine ⟨T.levelCard n, fun i ↦ T.raysThrough (e.symm i : V), ?_, fun i ↦ ?_⟩
    · refine Set.eq_univ_of_forall fun ξ ↦ Set.mem_iUnion.2 ?_
      refine ⟨e ⟨ξ n, T.mem_levelSet.2 (by simp)⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
      change ξ (T.level (ξ n)) = ξ n
      rw [ξ.level_apply]
    · have h1 : T.level (e.symm i : V) = n := T.mem_levelSet.1 (e.symm i).2
      refine (ediam_raysThrough_le (T.level_pos_iff.1 (by omega))).trans ?_
      rw [h1]
      exact ENNReal.ofReal_le_ofReal hε1
  · -- a set of diameter at most `ε` cannot intersect `U_v` and `U_w` for distinct `v, w` at level `n`
    rintro m ⟨C, hC1, hC2⟩
    choose ξ hξ using fun v ↦ exists_ray_of_no_leaves h v
    have h1 : ∀ v, ∃ i, ξ v ∈ C i := fun v ↦ by
      have h2 : ξ v ∈ ⋃ i, C i := hC1 ▸ Set.mem_univ _
      exact Set.mem_iUnion.1 h2
    choose i hi using h1
    have h2 : Set.InjOn i (T.levelSet n) := by
      intro v hv w hw hvw
      rw [Finset.mem_coe, T.mem_levelSet] at hv hw
      have h3 : dist (ξ v) (ξ w) ≤ ε :=
        (ediam_le_ofReal_iff hε0).1 (hC2 (i v)) _ (hi v) _ (hvw ▸ hi w)
      have h4 : dist (ξ v) (ξ w) ≤ (n : ℝ)⁻¹ := by
        have h5 := Ray.dist_le_of_lt (n := n - 1) (by omega) (h3.trans_lt hε2)
        rwa [Nat.sub_add_cancel (by omega)] at h5
      have h5 := (Ray.dist_le_inv_iff hn).1 h4
      have h6 : ξ v (T.level v) = v := hξ v
      have h7 : ξ w (T.level w) = w := hξ w
      rw [hv] at h6
      rw [hw] at h7
      rw [← h6, ← h7, h5]
    have h3 := Finset.card_le_card_of_injOn (t := Finset.univ) i (fun v _ ↦ Finset.mem_univ _) h2
    simpa [levelCard] using h3

/-- If the tree has no leaves, then `M_n` is nondecreasing. -/
theorem levelCard_mono (h : ∀ v, (T.children v).Nonempty) : Monotone T.levelCard := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  choose c hc using h
  refine Finset.card_le_card_of_injOn c (fun v hv ↦ ?_) fun v _ w _ hvw ↦ ?_
  · rw [Finset.mem_coe, T.mem_levelSet] at hv ⊢
    rw [level_of_mem_children (hc v), hv]
  · rw [← parent_of_mem_children (hc v), hvw, parent_of_mem_children (hc w)]

/-- If the tree has no leaves, then `n⁻¹ ∑_{k ≤ n} M_k ≤ M_n`, and therefore `gr_p(𝒯) ≤ limsup_n log M_n / log n`. -/
theorem grp_le_limsup_of_no_leaves [Infinite V] (h : ∀ v, (T.children v).Nonempty) :
    T.grp ≤ limsup (fun n : ℕ ↦ ((Real.log (T.levelCard n) / Real.log n : ℝ) : EReal)) atTop := by
  rw [grp]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < ∑ k ∈ Icc 1 n, (T.levelCard k : ℝ) := hn0.trans_le (T.natCast_le_sum_levelCard n)
  have h2 : ∑ k ∈ Icc 1 n, (T.levelCard k : ℝ) ≤ T.levelCard n * n := by
    calc ∑ k ∈ Icc 1 n, (T.levelCard k : ℝ) ≤ ∑ _k ∈ Icc 1 n, (T.levelCard n : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ by
            exact_mod_cast levelCard_mono h (Finset.mem_Icc.1 hk).2
      _ = T.levelCard n * n := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]
  rw [EReal.coe_le_coe_iff]
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) (Real.log_natCast_nonneg n)
  rwa [div_le_iff₀ hn0]

/-- If the tree has no leaves, then `limsup_n log M_n / log n = gr_p(𝒯)`. -/
theorem limsup_log_levelCard_eq [Infinite V] (h : ∀ v, (T.children v).Nonempty) :
    limsup (fun n : ℕ ↦ ((Real.log (T.levelCard n) / Real.log n : ℝ) : EReal)) atTop = T.grp := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_) (grp_le_limsup_of_no_leaves h)
  obtain ⟨c', hc'1, hc'2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hcc' : c' < c := by exact_mod_cast hc'2
  have hc'0 : 0 < c' := by
    have h1 : (0 : EReal) < (c' : EReal) := T.grp_nonneg.trans_lt hc'1
    exact_mod_cast h1
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc'1)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (max n₁ 2),
    hlog.eventually_ge_atTop ((c' + 1) * Real.log 2 / (c - c'))] with n hn hnlog
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hM : (0 : ℝ) < T.levelCard n := by exact_mod_cast T.levelCard_pos n
  have h1 := hn₁ (2 * n) (by omega)
  rw [EReal.coe_lt_coe_iff] at h1
  push_cast at h1
  have h2 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n := Real.log_mul two_ne_zero hn0.ne'
  have h2pos : 0 < Real.log (2 * (n : ℝ)) := by
    rw [h2]
    have := Real.log_pos one_lt_two
    linarith
  rw [div_lt_iff₀ h2pos] at h1
  -- `(2 n)⁻¹ ∑_{k ≤ 2 n} M_k ≥ M_n / 2`
  have h3 : (T.levelCard n : ℝ) / 2 ≤
      (∑ k ∈ Icc 1 (2 * n), (T.levelCard k : ℝ)) / (2 * (n : ℝ)) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    have h4 : (n : ℝ) * T.levelCard n ≤ ∑ k ∈ Ioc n (2 * n), (T.levelCard k : ℝ) := by
      have h5 : ∑ _k ∈ Ioc n (2 * n), (T.levelCard n : ℝ) = n * T.levelCard n := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        congr 2
        omega
      rw [← h5]
      exact Finset.sum_le_sum fun k hk ↦ by
        exact_mod_cast levelCard_mono h (Finset.mem_Ioc.1 hk).1.le
    have h5 : ∑ k ∈ Ioc n (2 * n), (T.levelCard k : ℝ) ≤
        ∑ k ∈ Icc 1 (2 * n), (T.levelCard k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rw [Finset.mem_Ioc] at hk
        exact Finset.mem_Icc.2 ⟨by omega, hk.2⟩) fun _ _ _ ↦ by positivity
    linarith
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_div hM.ne' two_ne_zero] at h4
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hL]
  rw [div_le_iff₀ (by linarith)] at hnlog
  rw [h2] at h1
  nlinarith

/-- **Proposition B.1.** If the tree has no leaves, then the upper Minkowski dimension of its boundary
is equal to the polynomial growth exponent. -/
theorem upperMinkowskiDim_eq_grp [Infinite V] (h : ∀ v, (T.children v).Nonempty) :
    upperMinkowskiDim T.Ray = T.grp := by
  rw [← limsup_log_levelCard_eq h]
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_) ?_
  · -- the upper bound, with `n = ⌈1 / ε⌉`
    obtain ⟨c', hc'1, hc'2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have hcc' : c' < c := by exact_mod_cast hc'2
    have hc'0 : 0 < c' := by
      rw [limsup_log_levelCard_eq h] at hc'1
      have h1 : (0 : EReal) < (c' : EReal) := T.grp_nonneg.trans_lt hc'1
      exact_mod_cast h1
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc'1)
    have hinv : Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hlog := Real.tendsto_log_atTop.comp hinv
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin, hinv.eventually_gt_atTop (max n₁ 2 : ℕ),
      hlog.eventually_ge_atTop (c' * Real.log 2 / (c - c'))] with ε hε hε1 hε2
    have hε0 : (0 : ℝ) < ε := hε
    set y := 1 / ε with hy
    have hy2 : (2 : ℝ) < y := lt_of_le_of_lt (by exact_mod_cast le_max_right n₁ 2) hε1
    have hyn : (n₁ : ℝ) < y := lt_of_le_of_lt (by exact_mod_cast le_max_left n₁ 2) hε1
    have hy0 : 0 < y := by linarith
    have hLy : 0 < Real.log y := Real.log_pos (by linarith)
    set n := ⌈y⌉₊ with hn
    have hn1 : y ≤ n := Nat.le_ceil y
    have hn2 : (n : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
    have hn3 : 2 ≤ n := by
      have : ((2 : ℕ) : ℝ) < n := by
        push_cast
        linarith
      exact (by exact_mod_cast this : 2 < n).le
    have hn4 : n₁ ≤ n := by
      have : (n₁ : ℝ) < n := by linarith
      exact (by exact_mod_cast this : n₁ < n).le
    have hn0 : (0 : ℝ) < n := by linarith
    have hεy : ε = y⁻¹ := by rw [hy, one_div, inv_inv]
    have h1 : coverNumber T.Ray ε = T.levelCard n := by
      refine coverNumber_eq h hn3 ?_ ?_
      · rw [hεy]
        exact inv_anti₀ hy0 hn1
      · rw [hεy]
        have h2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [h2]
        exact inv_strictAnti₀ (by linarith) (by linarith)
    have h2 := hn₁ n hn4
    rw [EReal.coe_lt_coe_iff, div_lt_iff₀ (Real.log_pos (by linarith))] at h2
    have h3 : Real.log n ≤ Real.log 2 + Real.log y := by
      rw [← Real.log_mul two_ne_zero hy0.ne']
      exact Real.log_le_log hn0 (by linarith)
    rw [Function.comp_apply, div_le_iff₀ (by linarith)] at hε2
    rw [h1, EReal.coe_le_coe_iff, div_le_iff₀ hLy]
    nlinarith
  · -- the lower bound, along the sequence `ε = 1 / n`
    have hu : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact inv_pos.2 hn0
    refine le_trans (le_of_eq ?_) (limsup_le_limsup_of_le hu)
    rw [limsup, limsup, Filter.map_map]
    refine limsup_congr ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Function.comp_apply, coverNumber_eq h hn le_rfl]
    · rw [one_div, inv_inv]
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact inv_strictAnti₀ (by linarith) (by linarith)

end RootedTree

end RWRETrees
