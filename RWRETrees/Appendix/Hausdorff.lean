module

public import RWRETrees.Appendix.Minkowski

/-! # The Hausdorff dimension of the boundary

The Hausdorff dimension of the boundary `∂𝒯`, with the metric `d(ξ, η) = 1 / |e|`, is the
branching-ruin number.

* `RootedTree.hausdorffMeasure_eq_zero`: `ℋ_λ(∂𝒯) = 0` for `λ > br_r(𝒯)`.
* `RootedTree.minCut_le_hausdorffMeasure`: `ℋ_λ(∂𝒯) ≥ inf_π ∑_{e ∈ π} |e|^(-λ)` for `λ > 0`.
* `RootedTree.dimH_eq_brr`: the Hausdorff dimension of `∂𝒯` is `br_r(𝒯)`.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace RWRETrees.RootedTree

variable {V : Type*} {T : RootedTree V}

/-- A set `π` of edges separates the root from infinity if and only if the sets `U_e`, `e ∈ π`, cover the
boundary. -/
theorem separates_iff_cover {π : Set V} (hπ : ∀ e ∈ π, e ≠ T.root) :
    T.Separates π ↔ (⋃ e ∈ π, T.raysThrough e) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  refine forall_congr' fun ξ ↦ ?_
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨_, hn, ?_⟩
    change ξ (T.level (ξ (n + 1))) = _
    rw [ξ.level_apply]
  · rintro ⟨e, he, h⟩
    have h1 := T.level_pos_iff.2 (hπ e he)
    refine ⟨T.level e - 1, ?_⟩
    have h2 : ξ (T.level e) = e := h
    rw [Nat.sub_add_cancel h1, h2]
    exact he

variable [MeasurableSpace T.Ray] [BorelSpace T.Ray]

/-- For `λ > br_r(𝒯)` the `λ`-dimensional Hausdorff measure of the boundary is zero. -/
theorem hausdorffMeasure_eq_zero {lam : ℝ} (hlam : 0 < lam) (h : T.brr < ENNReal.ofReal lam) :
    μH[lam] (Set.univ : Set T.Ray) = 0 := by
  have := T.countable
  have h0 := minCut_powWeight_eq_zero h
  -- cutsets with `∑_{e ∈ π_n} |e|^(-λ) < (n + 1)^(-λ)`
  have h1 : ∀ n : ℕ, ∃ π : Set V, T.IsCutset π ∧
      ∑' e : π, T.powWeight lam e < ENNReal.ofReal (((n : ℝ) + 1) ^ (-lam)) := fun n ↦
    exists_isCutset_of_minCut_eq_zero h0 (ENNReal.ofReal_pos.2 (by positivity))
  choose π hπ hsum using h1
  have hdiam : ∀ n, ∀ e : π n, Metric.ediam (T.raysThrough (e : V)) ≤
      ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
    intro n e
    have he := (hπ n).ne_root e.2
    have hlev : (0 : ℝ) < T.level (e : V) := by exact_mod_cast T.level_pos_iff.2 he
    refine (ediam_raysThrough_le he).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := (ENNReal.le_tsum e).trans_lt (hsum n)
    rw [powWeight, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
    have h3 : (n : ℝ) + 1 < T.level (e : V) := by
      by_contra! hle
      exact absurd h2 (not_lt.2 (Real.rpow_le_rpow_of_nonpos hlev hle (by linarith)))
    exact inv_anti₀ (by positivity) h3.le
  have h2 := Measure.hausdorffMeasure_le_liminf_tsum (X := T.Ray) lam Set.univ (l := atTop)
    (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) (by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))
    (fun n (e : π n) ↦ T.raysThrough (e : V)) (Eventually.of_forall hdiam)
    (Eventually.of_forall fun n ↦ by
      have h3 := (separates_iff_cover fun e he ↦ (hπ n).ne_root he).1 (hπ n).separates
      rw [← h3, Set.biUnion_eq_iUnion])
  refine le_antisymm (h2.trans ?_) zero_le
  have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ (-lam))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hlam).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  rw [← h3.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) (by isBoundedDefault)
    (by isBoundedDefault)
  refine le_trans (ENNReal.tsum_le_tsum fun e ↦ ?_) (hsum n).le
  have he := (hπ n).ne_root e.2
  have hlev : (0 : ℝ) < T.level (e : V) := by exact_mod_cast T.level_pos_iff.2 he
  refine (ENNReal.rpow_le_rpow (ediam_raysThrough_le he) hlam.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hlam.le, powWeight, Real.inv_rpow hlev.le,
    Real.rpow_neg hlev.le]

omit [MeasurableSpace T.Ray] [BorelSpace T.Ray] in
/-- A nonempty set `C` of rays of diameter at most `1 / 2` is contained in a set `U_e` for which
`|e|^(-λ)` is at most `(diam C)^λ`, up to a given error. -/
theorem exists_raysThrough_of_ediam_le {C : Set T.Ray} (hC : C.Nonempty)
    (hdiam : Metric.ediam C ≤ ENNReal.ofReal (1 / 2)) {lam : ℝ} (hlam : 0 < lam) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ e, e ≠ T.root ∧ C ⊆ T.raysThrough e ∧
      T.powWeight lam e ≤ Metric.ediam C ^ lam + ε := by
  obtain ⟨ξ, hξ⟩ := hC
  rcases eq_or_ne (Metric.ediam C) 0 with h0 | h0
  · -- a single ray
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (-lam))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hlam).comp tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn, hn1⟩ := ((h1.eventually_lt_const hε).and (eventually_gt_atTop 0)).exists
    refine ⟨ξ n, ξ.ne_root hn1, fun η hη ↦ ?_, ?_⟩
    · have h2 : η = ξ := (Metric.ediam_eq_zero_iff.1 h0) hη hξ
      change η (T.level (ξ n)) = ξ n
      rw [h2, ξ.level_apply]
    · rw [powWeight, ξ.level_apply]
      exact hn.le.trans le_add_self
  · -- let `m = ⌈1 / diam C⌉`
    have htop : Metric.ediam C ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiam
    set δ := (Metric.ediam C).toReal with hδ
    have hδ0 : 0 < δ := ENNReal.toReal_pos h0 htop
    have hδC : Metric.ediam C = ENNReal.ofReal δ := (ENNReal.ofReal_toReal htop).symm
    have hδ1 : δ ≤ 1 / 2 := by
      rw [hδC, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hdiam
      exact hdiam
    have hinv : (2 : ℝ) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ two_pos hδ0]
      linarith
    set m := ⌈δ⁻¹⌉₊ with hm
    have hm1 : δ⁻¹ ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) < δ⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm3 : 2 ≤ m := by
      have : ((2 : ℕ) : ℝ) ≤ m := by
        push_cast
        linarith
      exact_mod_cast this
    have hm0 : (0 : ℝ) < m := by linarith
    refine ⟨ξ m, ξ.ne_root (by omega), fun η hη ↦ ?_, ?_⟩
    · have h1 : dist η ξ ≤ δ := (ediam_le_ofReal_iff hδ0.le).1 hδC.le η hη ξ hξ
      have h2 : δ < ((m - 1 : ℕ) : ℝ)⁻¹ := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h3 : (0 : ℝ) < m - 1 := by linarith
        rw [lt_inv_comm₀ hδ0 h3]
        linarith
      have h3 := Ray.dist_le_of_lt (n := m - 1) (by omega) (h1.trans_lt h2)
      rw [Nat.sub_add_cancel (by omega)] at h3
      change η (T.level (ξ m)) = ξ m
      rw [ξ.level_apply]
      exact (Ray.dist_le_inv_iff hm3).1 h3
    · rw [powWeight, ξ.level_apply, hδC, ENNReal.ofReal_rpow_of_pos hδ0]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      rw [Real.rpow_neg hm0.le, ← Real.inv_rpow hm0.le]
      exact Real.rpow_le_rpow (by positivity) (by rw [inv_le_comm₀ hm0 hδ0]; exact hm1) hlam.le

/-- The lower bound `ℋ_λ(∂𝒯) ≥ inf_π ∑_{e ∈ π} |e|^(-λ)`. -/
theorem minCut_le_hausdorffMeasure {lam : ℝ} (hlam : 0 < lam) :
    T.minCut (T.powWeight lam) ≤ μH[lam] (Set.univ : Set T.Ray) := by
  rw [Measure.hausdorffMeasure_apply]
  refine le_trans ?_ (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
    ⨅ (t : ℕ → Set T.Ray) (_ : Set.univ ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ lam) (ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.2 (by norm_num)))
  refine le_iInf fun t ↦ le_iInf fun hcover ↦ le_iInf fun hdiam ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨ε, hε0, hε⟩ := ENNReal.exists_pos_sum_of_countable'
    (ENNReal.coe_ne_zero.2 hη.ne') ℕ
  -- replace the sets in the cover by sets `U_e`
  have h1 : ∀ n : {n // (t n).Nonempty}, ∃ e, e ≠ T.root ∧ t n ⊆ T.raysThrough e ∧
      T.powWeight lam e ≤ Metric.ediam (t n) ^ lam + ε n := fun n ↦
    exists_raysThrough_of_ediam_le n.2 (hdiam n) hlam (hε0 n)
  choose e he0 he1 he2 using h1
  have hsep : T.Separates (⋃ n, {e n}) := by
    refine (separates_iff_cover fun v hv ↦ ?_).2 (Set.eq_univ_of_forall fun ξ ↦ ?_)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
      rw [Set.mem_singleton_iff.1 hn]
      exact he0 n
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hcover (Set.mem_univ ξ))
      exact Set.mem_biUnion (Set.mem_iUnion.2 ⟨⟨n, ξ, hn⟩, rfl⟩) (he1 ⟨n, ξ, hn⟩ hn)
  calc T.minCut (T.powWeight lam) ≤ ∑' v : (⋃ n, {e n} : Set V), T.powWeight lam v :=
        minCut_le_of_separates hsep _
    _ ≤ ∑' n, ∑' v : ({e n} : Set V), T.powWeight lam v := ENNReal.tsum_iUnion_le_tsum _ _
    _ = ∑' n, T.powWeight lam (e n) := tsum_congr fun n ↦ by rw [tsum_singleton]
    _ ≤ ∑' n : {n // (t n).Nonempty}, (Metric.ediam (t n) ^ lam + ε n) := ENNReal.tsum_le_tsum he2
    _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ lam) + ε n) := by
        refine (tsum_subtype {n | (t n).Nonempty} fun n ↦
          Metric.ediam (t n) ^ lam + ε n).le.trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
        by_cases hn : (t n).Nonempty
        · rw [Set.indicator_of_mem (show n ∈ {n | (t n).Nonempty} from hn)]
          exact add_le_add_left (le_iSup (fun _ : (t n).Nonempty ↦ Metric.ediam (t n) ^ lam) hn) _
        · rw [Set.indicator_of_notMem (show n ∉ {n | (t n).Nonempty} from hn)]
          exact zero_le
    _ = ∑' n, (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ lam) + ∑' n, ε n := ENNReal.tsum_add
    _ ≤ _ := by gcongr

omit [MeasurableSpace T.Ray] [BorelSpace T.Ray] in
/-- **The Hausdorff dimension of the boundary `∂𝒯` is the branching-ruin number `br_r(𝒯)`.** -/
theorem dimH_eq_brr : dimH (Set.univ : Set T.Ray) = T.brr := by
  borelize T.Ray
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  · obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    refine le_trans (dimH_le_of_hausdorffMeasure_ne_top (d := d) ?_) hd2.le
    have hd0 : (0 : ℝ) < d := by
      have : (0 : ℝ≥0∞) < d := zero_le.trans_lt hd1
      exact_mod_cast this
    rw [hausdorffMeasure_eq_zero hd0 (by rwa [ENNReal.ofReal_coe_nnreal])]
    exact ENNReal.zero_ne_top
  · rcases eq_or_ne a 0 with rfl | ha0
    · exact zero_le
    have hatop : a ≠ ∞ := ne_top_of_lt ha
    lift a to ℝ≥0 using hatop
    have hd0 : (0 : ℝ) < a := by
      have : a ≠ 0 := by exact_mod_cast ha0
      exact_mod_cast pos_iff_ne_zero.2 this
    refine le_dimH_of_hausdorffMeasure_ne_zero (ne_of_gt ?_)
    exact (minCut_powWeight_pos (by rwa [ENNReal.ofReal_coe_nnreal])).trans_le
      (minCut_le_hausdorffMeasure hd0)

end RWRETrees.RootedTree
