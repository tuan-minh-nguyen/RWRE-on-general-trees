module

public import RWRETrees.Appendix.Minkowski

/-! # The Hausdorff dimension of the boundary

The Hausdorff dimension of the boundary `∂𝒯`, with the metric `d(ξ, η) = 1 / |e|`, is the
branching-ruin number.

* `RootedTree.hausdorffPre T λ δ`: the number `ℋ_λ^δ(∂𝒯)`.
* `RootedTree.hausdorffPre_eq_iInf_ediam`, `RootedTree.hausdorffPre_eq_iInf_level`: formula (12) for
  `0 < δ < 1`.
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

/-! ### Formula (12) -/

/-- The number `ℋ_λ^δ(∂𝒯)`: the infimum of `∑_k (diam C_k)^λ` over all covers `(C_k)` of the boundary by sets
with `diam C_k ≤ δ`. -/
noncomputable def hausdorffPre (T : RootedTree V) (lam δ : ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℕ → Set T.Ray) (_ : (⋃ k, C k) = Set.univ)
    (_ : ∀ k, Metric.ediam (C k) ≤ ENNReal.ofReal δ), ∑' k, Metric.ediam (C k) ^ lam

theorem hausdorffPre_anti (T : RootedTree V) (lam : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') :
    T.hausdorffPre lam δ' ≤ T.hausdorffPre lam δ :=
  le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hdiam ↦
    iInf_le_of_le C (iInf₂_le_of_le hC (fun k ↦ (hdiam k).trans (ENNReal.ofReal_le_ofReal h)) le_rfl)

/-- A nonempty set `C` of rays with `diam C ≤ δ < 1` is contained in a set `U_e` with `|e| ≥ 1 / δ`, for
which `|e|^(-λ)` is at most `(diam C)^λ`, up to a given error. -/
theorem exists_raysThrough_of_ediam_le {C : Set T.Ray} (hC : C.Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hdiam : Metric.ediam C ≤ ENNReal.ofReal δ) {lam : ℝ} (hlam : 0 < lam) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ e, e ≠ T.root ∧ C ⊆ T.raysThrough e ∧ δ⁻¹ ≤ T.level e ∧
      T.powWeight lam e ≤ Metric.ediam C ^ lam + ε := by
  obtain ⟨ξ, hξ⟩ := hC
  rcases eq_or_ne (Metric.ediam C) 0 with h0 | h0
  · -- a single ray
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (-lam))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hlam).comp tendsto_natCast_atTop_atTop)
    obtain ⟨n, ⟨hn, hn1⟩, hn2⟩ := (((h1.eventually_lt_const hε).and (eventually_gt_atTop 0)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop δ⁻¹))).exists
    refine ⟨ξ n, ξ.ne_root hn1, fun η hη ↦ ?_, by rwa [ξ.level_apply], ?_⟩
    · have h2 : η = ξ := (Metric.ediam_eq_zero_iff.1 h0) hη hξ
      change η (T.level (ξ n)) = ξ n
      rw [h2, ξ.level_apply]
    · rw [powWeight, ξ.level_apply]
      exact hn.le.trans le_add_self
  · -- `diam C = 1 / m` for an integer `m ≥ 2`; let `m = ⌈1 / diam C⌉`
    have htop : Metric.ediam C ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiam
    set d := (Metric.ediam C).toReal with hd
    have hd0 : 0 < d := ENNReal.toReal_pos h0 htop
    have hdC : Metric.ediam C = ENNReal.ofReal d := (ENNReal.ofReal_toReal htop).symm
    have hdδ : d ≤ δ := by
      rw [hdC, ENNReal.ofReal_le_ofReal_iff hδ0.le] at hdiam
      exact hdiam
    have hd2 : d ≤ 1 / 2 := by
      have h1 : Metric.ediam C ≤ ENNReal.ofReal (1 / 2) := by
        refine (ediam_le_ofReal_iff (by norm_num)).2 fun ζ hζ η hη ↦ ?_
        have h2 := (ediam_le_ofReal_iff hδ0.le).1 hdiam ζ hζ η hη
        have h3 := Ray.dist_le_of_lt (n := 1) le_rfl (h2.trans_lt (by simpa using hδ1))
        norm_num at h3 ⊢
        exact h3
      rwa [hdC, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
    have hinv : (2 : ℝ) ≤ d⁻¹ := by
      rw [le_inv_comm₀ two_pos hd0]
      linarith
    set m := ⌈d⁻¹⌉₊ with hm
    have hm1 : d⁻¹ ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) < d⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm3 : 2 ≤ m := by
      have : ((2 : ℕ) : ℝ) ≤ m := by
        push_cast
        linarith
      exact_mod_cast this
    have hm0 : (0 : ℝ) < m := by linarith
    refine ⟨ξ m, ξ.ne_root (by omega), fun η hη ↦ ?_, ?_, ?_⟩
    · have h1 : dist η ξ ≤ d := (ediam_le_ofReal_iff hd0.le).1 hdC.le η hη ξ hξ
      have h2 : d < ((m - 1 : ℕ) : ℝ)⁻¹ := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h3 : (0 : ℝ) < m - 1 := by linarith
        rw [lt_inv_comm₀ hd0 h3]
        linarith
      have h3 := Ray.dist_le_of_lt (n := m - 1) (by omega) (h1.trans_lt h2)
      rw [Nat.sub_add_cancel (by omega)] at h3
      change η (T.level (ξ m)) = ξ m
      rw [ξ.level_apply]
      exact (Ray.dist_le_inv_iff hm3).1 h3
    · rw [ξ.level_apply]
      exact (inv_anti₀ hd0 hdδ).trans hm1
    · rw [powWeight, ξ.level_apply, hdC, ENNReal.ofReal_rpow_of_pos hd0]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      rw [Real.rpow_neg hm0.le, ← Real.inv_rpow hm0.le]
      exact Real.rpow_le_rpow (by positivity) (by rw [inv_le_comm₀ hm0 hd0]; exact hm1) hlam.le

/-- `(diam U_e)^λ ≤ |e|^(-λ)`. -/
theorem ediam_rpow_le_powWeight {lam : ℝ} (hlam : 0 < lam) {e : V} (he : e ≠ T.root) :
    Metric.ediam (T.raysThrough e) ^ lam ≤ T.powWeight lam e := by
  have hlev : (0 : ℝ) < T.level e := by exact_mod_cast T.level_pos_iff.2 he
  refine (ENNReal.rpow_le_rpow (ediam_raysThrough_le he) hlam.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hlam.le, powWeight, Real.inv_rpow hlev.le,
    Real.rpow_neg hlev.le]

/-- The infimum over the covers is at most the infimum over the cutsets. -/
theorem hausdorffPre_le_iInf_ediam {lam : ℝ} (hlam : 0 < lam) (δ : ℝ) :
    T.hausdorffPre lam δ ≤ ⨅ (π : Set V) (_ : T.IsCutset π)
      (_ : ∀ e ∈ π, Metric.ediam (T.raysThrough e) ≤ ENNReal.ofReal δ),
        ∑' e : π, Metric.ediam (T.raysThrough (e : V)) ^ lam := by
  refine le_iInf fun π ↦ le_iInf₂ fun hπ hdiam ↦ ?_
  have := hπ.finite.countable.to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat π
  set C : ℕ → Set T.Ray := Function.extend g (fun e ↦ T.raysThrough (e : V)) fun _ ↦ ∅ with hC
  have h1 : ∀ e, C (g e) = T.raysThrough (e : V) := fun e ↦ hg.extend_apply _ _ e
  have h2 : ∀ k, (¬∃ e, g e = k) → C k = ∅ := fun k hk ↦ Function.extend_apply' _ _ _ hk
  have h3 : ∀ k, Metric.ediam (C k) ^ lam =
      Function.extend g (fun e : π ↦ Metric.ediam (T.raysThrough (e : V)) ^ lam) 0 k := fun k ↦ by
    by_cases hk : ∃ e, g e = k
    · obtain ⟨e, rfl⟩ := hk
      rw [h1, hg.extend_apply]
    · rw [h2 k hk, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hlam, Function.extend_apply' _ _ _ hk,
        Pi.zero_apply]
  rw [← tsum_extend_zero hg fun e : π ↦ Metric.ediam (T.raysThrough (e : V)) ^ lam]
  simp only [← h3]
  refine iInf_le_of_le C (iInf₂_le_of_le ?_ (fun k ↦ ?_) le_rfl)
  · refine Set.eq_univ_of_forall fun ξ ↦ ?_
    have h4 := (separates_iff_cover fun e he ↦ hπ.ne_root he).1 hπ.separates
    obtain ⟨e, he, hξ⟩ := Set.mem_iUnion₂.1 (h4 ▸ Set.mem_univ ξ)
    exact Set.mem_iUnion.2 ⟨g ⟨e, he⟩, by rwa [h1]⟩
  · by_cases hk : ∃ e, g e = k
    · obtain ⟨e, rfl⟩ := hk
      rw [h1]
      exact hdiam e e.2
    · rw [h2 k hk, Metric.ediam_empty]
      exact zero_le

theorem iInf_ediam_le_iInf_level {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ0 : 0 < δ) :
    (⨅ (π : Set V) (_ : T.IsCutset π)
      (_ : ∀ e ∈ π, Metric.ediam (T.raysThrough e) ≤ ENNReal.ofReal δ),
        ∑' e : π, Metric.ediam (T.raysThrough (e : V)) ^ lam) ≤
      ⨅ (π : Set V) (_ : T.IsCutset π) (_ : ∀ e ∈ π, δ⁻¹ ≤ T.level e), ∑' e : π, T.powWeight lam e := by
  refine le_iInf fun π ↦ le_iInf₂ fun hπ hlev ↦ iInf_le_of_le π (iInf₂_le_of_le hπ (fun e he ↦ ?_)
    (ENNReal.tsum_le_tsum fun e ↦ ediam_rpow_le_powWeight hlam (hπ.ne_root e.2)))
  refine (ediam_raysThrough_le (hπ.ne_root he)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact inv_le_of_inv_le₀ hδ0 (hlev e he)

/-- For each cover by sets of diameter at most `δ` there is a cutset with edges `e` with `|e| ≥ 1 / δ` and an
arbitrarily small loss. -/
theorem iInf_level_le_hausdorffPre {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (⨅ (π : Set V) (_ : T.IsCutset π) (_ : ∀ e ∈ π, δ⁻¹ ≤ T.level e), ∑' e : π, T.powWeight lam e) ≤
      T.hausdorffPre lam δ := by
  refine le_iInf fun C ↦ le_iInf₂ fun hcover hdiam ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨ε, hε0, hε⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hη.ne') ℕ
  -- replace the sets in the cover by sets `U_e`
  have h1 : ∀ k : {k // (C k).Nonempty}, ∃ e, e ≠ T.root ∧ C k ⊆ T.raysThrough e ∧ δ⁻¹ ≤ T.level e ∧
      T.powWeight lam e ≤ Metric.ediam (C k) ^ lam + ε k := fun k ↦
    exists_raysThrough_of_ediam_le k.2 hδ0 hδ1 (hdiam k) hlam (hε0 k)
  choose e he0 he1 he2 he3 using h1
  have hsep : T.Separates (⋃ k, {e k}) := by
    refine (separates_iff_cover fun v hv ↦ ?_).2 (Set.eq_univ_of_forall fun ξ ↦ ?_)
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hv
      rw [Set.mem_singleton_iff.1 hk]
      exact he0 k
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ ξ)
      exact Set.mem_biUnion (Set.mem_iUnion.2 ⟨⟨k, ξ, hk⟩, rfl⟩) (he1 ⟨k, ξ, hk⟩ hk)
  -- remove the superfluous edges
  obtain ⟨π, hπsub, hπ⟩ := hsep.exists_isCutset_subset
  have hlev : ∀ v ∈ π, δ⁻¹ ≤ T.level v := fun v hv ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hπsub hv)
    rw [Set.mem_singleton_iff.1 hk]
    exact he2 k
  refine iInf_le_of_le π (iInf₂_le_of_le hπ hlev ?_)
  calc ∑' v : π, T.powWeight lam v ≤ ∑' v : (⋃ k, {e k} : Set V), T.powWeight lam v :=
        ENNReal.tsum_mono_subtype _ hπsub
    _ ≤ ∑' k, ∑' v : ({e k} : Set V), T.powWeight lam v := ENNReal.tsum_iUnion_le_tsum _ _
    _ = ∑' k, T.powWeight lam (e k) := tsum_congr fun k ↦ by rw [tsum_singleton]
    _ ≤ ∑' k : {k // (C k).Nonempty}, (Metric.ediam (C k) ^ lam + ε k) := ENNReal.tsum_le_tsum he3
    _ ≤ ∑' k, (Metric.ediam (C k) ^ lam + ε k) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun k ↦
          Metric.ediam (C k) ^ lam + ε k
    _ = ∑' k, Metric.ediam (C k) ^ lam + ∑' k, ε k := ENNReal.tsum_add
    _ ≤ _ := by gcongr

/-- **Formula (12)**, first equality, for `0 < δ < 1`: `ℋ_λ^δ(∂𝒯)` is the infimum of `∑_{e ∈ π} (diam U_e)^λ` over
all cutsets `π` with `diam U_e ≤ δ` for all `e ∈ π`. -/
theorem hausdorffPre_eq_iInf_ediam {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    T.hausdorffPre lam δ = ⨅ (π : Set V) (_ : T.IsCutset π)
      (_ : ∀ e ∈ π, Metric.ediam (T.raysThrough e) ≤ ENNReal.ofReal δ),
        ∑' e : π, Metric.ediam (T.raysThrough (e : V)) ^ lam :=
  (hausdorffPre_le_iInf_ediam hlam δ).antisymm
    ((iInf_ediam_le_iInf_level hlam hδ0).trans (iInf_level_le_hausdorffPre hlam hδ0 hδ1))

/-- **Formula (12)**, second equality, for `0 < δ < 1`: `ℋ_λ^δ(∂𝒯)` is the infimum of `∑_{e ∈ π} |e|^(-λ)` over all
cutsets `π` with `|e| ≥ 1 / δ` for all `e ∈ π`. -/
theorem hausdorffPre_eq_iInf_level {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    T.hausdorffPre lam δ =
      ⨅ (π : Set V) (_ : T.IsCutset π) (_ : ∀ e ∈ π, δ⁻¹ ≤ T.level e), ∑' e : π, T.powWeight lam e :=
  ((hausdorffPre_le_iInf_ediam hlam δ).trans (iInf_ediam_le_iInf_level hlam hδ0)).antisymm
    (iInf_level_le_hausdorffPre hlam hδ0 hδ1)

/-! ### The Hausdorff measure and the Hausdorff dimension -/

variable [MeasurableSpace T.Ray] [BorelSpace T.Ray]

/-- `ℋ_λ(∂𝒯) = lim_{δ ↓ 0} ℋ_λ^δ(∂𝒯)`, written as a supremum. -/
theorem hausdorffMeasure_eq_iSup {lam : ℝ} (hlam : 0 < lam) :
    μH[lam] (Set.univ : Set T.Ray) = ⨆ (δ : ℝ) (_ : 0 < δ), T.hausdorffPre lam δ := by
  have h1 : ∀ C : Set T.Ray, (⨆ _ : C.Nonempty, Metric.ediam C ^ lam) = Metric.ediam C ^ lam := by
    intro C
    rcases C.eq_empty_or_nonempty with rfl | hC
    · rw [Metric.ediam_empty, ENNReal.zero_rpow_of_pos hlam]
      simp
    · exact iSup_pos hC
  rw [Measure.hausdorffMeasure_apply]
  simp only [h1]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (iSup₂_le fun δ hδ ↦ ?_)
  · obtain ⟨δ, hδ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ r := by
      obtain ⟨δ, _, h2, h3⟩ := ENNReal.lt_iff_exists_real_btwn.1 hr
      exact ⟨δ, ENNReal.ofReal_pos.1 h2, h3.le⟩
    refine le_trans ?_ (le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) ↦ T.hausdorffPre lam δ) δ hδ)
    exact le_iInf fun C ↦ le_iInf₂ fun hC hdiam ↦ iInf_le_of_le C
      (iInf₂_le_of_le hC.ge (fun k ↦ (hdiam k).trans hδr) le_rfl)
  · refine le_trans ?_ (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
      ⨅ (C : ℕ → Set T.Ray) (_ : Set.univ ⊆ ⋃ k, C k) (_ : ∀ k, Metric.ediam (C k) ≤ r),
        ∑' k, Metric.ediam (C k) ^ lam) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ))
    exact le_iInf fun C ↦ le_iInf₂ fun hC hdiam ↦ iInf_le_of_le C
      (iInf₂_le_of_le (Set.univ_subset_iff.1 hC) hdiam le_rfl)

/-- For `λ > br_r(𝒯)` the `λ`-dimensional Hausdorff measure of the boundary is zero, by formula (12). -/
theorem hausdorffMeasure_eq_zero {lam : ℝ} (hlam : 0 < lam) (h : T.brr < ENNReal.ofReal lam) :
    μH[lam] (Set.univ : Set T.Ray) = 0 := by
  rw [hausdorffMeasure_eq_iSup hlam]
  refine iSup₂_eq_bot.2 fun δ hδ ↦ le_antisymm ?_ bot_le
  -- it is sufficient to consider small `δ`
  set δ' := min δ (1 / 2) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine (T.hausdorffPre_anti lam (min_le_left δ (1 / 2))).trans ?_
  rw [hausdorffPre_eq_iInf_level hlam hδ0 hδ1]
  refine le_of_forall_gt fun ε hε ↦ ?_
  -- a cutset with a small sum has only edges at high levels
  obtain ⟨π, hπ, hsum⟩ := exists_isCutset_of_minCut_eq_zero (minCut_powWeight_eq_zero h)
    (lt_min hε (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (inv_pos.2 hδ0) (-lam))))
  refine lt_of_le_of_lt ?_ (hsum.trans_le (min_le_left _ _))
  refine iInf_le_of_le π (iInf₂_le_of_le hπ (fun e he ↦ ?_) le_rfl)
  have hlev : (0 : ℝ) < T.level e := by exact_mod_cast T.level_pos_iff.2 (hπ.ne_root he)
  have h2 := (ENNReal.le_tsum (f := fun e : π ↦ T.powWeight lam e) ⟨e, he⟩).trans_lt
    (hsum.trans_le (min_le_right _ _))
  rw [powWeight, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (inv_pos.2 hδ0) _)] at h2
  by_contra! hlt
  exact absurd h2 (not_lt.2 (Real.rpow_le_rpow_of_nonpos hlev hlt.le (by linarith)))

/-- The lower bound `ℋ_λ(∂𝒯) ≥ inf_π ∑_{e ∈ π} |e|^(-λ)`, by formula (12). -/
theorem minCut_le_hausdorffMeasure {lam : ℝ} (hlam : 0 < lam) :
    T.minCut (T.powWeight lam) ≤ μH[lam] (Set.univ : Set T.Ray) := by
  rw [hausdorffMeasure_eq_iSup hlam]
  refine le_trans ?_ (le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) ↦ T.hausdorffPre lam δ) (1 / 2)
    (by norm_num))
  rw [hausdorffPre_eq_iInf_level hlam (by norm_num) (by norm_num)]
  exact le_iInf fun π ↦ le_iInf₂ fun hπ _ ↦ minCut_le hπ _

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
