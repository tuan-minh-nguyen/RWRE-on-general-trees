module

public import RWRETrees.Main.Criterion
public import RWRETrees.Reinforced.ComparisonWalks
public import RWRETrees.Reinforced.NonExplosion

/-! # The phase transition of the vertex-reinforced jump process

* `exists_isIGFamily`: independent random variables `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})` exist.
* `tendsto_weight_div_level`: the limit (62), `ℓ_v ℓ_{v⁻¹} / |v| → γ^2`.
* `tendsto_edgeLog_truncEnv`: `|e| log E[A_e^x] → x + x (2 x - 1) / γ^2` for the comparison walks.
* `IsVRJP.recurrence_transience`: Theorem 1.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {ℓ : V → ℝ} {γ : ℝ}

/-- Independent random variables `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})`, `v ≠ ρ`, exist. -/
theorem exists_isIGFamily (T : RootedTree V) (hℓ : ∀ v, 0 < ℓ v) :
    ∃ P : Measure (T.Edge → ℝ), IsProbabilityMeasure P ∧ IsIGFamily T ℓ P fun e ω ↦ ω e := by
  have hP : ∀ e : T.Edge, IsProbabilityMeasure (invGaussian 1 (ℓ e * ℓ (T.parent e))) := fun e ↦
    isProbabilityMeasure_invGaussian one_pos (mul_pos (hℓ _) (hℓ _))
  refine ⟨Measure.infinitePi fun e : T.Edge ↦ invGaussian 1 (ℓ e * ℓ (T.parent e)), inferInstance,
    fun e ↦ measurable_pi_apply e, ?_, fun e ↦ Measure.infinitePi_map_eval _ e⟩
  exact iIndepFun_infinitePi (X := fun (_ : T.Edge) (y : ℝ) ↦ y) fun _ ↦ measurable_id

/-! ### Limits over the levels -/

/-- If `n h → c` with `n → ∞`, then `n log(1 + h) → c`. -/
theorem tendsto_mul_log_one_add {α : Type*} {F : Filter α} {n h : α → ℝ} {c : ℝ}
    (hn : Tendsto n F atTop) (hh : Tendsto (fun a ↦ n a * h a) F (𝓝 c)) :
    Tendsto (fun a ↦ n a * Real.log (1 + h a)) F (𝓝 c) := by
  have h0 : Tendsto h F (𝓝 0) := by
    have h1 := hh.mul (tendsto_inv_atTop_zero.comp hn)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with a ha
    simp only [Function.comp_apply]
    field_simp
  have h1 : Tendsto (fun a ↦ dslope Real.log 1 (1 + h a)) F (𝓝 1) := by
    have h2 : ContinuousAt (dslope Real.log 1) 1 :=
      continuousAt_dslope_same.2 (Real.hasDerivAt_log one_ne_zero).differentiableAt
    have h3 : Tendsto (fun a ↦ 1 + h a) F (𝓝 1) := by
      have h4 := h0.const_add 1
      rwa [add_zero] at h4
    have h5 := h2.tendsto.comp h3
    rw [dslope_same, Real.deriv_log, inv_one] at h5
    exact h5
  have h2 := hh.mul h1
  rw [mul_one] at h2
  refine h2.congr fun a ↦ ?_
  have h3 := sub_smul_dslope Real.log 1 (1 + h a)
  rw [Real.log_one, sub_zero, add_sub_cancel_left, smul_eq_mul] at h3
  rw [mul_assoc, h3]

theorem tendsto_level_parent_div :
    Tendsto (fun v ↦ (T.level (T.parent v) : ℝ) / T.level v) (comap T.level atTop) (𝓝 1) := by
  have h1 : Tendsto (fun v ↦ 1 - ((T.level v : ℝ))⁻¹) (comap T.level atTop) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_level_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 1)] with v hv
  have h2 := T.level_parent_add_one (T.level_pos_iff.1 hv)
  have h3 : (T.level v : ℝ) = T.level (T.parent v) + 1 := by exact_mod_cast h2.symm
  have h4 : (T.level v : ℝ) ≠ 0 := by
    have : (0 : ℝ) < T.level v := by exact_mod_cast hv
    exact this.ne'
  field_simp
  linarith

/-- **The limit (62)**: `ℓ_v ℓ_{v⁻¹} / |v| → γ^2`. -/
theorem tendsto_weight_div_level
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) :
    Tendsto (fun v ↦ ℓ v * ℓ (T.parent v) / T.level v) (comap T.level atTop) (𝓝 (γ ^ 2)) := by
  have h1 := (hlim.mul (hlim.comp tendsto_parent)).mul
    ((Real.continuous_sqrt.tendsto 1).comp (tendsto_level_parent_div (T := T)))
  rw [Real.sqrt_one, mul_one, ← sq] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_parent_ne_root (T := T)] with v hv
  have hv0 : v ≠ T.root := fun h ↦ hv (by rw [h, T.parent_root])
  have h2 : (0 : ℝ) < T.level v := by exact_mod_cast T.level_pos_iff.2 hv0
  have h3 : (0 : ℝ) < T.level (T.parent v) := by exact_mod_cast T.level_pos_iff.2 hv
  have h4 := (Real.sqrt_pos.2 h2).ne'
  have h5 := (Real.sqrt_pos.2 h3).ne'
  simp only [Function.comp_apply]
  rw [Real.sqrt_div h3.le]
  have h6 : √(T.level v : ℝ) * √(T.level v : ℝ) = T.level v := Real.mul_self_sqrt h2.le
  have key : ∀ a b s t L : ℝ, s ≠ 0 → t ≠ 0 → s * s = L → a / s * (b / t) * (t / s) * L = a * b := by
    intro a b s t L hs ht hL
    rw [← hL]
    field_simp
  rw [eq_div_iff h2.ne']
  exact key _ _ _ _ _ h4 h5 h6

/-- A positive function on the edges with a positive limit is bounded from above and from below. -/
theorem exists_bounds_of_tendsto {f : V → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ v, v ≠ T.root → 0 < f v)
    (h : Tendsto f (comap T.level atTop) (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, v ≠ T.root → f v ≤ C ∧ 1 ≤ C * f v := by
  classical
  have h1 := (h.eventually (gt_mem_nhds (by linarith : c < 2 * c))).and
    (h.eventually (lt_mem_nhds (half_lt_self hc)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_level_iff.1 h1)
  set s := (T.finite_level_lt N).toFinset with hs
  refine ⟨2 * c + 2 / c + ∑ v ∈ s, (|f v| + |f v|⁻¹), by positivity, fun v hv ↦ ?_⟩
  have hfv := hf v hv
  have hsum : 0 ≤ ∑ v ∈ s, (|f v| + |f v|⁻¹) := by positivity
  by_cases hvN : T.level v < N
  · have h2 : |f v| + |f v|⁻¹ ≤ ∑ v ∈ s, (|f v| + |f v|⁻¹) :=
      Finset.single_le_sum (f := fun v ↦ |f v| + |f v|⁻¹) (fun v _ ↦ by positivity)
        ((T.finite_level_lt N).mem_toFinset.2 hvN)
    rw [abs_of_pos hfv] at h2
    have h3 : 0 < (f v)⁻¹ := inv_pos.2 hfv
    have h4 : 0 < 2 * c + 2 / c := by positivity
    refine ⟨by linarith, ?_⟩
    calc 1 = (f v)⁻¹ * f v := (inv_mul_cancel₀ hfv.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hfv.le
  · obtain ⟨h2, h3⟩ := hN (T.level v) (not_lt.1 hvN) v rfl
    have h4 : 0 < 2 / c := by positivity
    refine ⟨by linarith, ?_⟩
    calc 1 = 2 / c * (c / 2) := by field_simp
      _ ≤ 2 / c * f v := mul_le_mul_of_nonneg_left h3.le h4.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hfv.le

/-! ### The exponents of the comparison walks -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : Ω → V → ℝ} {m : ℝ → ℝ}
  {hT : ∀ v, (T.nbrs v).Nonempty} {hm : IsTruncation m}

/-- For the comparison walks, `|e| log E[A_e^x] → x + x (2 x - 1) / γ^2` as `|e| → ∞`. -/
theorem tendsto_edgeLog_truncEnv (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) (hΛm : Measurable Λ)
    (hlaw : ∀ v, v ≠ T.root → P.map (fun ω ↦ Λ ω v) = invGaussian 1 (ℓ v * ℓ (T.parent v)))
    (hpos : ∀ᵐ ω ∂P, ∀ v, 0 < Λ ω v) (x : ℝ) :
    Tendsto (edgeLog P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x) (comap T.level atTop)
      (𝓝 ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal)) := by
  obtain ⟨C, hC0, hC⟩ := hm.exists_integral x
  have hlev : Tendsto (fun v ↦ (T.level v : ℝ)) (comap T.level atTop) atTop := tendsto_level_atTop
  have hq := tendsto_weight_div_level hlim
  have hγ2 : 0 < γ ^ 2 := by positivity
  -- the parameters `λ_v = ℓ_v ℓ_{v⁻¹}` tend to infinity
  set lam₀ : V → ℝ := fun v ↦ ℓ v * ℓ (T.parent v) with hlam₀
  have hlam : Tendsto lam₀ (comap T.level atTop) atTop := by
    have h1 := hq.pos_mul_atTop hγ2 hlev
    refine h1.congr' ?_
    filter_upwards [hlev.eventually (eventually_gt_atTop 0)] with v hv
    simp only [hlam₀]
    field_simp
  set I : V → ℝ := fun v ↦ ∫ y, m y ^ (2 * x) ∂invGaussian 1 (lam₀ v) with hI
  -- `λ_v (I_v - 1) → x (2 x - 1)`
  have h1 : Tendsto (fun v ↦ lam₀ v * (I v - 1)) (comap T.level atTop) (𝓝 (x * (2 * x - 1))) := by
    have h2 : Tendsto (fun v ↦ C * (lam₀ v)⁻¹) (comap T.level atTop) (𝓝 0) := by
      have h3 := (tendsto_inv_atTop_zero.comp hlam).const_mul C
      rwa [mul_zero] at h3
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun v ↦ dist_nonneg) ?_ h2
    filter_upwards [hlam.eventually (eventually_ge_atTop 1)] with v hv
    have hv0 : 0 < lam₀ v := by linarith
    have h4 := (hC (lam₀ v) hv).2
    rw [Real.dist_eq]
    have h5 : lam₀ v * (I v - 1) - x * (2 * x - 1) =
        lam₀ v * (I v - (1 + x * (2 * x - 1) / lam₀ v)) := by
      field_simp
      ring
    rw [h5, abs_mul, abs_of_pos hv0]
    calc lam₀ v * |I v - (1 + x * (2 * x - 1) / lam₀ v)| ≤ lam₀ v * (C / lam₀ v ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hv0.le
      _ = C * (lam₀ v)⁻¹ := by field_simp
  -- `|v| (I_v - 1) → x (2 x - 1) / γ^2`
  have h2 : Tendsto (fun v ↦ (T.level v : ℝ) * (I v - 1)) (comap T.level atTop)
      (𝓝 (x * (2 * x - 1) / γ ^ 2)) := by
    refine (h1.div hq hγ2.ne').congr' ?_
    filter_upwards [hlam.eventually (eventually_ge_atTop 1), hlev.eventually (eventually_gt_atTop 0)]
      with v hv hv'
    have hv0 : lam₀ v ≠ 0 := by
      have : 0 < lam₀ v := by linarith
      exact this.ne'
    change lam₀ v * (I v - 1) / (lam₀ v / T.level v) = _
    field_simp
  have h3 := tendsto_mul_log_one_add hlev h2
  -- `|v| (|v| / |v⁻¹| - 1) → 1`
  have h4 : Tendsto (fun v ↦ (T.level v : ℝ) * ((T.level v : ℝ) / T.level (T.parent v) - 1))
      (comap T.level atTop) (𝓝 1) := by
    have h5 := (tendsto_level_parent_div (T := T)).inv₀ one_ne_zero
    rw [inv_one] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_parent_ne_root (T := T)] with v hv
    have hv0 : v ≠ T.root := fun h ↦ hv (by rw [h, T.parent_root])
    have h6 : (T.level v : ℝ) = T.level (T.parent v) + 1 := by
      exact_mod_cast (T.level_parent_add_one hv0).symm
    have h7 : (0 : ℝ) < T.level (T.parent v) := by exact_mod_cast T.level_pos_iff.2 hv
    rw [inv_div]
    have h8 : (T.level v : ℝ) / T.level (T.parent v) - 1 = 1 / T.level (T.parent v) := by
      rw [h6]
      field_simp
      ring
    rw [h8]
    ring
  have h5 := tendsto_mul_log_one_add hlev h4
  have h6 : Tendsto (fun v ↦ x * ((T.level v : ℝ) *
      Real.log (1 + ((T.level v : ℝ) / T.level (T.parent v) - 1))) +
        (T.level v : ℝ) * Real.log (1 + (I v - 1))) (comap T.level atTop)
          (𝓝 (x + x * (2 * x - 1) / γ ^ 2)) := by
    have h7 := (h5.const_mul x).add h3
    rwa [mul_one] at h7
  have hI1 : Tendsto I (comap T.level atTop) (𝓝 1) := by
    have h7 : Tendsto (fun v ↦ I v - 1) (comap T.level atTop) (𝓝 0) := by
      have h8 := h2.mul (tendsto_inv_atTop_zero.comp hlev)
      rw [mul_zero] at h8
      refine h8.congr' ?_
      filter_upwards [hlev.eventually (eventually_gt_atTop 0)] with v hv
      simp only [Function.comp_apply]
      field_simp
    have h8 := h7.add_const 1
    simpa using h8
  refine ((continuous_coe_real_ereal.tendsto _).comp h6).congr' ?_
  filter_upwards [hlam.eventually (eventually_ge_atTop 1), eventually_parent_ne_root (T := T),
    hI1.eventually (lt_mem_nhds zero_lt_one)] with e he1 he hIe
  have he0 : e ≠ T.root := fun h ↦ he (by rw [h, T.parent_root])
  have h7 : (0 : ℝ) < T.level e := by exact_mod_cast T.level_pos_iff.2 he0
  have h8 : (0 : ℝ) < T.level (T.parent e) := by exact_mod_cast T.level_pos_iff.2 he
  have h9 : (0 : ℝ) < T.level e / T.level (T.parent e) := by positivity
  rw [Function.comp_apply, edgeLog, edgeMoment_truncEnv hΛm he1 he (hlaw e he0) hpos x,
    ENNReal.log_ofReal_of_pos (mul_pos (Real.rpow_pos_of_pos h9 x) hIe), ← EReal.coe_coe_eq_natCast,
    ← EReal.coe_mul, EReal.coe_eq_coe_iff, Real.log_mul (Real.rpow_pos_of_pos h9 x).ne' hIe.ne',
    Real.log_rpow h9, add_sub_cancel, add_sub_cancel]
  ring

/-- `sup_{x ∈ [0, 1]} (x - φ(x)) = 1 / (8 γ^2)` for `φ(x) = x + x (2 x - 1) / γ^2`. -/
theorem iSup_sub_eq_vrjp (hγ : 0 < γ) :
    ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal)) =
      ((1 / (8 * γ ^ 2) : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x _ ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h1 : 1 / (8 * γ ^ 2) - (x - (x + x * (2 * x - 1) / γ ^ 2)) = 2 * (x - 1 / 4) ^ 2 / γ ^ 2 := by
      field_simp
      ring
    have h2 : 0 ≤ 2 * (x - 1 / 4) ^ 2 / γ ^ 2 := by positivity
    linarith
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) ↦
      ((x : EReal) - ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal))) (1 / 4) ⟨by norm_num, by norm_num⟩)
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
    field_simp
    ring

/-! ### The comparison of the conductances -/

/-- **The bounds (63)**: `C⁻¹ c_1(e) ≤ c(e) ≤ C c_2(e)`. -/
theorem exists_cond_bounds (hℓ : ∀ v, 0 < ℓ v) (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) :
    ∃ C : ℝ, ∀ lam : V → ℝ, (∀ v, 0 < lam v) → ∀ v, v ≠ T.root →
      truncCond T (fun y ↦ min y 2) lam v ≤ C * vrjpCond T ℓ lam v ∧
        vrjpCond T ℓ lam v ≤ C * truncCond T (fun y ↦ max y (1 / 2)) lam v := by
  have hf : ∀ v, v ≠ T.root → 0 < ℓ v * ℓ (T.parent v) / T.level v := fun v hv ↦
    div_pos (mul_pos (hℓ v) (hℓ _)) (by exact_mod_cast T.level_pos_iff.2 hv)
  obtain ⟨C, hC0, hC⟩ := exists_bounds_of_tendsto (T := T) (by positivity : 0 < γ ^ 2) hf
    (tendsto_weight_div_level hlim)
  refine ⟨2 * C, fun lam hlam v hv ↦ ?_⟩
  have hv0 : (0 : ℝ) < T.level v := by exact_mod_cast T.level_pos_iff.2 hv
  obtain ⟨h1, h2⟩ := hC v hv
  have h3 : (T.level v : ℝ) ≤ C * (ℓ v * ℓ (T.parent v)) := by
    rw [← mul_div_assoc, le_div_iff₀ hv0, one_mul] at h2
    exact h2
  have h4 : ℓ v * ℓ (T.parent v) ≤ C * T.level v := (div_le_iff₀ hv0).1 h1
  have hl := hlam v
  have hℓℓ : 0 < ℓ v * ℓ (T.parent v) := mul_pos (hℓ v) (hℓ _)
  rw [truncCond, truncCond, vrjpCond, T.prod_path_of_ne_root hv, T.prod_path_of_ne_root hv]
  constructor
  · -- `min(y, 2)^2 ≤ 2 y`
    have h5 : min (lam v) 2 ^ 2 ≤ 2 * lam v := by
      rcases le_total (lam v) 2 with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        linarith
    have h6 : ∏ u ∈ T.path (T.parent v), min (lam u) 2 ^ 2 ≤ ∏ u ∈ T.path (T.parent v), lam u ^ 2 :=
      Finset.prod_le_prod (fun u _ ↦ sq_nonneg _) fun u _ ↦
        pow_le_pow_left₀ (lt_min (hlam u) two_pos).le (min_le_left _ _) 2
    calc (T.level v : ℝ) * ((∏ u ∈ T.path (T.parent v), min (lam u) 2 ^ 2) * min (lam v) 2 ^ 2)
        ≤ C * (ℓ v * ℓ (T.parent v)) * ((∏ u ∈ T.path (T.parent v), lam u ^ 2) * (2 * lam v)) := by
          gcongr
      _ = _ := by ring
  · -- `y ≤ 2 max(y, 1/2)^2`
    have h5 : lam v ≤ 2 * max (lam v) (1 / 2) ^ 2 := by
      rcases le_total (1 / 2) (lam v) with h | h
      · rw [max_eq_left h]
        nlinarith
      · rw [max_eq_right h]
        linarith
    have h6 : ∏ u ∈ T.path (T.parent v), lam u ^ 2 ≤
        ∏ u ∈ T.path (T.parent v), max (lam u) (1 / 2) ^ 2 :=
      Finset.prod_le_prod (fun u _ ↦ sq_nonneg _) fun u _ ↦
        pow_le_pow_left₀ (hlam u).le (le_max_left _ _) 2
    calc ℓ v * ℓ (T.parent v) * lam v * ∏ u ∈ T.path (T.parent v), lam u ^ 2
        ≤ C * T.level v * (2 * max (lam v) (1 / 2) ^ 2) *
            ∏ u ∈ T.path (T.parent v), max (lam u) (1 / 2) ^ 2 := by
          gcongr
      _ = _ := by ring

/-! ### Theorem 1.6 -/

variable [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] {Ω' : Type*}
  [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {Z : ℝ → Ω' → V} {X : ℕ → Ω' → V}
  {S : ℕ → Ω' → ℝ}

/-- The phase transition for the sequence of the positions of the vertex-reinforced jump process. -/
theorem IsVRJP.recurrence_transience_pos (h : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v) (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) :
    (T.brr < ENNReal.ofReal (1 / (8 * γ ^ 2)) → ∀ᵐ y ∂μ, ∀ v, ∃ᶠ n in atTop, X n y = v) ∧
    (ENNReal.ofReal (1 / (8 * γ ^ 2)) < T.brr → ∀ᵐ y ∂μ, ∀ v, ∀ᶠ n in atTop, X n y ≠ v) := by
  have := T.countable
  have hT : ∀ v, (T.nbrs v).Nonempty := fun v ↦ by
    by_cases hv : v = T.root
    · subst hv
      rw [T.nbrs_root, ← T.levelSet_one]
      exact T.levelSet_nonempty 1
    · exact ⟨_, T.parent_mem_nbrs hv⟩
  obtain ⟨P, hP, hΛ⟩ := exists_isIGFamily T hℓ
  -- the walk with the conductances (61)
  set env := condEnv T hT (randomCond T ℓ fun e (ω : T.Edge → ℝ) ↦ ω e) (randomCond_pos hℓ _) with henv
  have henvm : ∀ v u, Measurable fun ω ↦ (env ω).prob v u :=
    measurable_condEnv (measurable_randomCond hΛ)
  have hlaw := h.map_pos_eq_annealedLaw hℓ hT hΛ
  have hXm : Measurable fun y n ↦ X n y := measurable_pi_iff.2 h.measurable_pos
  have htransfer : ∀ {p : (ℕ → V) → Prop}, MeasurableSet {y | p y} →
      (∀ᵐ ω ∂P, ∀ᵐ y ∂(env ω).law T.root, p y) → ∀ᵐ y ∂μ, p fun n ↦ X n y := by
    intro p hp hp'
    have h1 := ae_annealedLaw henvm hp hp'
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  obtain ⟨C, hC⟩ := exists_cond_bounds (T := T) hℓ hγ hlim
  have hthr : ((1 / (8 * γ ^ 2) : ℝ) : EReal) = ((ENNReal.ofReal (1 / (8 * γ ^ 2)) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  -- the criterion for the comparison walks
  have hcrit : ∀ (m : ℝ → ℝ) (hm : IsTruncation m),
      (ENNReal.ofReal (1 / (8 * γ ^ 2)) < T.brr →
        ∀ᵐ ω ∂P, (truncEnv T hT m hm (extendEdge T ω)).IsTransient) ∧
      (T.brr < ENNReal.ofReal (1 / (8 * γ ^ 2)) →
        ∀ᵐ ω ∂P, (truncEnv T hT m hm (extendEdge T ω)).IsRecurrent) := by
    intro m hm
    have hR : IsRandomEnv P fun ω ↦ truncEnv T hT m hm (extendEdge T ω) :=
      isRandomEnv_truncEnv hΛ.measurable_extend hΛ.indep_extend
    have hφ := fun x ↦ tendsto_edgeLog_truncEnv (hT := hT) (hm := hm) hγ hlim hΛ.measurable_extend
      hΛ.law_extend hΛ.ae_pos x
    have h1 := hR.sharp_criterion (φ := fun x ↦ ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal))
      (fun x _ ↦ EReal.coe_lt_top _) fun x _ ↦
        ⟨lowerPhi_eq_of_tendsto (hφ x), upperPhi_eq_of_tendsto (hφ x)⟩
    rw [iSup_sub_eq_vrjp hγ, hthr, EReal.coe_ennreal_lt_coe_ennreal_iff,
      EReal.coe_ennreal_lt_coe_ennreal_iff] at h1
    exact h1
  refine ⟨fun hbr ↦ ?_, fun hbr ↦ ?_⟩
  · -- the walk with the larger conductances `c_2` is recurrent
    refine htransfer measurableSet_forall_frequently ?_
    filter_upwards [(hcrit _ isTruncation_max).2 hbr, hΛ.ae_pos] with ω hω hω'
    have h1 : ¬(env ω).IsTransient := fun hT' ↦ by
      refine Env.IsTransient.not_isRecurrent (hT'.of_le (condEnv_hasConductance ω)
        (randomCond_pos hℓ _ ω) (truncEnv_hasConductance (extendEdge T ω))
        (truncCond_pos isTruncation_max (posValue_pos _)) (K := C) fun v hv ↦ ?_) hω
      exact (hC _ (posValue_pos _) v hv).2
    exact ((env ω).not_isTransient_iff (condEnv_pos ω)).1 h1 T.root
  · -- the walk with the smaller conductances `c_1` is transient
    refine htransfer measurableSet_forall_eventually ?_
    filter_upwards [(hcrit _ isTruncation_min).1 hbr] with ω hω
    have h1 : (env ω).IsTransient := hω.of_le (truncEnv_hasConductance (extendEdge T ω))
      (truncCond_pos isTruncation_min (posValue_pos _)) (condEnv_hasConductance ω)
      (randomCond_pos hℓ _ ω) (K := C) fun v hv ↦ (hC _ (posValue_pos _) v hv).1
    exact h1 T.root

/-- **Theorem 1.6.** Assume that `br(𝒯) < ∞` and that `max_{|v| = n} |ℓ_v / √n - γ| → 0` for some `γ > 0`.
Then the vertex-reinforced jump process `Z` is almost surely recurrent if `br_r(𝒯) < 1 / (8 γ^2)`, i.e. it
visits every vertex at arbitrarily large times, and it is almost surely transient if
`br_r(𝒯) > 1 / (8 γ^2)`, i.e. it does not visit any given vertex after some time. -/
theorem IsVRJP.recurrence_transience (h : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v) (hbr : T.br < ∞)
    (hγ : 0 < γ)
    (hlim : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n → |ℓ v / √n - γ| ≤ ε) :
    (T.brr < ENNReal.ofReal (1 / (8 * γ ^ 2)) → ∀ᵐ y ∂μ, ∀ v, ∀ t, ∃ s ≥ t, Z s y = v) ∧
    (ENNReal.ofReal (1 / (8 * γ ^ 2)) < T.brr → ∀ᵐ y ∂μ, ∀ v, ∃ t, ∀ s ≥ t, Z s y ≠ v) := by
  have hlim' : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ) := by
    refine tendsto_level_iff.2 fun ε hε ↦ (hlim ε hε).mono fun n hn v hv ↦ ?_
    rw [hv]
    exact hn v hv
  -- the process is non-explosive
  have hexp : ∀ᵐ y ∂μ, Tendsto (fun n ↦ jumpTime (fun k ↦ S k y) n) atTop atTop := by
    refine h.nonexplosive hℓ hbr fun ε hε ↦ ?_
    have h1 : ∀ᶠ n : ℕ in atTop, (γ + 1) / ε ≤ √(n : ℝ) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
    filter_upwards [hlim 1 one_pos, h1, eventually_gt_atTop 0] with n hn hn1 hn0 v hv
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h2
    have h4 := (abs_le.1 (hn v hv)).2
    have h5 : ℓ v ≤ (γ + 1) * √(n : ℝ) := by
      rw [← div_le_iff₀ h3]
      linarith
    have h6 : γ + 1 ≤ ε * √(n : ℝ) := by
      rw [div_le_iff₀ hε] at hn1
      linarith
    calc ℓ v ≤ (γ + 1) * √(n : ℝ) := h5
      _ ≤ ε * √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right h6 h3.le
      _ = ε * n := by rw [mul_assoc, Real.mul_self_sqrt h2.le]
  obtain ⟨h1, h2⟩ := h.recurrence_transience_pos hℓ hγ hlim'
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · filter_upwards [h1 hb, hexp, h.time_pos, h.path] with y hy hyτ hyS hyZ v t
    obtain ⟨n, hn, hnv⟩ := ((hy v).and_eventually (hyτ.eventually (eventually_ge_atTop t))).exists
    refine ⟨jumpTime (fun k ↦ S k y) n, hnv, ?_⟩
    rw [hyZ n _ le_rfl (jumpTime_strictMono (s := fun k ↦ S k y) hyS (Nat.lt_succ_self n))]
    exact hn
  · filter_upwards [h2 hb, hexp, h.time_pos, h.path] with y hy hyτ hyS hyZ v
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hy v)
    refine ⟨jumpTime (fun k ↦ S k y) N, fun s hs ↦ ?_⟩
    -- the number of jumps up to time `s`
    have hmono := jumpTime_strictMono (s := fun k ↦ S k y) hyS
    have hex : ∃ n, s < jumpTime (fun k ↦ S k y) (n + 1) := by
      obtain ⟨n, hn⟩ := (hyτ.eventually (eventually_gt_atTop s)).exists
      exact ⟨n, hn.trans (hmono (Nat.lt_succ_self n))⟩
    classical
    have h3 := Nat.find_spec hex
    have h4 : N ≤ Nat.find hex := by
      by_contra! h5
      exact absurd (hs.trans_lt h3) (not_lt.2 (hmono.monotone h5))
    have h5 : jumpTime (fun k ↦ S k y) (Nat.find hex) ≤ s := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h6 | h6
      · have h7 : N = 0 := by omega
        rw [h6, ← h7]
        exact hs
      · have h7 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
        have h8 : Nat.find hex - 1 + 1 = Nat.find hex := by omega
        rw [h8] at h7
        exact not_lt.1 h7
    rw [hyZ _ s h5 h3]
    exact hN _ h4

end RWRETrees
