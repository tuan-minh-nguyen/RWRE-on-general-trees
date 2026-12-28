module

public import StatementCheck.Drift

/-! # Random environments with Gaussian logarithms

This file contains the proofs for the example after Theorem 1.4 of the manuscript, which is stated in
`Examples.lean`.

* `HasGaussianLogs`: for the edges with `|e| ≥ 2` the random variable `B_e = log A_e` has the normal
  distribution with mean `-α / |e|` and variance `w_{|e|}`, and for the edges with `|e| = 1` its variance is
  finite.
* If `∑_n w_n < ∞`, then such an environment satisfies Assumption 1.3. If `limsup_n n w_n = ∞`, then
  `φ̄(x) = ∞` for `x ≠ 0`, and `q̄ ≤ 0`.
* `gaussianEnv`: an environment with this property. At the root the walk chooses a neighbour with equal
  probabilities. At a vertex `v ≠ ρ` it moves to the child `u` with a probability proportional to
  `exp (m_u + s_u y_{v,u})`, and to the parent with a probability proportional to `1`. The random variables
  `y_{v,u}` are independent and have the standard normal distribution. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal NNReal Topology Nat

namespace StatementCheck

/-! ### Moments of the standard normal distribution -/

theorem integral_exp_add_exp_neg_gaussian :
    Integrable (fun y : ℝ ↦ Real.exp y + Real.exp (-y)) (gaussianReal 0 1) ∧
      ∫ y, (Real.exp y + Real.exp (-y)) ∂gaussianReal 0 1 = 2 * Real.exp (1 / 2) := by
  have h1 : Integrable (fun y : ℝ ↦ Real.exp y) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have h2 : Integrable (fun y : ℝ ↦ Real.exp (-y)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
  have h4 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-1)
  simp only [mgf, id_eq, one_mul, neg_mul, zero_mul, zero_add, NNReal.coe_one, one_pow, even_two,
    Even.neg_pow] at h3 h4
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, h3, h4]
  ring

theorem abs_integral_pow_gaussian (j : ℕ) : Integrable (fun y : ℝ ↦ y ^ j) (gaussianReal 0 1) ∧
    |∫ y, y ^ j ∂gaussianReal 0 1| ≤ 2 * Real.exp (1 / 2) * j ! := by
  obtain ⟨h1, h2⟩ := integral_exp_add_exp_neg_gaussian
  have h3 : ∀ y : ℝ, ‖y ^ j‖ ≤ j ! * (Real.exp y + Real.exp (-y)) := fun y ↦ by
    have h4 := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) j
    have h5 : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    rw [div_le_iff₀ h5] at h4
    rw [Real.norm_eq_abs, abs_pow, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (Real.exp_abs_le y) h5.le)
  refine ⟨(h1.const_mul _).mono' (by fun_prop) (Eventually.of_forall h3), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h1.const_mul (j ! : ℝ)) (Eventually.of_forall h3)).trans_eq ?_
  rw [integral_const_mul, h2]
  ring

/-- The moments of a random variable `X` that has the normal distribution with mean `m` and variance `w`. -/
theorem moments_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m w : ℝ} (hw : 0 ≤ w) (hX : P.map X = gaussianReal m w.toNNReal) :
    ∫ ω, X ω ∂P = m ∧ Var[X; P] = w ∧ eVar[X; P] = ENNReal.ofReal w ∧
    ∀ j : ℕ, Integrable (fun ω ↦ (X ω - m) ^ j) P ∧
      |∫ ω, (X ω - m) ^ j ∂P| ≤ √w ^ j * (2 * Real.exp (1 / 2) * j !) := by
  have hlaw : HasLaw X (gaussianReal m w.toNNReal) P :=
    ⟨AEMeasurable.of_map_ne_zero (by rw [hX]; exact IsProbabilityMeasure.ne_zero _), hX⟩
  have hvar : Var[X; P] = w := by
    rw [hlaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hw]
  have hmem : MemLp X 2 P := by
    have h1 := memLp_id_gaussianReal (μ := m) (v := w.toNNReal) 2
    rw [← hlaw.map_eq] at h1
    exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).1 h1
  refine ⟨?_, hvar, ?_, fun j ↦ ?_⟩
  · rw [hlaw.integral_eq, integral_id_gaussianReal]
  · rw [← hvar, ofReal_variance hmem]
  · -- `X` has the law of `m + √w y`, where `y` has the standard normal distribution
    obtain ⟨h3, h4⟩ := abs_integral_pow_gaussian j
    have h1 : HasLaw (fun y : ℝ ↦ m + √w * y) (gaussianReal m w.toNNReal) (gaussianReal 0 1) := by
      have h := gaussianReal_const_add
        (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√w)) m
      rw [mul_zero, zero_add, mul_one] at h
      have h2 : (.mk (√w ^ 2) (sq_nonneg _) : ℝ≥0) = w.toNNReal := by
        refine NNReal.coe_injective ?_
        rw [Real.coe_toNNReal _ hw]
        exact Real.sq_sqrt hw
      rwa [h2] at h
    have h5 : (fun y : ℝ ↦ (y - m) ^ j) ∘ (fun y : ℝ ↦ m + √w * y) = fun y ↦ √w ^ j * y ^ j := by
      funext y
      simp only [Function.comp_apply, add_sub_cancel_left, mul_pow]
    have h6 : Integrable (fun y : ℝ ↦ (y - m) ^ j) (gaussianReal m w.toNNReal) := by
      rw [← h1.map_eq]
      refine (integrable_map_measure (by fun_prop) h1.aemeasurable).2 ?_
      rw [h5]
      exact h3.const_mul _
    constructor
    · rw [← hlaw.map_eq] at h6
      exact (integrable_map_measure (g := fun y : ℝ ↦ (y - m) ^ j) (by fun_prop) hlaw.aemeasurable).1 h6
    · rw [show ∫ ω, (X ω - m) ^ j ∂P = ∫ y, (y - m) ^ j ∂gaussianReal m w.toNNReal from
        hlaw.integral_comp (f := fun y : ℝ ↦ (y - m) ^ j) (by fun_prop),
        ← h1.integral_comp (f := fun y : ℝ ↦ (y - m) ^ j) (by fun_prop), h5, integral_const_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ √w ^ j)]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The exponential moments of a random variable with a normal distribution. -/
theorem lintegral_exp_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {m w : ℝ} (hw : 0 ≤ w) (hX : P.map X = gaussianReal m w.toNNReal)
    (x : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (x * X ω)) ∂P =
      ENNReal.ofReal (Real.exp (m * x + w * x ^ 2 / 2)) := by
  have hXm : AEMeasurable X P := AEMeasurable.of_map_ne_zero (by
    rw [hX]; exact IsProbabilityMeasure.ne_zero _)
  have h2 := mgf_gaussianReal hX x
  have h3 : Integrable (fun ω ↦ Real.exp (x * X ω)) P := by
    have h4 := integrable_exp_mul_gaussianReal (μ := m) (v := w.toNNReal) x
    rw [← hX] at h4
    exact (integrable_map_measure (g := fun y : ℝ ↦ Real.exp (x * y)) (by fun_prop) hXm).1 h4
  rw [mgf, Real.coe_toNNReal _ hw] at h2
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun y ↦ (Real.exp_pos _).le), h2]

/-! ### Environments with Gaussian logarithms -/

/-- For each edge `e` with `|e| ≥ 2` the random variable `B_e` has the normal distribution with mean
`-α / |e|` and variance `w_{|e|}`, and for `|e| = 1` the variance of `B_e` is finite. -/
structure HasGaussianLogs {V Ω : Type*} (G : SimpleGraph V) (ρ : V) [MeasurableSpace Ω] (P : Measure Ω)
    (env : Ω → V → V → ℝ) (α : ℝ) (w : ℕ → ℝ) : Prop where
  law : ∀ v, 2 ≤ G.dist ρ v →
    P.map (logRatio G ρ env v) = gaussianReal (-α / G.dist ρ v) (w (G.dist ρ v)).toNNReal
  evariance_lt_top : ∀ v, G.dist ρ v = 1 → eVar[logRatio G ρ env v; P] < ∞

theorem tendsto_const_div_log {C : ℝ≥0∞} (hC : C ≠ ∞) :
    Tendsto (fun n : ℕ ↦ C / ENNReal.ofReal (Real.log n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log n)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := ENNReal.Tendsto.const_div (a := C) h1 (Or.inr hC)
  rwa [ENNReal.div_top] at h2

section General

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V} (h : Represents T G) {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {env : Ω → V → V → ℝ} {α : ℝ} {w : ℕ → ℝ}
  (hE : HasGaussianLogs G T.root P env α w) (hw : ∀ n, 0 ≤ w n)

namespace HasGaussianLogs

include hE hw

/-! ### Assumption 1.3 -/

theorem meanCondition : MeanCondition G T.root P env α := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1 : ∀ v : {v // G.dist T.root v = n}, |(n : ℝ) * ∫ y, logRatio G T.root env v y ∂P + α| = 0 :=
    fun v ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by
        have : 0 < n := by omega
        exact_mod_cast this.ne'
      rw [(moments_of_map_eq_gaussianReal (hw _) (hE.law v (by rw [v.2]; exact hn))).1, v.2,
        mul_div_cancel₀ _ hn0, neg_add_cancel, abs_zero]
  simp only [h1]
  exact Real.iSup_const_zero.symm

theorem momentCondition (hlim : Tendsto w atTop (𝓝 0)) : MomentCondition G T.root P env := by
  intro δ hδ
  have hδ' : 0 < δ⁻¹ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hδ')
  refine ⟨max N 2, δ ^ 2 * (2 * Real.exp (1 / 2)), by positivity, fun v hv j hj ↦ ?_⟩
  obtain ⟨h1, h2, -, h3⟩ := moments_of_map_eq_gaussianReal (hw _) (hE.law v ((le_max_right _ _).trans hv))
  rw [h1, h2]
  refine ⟨(h3 j).1, (h3 j).2.trans ?_⟩
  set σ := √(w (G.dist T.root v)) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ1 : σ ≤ δ⁻¹ := by
    rw [hσ, Real.sqrt_le_left (by positivity)]
    exact (hN _ ((le_max_left _ _).trans hv)).le
  have hσ2 : w (G.dist T.root v) = σ ^ 2 := (Real.sq_sqrt (hw _)).symm
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have h4 : σ ^ i ≤ δ⁻¹ ^ i := pow_le_pow_left₀ hσ0 hσ1 i
  have h5 : δ ^ 2 * δ⁻¹ ^ (i + 2) = δ⁻¹ ^ i := by
    rw [pow_add, mul_comm (δ⁻¹ ^ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  rw [hσ2]
  calc σ ^ (i + 2) * (2 * Real.exp (1 / 2) * (i + 2) !)
      = σ ^ i * (σ ^ 2 * (2 * Real.exp (1 / 2) * (i + 2) !)) := by ring
    _ ≤ δ⁻¹ ^ i * (σ ^ 2 * (2 * Real.exp (1 / 2) * (i + 2) !)) := by gcongr
    _ = δ ^ 2 * (2 * Real.exp (1 / 2)) * σ ^ 2 * (i + 2) ! * δ⁻¹ ^ (i + 2) := by
        rw [← h5]
        ring

include h

/-- A bound for the variances of `B_e`: they are at most `w_{|e|}` for `|e| ≥ 2` and bounded for
`|e| = 1`. -/
theorem exists_evariance_le : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ v, v ≠ T.root →
    eVar[logRatio G T.root env v; P] ≤
      (if G.dist T.root v = 1 then C else 0) + ENNReal.ofReal (w (G.dist T.root v)) := by
  refine ⟨∑ v ∈ T.levelSet 1, eVar[logRatio G T.root env v; P], ?_, fun v hv ↦ ?_⟩
  · refine (ENNReal.sum_lt_top.2 fun v hv ↦ hE.evariance_lt_top v ?_).ne
    rw [h.dist_root]
    exact (T.mem_levelSet).1 hv
  · split_ifs with h1
    · refine le_trans ?_ le_self_add
      refine Finset.single_le_sum (f := fun v ↦ eVar[logRatio G T.root env v; P])
        (fun _ _ ↦ zero_le) (T.mem_levelSet.2 ?_)
      rwa [← h.dist_root]
    · have h2 : 0 < G.dist T.root v := by
        rw [h.dist_root]
        exact T.level_pos_iff.2 hv
      rw [zero_add, (moments_of_map_eq_gaussianReal (hw _) (hE.law v (by omega))).2.2.1]

omit h hE hw in
theorem sum_bound_le (w : ℕ → ℝ) {C : ℝ≥0∞} (n : ℕ) :
    ∑ k ∈ Icc 1 n, ((if k = 1 then C else 0) + ENNReal.ofReal (w k)) ≤ C + ∑' k, ENNReal.ofReal (w k) := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Icc 1 n) 1 fun _ ↦ C]
  refine add_le_add ?_ (ENNReal.sum_le_tsum _)
  split_ifs <;> simp

theorem varianceCondition (hsum : Summable w) : VarianceCondition G T.root P env := by
  obtain ⟨C, hC, hle⟩ := hE.exists_evariance_le h hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_log (ENNReal.add_ne_top.2 ⟨hC, hsum.tsum_ofReal_ne_top⟩)) (fun n ↦ zero_le)
      fun n ↦ ?_
  refine ENNReal.div_le_div_right (iSup₂_le fun v hv ↦ ?_) _
  have h1 := h.sum_path (fun u ↦ eVar[logRatio G T.root env u; P]) v
  rw [hv] at h1
  rw [h1, T.sum_path_eq_sum_Icc]
  rw [h.dist_root] at hv
  rw [hv]
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (sum_bound_le w n)
  rw [Finset.mem_Icc] at hk
  refine (hle _ (T.anc_ne_root hk.1 (by omega))).trans_eq ?_
  rw [h.dist_root, T.level_anc (by omega)]

theorem coreVarianceCondition (hsum : Summable w) : CoreVarianceCondition G T.root P env := by
  obtain ⟨C, hC, hle⟩ := hE.exists_evariance_le h hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_log (ENNReal.add_ne_top.2 ⟨hC, hsum.tsum_ofReal_ne_top⟩)) (fun n ↦ zero_le)
      fun n ↦ ?_
  refine ENNReal.div_le_div_right (le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (sum_bound_le w n)) _
  refine iSup₂_le fun v hv ↦ (hle v ?_).trans_eq (by rw [hv.2])
  rintro rfl
  have h1 := hv.2
  rw [SimpleGraph.dist_self] at h1
  have := (Finset.mem_Icc.1 hk).1
  omega

/-! ### The numbers `φ̄(x)` and `q̄` -/

/-- The formula for `log E[A_e^x]` in the example after Theorem 1.4, for all real `x`. -/
theorem log_moment [G.LocallyFinite] (hrand : IsRandomEnvironment G P env) {v : V}
    (hv : 2 ≤ G.dist T.root v) (x : ℝ) :
    ENNReal.log (∫⁻ ω, ENNReal.ofReal (ratio G T.root (env ω) v ^ x) ∂P) =
      ((-α * x / G.dist T.root v + x ^ 2 / 2 * w (G.dist T.root v) : ℝ) : EReal) := by
  have hv' := hv
  rw [h.dist_root] at hv'
  have hv0 : v ≠ T.root := T.level_pos_iff.1 (by omega)
  have h1 := T.level_parent_add_one hv0
  have hp0 : T.parent v ≠ T.root := T.level_pos_iff.1 (by omega)
  have h2 : ∫⁻ ω, ENNReal.ofReal (ratio G T.root (env ω) v ^ x) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (x * logRatio G T.root env v ω)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrand.pos] with ω hω
    have h3 : 0 < ratio G T.root (env ω) v := by
      rw [ratio, if_pos hv, h.parent_eq hv0, h.parent_eq hp0]
      refine div_pos (hω _ _ ?_) (hω _ _ ?_)
      · rw [h.neighborFinset]
        exact T.mem_nbrs_of_mem_children (T.mem_children_parent hv0)
      · rw [h.neighborFinset]
        exact T.mem_nbrs.2 (Or.inl ⟨hp0, rfl⟩)
    rw [Real.rpow_def_of_pos h3, mul_comm]
    rfl
  rw [h2, lintegral_exp_of_map_eq_gaussianReal (hw _) (hE.law v hv),
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

variable [Infinite V] [G.LocallyFinite] (hrand : IsRandomEnvironment G P env)

include hrand

/-- If `limsup_n n w_n = ∞`, then `φ̄(x) = ∞` for all `x ≠ 0`. -/
theorem upperPhi_eq_top (hfreq : ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ n * w n) {x : ℝ} (hx : x ≠ 0) :
    upperPhi G T.root P env x = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  have hx2 : 0 < x ^ 2 / 2 := by positivity
  refine lt_of_lt_of_le (b := ((M + 1 : ℝ) : EReal)) (by exact_mod_cast lt_add_one M) ?_
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine ((hfreq ((M + 1 + α * x) / (x ^ 2 / 2))).and_eventually (eventually_ge_atTop 2)).mono ?_
  rintro n ⟨hn, hn2⟩
  obtain ⟨v, hv⟩ := T.levelSet_nonempty n
  rw [T.mem_levelSet, ← h.dist_root] at hv
  refine le_trans ?_ (le_iSup₂ (f := fun (v : V) (_ : G.dist T.root v = n) ↦
    logMoment G T.root P env x v) v hv)
  rw [logMoment, hE.log_moment h hw hrand (by rw [hv]; exact hn2) x, hv]
  have h3 : ((n : ℕ) : EReal) = (((n : ℕ) : ℝ) : EReal) := rfl
  rw [h3, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  rw [div_le_iff₀ hx2] at hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  have h4 : (n : ℝ) * (-α * x / n + x ^ 2 / 2 * w n) = -(α * x) + n * w n * (x ^ 2 / 2) := by
    field_simp
  rw [h4]
  linarith

/-- We have `φ̄(0) ≥ 0`. -/
theorem upperPhi_zero : 0 ≤ upperPhi G T.root P env 0 := by
  refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨v, hv⟩ := T.levelSet_nonempty n
  rw [T.mem_levelSet, ← h.dist_root] at hv
  refine le_trans ?_ (le_iSup₂ (f := fun (v : V) (_ : G.dist T.root v = n) ↦
    logMoment G T.root P env 0 v) v hv)
  rw [logMoment, hE.log_moment h hw hrand (by rw [hv]; exact hn) 0]
  simp

/-- If `limsup_n n w_n = ∞`, then `q̄ ≤ 0`. -/
theorem upperQ_le (hfreq : ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ n * w n) : upperQ G T.root P env ≤ 0 := by
  refine iSup₂_le fun x _ ↦ ?_
  by_cases hx : x = 0
  · rw [hx, EReal.coe_zero, EReal.sub_nonpos]
    exact hE.upperPhi_zero h hw hrand
  · rw [hE.upperPhi_eq_top h hw hrand hfreq hx, EReal.sub_top]
    exact bot_le

end HasGaussianLogs

end General

/-! ### Existence -/

section Environment

variable {V : Type*} (G : SimpleGraph V) (ρ : V) (m s : V → ℝ)

open scoped Classical in
/-- The weight of the jump from `v` to its neighbour `u`. -/
noncomputable def gaussianWeight (v : V) (y : V → ℝ) (u : V) : ℝ :=
  if v = ρ ∨ u = parent G ρ v then 1 else Real.exp (m u + s u * y u)

/-- The transition probabilities at the vertex `v`. -/
noncomputable def gaussianVector [G.LocallyFinite] (v : V) (y : V → ℝ) (u : V) : ℝ :=
  gaussianWeight G ρ m s v y u / ∑ w ∈ G.neighborFinset v, gaussianWeight G ρ m s v y w

/-- The random environment on the space of the families `(y_{v,u})_{v,u ∈ V}`. -/
noncomputable def gaussianEnv [G.LocallyFinite] (y : V → V → ℝ) (v u : V) : ℝ :=
  gaussianVector G ρ m s v (y v) u

/-- The law of a family of independent random variables with the standard normal distribution. -/
noncomputable def gaussianFamily (V : Type*) : Measure (V → V → ℝ) :=
  Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ gaussianReal 0 1

instance : IsProbabilityMeasure (gaussianFamily V) := by
  rw [gaussianFamily]
  infer_instance

theorem hasLaw_gaussianFamily (v u : V) :
    HasLaw (fun y : V → V → ℝ ↦ y v u) (gaussianReal 0 1) (gaussianFamily V) :=
  ((measurePreserving_eval_infinitePi (fun _ : V ↦ gaussianReal 0 1) u).comp
    (measurePreserving_eval_infinitePi (fun _ : V ↦ Measure.infinitePi fun _ : V ↦ gaussianReal 0 1)
      v)).hasLaw

theorem gaussianWeight_pos (v : V) (y : V → ℝ) (u : V) : 0 < gaussianWeight G ρ m s v y u := by
  rw [gaussianWeight]
  split_ifs
  exacts [one_pos, Real.exp_pos _]

theorem measurable_gaussianWeight (v u : V) : Measurable fun y ↦ gaussianWeight G ρ m s v y u := by
  simp only [gaussianWeight]
  split_ifs
  · exact measurable_const
  · fun_prop

variable [G.LocallyFinite]

theorem measurable_gaussianVector (v u : V) : Measurable fun y ↦ gaussianVector G ρ m s v y u :=
  (measurable_gaussianWeight G ρ m s v u).div
    (Finset.measurable_fun_sum _ fun w _ ↦ measurable_gaussianWeight G ρ m s v w)

end Environment

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V} (m s : V → ℝ)

namespace Represents

variable [G.LocallyFinite] (h : Represents T G)

include h

theorem sum_gaussianWeight_pos [Infinite V] (v : V) (y : V → ℝ) :
    0 < ∑ w ∈ G.neighborFinset v, gaussianWeight G T.root m s v y w :=
  Finset.sum_pos (fun w _ ↦ gaussianWeight_pos G T.root m s v y w)
    (by rw [h.neighborFinset]; exact T.nbrs_nonempty v)

theorem isRandomEnvironment_gaussianEnv [Infinite V] :
    IsRandomEnvironment G (gaussianFamily V) (gaussianEnv G T.root m s) := by
  have hpos : ∀ v y u, 0 < gaussianVector G T.root m s v y u := fun v y u ↦
    div_pos (gaussianWeight_pos G T.root m s v y u) (h.sum_gaussianWeight_pos m s v y)
  refine ⟨fun y ↦ ⟨fun v u _ ↦ (hpos v (y v) u).le, fun v ↦ ?_⟩, fun v u _ ↦ ?_, ?_,
    Eventually.of_forall fun y v u _ ↦ hpos v (y v) u⟩
  · simp only [gaussianEnv, gaussianVector]
    rw [← Finset.sum_div, div_self (h.sum_gaussianWeight_pos m s v (y v)).ne']
  · exact (measurable_gaussianVector G T.root m s v u).comp (measurable_pi_apply v)
  · exact iIndepFun_infinitePi
      (X := fun v (y : V → ℝ) (u : G.neighborFinset v) ↦ gaussianVector G T.root m s v y u)
        fun v ↦ measurable_pi_iff.2 fun u ↦ measurable_gaussianVector G T.root m s v u

/-- The random variables `B_e`: for `|e| ≥ 2` they are `m_v + s_v y_{v⁻¹,v}`. -/
theorem logRatio_gaussianEnv [Infinite V] {v : V} (hv : 2 ≤ G.dist T.root v) :
    logRatio G T.root (gaussianEnv G T.root m s) v = fun y ↦ m v + s v * y (parent G T.root v) v := by
  classical
  funext y
  rw [h.dist_root] at hv
  have hv0 : v ≠ T.root := T.level_pos_iff.1 (by omega)
  have h1 := T.level_parent_add_one hv0
  have hp0 : T.parent v ≠ T.root := T.level_pos_iff.1 (by omega)
  have h2 := T.level_parent_add_one hp0
  have h3 : v ≠ T.parent (T.parent v) := fun h4 ↦ by
    have := congrArg T.level h4
    omega
  rw [logRatio, ratio, if_pos (by rwa [h.dist_root]), h.parent_eq hv0, h.parent_eq hp0, gaussianEnv,
    gaussianEnv, gaussianVector, gaussianVector,
    div_div_div_cancel_right₀ (h.sum_gaussianWeight_pos m s _ _).ne', gaussianWeight, gaussianWeight,
    if_neg (by rw [h.parent_eq hp0]; exact not_or.2 ⟨hp0, h3⟩),
    if_pos (Or.inr (h.parent_eq hp0).symm), div_one, Real.log_exp]

omit h in
/-- For the edges at the root the random variables `B_e` are constant. -/
theorem logRatio_gaussianEnv_root [Infinite V] {v : V} (hv : ¬2 ≤ G.dist T.root v) :
    logRatio G T.root (gaussianEnv G T.root m s) v =
      fun _ ↦ Real.log (1 / #(G.neighborFinset T.root)) := by
  classical
  funext y
  rw [logRatio, ratio, if_neg hv, gaussianEnv, gaussianVector]
  simp only [gaussianWeight, true_or, if_true, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For `|e| ≥ 2` the random variable `B_e` has the normal distribution with mean `m_v` and variance
`s_v²`. -/
theorem hasLaw_logRatio_gaussianEnv [Infinite V] {v : V} (hv : 2 ≤ G.dist T.root v) :
    HasLaw (logRatio G T.root (gaussianEnv G T.root m s) v)
      (gaussianReal (m v) (.mk (s v ^ 2) (sq_nonneg _))) (gaussianFamily V) := by
  rw [h.logRatio_gaussianEnv m s hv]
  have h1 := gaussianReal_const_add
    (gaussianReal_const_mul (hasLaw_gaussianFamily (parent G T.root v) v) (s v)) (m v)
  rwa [mul_zero, zero_add, mul_one] at h1

/-- The environment `gaussianEnv` has Gaussian logarithms. -/
theorem hasGaussianLogs_gaussianEnv [Infinite V] (α : ℝ) {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) :
    HasGaussianLogs G T.root (gaussianFamily V) (gaussianEnv G T.root (fun v ↦ -α / G.dist T.root v)
      fun v ↦ √(w (G.dist T.root v))) α w := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · refine (h.hasLaw_logRatio_gaussianEnv _ _ hv).map_eq.trans ?_
    congr 1
    refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ (hw _)]
    exact Real.sq_sqrt (hw _)
  · rw [logRatio_gaussianEnv_root _ _ (by omega), (evariance_eq_zero_iff aemeasurable_const).2 (by simp)]
    exact ENNReal.zero_lt_top

end Represents

end StatementCheck
