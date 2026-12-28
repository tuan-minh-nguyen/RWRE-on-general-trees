module

public import StatementCheck.Drift

/-! # Random environments with Gaussian logarithms

For given numbers `m_v` and `s_v` we define a random environment such that the random variables
`B_e = log A_e` with `|e| ≥ 2` have the normal distribution with mean `m_v` and variance `s_v²`, where
`e = {v⁻¹, v}`. It is used in `Examples.lean` for the example after Theorem 1.4 of the manuscript.

* `gaussianEnv`: at the root the walk chooses a neighbour with equal probabilities. At a vertex `v ≠ ρ` it
  moves to the child `u` with a probability proportional to `exp (m_u + s_u y_{v,u})`, and to the parent
  with a probability proportional to `1`. The random variables `y_{v,u}` are independent and have the
  standard normal distribution.
* `isRandomEnvironment_gaussianEnv`, `logRatio_gaussianEnv`, `hasLaw_logRatio_gaussianEnv`. -/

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

/-! ### The environment -/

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

/-- The moments of `B_e` for `|e| ≥ 2`. -/
theorem moments_gaussianEnv [Infinite V] {v : V} (hv : 2 ≤ G.dist T.root v) :
    ∫ y, logRatio G T.root (gaussianEnv G T.root m s) v y ∂gaussianFamily V = m v ∧
    Var[logRatio G T.root (gaussianEnv G T.root m s) v; gaussianFamily V] = s v ^ 2 ∧
    eVar[logRatio G T.root (gaussianEnv G T.root m s) v; gaussianFamily V] =
      ENNReal.ofReal (s v ^ 2) ∧
    ∀ j : ℕ, Integrable (fun y ↦ (logRatio G T.root (gaussianEnv G T.root m s) v y - m v) ^ j)
        (gaussianFamily V) ∧
      |∫ y, (logRatio G T.root (gaussianEnv G T.root m s) v y - m v) ^ j ∂gaussianFamily V| ≤
        |s v| ^ j * (2 * Real.exp (1 / 2) * j !) := by
  have hlaw := h.hasLaw_logRatio_gaussianEnv m s hv
  have hvar : Var[logRatio G T.root (gaussianEnv G T.root m s) v; gaussianFamily V] = s v ^ 2 := by
    rw [hlaw.variance_eq, variance_id_gaussianReal]
    rfl
  have hmem : MemLp (logRatio G T.root (gaussianEnv G T.root m s) v) 2 (gaussianFamily V) := by
    have h1 := memLp_id_gaussianReal (μ := m v) (v := .mk (s v ^ 2) (sq_nonneg _)) 2
    rw [← hlaw.map_eq] at h1
    exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).1 h1
  refine ⟨?_, hvar, ?_, fun j ↦ ?_⟩
  · rw [hlaw.integral_eq, integral_id_gaussianReal]
  · rw [← hvar, ofReal_variance hmem]
  · have h2 := hasLaw_gaussianFamily (parent G T.root v) v
    obtain ⟨h3, h4⟩ := abs_integral_pow_gaussian j
    have h5 : (fun y ↦ (logRatio G T.root (gaussianEnv G T.root m s) v y - m v) ^ j) =
        fun y : V → V → ℝ ↦ s v ^ j * y (parent G T.root v) v ^ j := by
      funext y
      rw [h.logRatio_gaussianEnv m s hv, add_sub_cancel_left, mul_pow]
    have h6 : Integrable (fun y : V → V → ℝ ↦ y (parent G T.root v) v ^ j) (gaussianFamily V) := by
      rw [← h2.map_eq] at h3
      exact (integrable_map_measure (g := fun y : ℝ ↦ y ^ j)
        (measurable_id.pow_const j).aestronglyMeasurable h2.aemeasurable).1 h3
    have h7 : ∫ y : V → V → ℝ, y (parent G T.root v) v ^ j ∂gaussianFamily V =
        ∫ y, y ^ j ∂gaussianReal 0 1 :=
      h2.integral_comp (f := fun y : ℝ ↦ y ^ j) (by fun_prop)
    rw [h5]
    refine ⟨h6.const_mul _, ?_⟩
    rw [integral_const_mul, h7, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### Assumption 1.3

Let `m_v = -α / |v|` and `s_v² = w_{|v|}`, where `∑_n w_n < ∞`. -/

/-- The variance of `B_e` is at most `w_{|e|}`. -/
theorem evariance_gaussianEnv_le [Infinite V] {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (v : V) :
    eVar[logRatio G T.root (gaussianEnv G T.root m fun v ↦ √(w (G.dist T.root v))) v; gaussianFamily V] ≤
      ENNReal.ofReal (w (G.dist T.root v)) := by
  by_cases hv : 2 ≤ G.dist T.root v
  · rw [(h.moments_gaussianEnv m _ hv).2.2.1, Real.sq_sqrt (hw _)]
  · rw [logRatio_gaussianEnv_root m _ hv, (evariance_eq_zero_iff aemeasurable_const).2 (by simp)]
    exact zero_le

variable (α : ℝ)

theorem meanCondition_gaussianEnv [Infinite V] : MeanCondition G T.root (gaussianFamily V)
    (gaussianEnv G T.root (fun v ↦ -α / G.dist T.root v) s) α := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h1 : ∀ v : {v // G.dist T.root v = n}, |(n : ℝ) * ∫ y, logRatio G T.root (gaussianEnv G T.root
      (fun v ↦ -α / G.dist T.root v) s) v y ∂gaussianFamily V + α| = 0 := fun v ↦ by
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := by omega
      exact_mod_cast this.ne'
    rw [(h.moments_gaussianEnv _ s (v := (v : V)) (by rw [v.2]; exact hn)).1, v.2, mul_div_cancel₀ _ hn0,
      neg_add_cancel, abs_zero]
  simp only [h1]
  exact Real.iSup_const_zero.symm

theorem momentCondition_gaussianEnv [Infinite V] {w : ℕ → ℝ} (hlim : Tendsto w atTop (𝓝 0)) :
    MomentCondition G T.root (gaussianFamily V)
      (gaussianEnv G T.root m fun v ↦ √(w (G.dist T.root v))) := by
  intro δ hδ
  have hδ' : 0 < δ⁻¹ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hδ')
  refine ⟨max N 2, δ ^ 2 * (2 * Real.exp (1 / 2)), by positivity, fun v hv j hj ↦ ?_⟩
  have hv2 : 2 ≤ G.dist T.root v := (le_max_right _ _).trans hv
  obtain ⟨h1, h2, -, h3⟩ := h.moments_gaussianEnv m (fun v ↦ √(w (G.dist T.root v))) hv2
  rw [h1, h2]
  refine ⟨(h3 j).1, (h3 j).2.trans ?_⟩
  set σ := √(w (G.dist T.root v)) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ1 : σ ≤ δ⁻¹ := by
    rw [hσ, Real.sqrt_le_left (by positivity)]
    exact (hN _ ((le_max_left _ _).trans hv)).le
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have h4 : σ ^ i ≤ δ⁻¹ ^ i := pow_le_pow_left₀ hσ0 hσ1 i
  have h5 : δ ^ 2 * δ⁻¹ ^ (i + 2) = δ⁻¹ ^ i := by
    rw [pow_add, mul_comm (δ⁻¹ ^ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  rw [abs_of_nonneg hσ0]
  calc σ ^ (i + 2) * (2 * Real.exp (1 / 2) * (i + 2) !)
      = σ ^ i * (σ ^ 2 * (2 * Real.exp (1 / 2) * (i + 2) !)) := by ring
    _ ≤ δ⁻¹ ^ i * (σ ^ 2 * (2 * Real.exp (1 / 2) * (i + 2) !)) := by gcongr
    _ = δ ^ 2 * (2 * Real.exp (1 / 2)) * σ ^ 2 * (i + 2) ! * δ⁻¹ ^ (i + 2) := by
        rw [← h5]
        ring

omit h [G.LocallyFinite] in
theorem tendsto_const_div_log {C : ℝ≥0∞} (hC : C ≠ ∞) :
    Tendsto (fun n : ℕ ↦ C / ENNReal.ofReal (Real.log n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log n)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := ENNReal.Tendsto.const_div (a := C) h1 (Or.inr hC)
  rwa [ENNReal.div_top] at h2

theorem varianceCondition_gaussianEnv [Infinite V] {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hsum : Summable w) :
    VarianceCondition G T.root (gaussianFamily V)
      (gaussianEnv G T.root m fun v ↦ √(w (G.dist T.root v))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_log (hsum.tsum_ofReal_ne_top)) (fun n ↦ zero_le) fun n ↦ ?_
  refine ENNReal.div_le_div_right (iSup₂_le fun v hv ↦ ?_) _
  have h1 := h.sum_path (fun u ↦ eVar[logRatio G T.root (gaussianEnv G T.root m
    fun v ↦ √(w (G.dist T.root v))) u; gaussianFamily V]) v
  rw [hv] at h1
  rw [h1, T.sum_path_eq_sum_Icc]
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (ENNReal.sum_le_tsum (Icc 1 (T.level v)))
  refine (h.evariance_gaussianEnv_le m hw _).trans_eq ?_
  rw [h.dist_root, T.level_anc (Finset.mem_Icc.1 hk).2]

theorem coreVarianceCondition_gaussianEnv [Infinite V] {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hsum : Summable w) : CoreVarianceCondition G T.root (gaussianFamily V)
      (gaussianEnv G T.root m fun v ↦ √(w (G.dist T.root v))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_log (hsum.tsum_ofReal_ne_top)) (fun n ↦ zero_le) fun n ↦ ?_
  refine ENNReal.div_le_div_right (le_trans (Finset.sum_le_sum fun k hk ↦ ?_)
    (ENNReal.sum_le_tsum (Icc 1 n))) _
  refine iSup₂_le fun v hv ↦ (h.evariance_gaussianEnv_le m hw v).trans_eq ?_
  rw [hv.2]

/-! ### The numbers `φ̄(x)` and `q̄` -/

/-- The number `|e| log E[A_e^x]` for `|e| ≥ 2`. -/
theorem logMoment_gaussianEnv [Infinite V] (x : ℝ) {v : V} (hv : 2 ≤ G.dist T.root v) :
    logMoment G T.root (gaussianFamily V) (gaussianEnv G T.root m s) x v =
      ((G.dist T.root v * (m v * x + s v ^ 2 * x ^ 2 / 2) : ℝ) : EReal) := by
  have hlaw := h.hasLaw_logRatio_gaussianEnv m s hv
  have hpos : ∀ y, 0 < ratio G T.root (gaussianEnv G T.root m s y) v := fun y ↦ by
    have hv0 : v ≠ T.root := by
      rintro rfl
      rw [SimpleGraph.dist_self] at hv
      omega
    have h1 : ∀ v u, 0 < gaussianEnv G T.root m s y v u := fun v u ↦
      div_pos (gaussianWeight_pos G T.root m s v (y v) u) (h.sum_gaussianWeight_pos m s v (y v))
    rw [ratio, if_pos hv]
    exact div_pos (h1 _ _) (h1 _ _)
  have h1 : ∀ y, ratio G T.root (gaussianEnv G T.root m s y) v ^ x =
      Real.exp (x * logRatio G T.root (gaussianEnv G T.root m s) v y) := fun y ↦ by
    rw [Real.rpow_def_of_pos (hpos y), mul_comm]
    rfl
  have h2 := mgf_gaussianReal hlaw.map_eq x
  have h3 : Integrable (fun y ↦ Real.exp (x * logRatio G T.root (gaussianEnv G T.root m s) v y))
      (gaussianFamily V) := by
    have h4 := integrable_exp_mul_gaussianReal (μ := m v) (v := .mk (s v ^ 2) (sq_nonneg _)) x
    rw [← hlaw.map_eq] at h4
    exact (integrable_map_measure (g := fun y : ℝ ↦ Real.exp (x * y))
      (by fun_prop) hlaw.aemeasurable).1 h4
  rw [mgf] at h2
  rw [logMoment]
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun y ↦ (Real.exp_pos _).le), h2,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_mul]
  rfl

/-- If `limsup_n n w_n = ∞`, then `φ̄(x) = ∞` for all `x ≠ 0`. -/
theorem upperPhi_gaussianEnv_eq_top [Infinite V] {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hfreq : ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ n * w n) {x : ℝ} (hx : x ≠ 0) :
    upperPhi G T.root (gaussianFamily V) (gaussianEnv G T.root (fun v ↦ -α / G.dist T.root v)
      fun v ↦ √(w (G.dist T.root v))) x = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  have hx2 : 0 < x ^ 2 / 2 := by positivity
  refine lt_of_lt_of_le (b := ((M + 1 : ℝ) : EReal)) (by exact_mod_cast lt_add_one M) ?_
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine ((hfreq ((M + 1 + α * x) / (x ^ 2 / 2))).and_eventually (eventually_ge_atTop 2)).mono ?_
  rintro n ⟨hn, hn2⟩
  obtain ⟨v, hv⟩ := T.levelSet_nonempty n
  rw [T.mem_levelSet, ← h.dist_root] at hv
  refine le_trans ?_ (le_iSup₂ (f := fun (v : V) (_ : G.dist T.root v = n) ↦ logMoment G T.root
    (gaussianFamily V) (gaussianEnv G T.root (fun v ↦ -α / G.dist T.root v)
      fun v ↦ √(w (G.dist T.root v))) x v) v hv)
  rw [h.logMoment_gaussianEnv _ _ x (by rw [hv]; exact hn2), hv, Real.sq_sqrt (hw n)]
  rw [EReal.coe_le_coe_iff]
  rw [div_le_iff₀ hx2] at hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  have h1 : (n : ℝ) * (-α / n * x + w n * x ^ 2 / 2) = -(α * x) + n * w n * (x ^ 2 / 2) := by
    field_simp
  rw [h1]
  linarith

/-- We have `φ̄(0) ≥ 0`. -/
theorem upperPhi_gaussianEnv_zero [Infinite V] :
    0 ≤ upperPhi G T.root (gaussianFamily V) (gaussianEnv G T.root m s) 0 := by
  refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨v, hv⟩ := T.levelSet_nonempty n
  rw [T.mem_levelSet, ← h.dist_root] at hv
  refine le_trans ?_ (le_iSup₂ (f := fun (v : V) (_ : G.dist T.root v = n) ↦ logMoment G T.root
    (gaussianFamily V) (gaussianEnv G T.root m s) 0 v) v hv)
  rw [h.logMoment_gaussianEnv _ _ 0 (by rw [hv]; exact hn)]
  norm_num

/-- If `limsup_n n w_n = ∞`, then `q̄ ≤ 0`. -/
theorem upperQ_gaussianEnv_le [Infinite V] {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hfreq : ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ n * w n) :
    upperQ G T.root (gaussianFamily V) (gaussianEnv G T.root (fun v ↦ -α / G.dist T.root v)
      fun v ↦ √(w (G.dist T.root v))) ≤ 0 := by
  refine iSup₂_le fun x _ ↦ ?_
  by_cases hx : x = 0
  · rw [hx, EReal.sub_nonpos]
    exact h.upperPhi_gaussianEnv_zero _ _
  · rw [h.upperPhi_gaussianEnv_eq_top α hw hfreq hx, EReal.sub_top]
    exact bot_le

end Represents

end StatementCheck
