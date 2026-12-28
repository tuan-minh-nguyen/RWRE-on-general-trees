module

public import RWRETrees.Appendix.BesselK

/-! # The inverse Gaussian distribution

* `invGaussian m lam`: the inverse Gaussian distribution `IG(m, λ)` with mean `m > 0` and shape parameter
  `λ > 0`, with the density `√(λ / (2 π x^3)) exp(-λ (x - m)^2 / (2 m^2 x))` on `(0, ∞)`.
* `lintegral_invGaussian_rpow`, `integral_invGaussian_rpow`: formula (60) for the moments,
  `E[ξ^x] = √(2 λ / π) m^(x - 1/2) e^(λ / m) K_{x - 1/2}(λ / m)`.
* `exists_integral_rpow`: the expansion (65), `E[ξ^x] = 1 + x (x - 1) / (2 λ) + O(1 / λ^2)` for
  `ξ ∼ IG(1, λ)`.
* `lintegral_rpow_neg_three_halves`, `lintegral_rpow_neg_half`: the integrals of
  `x^(-3/2) e^(-α x - β / x)` and `x^(-1/2) e^(-α x - β / x)` over `(0, ∞)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RWRETrees

/-- The density of the inverse Gaussian distribution `IG(m, λ)`. -/
noncomputable def invGaussianPDF (m lam x : ℝ) : ℝ :=
  if 0 < x then √(lam / (2 * Real.pi * x ^ 3)) *
    Real.exp (-(lam * (x - m) ^ 2 / (2 * m ^ 2 * x))) else 0

/-- The inverse Gaussian distribution `IG(m, λ)` with mean `m` and shape parameter `λ`. -/
noncomputable def invGaussian (m lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (invGaussianPDF m lam x)

theorem invGaussianPDF_nonneg (m lam x : ℝ) : 0 ≤ invGaussianPDF m lam x := by
  rw [invGaussianPDF]
  split_ifs <;> positivity

theorem measurable_invGaussianPDF (m lam : ℝ) : Measurable (invGaussianPDF m lam) := by
  unfold invGaussianPDF
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem ae_pos_invGaussian (m lam : ℝ) : ∀ᵐ x ∂invGaussian m lam, 0 < x := by
  have h1 : {x : ℝ | ¬0 < x} = Iic 0 := by
    ext x
    simp
  rw [ae_iff, h1, invGaussian, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  rw [invGaussianPDF, if_neg (not_lt.2 hx), ENNReal.ofReal_zero]
  rfl

/-- The substitution `y = m e^u`. -/
theorem integral_comp_mul_exp {m : ℝ} (hm : 0 < m) (g : ℝ → ℝ) :
    (Integrable (fun u ↦ m * Real.exp u * g (m * Real.exp u)) ↔ IntegrableOn g (Ioi 0)) ∧
      ∫ u, m * Real.exp u * g (m * Real.exp u) = ∫ y in Ioi 0, g y := by
  have himage : (fun u : ℝ ↦ m * Real.exp u) '' univ = Ioi 0 := by
    ext y
    simp only [image_univ, mem_range, mem_Ioi]
    constructor
    · rintro ⟨u, rfl⟩
      positivity
    · intro hy
      refine ⟨Real.log (y / m), ?_⟩
      rw [Real.exp_log (by positivity)]
      field_simp
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (fun u : ℝ ↦ m * Real.exp u)
      (m * Real.exp u) univ u := fun u _ ↦ ((Real.hasDerivAt_exp u).const_mul m).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ m * Real.exp u) univ := fun s _ t _ hst ↦
    Real.exp_injective (mul_left_cancel₀ hm.ne' hst)
  have h1 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj g
  have h2 := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv hinj g
  have h3 : (fun u ↦ |m * Real.exp u| • g (m * Real.exp u)) = fun u ↦
      m * Real.exp u * g (m * Real.exp u) := by
    funext u
    rw [abs_of_pos (by positivity), smul_eq_mul]
  rw [himage, h3, integrableOn_univ] at h2
  rw [himage, Measure.restrict_univ, h3] at h1
  exact ⟨h2.symm, h1.symm⟩

/-- The integral `∫_ℝ e^(ν u) e^(-z cosh u) du = 2 K_ν(z)`. -/
theorem integral_exp_mul_exp_cosh (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun u ↦ Real.exp (ν * u) * Real.exp (-(z * Real.cosh u))) ∧
      ∫ u, Real.exp (ν * u) * Real.exp (-(z * Real.cosh u)) = 2 * besselK ν z := by
  set f : ℝ → ℝ := fun u ↦ Real.exp (ν * u) * Real.exp (-(z * Real.cosh u)) with hf
  have hint : Integrable f := by
    have h1 : Integrable fun t : ℝ ↦ Real.exp (ν ^ 2 / z) * Real.exp (-(z / 4) * t ^ 2) :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    have h2 := one_add_sq_div_two_le_cosh t
    have h3 := (le_abs_self _).trans (abs_mul_le_sq_div_add ν t hz)
    rw [Real.norm_eq_abs, hf, abs_of_nonneg (by positivity), ← Real.exp_add]
    beta_reduce
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  refine ⟨hint, ?_⟩
  have h1 : ∫ u in Iic 0, f u = ∫ u in Ioi 0, f (-u) := by
    have h2 := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at h2
    exact h2.symm
  have h3 : IntegrableOn (fun u ↦ f (-u)) (Ioi 0) := hint.comp_neg.integrableOn
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint, compl_Iic, h1,
    ← integral_add h3 hint.integrableOn, besselK, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [hf, Real.cosh_neg, mul_neg]
  rw [Real.cosh_eq (ν * u)]
  ring

/-- The density times a power, after the substitution `y = m e^u`. -/
theorem mul_exp_mul_invGaussianPDF {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (x u : ℝ) :
    m * Real.exp u * (invGaussianPDF m lam (m * Real.exp u) * (m * Real.exp u) ^ x) =
      √(lam / (2 * Real.pi)) * m ^ (x - 1 / 2) * Real.exp (lam / m) *
        (Real.exp ((x - 1 / 2) * u) * Real.exp (-(lam / m * Real.cosh u))) := by
  have hy : 0 < m * Real.exp u := by positivity
  set y := m * Real.exp u with hydef
  rw [invGaussianPDF, if_pos hy]
  have h1 : √(lam / (2 * Real.pi * y ^ 3)) = √(lam / (2 * Real.pi)) * y ^ (-(3 / 2) : ℝ) := by
    rw [← div_div, Real.sqrt_div (by positivity), Real.rpow_neg hy.le, div_eq_mul_inv]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have h2 : y * y ^ (-(3 / 2) : ℝ) * y ^ x = y ^ (x - 1 / 2) := by
    rw [← Real.rpow_one_add' hy.le (by norm_num), ← Real.rpow_add hy]
    congr 1
    ring
  have h3 : y ^ (x - 1 / 2) = m ^ (x - 1 / 2) * Real.exp ((x - 1 / 2) * u) := by
    rw [hydef, Real.mul_rpow hm.le (Real.exp_pos u).le, ← Real.exp_mul, mul_comm u]
  have h4 : -(lam * (y - m) ^ 2 / (2 * m ^ 2 * y)) = lam / m + -(lam / m * Real.cosh u) := by
    rw [Real.cosh_eq, Real.exp_neg, hydef]
    have := (Real.exp_pos u).ne'
    field_simp
    ring
  rw [h1, h4, Real.exp_add]
  calc y * (√(lam / (2 * Real.pi)) * y ^ (-(3 / 2) : ℝ) *
        (Real.exp (lam / m) * Real.exp (-(lam / m * Real.cosh u))) * y ^ x)
      = √(lam / (2 * Real.pi)) * (y * y ^ (-(3 / 2) : ℝ) * y ^ x) * Real.exp (lam / m) *
          Real.exp (-(lam / m * Real.cosh u)) := by ring
    _ = _ := by
      rw [h2, h3]
      ring

/-- The moments of the inverse Gaussian distribution: integrability and formula (60). -/
theorem integral_invGaussianPDF_mul_rpow {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (x : ℝ) :
    IntegrableOn (fun y ↦ invGaussianPDF m lam y * y ^ x) (Ioi 0) ∧
      ∫ y in Ioi 0, invGaussianPDF m lam y * y ^ x =
        √(2 * lam / Real.pi) * m ^ (x - 1 / 2) * Real.exp (lam / m) * besselK (x - 1 / 2) (lam / m) := by
  have hz : 0 < lam / m := by positivity
  obtain ⟨h1, h2⟩ := integral_exp_mul_exp_cosh (x - 1 / 2) hz
  obtain ⟨h3, h4⟩ := integral_comp_mul_exp hm fun y ↦ invGaussianPDF m lam y * y ^ x
  simp only [mul_exp_mul_invGaussianPDF hm hlam] at h3 h4
  refine ⟨h3.1 (h1.const_mul _), ?_⟩
  rw [← h4, integral_const_mul, h2]
  have h5 : √(2 * lam / Real.pi) = 2 * √(lam / (2 * Real.pi)) := by
    rw [show 2 * lam / Real.pi = 2 ^ 2 * (lam / (2 * Real.pi)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
  rw [h5]
  ring

/-- **Formula (60).** For a random variable `ξ` with the inverse Gaussian distribution `IG(m, λ)`,
`E[ξ^x] = √(2 λ / π) m^(x - 1/2) e^(λ / m) K_{x - 1/2}(λ / m)`. -/
theorem lintegral_invGaussian_rpow {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (y ^ x) ∂invGaussian m lam =
      ENNReal.ofReal (√(2 * lam / Real.pi) * m ^ (x - 1 / 2) * Real.exp (lam / m) *
        besselK (x - 1 / 2) (lam / m)) := by
  obtain ⟨h1, h2⟩ := integral_invGaussianPDF_mul_rpow hm hlam x
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) ↦
      mul_nonneg (invGaussianPDF_nonneg m lam y) (by positivity))),
    invGaussian, lintegral_withDensity_eq_lintegral_mul _
      (measurable_invGaussianPDF m lam).ennreal_ofReal (by fun_prop),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y ↦ ?_
  rw [Pi.mul_apply]
  by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 hy), ENNReal.ofReal_mul (invGaussianPDF_nonneg m lam y)]
  · rw [indicator_of_notMem (by simpa using hy), invGaussianPDF, if_neg hy, ENNReal.ofReal_zero,
      zero_mul]

theorem isProbabilityMeasure_invGaussian {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    IsProbabilityMeasure (invGaussian m lam) := by
  refine ⟨?_⟩
  have h1 := lintegral_invGaussian_rpow hm hlam 0
  simp only [Real.rpow_zero, ENNReal.ofReal_one, lintegral_one] at h1
  rw [h1, zero_sub, besselK_neg, besselK_half, Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow,
    ENNReal.ofReal_eq_one]
  have h2 : √(2 * lam / Real.pi) * √(Real.pi / (2 * (lam / m))) = √m := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h3 : Real.exp (lam / m) * Real.exp (-(lam / m)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : √m ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  calc √(2 * lam / Real.pi) * (√m)⁻¹ * Real.exp (lam / m) *
        (√(Real.pi / (2 * (lam / m))) * Real.exp (-(lam / m)))
      = √(2 * lam / Real.pi) * √(Real.pi / (2 * (lam / m))) * (√m)⁻¹ *
          (Real.exp (lam / m) * Real.exp (-(lam / m))) := by ring
    _ = 1 := by rw [h2, h3, mul_one, mul_inv_cancel₀ h4]

/-- The mean of `IG(m, λ)` is `m`. -/
theorem lintegral_invGaussian_id {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    ∫⁻ y, ENNReal.ofReal y ∂invGaussian m lam = ENNReal.ofReal m := by
  have h1 := lintegral_invGaussian_rpow hm hlam 1
  simp only [Real.rpow_one] at h1
  rw [h1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, besselK_half, ← Real.sqrt_eq_rpow]
  congr 1
  have h2 : √(2 * lam / Real.pi) * √(Real.pi / (2 * (lam / m))) = √m := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h3 : Real.exp (lam / m) * Real.exp (-(lam / m)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc √(2 * lam / Real.pi) * √m * Real.exp (lam / m) *
        (√(Real.pi / (2 * (lam / m))) * Real.exp (-(lam / m)))
      = √(2 * lam / Real.pi) * √(Real.pi / (2 * (lam / m))) * √m *
          (Real.exp (lam / m) * Real.exp (-(lam / m))) := by ring
    _ = m := by rw [h2, h3, mul_one, Real.mul_self_sqrt hm.le]

/-- **Formula (60)** in terms of the Bochner integral. -/
theorem integral_invGaussian_rpow {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (x : ℝ) :
    Integrable (fun y ↦ y ^ x) (invGaussian m lam) ∧ ∫ y, y ^ x ∂invGaussian m lam =
      √(2 * lam / Real.pi) * m ^ (x - 1 / 2) * Real.exp (lam / m) * besselK (x - 1 / 2) (lam / m) := by
  have h1 := lintegral_invGaussian_rpow hm hlam x
  have h2 : 0 ≤ᵐ[invGaussian m lam] fun y ↦ y ^ x := by
    filter_upwards [ae_pos_invGaussian m lam] with y hy
    exact (Real.rpow_pos_of_pos hy x).le
  have h3 : AEStronglyMeasurable (fun y : ℝ ↦ y ^ x) (invGaussian m lam) :=
    (by fun_prop : Measurable fun y : ℝ ↦ y ^ x).aestronglyMeasurable
  constructor
  · refine ⟨h3, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h2, h1]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h2 h3, h1, ENNReal.toReal_ofReal]
    have h4 : 0 ≤ besselK (x - 1 / 2) (lam / m) :=
      setIntegral_nonneg measurableSet_Ioi fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
    positivity

/-- **The expansion (65)**: `E[ξ^x] = 1 + x (x - 1) / (2 λ) + O(1 / λ^2)` for `ξ ∼ IG(1, λ)`. -/
theorem exists_integral_rpow (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam →
    |∫ y, y ^ x ∂invGaussian 1 lam - (1 + x * (x - 1) / (2 * lam))| ≤ C / lam ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_besselK_expansion (x - 1 / 2)
  refine ⟨C, hC0, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  have h1 := hC lam hlam
  rw [(integral_invGaussian_rpow one_pos hlam0 x).2, div_one, Real.one_rpow, mul_one]
  set K := besselK (x - 1 / 2) lam with hK
  -- `a` is the factor in front of the bracket in the expansion of the Bessel function
  set a := √(Real.pi / (2 * lam)) * Real.exp (-lam) with ha
  have ha0 : 0 < a := mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)
  have h2 : √(2 * lam / Real.pi) * Real.exp lam = a⁻¹ := by
    rw [ha, mul_inv, ← Real.sqrt_inv, inv_div, ← Real.exp_neg, neg_neg]
  have h3 : (4 * (x - 1 / 2) ^ 2 - 1) / (8 * lam) = x * (x - 1) / (2 * lam) := by
    field_simp
    ring
  rw [h3] at h1
  rw [h2]
  have h4 : a⁻¹ * K - (1 + x * (x - 1) / (2 * lam)) =
      a⁻¹ * (K - a * (1 + x * (x - 1) / (2 * lam))) := by
    generalize 1 + x * (x - 1) / (2 * lam) = B
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
  rw [h4, abs_mul, abs_of_pos (inv_pos.2 ha0)]
  calc a⁻¹ * |K - a * (1 + x * (x - 1) / (2 * lam))| ≤ a⁻¹ * (a * (C / lam ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 ha0).le
    _ = C / lam ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]

/-! ### Two integrals -/

/-- The density of `IG(√(β/α), 2 β)` in terms of `α` and `β`. -/
theorem invGaussianPDF_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    invGaussianPDF √(β / α) (2 * β) x = √(β / Real.pi) * Real.exp (2 * √(α * β)) *
      (x ^ (-(3 / 2) : ℝ) * Real.exp (-(α * x) - β / x)) := by
  have hm : 0 < √(β / α) := Real.sqrt_pos.2 (by positivity)
  have hm2 : √(β / α) ^ 2 = β / α := Real.sq_sqrt (by positivity)
  have h1 : √(2 * β / (2 * Real.pi * x ^ 3)) = √(β / Real.pi) * x ^ (-(3 / 2) : ℝ) := by
    rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero, ← div_div, Real.sqrt_div (by positivity),
      Real.rpow_neg hx.le, div_eq_mul_inv]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have h2 : √(α * β) = α * √(β / α) := by
    rw [show α * β = α ^ 2 * (β / α) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hα.le]
  have h3 : -(2 * β * (x - √(β / α)) ^ 2 / (2 * √(β / α) ^ 2 * x)) =
      2 * √(α * β) + (-(α * x) - β / x) := by
    have h4 : (x - √(β / α)) ^ 2 = x ^ 2 - 2 * x * √(β / α) + β / α := by
      rw [sub_sq, hm2]
    rw [h4, hm2, h2]
    field_simp
    ring
  rw [invGaussianPDF, if_pos hx, h1, h3, Real.exp_add]
  ring

/-- `∫_0^∞ x^(-3/2) e^(-α x - β / x) dx = √(π / β) e^(-2 √(α β))`. -/
theorem lintegral_rpow_neg_three_halves {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(3 / 2) : ℝ) * Real.exp (-(α * x) - β / x)) =
      ENNReal.ofReal (√(Real.pi / β) * Real.exp (-(2 * √(α * β)))) := by
  have hm : 0 < √(β / α) := Real.sqrt_pos.2 (by positivity)
  have h1 := (isProbabilityMeasure_invGaussian hm (by positivity : 0 < 2 * β)).measure_univ
  rw [invGaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))] at h1
  have h2 : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (invGaussianPDF √(β / α) (2 * β) x) = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
      rw [invGaussianPDF, if_neg (show ¬0 < x from hx), ENNReal.ofReal_zero]
      rfl
  have hA : 0 < √(β / Real.pi) * Real.exp (2 * √(α * β)) :=
    mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)
  have h3 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (invGaussianPDF √(β / α) (2 * β) x) =
      ENNReal.ofReal (√(β / Real.pi) * Real.exp (2 * √(α * β))) *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(3 / 2) : ℝ) * Real.exp (-(α * x) - β / x)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [invGaussianPDF_eq hα hβ hx, ENNReal.ofReal_mul hA.le]
  rw [h2, add_zero, h3] at h1
  have h4 : ENNReal.ofReal (√(Real.pi / β) * Real.exp (-(2 * √(α * β)))) *
      ENNReal.ofReal (√(β / Real.pi) * Real.exp (2 * √(α * β))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_one]
    calc √(Real.pi / β) * Real.exp (-(2 * √(α * β))) * (√(β / Real.pi) * Real.exp (2 * √(α * β)))
        = (√(Real.pi / β) * √(β / Real.pi)) *
            (Real.exp (-(2 * √(α * β))) * Real.exp (2 * √(α * β))) := by ring
      _ = 1 := by
        rw [← Real.sqrt_mul (by positivity), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          div_mul_div_cancel₀ hβ.ne', div_self Real.pi_pos.ne', Real.sqrt_one]
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(3 / 2) : ℝ) * Real.exp (-(α * x) - β / x))
      = ENNReal.ofReal (√(Real.pi / β) * Real.exp (-(2 * √(α * β)))) *
          ENNReal.ofReal (√(β / Real.pi) * Real.exp (2 * √(α * β))) *
            ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(3 / 2) : ℝ) * Real.exp (-(α * x) - β / x)) := by
        rw [h4, one_mul]
    _ = _ := by rw [mul_assoc, h1, mul_one]

/-- `∫_0^∞ x^(-1/2) e^(-α x - β / x) dx = √(π / α) e^(-2 √(α β))`. -/
theorem lintegral_rpow_neg_half {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(1 / 2) : ℝ) * Real.exp (-(α * x) - β / x)) =
      ENNReal.ofReal (√(Real.pi / α) * Real.exp (-(2 * √(α * β)))) := by
  have hm : 0 < √(β / α) := Real.sqrt_pos.2 (by positivity)
  have h1 := lintegral_invGaussian_id hm (by positivity : 0 < 2 * β)
  rw [invGaussian, lintegral_withDensity_eq_lintegral_mul _
      (measurable_invGaussianPDF _ _).ennreal_ofReal (by fun_prop),
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))] at h1
  have h2 : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, ((fun x ↦ ENNReal.ofReal (invGaussianPDF √(β / α) (2 * β) x)) *
      fun x ↦ ENNReal.ofReal x) x = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
      rw [Pi.mul_apply, invGaussianPDF, if_neg (show ¬0 < x from hx), ENNReal.ofReal_zero, zero_mul]
      rfl
  have hA : 0 < √(β / Real.pi) * Real.exp (2 * √(α * β)) :=
    mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _)
  have h3 : ∫⁻ x in Ioi (0 : ℝ), ((fun x ↦ ENNReal.ofReal (invGaussianPDF √(β / α) (2 * β) x)) *
      fun x ↦ ENNReal.ofReal x) x = ENNReal.ofReal (√(β / Real.pi) * Real.exp (2 * √(α * β))) *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(1 / 2) : ℝ) * Real.exp (-(α * x) - β / x)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have h5 : x ^ (-(1 / 2) : ℝ) = x ^ (-(3 / 2) : ℝ) * x := by
      rw [← Real.rpow_add_one hx.ne']
      norm_num
    rw [Pi.mul_apply, invGaussianPDF_eq hα hβ hx, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), h5]
    congr 1
    ring
  rw [h2, add_zero, h3] at h1
  have h4 : ENNReal.ofReal (√(Real.pi / β) * Real.exp (-(2 * √(α * β)))) *
      ENNReal.ofReal (√(β / Real.pi) * Real.exp (2 * √(α * β))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_one]
    calc √(Real.pi / β) * Real.exp (-(2 * √(α * β))) * (√(β / Real.pi) * Real.exp (2 * √(α * β)))
        = (√(Real.pi / β) * √(β / Real.pi)) *
            (Real.exp (-(2 * √(α * β))) * Real.exp (2 * √(α * β))) := by ring
      _ = 1 := by
        rw [← Real.sqrt_mul (by positivity), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          div_mul_div_cancel₀ hβ.ne', div_self Real.pi_pos.ne', Real.sqrt_one]
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(1 / 2) : ℝ) * Real.exp (-(α * x) - β / x))
      = ENNReal.ofReal (√(Real.pi / β) * Real.exp (-(2 * √(α * β)))) *
          ENNReal.ofReal (√(β / Real.pi) * Real.exp (2 * √(α * β))) *
            ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(1 / 2) : ℝ) * Real.exp (-(α * x) - β / x)) := by
        rw [h4, one_mul]
    _ = _ := by
      rw [mul_assoc, h1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h5 : √(Real.pi / β) * √(β / α) = √(Real.pi / α) := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hβ.ne']
      rw [mul_right_comm, h5]

end RWRETrees
