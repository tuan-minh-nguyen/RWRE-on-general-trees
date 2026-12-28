module

public import Mathlib

/-! # Exponential moments from bounds for the central moments

* `exp_moment_bounds`: the bound (41). If `E[X] = 0` and `|E[X^j]| ≤ K v j! (2 δ)^(-j)` for all
  `j ≥ 2`, then `1 ≤ E[e^{t X}] ≤ e^{K v / 2}` for `|t| ≤ δ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology Nat

namespace RWRETrees

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Summing the even moments, `E[cosh (δ X)] < ∞`. -/
theorem integrable_cosh_of_moments {X : Ω → ℝ} (hX : Measurable X)
    (hint : ∀ j : ℕ, Integrable (fun x ↦ X x ^ j) P) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hmom : ∀ j ≥ 2, |∫ x, X x ^ j ∂P| ≤ C * j ! * ((2 * δ)⁻¹) ^ j) :
    Integrable (fun x ↦ Real.cosh (δ * X x)) P := by
  have hm : Measurable fun x ↦ Real.cosh (δ * X x) :=
    Real.continuous_cosh.measurable.comp (hX.const_mul δ)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (Real.cosh_pos _).le)]
  have h1 : ∀ x, ENNReal.ofReal (Real.cosh (δ * X x)) =
      ∑' n : ℕ, ENNReal.ofReal ((δ * X x) ^ (2 * n) / (2 * n)!) := fun x ↦ by
    have h2 := Real.hasSum_cosh (δ * X x)
    rw [← h2.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg (by
      rw [pow_mul]
      positivity) (by positivity)) h2.summable
  simp only [h1]
  rw [lintegral_tsum fun n ↦ by fun_prop]
  have h3 : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal ((δ * X x) ^ (2 * n) / (2 * n)!) ∂P =
      ENNReal.ofReal (δ ^ (2 * n) / (2 * n)! * ∫ x, X x ^ (2 * n) ∂P) := by
    intro n
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hint _).const_mul _)
      (Eventually.of_forall fun x ↦ ?_)]
    · refine lintegral_congr fun x ↦ ?_
      rw [mul_pow]
      ring_nf
    · refine mul_nonneg (by positivity) ?_
      change 0 ≤ X x ^ (2 * n)
      rw [pow_mul]
      positivity
  simp only [h3]
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩
  -- the terms with `n ≥ 1` are at most `C 4^(-n)`
  have h4 : ∀ n : ℕ, ENNReal.ofReal (δ ^ (2 * (n + 1)) / (2 * (n + 1))! *
      ∫ x, X x ^ (2 * (n + 1)) ∂P) ≤ ENNReal.ofReal (C * (1 / 4) ^ n) := by
    intro n
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := (le_abs_self _).trans (hmom (2 * (n + 1)) (by omega))
    have hf : (0 : ℝ) < ((2 * (n + 1))! : ℕ) := by exact_mod_cast Nat.factorial_pos _
    calc δ ^ (2 * (n + 1)) / (2 * (n + 1))! * ∫ x, X x ^ (2 * (n + 1)) ∂P
        ≤ δ ^ (2 * (n + 1)) / (2 * (n + 1))! *
          (C * (2 * (n + 1))! * ((2 * δ)⁻¹) ^ (2 * (n + 1))) := by gcongr
      _ = C * (δ * (2 * δ)⁻¹) ^ (2 * (n + 1)) := by
          rw [mul_pow]
          field_simp
      _ = C * (1 / 4) ^ (n + 1) := by
          rw [pow_mul]
          congr 2
          field_simp
          norm_num
      _ ≤ C * (1 / 4) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  refine (ENNReal.tsum_le_tsum h4).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)]
  exact ENNReal.ofReal_lt_top

/-- **The bound (41).** -/
theorem exp_moment_bounds [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hint : ∀ j : ℕ, Integrable (fun x ↦ X x ^ j) P) (h0 : ∫ x, X x ∂P = 0) {δ K v : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hv : 0 ≤ v)
    (hmom : ∀ j ≥ 2, |∫ x, X x ^ j ∂P| ≤ K * v * j ! * ((2 * δ)⁻¹) ^ j) {t : ℝ} (ht : |t| ≤ δ) :
    Integrable (fun x ↦ Real.exp (t * X x)) P ∧ 1 ≤ ∫ x, Real.exp (t * X x) ∂P ∧
      ∫ x, Real.exp (t * X x) ∂P ≤ Real.exp (K / 2 * v) := by
  have hcosh := integrable_cosh_of_moments hX hint hδ (mul_nonneg hK hv) hmom
  -- `e^{|t X|} ≤ 2 cosh (δ X)`
  have habs : Integrable (fun x ↦ Real.exp (|t * X x|)) P := by
    refine (hcosh.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : |t * X x| ≤ |δ * X x| := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    refine (Real.exp_le_exp.2 h1).trans ?_
    rw [Real.cosh_eq]
    rcases abs_cases (δ * X x) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] <;>
      nlinarith [Real.exp_pos (δ * X x), Real.exp_pos (-(δ * X x))]
  have hexp : Integrable (fun x ↦ Real.exp (t * X x)) P := by
    refine habs.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (le_abs_self _)
  refine ⟨hexp, ?_, ?_⟩
  · -- Jensen's inequality
    have h1 : ∫ x, (1 + t * X x) ∂P = 1 := by
      have h2 : Integrable X P := by simpa using hint 1
      rw [integral_add (integrable_const _) (h2.const_mul t), integral_const_mul, h0]
      simp
    rw [← h1]
    have h2 : Integrable X P := by simpa using hint 1
    refine integral_mono ((integrable_const _).add (h2.const_mul t)) hexp fun x ↦ ?_
    have := Real.add_one_le_exp (t * X x)
    simp only
    linarith
  · -- the expansion in the moments
    have hsum : HasSum (fun j : ℕ ↦ ∫ x, (t * X x) ^ j / (j ! : ℝ) ∂P) (∫ x, Real.exp (t * X x) ∂P) := by
      refine hasSum_integral_of_dominated_convergence (fun j x ↦ |t * X x| ^ j / j !)
        (fun j ↦ by fun_prop) (fun j ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ Real.summable_pow_div_factorial _) ?_
        (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      · refine habs.congr (Eventually.of_forall fun x ↦ ?_)
        simp only
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      · rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
    have hterm : ∀ j : ℕ, ∫ x, (t * X x) ^ j / (j ! : ℝ) ∂P = t ^ j / j ! * ∫ x, X x ^ j ∂P := fun j ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only
      rw [mul_pow]
      ring
    simp only [hterm] at hsum
    have h1 := (hasSum_nat_add_iff' 2).2 hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
      zero_add, pow_one, Nat.factorial_one, h0, mul_zero, add_zero] at h1
    have h2 : HasSum (fun j : ℕ ↦ K * v * (1 / 4) * (1 / 2) ^ j) (K * v * (1 / 4) * (1 - 1 / 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h3 := hasSum_le (fun j ↦ ?_) h1 h2
    · have h4 := Real.add_one_le_exp (K / 2 * v)
      norm_num at h3
      linarith
    · -- the terms
      have hf : (0 : ℝ) < ((j + 2)! : ℕ) := by exact_mod_cast Nat.factorial_pos _
      have h5 := hmom (j + 2) (by omega)
      calc t ^ (j + 2) / (j + 2)! * ∫ x, X x ^ (j + 2) ∂P
          ≤ |t ^ (j + 2) / (j + 2)! * ∫ x, X x ^ (j + 2) ∂P| := le_abs_self _
        _ = |t| ^ (j + 2) / (j + 2)! * |∫ x, X x ^ (j + 2) ∂P| := by
            rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
        _ ≤ δ ^ (j + 2) / (j + 2)! * (K * v * (j + 2)! * ((2 * δ)⁻¹) ^ (j + 2)) := by gcongr
        _ = K * v * (δ * (2 * δ)⁻¹) ^ (j + 2) := by
            rw [mul_pow]
            field_simp
        _ = K * v * (1 / 4) * (1 / 2) ^ j := by
            have h6 : δ * (2 * δ)⁻¹ = 1 / 2 := by field_simp
            rw [h6, pow_add]
            ring

end RWRETrees
