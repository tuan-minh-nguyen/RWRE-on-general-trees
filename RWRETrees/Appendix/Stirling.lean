module

public import RWRETrees.Appendix.ZetaSum

/-! # Stirling's approximation

* `abs_stirlingError_le`: Stirling's approximation
  `log Γ(z) = (z - 1/2) log z - z + (log 2 π) / 2 + 1 / (12 z) + O(1 / z^3)` for real `z → ∞`, see
  6.1.41 in Abramowitz and Stegun, *Handbook of mathematical functions*.
-/

@[expose] public section

open Finset Filter
open scoped Topology Nat

namespace RWRETrees

/-- The error in Stirling's approximation. -/
noncomputable def stirlingError (z : ℝ) : ℝ :=
  Real.log (Real.Gamma z) - ((z - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2 + 1 / (12 * z))

/-- The Taylor expansion of the logarithm of order four. -/
theorem abs_log_one_add_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    |Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4)| ≤ 2 * y ^ 5 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; linarith) 4
  rw [abs_neg, abs_of_nonneg hy0, sub_neg_eq_add] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  have h2 : y ^ (4 + 1) / (1 - y) ≤ 2 * y ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    have h3 := mul_nonneg (pow_nonneg hy0 5) (by linarith : 0 ≤ 1 - 2 * y)
    calc y ^ (4 + 1) = 2 * y ^ 5 * (1 - y) - y ^ 5 * (1 - 2 * y) := by ring
      _ ≤ _ := by linarith
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  congr 1
  push_cast
  ring

/-- The difference of consecutive errors is of order `1 / z^4`. -/
theorem abs_stirlingError_sub_le {z : ℝ} (hz : 2 ≤ z) :
    |stirlingError z - stirlingError (z + 1)| ≤ 3 / z ^ 4 := by
  have hz0 : 0 < z := by linarith
  set y := 1 / z with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hz
  have hzy : z = 1 / y := by rw [hy, one_div_one_div]
  set r := Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4) with hr
  have hr1 : |r| ≤ 2 * y ^ 5 := abs_log_one_add_sub_le hy0.le hy1
  have hlog : Real.log (z + 1) = Real.log z + Real.log (1 + y) := by
    rw [← Real.log_mul hz0.ne' (by positivity)]
    congr 1
    rw [hy]
    field_simp
  have h1 : stirlingError z - stirlingError (z + 1) =
      -(y ^ 4 / 8) - y ^ 4 / (12 * (1 + y)) + (1 / y + 1 / 2) * r := by
    rw [stirlingError, stirlingError, Real.Gamma_add_one hz0.ne',
      Real.log_mul hz0.ne' (Real.Gamma_pos_of_pos hz0).ne', hlog]
    have h2 : Real.log (1 + y) = r + (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4) := by
      rw [hr]
      ring
    rw [h2]
    have h3 : 1 / (12 * z) = y / 12 := by
      rw [hy]
      field_simp
    have h4 : 1 / (12 * (z + 1)) = y / (12 * (1 + y)) := by
      rw [hzy]
      field_simp
    rw [h3, h4, hzy]
    have : (1 + y) ≠ 0 := by positivity
    field_simp
    ring
  have h2 : |(1 / y + 1 / 2) * r| ≤ 5 / 2 * y ^ 4 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (1 / y + 1 / 2) * |r| ≤ (1 / y + 1 / 2) * (2 * y ^ 5) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = 2 * y ^ 4 + y * y ^ 4 := by
          field_simp
      _ ≤ 5 / 2 * y ^ 4 := by nlinarith [pow_pos hy0 4]
  have h3 : y ^ 4 / (12 * (1 + y)) ≤ y ^ 4 / 12 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h4 : 0 ≤ y ^ 4 / (12 * (1 + y)) := by positivity
  have h5 : 3 / z ^ 4 = 3 * y ^ 4 := by
    rw [hy]
    field_simp
  rw [h1, h5]
  have h6 := abs_le.1 h2
  rw [abs_le]
  constructor <;> nlinarith [pow_pos hy0 4, h6.1, h6.2]

/-- The error in Stirling's approximation tends to zero along `z + n`. -/
theorem tendsto_stirlingError_add_nat {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ ↦ stirlingError (z + (n + 1 : ℕ))) atTop (𝓝 0) := by
  have h1 := Real.BohrMollerup.tendsto_log_gamma hz
  have h2 : Tendsto (fun n ↦ Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log √Real.pi)) :=
    (Real.continuousAt_log (Real.sqrt_ne_zero'.2 Real.pi_pos)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + (z + 1) / n)) atTop (𝓝 (z + 1)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (z + 1)).comp hnat
  have h4 : Tendsto (fun n : ℕ ↦ Real.log (1 + (z + 1) / n)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun n : ℕ ↦ 1 + (z + 1) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hnat.const_div_atTop (z + 1))
    rw [add_zero] at h5
    have h6 := (Real.continuousAt_log one_ne_zero).tendsto.comp h5
    rwa [Real.log_one] at h6
  have h5 : Tendsto (fun n : ℕ ↦ 1 / (12 * (z + (n + 1 : ℕ)))) atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_left _ _ ?_)) 1
    exact hnat.comp (tendsto_add_atTop_nat 1)
  have h6 := ((((tendsto_const_nhds (x := Real.log (Real.Gamma z))).sub h1).add h2).sub h3).sub
    ((h4.const_mul (z + 1 / 2)).add h5)
  have h7 : Real.log (Real.Gamma z) - Real.log (Real.Gamma z) + Real.log √Real.pi - (z + 1) -
      ((z + 1 / 2) * 0 + 0) = Real.log √Real.pi - (z + 1) := by ring
  rw [h7] at h6
  have h8 := h6.add_const (z + 1 - Real.log √Real.pi)
  rw [show Real.log √Real.pi - (z + 1) + (z + 1 - Real.log √Real.pi) = 0 by ring] at h8
  refine h8.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h9 : Real.log (Real.Gamma (z + (n + 1 : ℕ))) = Real.log (Real.Gamma z) +
      ∑ m ∈ Finset.range (n + 1), Real.log (z + m) :=
    Real.BohrMollerup.f_add_nat_eq (f := fun y ↦ Real.log (Real.Gamma y)) (fun {y} hy ↦ by
      rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm])
      hz (n + 1)
  have h10 : Real.log (z + (n + 1 : ℕ)) = Real.log n + Real.log (1 + (z + 1) / n) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have h11 : Real.log (2 * n) = Real.log 2 + Real.log n := Real.log_mul two_ne_zero hn0.ne'
  have h12 : Real.log (n / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h13 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  rw [stirlingError, h9, h10, Real.BohrMollerup.logGammaSeq, Stirling.log_stirlingSeq_formula, h11,
    h12, h13, Real.log_sqrt Real.pi_pos.le]
  push_cast
  ring

/-- **Stirling's approximation.** For `z ≥ 2`,
`|log Γ(z) - ((z - 1/2) log z - z + (log 2 π) / 2 + 1 / (12 z))| ≤ 3 / z^3`. -/
theorem abs_stirlingError_le {z : ℝ} (hz : 2 ≤ z) : |stirlingError z| ≤ 3 / z ^ 3 := by
  have hz0 : 0 < z := by linarith
  have h1 : ∀ N : ℕ, |stirlingError z| ≤
      3 / z ^ 4 + 3 * ∑ n ∈ Finset.range N, (z + (n + 1 : ℕ)) ^ (-(4 : ℝ)) +
        |stirlingError (z + (N + 1 : ℕ))| := by
    intro N
    induction N with
    | zero =>
      have h2 := abs_stirlingError_sub_le hz
      have h3 := abs_sub_abs_le_abs_sub (stirlingError z) (stirlingError (z + 1))
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, zero_add, Nat.cast_one]
      linarith
    | succ N ih =>
      have h2 : (2 : ℝ) ≤ z + (N + 1 : ℕ) := by
        have : (0 : ℝ) ≤ (N + 1 : ℕ) := Nat.cast_nonneg _
        linarith
      have h3 := abs_stirlingError_sub_le h2
      have h4 := abs_sub_abs_le_abs_sub (stirlingError (z + (N + 1 : ℕ)))
        (stirlingError (z + (N + 1 : ℕ) + 1))
      have h5 : z + ((N + 1 + 1 : ℕ) : ℝ) = z + (N + 1 : ℕ) + 1 := by
        push_cast
        ring
      have h6 : (z + (N + 1 : ℕ)) ^ (-(4 : ℝ)) = 1 / (z + (N + 1 : ℕ)) ^ 4 := by
        rw [Real.rpow_neg (by linarith), one_div]
        norm_cast
      rw [Finset.sum_range_succ, h6, h5, mul_add]
      have h7 : 3 / (z + ((N + 1 : ℕ) : ℝ)) ^ 4 = 3 * (1 / (z + ((N + 1 : ℕ) : ℝ)) ^ 4) := by ring
      linarith
  have h2 : ∀ N : ℕ, |stirlingError z| ≤
      3 / z ^ 4 + 3 * ((4 - 1)⁻¹ * z ^ (1 - (4 : ℝ))) + |stirlingError (z + (N + 1 : ℕ))| := by
    intro N
    have h3 := ((summable_add_rpow_neg (s := 4) (by norm_num) hz0).sum_le_tsum (Finset.range N)
      fun n _ ↦ by positivity).trans (tsum_add_rpow_neg_le (s := 4) (by norm_num) hz0)
    linarith [h1 N]
  have h3 := ge_of_tendsto' (((tendsto_stirlingError_add_nat hz0).abs).const_add
    (3 / z ^ 4 + 3 * ((4 - 1)⁻¹ * z ^ (1 - (4 : ℝ))))) h2
  have h4 : z ^ (1 - (4 : ℝ)) = 1 / z ^ 3 := by
    rw [show (1 - (4 : ℝ)) = -(3 : ℝ) by norm_num, Real.rpow_neg hz0.le, one_div]
    norm_cast
  rw [abs_zero, add_zero, h4] at h3
  refine h3.trans ?_
  have h5 : 3 / z ^ 4 ≤ 3 / 2 * (1 / z ^ 3) := by
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hz0 3]
  have h6 : 0 < 1 / z ^ 3 := by positivity
  have h7 : 3 / z ^ 3 = 3 * (1 / z ^ 3) := by ring
  have h8 : (4 - 1 : ℝ)⁻¹ = 1 / 3 := by norm_num
  rw [h7, h8]
  linarith

end RWRETrees
