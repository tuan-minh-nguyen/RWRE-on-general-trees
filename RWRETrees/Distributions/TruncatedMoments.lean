module

public import RWRETrees.Distributions.InverseGaussian

/-! # Truncated moments of the inverse Gaussian distribution

For `ξ ∼ IG(1, λ)` with `λ ≥ 1`:

* `exists_integral_rpow_mul_pow_four`: `E[ξ^x (ξ - 1)^4] = O(1 / λ^2)`, by the binomial formula.
* `IsTruncation.exists_integral`: the expansion `E[m(ξ)^(2 x)] = 1 + x (2 x - 1) / λ + O(1 / λ^2)` for
  `m(y) = min(y, 2)` and `m(y) = max(y, 1/2)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RWRETrees

theorem integrable_rpow_invGaussian {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Integrable (fun y ↦ y ^ x) (invGaussian 1 lam) := (integral_invGaussian_rpow one_pos hlam x).1

/-- `y^x (y - 1)^4` in terms of the powers of `y`. -/
theorem rpow_mul_pow_four {y : ℝ} (hy : 0 < y) (x : ℝ) : y ^ x * (y - 1) ^ 4 =
    y ^ (x + 4) - 4 * y ^ (x + 3) + 6 * y ^ (x + 2) - 4 * y ^ (x + 1) + y ^ x := by
  have h1 : ∀ j : ℕ, y ^ (x + j) = y ^ x * y ^ j := fun j ↦ by
    rw [Real.rpow_add hy, Real.rpow_natCast]
  have h2 := h1 4
  have h3 := h1 3
  have h4 := h1 2
  have h5 := h1 1
  norm_num at h2 h3 h4 h5
  rw [h2, h3, h4, h5]
  ring

theorem integrable_rpow_mul_pow_four {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Integrable (fun y ↦ y ^ x * (y - 1) ^ 4) (invGaussian 1 lam) := by
  have h := integrable_rpow_invGaussian hlam
  refine ((((h (x + 4)).sub ((h (x + 3)).const_mul 4)).add ((h (x + 2)).const_mul 6)).sub
    ((h (x + 1)).const_mul 4)).add (h x) |>.congr ?_
  filter_upwards [ae_pos_invGaussian 1 lam] with y hy
  exact (rpow_mul_pow_four hy x).symm

/-- `E[ξ^x (ξ - 1)^4] = O(1 / λ^2)` for `ξ ∼ IG(1, λ)`: the terms of order `1` and `1 / λ` cancel. -/
theorem exists_integral_rpow_mul_pow_four (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 1 ≤ lam →
    ∫ y, y ^ x * (y - 1) ^ 4 ∂invGaussian 1 lam ≤ C / lam ^ 2 := by
  obtain ⟨C4, h40, h4⟩ := exists_integral_rpow (x + 4)
  obtain ⟨C3, h30, h3⟩ := exists_integral_rpow (x + 3)
  obtain ⟨C2, h20, h2⟩ := exists_integral_rpow (x + 2)
  obtain ⟨C1, h10, h1⟩ := exists_integral_rpow (x + 1)
  obtain ⟨C0, h00, h0⟩ := exists_integral_rpow x
  refine ⟨C4 + 4 * C3 + 6 * C2 + 4 * C1 + C0, by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  have h := integrable_rpow_invGaussian hlam0
  have h5 : ∫ y, y ^ x * (y - 1) ^ 4 ∂invGaussian 1 lam =
      ∫ y, y ^ (x + 4) ∂invGaussian 1 lam - 4 * ∫ y, y ^ (x + 3) ∂invGaussian 1 lam +
        6 * ∫ y, y ^ (x + 2) ∂invGaussian 1 lam - 4 * ∫ y, y ^ (x + 1) ∂invGaussian 1 lam +
          ∫ y, y ^ x ∂invGaussian 1 lam := by
    have h6 : ∫ y, y ^ x * (y - 1) ^ 4 ∂invGaussian 1 lam = ∫ y, (y ^ (x + 4) - 4 * y ^ (x + 3) +
        6 * y ^ (x + 2) - 4 * y ^ (x + 1) + y ^ x) ∂invGaussian 1 lam := by
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_invGaussian 1 lam] with y hy
      exact rpow_mul_pow_four hy x
    have i1 := (h (x + 4)).sub ((h (x + 3)).const_mul 4)
    have i2 := i1.add ((h (x + 2)).const_mul 6)
    have i3 := i2.sub ((h (x + 1)).const_mul 4)
    rw [h6]
    refine (integral_add i3 (h x)).trans ?_
    refine congrArg (· + ∫ y, y ^ x ∂invGaussian 1 lam) ?_
    refine (integral_sub i2 ((h (x + 1)).const_mul 4)).trans ?_
    rw [integral_const_mul]
    refine congrArg (· - 4 * ∫ y, y ^ (x + 1) ∂invGaussian 1 lam) ?_
    refine (integral_add i1 ((h (x + 2)).const_mul 6)).trans ?_
    rw [integral_const_mul]
    refine congrArg (· + 6 * ∫ y, y ^ (x + 2) ∂invGaussian 1 lam) ?_
    refine (integral_sub (h (x + 4)) ((h (x + 3)).const_mul 4)).trans ?_
    rw [integral_const_mul]
  have e4 := abs_le.1 (h4 lam hlam)
  have e3 := abs_le.1 (h3 lam hlam)
  have e2 := abs_le.1 (h2 lam hlam)
  have e1 := abs_le.1 (h1 lam hlam)
  have e0 := abs_le.1 (h0 lam hlam)
  -- the main terms cancel
  have h7 : (1 + (x + 4) * (x + 4 - 1) / (2 * lam)) - 4 * (1 + (x + 3) * (x + 3 - 1) / (2 * lam)) +
      6 * (1 + (x + 2) * (x + 2 - 1) / (2 * lam)) - 4 * (1 + (x + 1) * (x + 1 - 1) / (2 * lam)) +
        (1 + x * (x - 1) / (2 * lam)) = 0 := by
    field_simp
    ring
  have h8 : (C4 + 4 * C3 + 6 * C2 + 4 * C1 + C0) / lam ^ 2 =
      C4 / lam ^ 2 + 4 * (C3 / lam ^ 2) + 6 * (C2 / lam ^ 2) + 4 * (C1 / lam ^ 2) + C0 / lam ^ 2 := by
    ring
  rw [h5, h8]
  linarith [e4.2, e3.1, e2.2, e1.1, e0.2]

/-- The functions `m` by which the random variables `Λ_v` are replaced in the comparison walks: `m` is
positive and measurable, `m(y) = y` for `1/2 ≤ y ≤ 2`, `m(y) ∈ {y, 2}` for `y > 2` and `m(y) ∈ {y, 1/2}` for
`y < 1/2`. -/
structure IsTruncation (m : ℝ → ℝ) : Prop where
  measurable : Measurable m
  pos : ∀ y, 0 < y → 0 < m y
  eq_or : ∀ y, 0 < y → m y = y ∨ (m y = 2 ∧ 2 < y) ∨ (m y = 1 / 2 ∧ y < 1 / 2)

theorem isTruncation_min : IsTruncation fun y ↦ min y 2 where
  measurable := measurable_id.min measurable_const
  pos y hy := lt_min hy two_pos
  eq_or y _ := by
    rcases le_or_gt y 2 with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (Or.inl ⟨min_eq_right h.le, h⟩)

theorem isTruncation_max : IsTruncation fun y ↦ max y (1 / 2) where
  measurable := measurable_id.max measurable_const
  pos y hy := lt_max_of_lt_left hy
  eq_or y _ := by
    rcases le_or_gt (1 / 2) y with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr (Or.inr ⟨max_eq_right h.le, h⟩)

/-- The truncation changes `y^p` at most by `C_p (1 + y^p) (y - 1)^4`, because it changes `y` only outside
the interval `[1/2, 2]`. -/
theorem IsTruncation.abs_rpow_sub_le {m : ℝ → ℝ} (hm : IsTruncation m) (p : ℝ) {y : ℝ} (hy : 0 < y) :
    |m y ^ p - y ^ p| ≤ 16 * (1 + 2 ^ p + (1 / 2) ^ p) * ((1 + y ^ p) * (y - 1) ^ 4) := by
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have h2p' : (0 : ℝ) < (1 / 2) ^ p := by positivity
  have key : ∀ c : ℝ, 0 < c → c ≤ 2 ^ p + (1 / 2) ^ p → 1 / 16 ≤ (y - 1) ^ 4 →
      |c - y ^ p| ≤ 16 * (1 + 2 ^ p + (1 / 2) ^ p) * ((1 + y ^ p) * (y - 1) ^ 4) := by
    intro c hc hc' h4
    have h5 : |c - y ^ p| ≤ (1 + 2 ^ p + (1 / 2) ^ p) * (1 + y ^ p) := by
      rw [abs_le]
      constructor <;> nlinarith
    have h6 : 0 < (1 + 2 ^ p + (1 / 2) ^ p) * (1 + y ^ p) := by positivity
    calc |c - y ^ p| ≤ (1 + 2 ^ p + (1 / 2) ^ p) * (1 + y ^ p) * (16 * (y - 1) ^ 4) :=
          h5.trans (le_mul_of_one_le_right h6.le (by linarith))
      _ = _ := by ring
  rcases hm.eq_or y hy with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, sub_self, abs_zero]
    positivity
  · rw [h]
    refine key _ h2p (by linarith) ?_
    have h7 : 1 ≤ y - 1 := by linarith
    exact le_trans (by norm_num) (one_le_pow₀ h7)
  · rw [h]
    refine key _ h2p' (by linarith) ?_
    have h7 : 1 / 2 ≤ 1 - y := by linarith
    have h8 : (y - 1) ^ 4 = (1 - y) ^ 4 := by ring
    rw [h8]
    calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
      _ ≤ (1 - y) ^ 4 := pow_le_pow_left₀ (by norm_num) h7 4

/-- **The moments after the truncation**: `E[m(ξ)^(2 x)] = 1 + x (2 x - 1) / λ + O(1 / λ^2)` for
`ξ ∼ IG(1, λ)`. -/
theorem IsTruncation.exists_integral {m : ℝ → ℝ} (hm : IsTruncation m) (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ lam : ℝ, 1 ≤ lam → Integrable (fun y ↦ m y ^ (2 * x)) (invGaussian 1 lam) ∧
      |∫ y, m y ^ (2 * x) ∂invGaussian 1 lam - (1 + x * (2 * x - 1) / lam)| ≤ C / lam ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_rpow (2 * x)
  obtain ⟨D, hD0, hD⟩ := exists_integral_rpow_mul_pow_four 0
  obtain ⟨E, hE0, hE⟩ := exists_integral_rpow_mul_pow_four (2 * x)
  set K : ℝ := 16 * (1 + 2 ^ (2 * x) + (1 / 2) ^ (2 * x)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + K * (D + E), by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  have i1 := integrable_rpow_mul_pow_four hlam0 0
  have i2 := integrable_rpow_mul_pow_four hlam0 (2 * x)
  have i3 : Integrable (fun y ↦ K * (y ^ (0 : ℝ) * (y - 1) ^ 4 + y ^ (2 * x) * (y - 1) ^ 4))
      (invGaussian 1 lam) := (i1.add i2).const_mul K
  have i4 := integrable_rpow_invGaussian hlam0 (2 * x)
  have hbound : ∀ᵐ y ∂invGaussian 1 lam, ‖m y ^ (2 * x) - y ^ (2 * x)‖ ≤
      K * (y ^ (0 : ℝ) * (y - 1) ^ 4 + y ^ (2 * x) * (y - 1) ^ 4) := by
    filter_upwards [ae_pos_invGaussian 1 lam] with y hy
    refine (hm.abs_rpow_sub_le (2 * x) hy).trans (le_of_eq ?_)
    rw [Real.rpow_zero]
    ring
  have hmm : Measurable fun y ↦ m y ^ (2 * x) := hm.measurable.pow_const _
  have i5 : Integrable (fun y ↦ m y ^ (2 * x) - y ^ (2 * x)) (invGaussian 1 lam) :=
    i3.mono' (hmm.sub (by fun_prop)).aestronglyMeasurable hbound
  have i6 : Integrable (fun y ↦ m y ^ (2 * x)) (invGaussian 1 lam) :=
    (i5.add i4).congr (Eventually.of_forall fun y ↦ by simp)
  refine ⟨i6, ?_⟩
  have h1 : |∫ y, m y ^ (2 * x) ∂invGaussian 1 lam - ∫ y, y ^ (2 * x) ∂invGaussian 1 lam| ≤
      K * (D / lam ^ 2 + E / lam ^ 2) := by
    rw [← integral_sub i6 i4, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i3 hbound).trans ?_
    rw [integral_const_mul, integral_add i1 i2]
    exact mul_le_mul_of_nonneg_left (add_le_add (hD lam hlam) (hE lam hlam)) hK0
  have h2 := hC lam hlam
  have h3 : 2 * x * (2 * x - 1) / (2 * lam) = x * (2 * x - 1) / lam := by
    field_simp
  rw [h3] at h2
  have h4 : (C + K * (D + E)) / lam ^ 2 = C / lam ^ 2 + K * (D / lam ^ 2 + E / lam ^ 2) := by ring
  rw [h4]
  calc |∫ y, m y ^ (2 * x) ∂invGaussian 1 lam - (1 + x * (2 * x - 1) / lam)|
      ≤ |∫ y, m y ^ (2 * x) ∂invGaussian 1 lam - ∫ y, y ^ (2 * x) ∂invGaussian 1 lam| +
          |∫ y, y ^ (2 * x) ∂invGaussian 1 lam - (1 + x * (2 * x - 1) / lam)| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end RWRETrees
