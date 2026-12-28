module

public import Mathlib

/-! # The modified Bessel function of the second kind

* `besselK ν z`: the modified Bessel function of the second kind for real `ν` and `z > 0`, by the
  integral `K_ν(z) = ∫_0^∞ e^{-z cosh t} cosh(ν t) dt`, which is formula 9.6.24 in Abramowitz and Stegun,
  *Handbook of mathematical functions*.
* `besselK_half`: `K_{1/2}(z) = √(π / (2 z)) e^{-z}`.
* `exists_besselK_expansion`: the expansion
  `K_ν(z) = √(π / (2 z)) e^{-z} (1 + (4 ν^2 - 1) / (8 z) + O(1 / z^2))` as `z → ∞`, which is formula 9.7.2 in
  the same book.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Nat

namespace RWRETrees

/-- The modified Bessel function `K_ν(z) = ∫_0^∞ e^{-z cosh t} cosh(ν t) dt` of the second kind. -/
noncomputable def besselK (ν z : ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-(z * Real.cosh t)) * Real.cosh (ν * t)

theorem besselK_neg (ν z : ℝ) : besselK (-ν) z = besselK ν z := by
  simp only [besselK, neg_mul, Real.cosh_neg]

/-! ### Bounds for the hyperbolic cosine -/

theorem one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have h1 := sum_le_hasSum (Finset.range 2) (fun n _ ↦ by
    rw [pow_mul]
    positivity) (Real.hasSum_cosh t)
  simpa [Finset.sum_range_succ] using h1

theorem cosh_le_exp_abs (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 : Real.exp (-|t|) ≤ Real.exp |t| := Real.exp_le_exp.2 (by linarith [abs_nonneg t])
  linarith

/-- The Taylor expansion `cosh t = 1 + t^2 / 2 + O(t^4 cosh t)`. -/
theorem abs_cosh_sub_le (t : ℝ) : |Real.cosh t - (1 + t ^ 2 / 2)| ≤ t ^ 4 / 24 * Real.cosh t := by
  rw [abs_of_nonneg (by linarith [one_add_sq_div_two_le_cosh t])]
  have h1 : HasSum (fun n ↦ t ^ (2 * (n + 2)) / (2 * (n + 2)) !) (Real.cosh t - (1 + t ^ 2 / 2)) := by
    have h2 := (hasSum_nat_add_iff' 2).2 (Real.hasSum_cosh t)
    simpa [Finset.sum_range_succ] using h2
  have h2 : HasSum (fun n ↦ t ^ 4 / 24 * (t ^ (2 * n) / (2 * n) !)) (t ^ 4 / 24 * Real.cosh t) :=
    (Real.hasSum_cosh t).mul_left _
  refine hasSum_le (fun n ↦ ?_) h1 h2
  have h3 : (24 : ℝ) * (2 * n) ! ≤ (2 * (n + 2)) ! := by
    have h4 : 24 * (2 * n) ! ≤ (2 * (n + 2)) ! := by
      have h5 : (2 * (n + 2)) ! = (2 * n + 4) * ((2 * n + 3) * ((2 * n + 2) * ((2 * n + 1) * (2 * n) !))) := by
        rw [show 2 * (n + 2) = 2 * n + 1 + 1 + 1 + 1 by ring]
        simp only [Nat.factorial_succ]
      rw [h5]
      have h6 : 0 < (2 * n) ! := Nat.factorial_pos _
      nlinarith [Nat.zero_le n, Nat.zero_le (n * (2 * n) !), Nat.zero_le (n * n * (2 * n) !),
        Nat.zero_le (n * n * n * (2 * n) !), Nat.zero_le (n * n * n * n * (2 * n) !)]
    exact_mod_cast h4
  have h4 : 0 ≤ t ^ (2 * n) := by
    rw [pow_mul]
    positivity
  have h5 : (0 : ℝ) < (2 * n) ! := by exact_mod_cast Nat.factorial_pos _
  have h6 : t ^ (2 * (n + 2)) = t ^ 4 * t ^ (2 * n) := by ring
  rw [h6, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3

/-! ### Integrals -/

theorem abs_mul_le_sq_div_add (ν t : ℝ) {z : ℝ} (hz : 0 < z) : |ν * t| ≤ ν ^ 2 / z + z / 4 * t ^ 2 := by
  have h1 : 0 ≤ (2 * |ν| - z * |t|) ^ 2 / (4 * z) := by positivity
  have h2 : (2 * |ν| - z * |t|) ^ 2 / (4 * z) = |ν| ^ 2 / z + z / 4 * |t| ^ 2 - |ν| * |t| := by
    field_simp
    ring
  rw [h2, sq_abs, sq_abs, ← abs_mul] at h1
  linarith

theorem integrableOn_besselK (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t ↦ Real.exp (-(z * Real.cosh t)) * Real.cosh (ν * t)) (Ioi 0) := by
  -- compare with a Gaussian function
  have h1 : Integrable fun t : ℝ ↦ Real.exp (ν ^ 2 / z) * Real.exp (-(z / 4) * t ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine Integrable.integrableOn (h1.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_))
  have h2 := one_add_sq_div_two_le_cosh t
  have h3 := abs_mul_le_sq_div_add ν t hz
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le),
    ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (cosh_le_exp_abs _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- The substitution `s = sinh(t / 2)`. -/
theorem integral_comp_sinh_half (g : ℝ → ℝ) :
    ∫ t in Ioi 0, Real.cosh (t / 2) / 2 * g (Real.sinh (t / 2)) = ∫ s in Ioi 0, g s := by
  have himage : (fun t : ℝ ↦ Real.sinh (t / 2)) '' Ioi 0 = Ioi 0 := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.sinh_pos_iff.2 (half_pos ht)
    · intro hs
      refine ⟨2 * Real.arsinh s, mul_pos two_pos (Real.arsinh_pos_iff.2 hs), ?_⟩
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
  have h1 := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ Real.sinh (t / 2))
    (f' := fun t ↦ Real.cosh (t / 2) / 2) (s := Ioi 0) measurableSet_Ioi (fun t _ ↦ by
      have h2 := (Real.hasDerivAt_sinh (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
      rw [mul_one_div] at h2
      exact h2.hasDerivWithinAt) (fun s _ t _ hst ↦ by
      have h3 := Real.sinh_injective hst
      linarith) g
  rw [himage] at h1
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_eq_mul]
  rw [abs_of_pos (div_pos (Real.cosh_pos _) two_pos)]

theorem cosh_eq_one_add (t : ℝ) : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
  have h1 := Real.cosh_two_mul (t / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.cosh_sq] at h1
  linarith

theorem integral_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-b * s ^ 2) = √(Real.pi / b) / (4 * b) := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) two_pos (by norm_num) hb
  have h2 : ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-b * s ^ 2) =
      ∫ s in Ioi (0 : ℝ), s ^ (2 : ℝ) * Real.exp (-b * s ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by norm_cast
  have h3 : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h4 : b ^ (-((2 : ℝ) + 1) / 2) = (√b * b)⁻¹ := by
    rw [show (-((2 : ℝ) + 1) / 2) = -(1 / 2 + 1) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h2, h1, h3, h4, Real.sqrt_div Real.pi_pos.le]
  have h5 : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  field_simp
  norm_num

/-- `K_{1/2}(z) = √(π / (2 z)) e^{-z}`. -/
theorem besselK_half (z : ℝ) :
    besselK (1 / 2) z = √(Real.pi / (2 * z)) * Real.exp (-z) := by
  have h1 : besselK (1 / 2) z = ∫ t in Ioi 0, Real.cosh (t / 2) / 2 *
      (fun s ↦ 2 * Real.exp (-z) * Real.exp (-(2 * z) * s ^ 2)) (Real.sinh (t / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h2 : -(z * Real.cosh t) = -z + -(2 * z) * Real.sinh (t / 2) ^ 2 := by
      rw [cosh_eq_one_add]
      ring
    simp only
    rw [h2, Real.exp_add, show 1 / 2 * t = t / 2 by ring]
    ring
  rw [h1, integral_comp_sinh_half fun s ↦ 2 * Real.exp (-z) * Real.exp (-(2 * z) * s ^ 2),
    integral_const_mul, integral_gaussian_Ioi]
  ring

/-- `K_{3/2}(z) = √(π / (2 z)) e^{-z} (1 + 1 / z)`. -/
theorem besselK_three_halves {z : ℝ} (hz : 0 < z) :
    besselK (3 / 2) z = √(Real.pi / (2 * z)) * Real.exp (-z) * (1 + 1 / z) := by
  have h1 : besselK (3 / 2) z = ∫ t in Ioi 0, Real.cosh (t / 2) / 2 *
      (fun s ↦ 2 * Real.exp (-z) * Real.exp (-(2 * z) * s ^ 2) +
        8 * Real.exp (-z) * (s ^ 2 * Real.exp (-(2 * z) * s ^ 2))) (Real.sinh (t / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h2 : -(z * Real.cosh t) = -z + -(2 * z) * Real.sinh (t / 2) ^ 2 := by
      rw [cosh_eq_one_add]
      ring
    have h3 : Real.cosh (3 / 2 * t) = Real.cosh (t / 2) * (1 + 4 * Real.sinh (t / 2) ^ 2) := by
      rw [show 3 / 2 * t = 3 * (t / 2) by ring, Real.cosh_three_mul]
      have h4 := Real.cosh_sq (t / 2)
      calc 4 * Real.cosh (t / 2) ^ 3 - 3 * Real.cosh (t / 2) =
          Real.cosh (t / 2) * (4 * Real.cosh (t / 2) ^ 2 - 3) := by ring
        _ = _ := by rw [h4]; ring
    simp only
    rw [h2, Real.exp_add, h3]
    ring
  have hb : 0 < 2 * z := by positivity
  have h2 : IntegrableOn (fun s : ℝ ↦ 2 * Real.exp (-z) * Real.exp (-(2 * z) * s ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hb).const_mul _).integrableOn
  have h3 : IntegrableOn (fun s : ℝ ↦ 8 * Real.exp (-z) * (s ^ 2 * Real.exp (-(2 * z) * s ^ 2)))
      (Ioi 0) := by
    have h4 := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul
      (8 * Real.exp (-z))
    refine Integrable.integrableOn (h4.congr (Eventually.of_forall fun s ↦ ?_))
    norm_cast
  rw [h1, integral_comp_sinh_half fun s ↦ 2 * Real.exp (-z) * Real.exp (-(2 * z) * s ^ 2) +
    8 * Real.exp (-z) * (s ^ 2 * Real.exp (-(2 * z) * s ^ 2)), integral_add h2 h3,
    integral_const_mul, integral_const_mul, integral_gaussian_Ioi, integral_sq_mul_exp hb]
  field_simp
  ring

/-! ### The asymptotic expansion -/

/-- The integral of `t^4 e^{-z t^2 / 4}`. -/
theorem integral_pow_four_mul_exp {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-(z / 4) * t ^ 2) =
      16 * Real.Gamma (5 / 2) / √(Real.pi / 2) * (√(Real.pi / (2 * z)) / z ^ 2) := by
  have hb : 0 < z / 4 := by positivity
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) two_pos (by norm_num) hb
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-(z / 4) * t ^ 2) =
      ∫ t in Ioi (0 : ℝ), t ^ (4 : ℝ) * Real.exp (-(z / 4) * t ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by norm_cast
  have h3 : (z / 4) ^ (-((4 : ℝ) + 1) / 2) = 32 / (√z * z ^ 2) := by
    rw [show (-((4 : ℝ) + 1) / 2) = -(1 / 2 + (2 : ℕ)) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_add hb, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_div hz.le,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le]
    field_simp
    norm_num
  have h4 : √(Real.pi / (2 * z)) = √(Real.pi / 2) / √z := by
    rw [← div_div, Real.sqrt_div (by positivity)]
  have h5 : √(Real.pi / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h6 : √z ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  rw [h2, h1, h3, h4, show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num]
  field_simp
  norm_num

/-- **The expansion of the modified Bessel function of the second kind**:
`K_ν(z) = √(π / (2 z)) e^{-z} (1 + (4 ν^2 - 1) / (8 z) + O(1 / z^2))`. -/
theorem exists_besselK_expansion (ν : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 ≤ z →
    |besselK ν z - √(Real.pi / (2 * z)) * Real.exp (-z) * (1 + (4 * ν ^ 2 - 1) / (8 * z))| ≤
      √(Real.pi / (2 * z)) * Real.exp (-z) * (C / z ^ 2) := by
  -- compare `cosh(ν t)` with a combination of `cosh(t / 2)` and `cosh(3 t / 2)`
  set c : ℝ := (4 * ν ^ 2 - 1) / 8 with hc
  set m : ℝ := max |ν| (3 / 2) with hm
  set A : ℝ := (ν ^ 4 + |1 - c| / 16 + |c| * (81 / 16)) / 24 with hA
  have hA0 : 0 ≤ A := by positivity
  have hcosh : ∀ (a t : ℝ), |a| ≤ m → Real.cosh (a * t) ≤ Real.cosh (m * t) := fun a t ha ↦ by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (ha.trans (le_abs_self m)) (abs_nonneg t)
  have hE : ∀ t : ℝ, |Real.cosh (ν * t) - (1 - c) * Real.cosh (1 / 2 * t) - c * Real.cosh (3 / 2 * t)| ≤
      A * (t ^ 4 * Real.cosh (m * t)) := by
    intro t
    have h1 := abs_cosh_sub_le (ν * t)
    have h2 := abs_cosh_sub_le (1 / 2 * t)
    have h3 := abs_cosh_sub_le (3 / 2 * t)
    have h4 := hcosh ν t (le_max_left _ _)
    have h5 := hcosh (1 / 2) t (by
      rw [abs_of_pos (by norm_num)]
      exact le_trans (by norm_num) (le_max_right _ _))
    have h6 := hcosh (3 / 2) t (by
      rw [abs_of_pos (by norm_num)]
      exact le_max_right _ _)
    have h7 : Real.cosh (ν * t) - (1 - c) * Real.cosh (1 / 2 * t) - c * Real.cosh (3 / 2 * t) =
        (Real.cosh (ν * t) - (1 + (ν * t) ^ 2 / 2)) -
          (1 - c) * (Real.cosh (1 / 2 * t) - (1 + (1 / 2 * t) ^ 2 / 2)) -
            c * (Real.cosh (3 / 2 * t) - (1 + (3 / 2 * t) ^ 2 / 2)) := by
      rw [hc]
      ring
    have ht4 : 0 ≤ t ^ 4 := by positivity
    rw [h7]
    calc |(Real.cosh (ν * t) - (1 + (ν * t) ^ 2 / 2)) -
          (1 - c) * (Real.cosh (1 / 2 * t) - (1 + (1 / 2 * t) ^ 2 / 2)) -
            c * (Real.cosh (3 / 2 * t) - (1 + (3 / 2 * t) ^ 2 / 2))|
        ≤ |Real.cosh (ν * t) - (1 + (ν * t) ^ 2 / 2)| +
          |1 - c| * |Real.cosh (1 / 2 * t) - (1 + (1 / 2 * t) ^ 2 / 2)| +
            |c| * |Real.cosh (3 / 2 * t) - (1 + (3 / 2 * t) ^ 2 / 2)| := by
          rw [← abs_mul, ← abs_mul]
          exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ (ν * t) ^ 4 / 24 * Real.cosh (m * t) + |1 - c| * ((1 / 2 * t) ^ 4 / 24 * Real.cosh (m * t)) +
            |c| * ((3 / 2 * t) ^ 4 / 24 * Real.cosh (m * t)) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
          · exact h2.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
          · exact h3.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
      _ = A * (t ^ 4 * Real.cosh (m * t)) := by
          rw [hA]
          ring
  set C₀ : ℝ := 16 * Real.Gamma (5 / 2) / √(Real.pi / 2) with hC₀
  have hC₀' : 0 ≤ C₀ := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
    positivity
  refine ⟨A * Real.exp (m ^ 2) * C₀, by positivity, fun z hz ↦ ?_⟩
  have hz0 : 0 < z := by linarith
  -- the main terms
  have h1 : √(Real.pi / (2 * z)) * Real.exp (-z) * (1 + (4 * ν ^ 2 - 1) / (8 * z)) =
      (1 - c) * besselK (1 / 2) z + c * besselK (3 / 2) z := by
    rw [besselK_half, besselK_three_halves hz0, hc]
    field_simp
    ring
  have hi1 := integrableOn_besselK ν hz0
  have hi2 := (integrableOn_besselK (1 / 2) hz0).const_mul (1 - c)
  have hi3 := (integrableOn_besselK (3 / 2) hz0).const_mul c
  have h2 : besselK ν z - √(Real.pi / (2 * z)) * Real.exp (-z) * (1 + (4 * ν ^ 2 - 1) / (8 * z)) =
      ∫ t in Ioi 0, Real.exp (-(z * Real.cosh t)) *
        (Real.cosh (ν * t) - (1 - c) * Real.cosh (1 / 2 * t) - c * Real.cosh (3 / 2 * t)) := by
    have hi23 : IntegrableOn (fun t ↦
        (1 - c) * (Real.exp (-(z * Real.cosh t)) * Real.cosh (1 / 2 * t)) +
          c * (Real.exp (-(z * Real.cosh t)) * Real.cosh (3 / 2 * t))) (Ioi 0) := hi2.add hi3
    rw [h1, besselK, besselK, besselK, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi2 hi3, ← integral_sub hi1 hi23]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  -- the error term
  have hbound : ∀ t : ℝ, ‖Real.exp (-(z * Real.cosh t)) *
      (Real.cosh (ν * t) - (1 - c) * Real.cosh (1 / 2 * t) - c * Real.cosh (3 / 2 * t))‖ ≤
        A * Real.exp (m ^ 2) * Real.exp (-z) * (t ^ 4 * Real.exp (-(z / 4) * t ^ 2)) := by
    intro t
    have h3 := one_add_sq_div_two_le_cosh t
    have h4 := abs_mul_le_sq_div_add m t one_pos
    have h5 : Real.exp (-(z * Real.cosh t)) * Real.cosh (m * t) ≤
        Real.exp (m ^ 2) * Real.exp (-z) * Real.exp (-(z / 4) * t ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (cosh_le_exp_abs _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h6 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(z * Real.cosh t)) *
          |Real.cosh (ν * t) - (1 - c) * Real.cosh (1 / 2 * t) - c * Real.cosh (3 / 2 * t)|
        ≤ Real.exp (-(z * Real.cosh t)) * (A * (t ^ 4 * Real.cosh (m * t))) :=
          mul_le_mul_of_nonneg_left (hE t) (Real.exp_pos _).le
      _ = A * t ^ 4 * (Real.exp (-(z * Real.cosh t)) * Real.cosh (m * t)) := by ring
      _ ≤ A * t ^ 4 * (Real.exp (m ^ 2) * Real.exp (-z) * Real.exp (-(z / 4) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have hint : IntegrableOn (fun t : ℝ ↦ A * Real.exp (m ^ 2) * Real.exp (-z) *
      (t ^ 4 * Real.exp (-(z / 4) * t ^ 2))) (Ioi 0) := by
    have h4 := (integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < z / 4) (s := 4)
      (by norm_num)).const_mul (A * Real.exp (m ^ 2) * Real.exp (-z))
    refine Integrable.integrableOn (h4.congr (Eventually.of_forall fun s ↦ ?_))
    norm_cast
  rw [h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_pow_four_mul_exp hz0]
  ring

end RWRETrees
