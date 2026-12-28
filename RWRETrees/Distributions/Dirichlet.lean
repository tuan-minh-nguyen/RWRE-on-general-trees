module

public import Mathlib

/-! # The Dirichlet distribution

* `dirichlet a`: the Dirichlet distribution with parameters `a = (a_i)`, the law of
  `(G_i / ∑_j G_j)_i` for independent random variables `G_i` with the Gamma distribution with shape
  `a_i` and rate `1`.
* `lintegral_gammaMeasure`: the moments `E[G^b e^{-s G}]` of a Gamma random variable `G`.
* `lintegral_dirichlet_mul`: the predictive rule. If `ω` has the Dirichlet distribution with parameters
  `a`, then `E[(∏_i ω_i^{k_i}) ω_z] = (a_z + k_z) / ∑_i (a_i + k_i) E[∏_i ω_i^{k_i}]`. Hence independent
  draws with the random probabilities `ω` have the law of the draws from a Pólya urn.
* `lintegral_dirichlet_div_rpow`: the moments `E[(ω_i / ω_j)^x]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

/-! ### Gamma random variables -/

theorem measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

/-- For a Gamma random variable `G` with shape `a` and rate `1`, for `a + b > 0` and `s > -1`,
`E[G^b e^{-s G}] = Γ(a + b) / Γ(a) (1 + s)^{-(a + b)}`. -/
theorem lintegral_gammaMeasure {a b s : ℝ} (ha : 0 < a) (hab : 0 < a + b) (hs : -1 < s) :
    ∫⁻ x, ENNReal.ofReal (x ^ b * Real.exp (-(s * x))) ∂gammaMeasure a 1 =
      ENNReal.ofReal (Real.Gamma (a + b) / Real.Gamma a * (1 + s) ^ (-(a + b))) := by
  have hs1 : 0 < 1 + s := by linarith
  have hG := Real.Gamma_pos_of_pos ha
  have hG' := Real.Gamma_pos_of_pos hab
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF a 1)
    (by fun_prop)]
  have h1 : ∀ᵐ x : ℝ, (gammaPDF a 1 * fun x ↦ ENNReal.ofReal (x ^ b * Real.exp (-(s * x)))) x =
      ENNReal.ofReal (Real.Gamma (a + b) / Real.Gamma a * (1 + s) ^ (-(a + b))) *
        gammaPDF (a + b) (1 + s) x := by
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with x hx
    rw [Pi.mul_apply]
    rcases lt_or_gt_of_ne hx with hx | hx
    · rw [gammaPDF_of_neg hx, gammaPDF_of_neg hx, zero_mul, mul_zero]
    · rw [gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h2 : (1 + s) ^ (-(a + b)) * (1 + s) ^ (a + b) = 1 := by
        rw [← Real.rpow_add hs1, neg_add_cancel, Real.rpow_zero]
      have h3 : x ^ (a + b - 1) = x ^ (a - 1) * x ^ b := by
        rw [← Real.rpow_add hx]
        congr 1
        ring
      have h4 : Real.exp (-((1 + s) * x)) = Real.exp (-(1 * x)) * Real.exp (-(s * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.one_rpow, h3, h4]
      calc 1 / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x)) * (x ^ b * Real.exp (-(s * x)))
          = 1 / Real.Gamma a * x ^ (a - 1) * Real.exp (-(1 * x)) * (x ^ b * Real.exp (-(s * x))) *
            ((1 + s) ^ (-(a + b)) * (1 + s) ^ (a + b)) := by rw [h2, mul_one]
        _ = _ := by field_simp
  rw [lintegral_congr_ae h1, lintegral_const_mul _ (measurable_gammaPDF _ _),
    lintegral_gammaPDF_eq_one hab hs1, mul_one]

theorem ae_pos_gammaMeasure (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, 0 < x := by
  have h1 : {x : ℝ | ¬0 < x} = Set.Iic 0 := by
    ext x
    simp
  rw [ae_iff, h1, gammaMeasure, withDensity_apply _ measurableSet_Iic, setLIntegral_congr (Iio_ae_eq_Iic (μ := volume) (a := (0 : ℝ))).symm]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-! ### The Dirichlet distribution -/

variable {ι : Type*} [Fintype ι]

/-- The joint law of independent Gamma random variables with shapes `a_i` and rate `1`. -/
noncomputable def gammaPi (a : ι → ℝ) : Measure (ι → ℝ) := Measure.pi fun i ↦ gammaMeasure (a i) 1

/-- The Dirichlet distribution with parameters `a`: the law of `(G_i / ∑_j G_j)_i` for independent
Gamma random variables `G_i` with shapes `a_i` and rate `1`. -/
noncomputable def dirichlet (a : ι → ℝ) : Measure (ι → ℝ) :=
  (gammaPi a).map fun x i ↦ x i / ∑ j, x j

variable {a : ι → ℝ}

theorem isProbabilityMeasure_gammaPi (ha : ∀ i, 0 < a i) : IsProbabilityMeasure (gammaPi a) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) := fun i ↦
    isProbabilityMeasure_gammaMeasure (ha i) one_pos
  unfold gammaPi
  infer_instance

theorem ae_pos_gammaPi (ha : ∀ i, 0 < a i) : ∀ᵐ x ∂gammaPi a, ∀ i, 0 < x i := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) := fun i ↦
    isProbabilityMeasure_gammaMeasure (ha i) one_pos
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun i ↦ gammaMeasure (a i) 1) i).quasiMeasurePreserving.ae
    (ae_pos_gammaMeasure (a i))

theorem measurable_normalize : Measurable fun (x : ι → ℝ) (i : ι) ↦ x i / ∑ j, x j :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).div
    (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j)

theorem isProbabilityMeasure_dirichlet (ha : ∀ i, 0 < a i) : IsProbabilityMeasure (dirichlet a) := by
  have := isProbabilityMeasure_gammaPi ha
  exact Measure.isProbabilityMeasure_map measurable_normalize.aemeasurable

/-- The expectation of a product of functions of independent Gamma random variables. -/
theorem lintegral_gammaPi_prod (ha : ∀ i, 0 < a i) {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂gammaPi a = ∏ i, ∫⁻ y, f i y ∂gammaMeasure (a i) 1 := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) 1) := fun i ↦
    isProbabilityMeasure_gammaMeasure (ha i) one_pos
  have h1 : iIndepFun (fun i (x : ι → ℝ) ↦ f i (x i)) (gammaPi a) :=
    iIndepFun_pi (X := f) fun i ↦ (hf i).aemeasurable
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ι → ℝ) ↦ f i (x i)) h1 fun i ↦ (hf i).comp (measurable_pi_apply i)
  rw [h2]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (measurePreserving_eval (fun i ↦ gammaMeasure (a i) 1) i).lintegral_comp (hf i)

/-- The formula `S^{-m} = Γ(m)^{-1} ∫_0^∞ s^{m-1} e^{-s S} ds`. -/
theorem ofReal_rpow_neg_eq {S m : ℝ} (hS : 0 < S) (hm : 0 < m) : ENNReal.ofReal (S ^ (-m)) =
    ENNReal.ofReal (Real.Gamma m)⁻¹ *
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (m - 1) * Real.exp (-(S * s))) := by
  have hG := Real.Gamma_pos_of_pos hm
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hm hS
  have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (m - 1) * Real.exp (-(S * s))) (Set.Ioi 0) := by
    by_contra h3
    rw [integral_undef h3] at h1
    have h4 : 0 < (1 / S) ^ m * Real.Gamma m := by positivity
    exact h4.ne h1
  rw [← ofReal_integral_eq_lintegral_ofReal h2
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) ↦ by
      positivity)), h1, ← ENNReal.ofReal_mul (inv_pos.2 hG).le]
  congr 1
  rw [one_div, Real.inv_rpow hS.le, Real.rpow_neg hS.le]
  field_simp

/-- The moments of a Dirichlet random vector up to a factor that depends only on `∑ a_i` and on the
degree `m = ∑ k_i ≥ 1`. -/
theorem lintegral_dirichlet_pow [Nonempty ι] (ha : ∀ i, 0 < a i) (k : ι → ℕ) (hk : 1 ≤ ∑ i, k i) :
    ∫⁻ y, ∏ i, ENNReal.ofReal (y i) ^ k i ∂dirichlet a =
      ENNReal.ofReal (∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i)) *
        (ENNReal.ofReal (Real.Gamma (∑ i, k i : ℕ))⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (((∑ i, k i : ℕ) : ℝ) - 1) *
            (1 + s) ^ (-((∑ i, a i) + (∑ i, k i : ℕ))))) := by
  have := isProbabilityMeasure_gammaPi ha
  set m := ∑ i, k i with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hk
  have hsm : Measurable fun y : ι → ℝ ↦ ∏ i, ENNReal.ofReal (y i) ^ k i :=
    Finset.measurable_fun_prod _ fun i _ ↦ (measurable_pi_apply i).ennreal_ofReal.pow_const _
  rw [dirichlet, lintegral_map hsm measurable_normalize]
  -- write `S^{-m}` as an integral
  set g : ℝ → (ι → ℝ) → ℝ≥0∞ := fun s x ↦
    ENNReal.ofReal (s ^ ((m : ℝ) - 1)) * ∏ i, ENNReal.ofReal (x i ^ (k i : ℝ) * Real.exp (-(s * x i)))
    with hg
  have h1 : ∀ᵐ x ∂gammaPi a, ∏ i, ENNReal.ofReal (x i / ∑ j, x j) ^ k i =
      ENNReal.ofReal (Real.Gamma m)⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ), g s x := by
    filter_upwards [ae_pos_gammaPi ha] with x hx
    have hS : 0 < ∑ j, x j := Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty
    have h2 : ∏ i, ENNReal.ofReal (x i / ∑ j, x j) ^ k i =
        ENNReal.ofReal (∏ i, x i ^ k i) * ENNReal.ofReal ((∑ j, x j) ^ (-(m : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i).le _),
        Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_pow (div_pos (hx i) hS).le _).symm,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (div_pos (hx i) hS).le _]
      congr 1
      rw [Finset.prod_congr rfl fun i _ ↦ div_pow (x i) (∑ j, x j) (k i), Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, Real.rpow_neg hS.le, Real.rpow_natCast, div_eq_mul_inv]
    rw [h2, ofReal_rpow_neg_eq hS hm0, mul_left_comm]
    congr 1
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    simp only [hg]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i).le _),
      ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    simp only [Real.rpow_natCast]
    have h3 : ∑ i, -(s * x i) = -((∑ j, x j) * s) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_comm]
    rw [h3]
    ring
  have hgm : Measurable (Function.uncurry g) := by
    simp only [hg]
    refine Measurable.mul (by fun_prop) (Finset.measurable_fun_prod _ fun i _ ↦ ?_)
    fun_prop
  have hin : Measurable fun x : ι → ℝ ↦ ∫⁻ s in Set.Ioi (0 : ℝ), g s x := hgm.lintegral_prod_left'
  have hswap : AEMeasurable (Function.uncurry fun (x : ι → ℝ) s ↦ g s x)
      ((gammaPi a).prod (volume.restrict (Set.Ioi 0))) := (hgm.comp measurable_swap).aemeasurable
  rw [lintegral_congr_ae h1, lintegral_const_mul _ hin, lintegral_lintegral_swap hswap]
  -- the inner integrals are moments of Gamma random variables
  have h2 : ∀ s ∈ Set.Ioi (0 : ℝ), ∫⁻ x, g s x ∂gammaPi a =
      ENNReal.ofReal (∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i)) *
        ENNReal.ofReal (s ^ ((m : ℝ) - 1) * (1 + s) ^ (-((∑ i, a i) + m))) := by
    intro s (hs : 0 < s)
    have hs1 : 0 < 1 + s := by linarith
    have hpos : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ by
      have := ha i
      positivity
    simp only [hg]
    rw [lintegral_const_mul _ (Finset.measurable_fun_prod _ fun i _ ↦ by fun_prop),
      lintegral_gammaPi_prod ha (f := fun i y ↦
        ENNReal.ofReal (y ^ (k i : ℝ) * Real.exp (-(s * y)))) fun i ↦ by fun_prop,
      Finset.prod_congr rfl fun i _ ↦ lintegral_gammaMeasure (ha i) (hpos i) (by linarith),
      ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ ?_)]
    · congr 1
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hs1]
      have h3 : ∑ i, -(a i + (k i : ℝ)) = -((∑ i, a i) + m) := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, hm, Nat.cast_sum]
      rw [h3]
      ring
    · exact (div_pos (Real.Gamma_pos_of_pos (hpos i)) (Real.Gamma_pos_of_pos (ha i))).le
    · have := Real.Gamma_pos_of_pos (hpos i)
      have := Real.Gamma_pos_of_pos (ha i)
      positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_const_mul _ (by fun_prop),
    mul_left_comm]

theorem ae_dirichlet [Nonempty ι] (ha : ∀ i, 0 < a i) :
    ∀ᵐ y ∂dirichlet a, (∀ i, 0 < y i) ∧ ∑ i, y i = 1 := by
  have hset : MeasurableSet {y : ι → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i = 1} := by
    have h1 : {y : ι → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i = 1} =
        (⋂ i, {y | 0 < y i}) ∩ {y | ∑ i, y i = 1} := by
      ext y
      simp
    rw [h1]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurableSet_eq_fun
        (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)
  rw [dirichlet, ae_map_iff measurable_normalize.aemeasurable hset]
  filter_upwards [ae_pos_gammaPi ha] with x hx
  have hS : 0 < ∑ j, x j := Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty
  exact ⟨fun i ↦ div_pos (hx i) hS, by rw [← Finset.sum_div, div_self hS.ne']⟩

/-- **The predictive rule for the Dirichlet distribution.** If `ω` has the Dirichlet distribution with
parameters `a`, then `E[(∏_i ω_i^{k_i}) ω_z] = (a_z + k_z) / ∑_i (a_i + k_i) E[∏_i ω_i^{k_i}]`. The
fraction is the probability to draw the colour `z` from a Pólya urn with the initial weights `a_i`,
after each colour `i` has been drawn `k_i` times. -/
theorem lintegral_dirichlet_mul [Nonempty ι] (ha : ∀ i, 0 < a i) (k : ι → ℕ) (z : ι) :
    ∫⁻ y, (∏ i, ENNReal.ofReal (y i) ^ k i) * ENNReal.ofReal (y z) ∂dirichlet a =
      ENNReal.ofReal ((a z + k z) / ∑ i, (a i + k i)) *
        ∫⁻ y, ∏ i, ENNReal.ofReal (y i) ^ k i ∂dirichlet a := by
  classical
  have hpos : ∀ i, 0 < a i + (k i : ℝ) := fun i ↦ by
    have := ha i
    positivity
  have hsum : 0 < ∑ i, (a i + (k i : ℝ)) := Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty
  -- the moments with one more draw of the colour `z` are proportional to `a_z + k_z`
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0∞, ∀ z, ∫⁻ y, (∏ i, ENNReal.ofReal (y i) ^ k i) *
      ENNReal.ofReal (y z) ∂dirichlet a = ENNReal.ofReal (a z + k z) * D := by
    refine ⟨ENNReal.ofReal (∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i)) *
      (ENNReal.ofReal (Real.Gamma (∑ i, k i + 1 : ℕ))⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (((∑ i, k i + 1 : ℕ) : ℝ) - 1) *
          (1 + s) ^ (-((∑ i, a i) + (∑ i, k i + 1 : ℕ))))), fun z ↦ ?_⟩
    set k' : ι → ℕ := fun i ↦ k i + if i = z then 1 else 0 with hk'
    have h1 : ∑ i, k' i = ∑ i, k i + 1 := by
      simp only [hk', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h2 : ∀ y : ι → ℝ, (∏ i, ENNReal.ofReal (y i) ^ k i) * ENNReal.ofReal (y z) =
        ∏ i, ENNReal.ofReal (y i) ^ k' i := fun y ↦ by
      simp only [hk', pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, if_true]
    have h3 : ∏ i, Real.Gamma (a i + k' i) / Real.Gamma (a i) =
        (a z + k z) * ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
      have h4 : ∏ i ∈ Finset.univ.erase z, Real.Gamma (a i + k' i) / Real.Gamma (a i) =
          ∏ i ∈ Finset.univ.erase z, Real.Gamma (a i + k i) / Real.Gamma (a i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp only [hk', if_neg (Finset.ne_of_mem_erase hi), add_zero]
      have h5 : Real.Gamma (a z + k' z) = (a z + k z) * Real.Gamma (a z + k z) := by
        rw [← Real.Gamma_add_one (hpos z).ne']
        congr 1
        simp only [hk', if_true]
        push_cast
        ring
      rw [h4, h5]
      ring
    simp only [h2]
    rw [lintegral_dirichlet_pow ha k' (by omega), h1, h3, ENNReal.ofReal_mul (hpos z).le, mul_assoc]
  -- the sum over all colours
  have h1 : ∑ z, ∫⁻ y, (∏ i, ENNReal.ofReal (y i) ^ k i) * ENNReal.ofReal (y z) ∂dirichlet a =
      ∫⁻ y, ∏ i, ENNReal.ofReal (y i) ^ k i ∂dirichlet a := by
    rw [← lintegral_finsetSum _ fun z _ ↦ ?_]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_dirichlet ha] with y hy
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hy.1 i).le, hy.2,
        ENNReal.ofReal_one, mul_one]
    · exact (Finset.measurable_fun_prod _ fun i _ ↦
        (measurable_pi_apply i).ennreal_ofReal.pow_const _).mul (measurable_pi_apply z).ennreal_ofReal
  simp only [hD] at h1 ⊢
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hpos i).le] at h1
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos (hpos z) hsum).le, div_mul_cancel₀ _ hsum.ne']

/-- **The moments of ratios.** If `ω` has the Dirichlet distribution with parameters `a`, then
`E[(ω_i / ω_j)^x] = Γ(a_i + x) Γ(a_j - x) / (Γ(a_i) Γ(a_j))` for `i ≠ j` and `-a_i < x < a_j`. -/
theorem lintegral_dirichlet_div_rpow [Nonempty ι] (ha : ∀ i, 0 < a i) {i j : ι} (hij : i ≠ j) {x : ℝ}
    (hx1 : -a i < x) (hx2 : x < a j) :
    ∫⁻ y, ENNReal.ofReal ((y i / y j) ^ x) ∂dirichlet a =
      ENNReal.ofReal (Real.Gamma (a i + x) / Real.Gamma (a i) *
        (Real.Gamma (a j - x) / Real.Gamma (a j))) := by
  classical
  rw [dirichlet, lintegral_map (by fun_prop) measurable_normalize]
  -- the ratio is the ratio of the Gamma random variables
  set f : ι → ℝ → ℝ≥0∞ := fun l y ↦ if l = i then ENNReal.ofReal (y ^ x * Real.exp (-(0 * y))) else
    if l = j then ENNReal.ofReal (y ^ (-x) * Real.exp (-(0 * y))) else 1 with hf
  have hfm : ∀ l, Measurable (f l) := fun l ↦ by
    simp only [hf]
    split_ifs <;> fun_prop
  have h2 : ∀ᵐ y ∂gammaPi a, ENNReal.ofReal (((y i / ∑ l, y l) / (y j / ∑ l, y l)) ^ x) =
      ∏ l, f l (y l) := by
    filter_upwards [ae_pos_gammaPi ha] with y hy
    have hS : 0 < ∑ l, y l := Finset.sum_pos (fun l _ ↦ hy l) Finset.univ_nonempty
    have h3 : ∏ l, f l (y l) = f i (y i) * f j (y j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.prod_eq_one, mul_one]
      intro l hl
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      simp only [hf, if_neg hl.2.1, if_neg hl.1]
    rw [h3]
    simp only [hf, if_true, if_neg hij.symm, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hy i).le _)]
    congr 1
    rw [div_div_div_cancel_right₀ hS.ne', Real.div_rpow (hy i).le (hy j).le,
      Real.rpow_neg (hy j).le, div_eq_mul_inv]
  rw [lintegral_congr_ae h2, lintegral_gammaPi_prod ha hfm,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one, mul_one]
  · simp only [hf, if_true, if_neg hij.symm]
    have hGi := Real.Gamma_pos_of_pos (ha i)
    have hGi' := Real.Gamma_pos_of_pos (by linarith : 0 < a i + x)
    rw [lintegral_gammaMeasure (ha i) (by linarith) (by norm_num),
      lintegral_gammaMeasure (ha j) (by linarith) (by norm_num), add_zero, Real.one_rpow,
      Real.one_rpow, mul_one, mul_one, ← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg]
  · intro l hl
    rw [Finset.mem_erase, Finset.mem_erase] at hl
    have : IsProbabilityMeasure (gammaMeasure (a l) 1) :=
      isProbabilityMeasure_gammaMeasure (ha l) one_pos
    simp only [hf, if_neg hl.2.1, if_neg hl.1, lintegral_one, measure_univ]

end RWRETrees
