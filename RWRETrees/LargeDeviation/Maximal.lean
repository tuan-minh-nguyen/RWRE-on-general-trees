module

public import Mathlib

/-! # Maximal inequalities for independent random variables

* `measure_exists_le_prod_le`: Doob's maximal inequality for the nonnegative martingale
  `∏_{i ≤ k} X_i`, where the `X_i ≥ 0` are independent with mean one.
* `measure_exists_le_abs_sum_le`: Doob's maximal inequality for the square of the martingale
  `∑_{i ≤ k} ξ_i`, where the `ξ_i` are independent and centred (Kolmogorov's inequality).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace RWRETrees

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Doob's maximal inequality, for a nonnegative submartingale. -/
theorem measure_exists_ge_le_of_submartingale {f : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ mΩ}
    (hsub : Submartingale f 𝒢 μ) (h0 : 0 ≤ f) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    μ {ω | ∃ k ≤ n, a ≤ f k ω} ≤ ENNReal.ofReal ((∫ ω, f n ω ∂μ) / a) := by
  have h := maximal_ineq hsub h0 (ε := a.toNNReal) n
  rw [Real.coe_toNNReal a ha.le] at h
  have hset : {ω | ∃ k ≤ n, a ≤ f k ω} =
      {ω | a ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ f k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
  rw [hset]
  have hle : ENNReal.ofReal (∫ ω in {ω | a ≤
      (range (n + 1)).sup' nonempty_range_add_one fun k ↦ f k ω}, f n ω ∂μ) ≤
      ENNReal.ofReal (∫ ω, f n ω ∂μ) :=
    ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hsub.integrable n)
      (Filter.Eventually.of_forall fun ω ↦ h0 n ω))
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ha))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h.trans hle

/-- The products of independent nonnegative random variables with mean one form a martingale. -/
theorem martingale_prod {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hint : ∀ i, Integrable (X i) μ) (h1 : ∀ i, ∫ ω, X i ω ∂μ = 1) :
    Martingale (fun k ω ↦ ∏ i ∈ range (k + 1), X i ω)
      (Filtration.natural X fun i ↦ (hX i).stronglyMeasurable) μ := by
  set 𝒢 := Filtration.natural X fun i ↦ (hX i).stronglyMeasurable with h𝒢
  have hXm : ∀ i k, i ≤ k → StronglyMeasurable[𝒢 k] (X i) := fun i k h ↦
    ((Filtration.stronglyAdapted_natural fun i ↦ (hX i).stronglyMeasurable) i).mono (𝒢.mono h)
  have hadp : StronglyAdapted 𝒢 fun k ω ↦ ∏ i ∈ range (k + 1), X i ω := fun k ↦
    Finset.stronglyMeasurable_fun_prod _ fun i hi ↦ hXm i k (by
      rw [Finset.mem_range] at hi
      omega)
  have hindep : ∀ k, IndepFun (fun ω ↦ ∏ i ∈ range k, X i ω) (X k) μ := fun k ↦ by
    have := hind.indepFun_prod_range_succ hX k
    convert! this using 1
    ext ω
    rw [Finset.prod_apply]
  have hpint : ∀ k, Integrable (fun ω ↦ ∏ i ∈ range k, X i ω) μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.prod_range_succ]
      exact (hindep k).integrable_mul ih (hint k)
  refine martingale_nat hadp (fun k ↦ hpint (k + 1)) fun k ↦ ?_
  have h2 : (fun ω ↦ ∏ i ∈ range (k + 1 + 1), X i ω) =
      (fun ω ↦ ∏ i ∈ range (k + 1), X i ω) * X (k + 1) := by
    ext ω
    rw [Finset.prod_range_succ]
    rfl
  rw [h2]
  have h3 : μ[X (k + 1) | 𝒢 k] =ᵐ[μ] fun _ ↦ ∫ ω, X (k + 1) ω ∂μ :=
    condExp_indep_eq (hX _).comap_le (𝒢.le k) (comap_measurable (X (k + 1))).stronglyMeasurable
      (hind.indep_comap_natural_of_lt (fun i ↦ (hX i).stronglyMeasurable) k.lt_succ_self)
  have h4 := condExp_mul_of_stronglyMeasurable_left (hadp k)
    (h2 ▸ hpint (k + 1 + 1)) (hint (k + 1))
  filter_upwards [h3, h4] with ω h5 h6
  rw [h6, Pi.mul_apply, h5, h1, mul_one]

/-- Doob's maximal inequality for products of independent nonnegative random variables with mean
one. -/
theorem measure_exists_le_prod_le {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (h0 : ∀ i ω, 0 ≤ X i ω) (hint : ∀ i, Integrable (X i) μ)
    (h1 : ∀ i, ∫ ω, X i ω ∂μ = 1) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    μ {ω | ∃ k ≤ n, a ≤ ∏ i ∈ range (k + 1), X i ω} ≤ ENNReal.ofReal a⁻¹ := by
  have hM := martingale_prod hX hind hint h1
  have h2 := measure_exists_ge_le_of_submartingale hM.submartingale
    (fun k ω ↦ Finset.prod_nonneg fun i _ ↦ h0 i ω) ha n
  refine h2.trans_eq ?_
  have h3 : ∫ ω, ∏ i ∈ range (n + 1), X i ω ∂μ = 1 := by
    have h4 := hM.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    simp only [setIntegral_univ] at h4
    rw [← h4]
    simpa using h1 0
  rw [h3, one_div]

/-- The sums of independent centred random variables form a martingale. -/
theorem martingale_sum {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hint : ∀ i, Integrable (ξ i) μ) (h0 : ∀ i, ∫ ω, ξ i ω ∂μ = 0) :
    Martingale (fun k ω ↦ ∑ i ∈ range (k + 1), ξ i ω)
      (Filtration.natural ξ fun i ↦ (hξ i).stronglyMeasurable) μ := by
  set 𝒢 := Filtration.natural ξ fun i ↦ (hξ i).stronglyMeasurable with h𝒢
  have hadp : StronglyAdapted 𝒢 fun k ω ↦ ∑ i ∈ range (k + 1), ξ i ω := fun k ↦
    Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      ((Filtration.stronglyAdapted_natural fun i ↦ (hξ i).stronglyMeasurable) i).mono
        (𝒢.mono (by rw [Finset.mem_range] at hi; omega))
  have hsint : ∀ k, Integrable (fun ω ↦ ∑ i ∈ range k, ξ i ω) μ := fun k ↦
    integrable_finsetSum _ fun i _ ↦ hint i
  refine martingale_nat hadp (fun k ↦ hsint (k + 1)) fun k ↦ ?_
  have h2 : (fun ω ↦ ∑ i ∈ range (k + 1 + 1), ξ i ω) =
      (fun ω ↦ ∑ i ∈ range (k + 1), ξ i ω) + ξ (k + 1) := by
    ext ω
    rw [Finset.sum_range_succ]
    rfl
  rw [h2]
  have h3 : μ[ξ (k + 1) | 𝒢 k] =ᵐ[μ] fun _ ↦ ∫ ω, ξ (k + 1) ω ∂μ :=
    condExp_indep_eq (hξ _).comap_le (𝒢.le k) (comap_measurable (ξ (k + 1))).stronglyMeasurable
      (hind.indep_comap_natural_of_lt (fun i ↦ (hξ i).stronglyMeasurable) k.lt_succ_self)
  have h4 := condExp_add (hsint (k + 1)) (hint (k + 1)) (𝒢 k)
  have h5 : μ[fun ω ↦ ∑ i ∈ range (k + 1), ξ i ω | 𝒢 k] = fun ω ↦ ∑ i ∈ range (k + 1), ξ i ω :=
    condExp_of_stronglyMeasurable (𝒢.le k) (hadp k) (hsint (k + 1))
  filter_upwards [h3, h4] with ω h6 h7
  rw [h7, Pi.add_apply, h5, h6, h0, add_zero]

/-- Kolmogorov's maximal inequality. -/
theorem measure_exists_le_abs_sum_le {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ μ) (hL2 : ∀ i, MemLp (ξ i) 2 μ) (h0 : ∀ i, ∫ ω, ξ i ω ∂μ = 0) {a : ℝ}
    (ha : 0 < a) (n : ℕ) : μ {ω | ∃ k ≤ n, a ≤ |∑ i ∈ range (k + 1), ξ i ω|} ≤
      ENNReal.ofReal ((∑ i ∈ range (n + 1), Var[ξ i; μ]) / a ^ 2) := by
  have hM := martingale_sum hξ hind (fun i ↦ (hL2 i).integrable one_le_two) h0
  set 𝒢 := Filtration.natural ξ fun i ↦ (hξ i).stronglyMeasurable with h𝒢
  have hSL2 : ∀ k, MemLp (fun ω ↦ ∑ i ∈ range k, ξ i ω) 2 μ := fun k ↦
    memLp_finsetSum _ fun i _ ↦ hL2 i
  -- the square of the martingale is a submartingale, by Jensen's inequality
  have hsub : Submartingale (fun k ω ↦ (∑ i ∈ range (k + 1), ξ i ω) ^ 2) 𝒢 μ := by
    refine submartingale_nat (fun k ↦ (hM.stronglyAdapted k).pow 2)
      (fun k ↦ (hSL2 (k + 1)).integrable_sq) fun k ↦ ?_
    have h1 := hM.condExp_ae_eq k.le_succ
    have h2 := ConvexOn.map_condExp_le_univ (φ := fun x : ℝ ↦ x ^ 2) (𝒢.le k)
      (even_two.convexOn_pow) (continuous_pow 2).lowerSemicontinuous
      (hM.integrable (k + 1)) (hSL2 (k + 1 + 1)).integrable_sq
    filter_upwards [h1, h2] with ω h3 h4
    rw [← h3]
    exact h4
  have h1 := measure_exists_ge_le_of_submartingale hsub (fun k ω ↦ sq_nonneg _)
    (by positivity : 0 < a ^ 2) n
  have hset : {ω | ∃ k ≤ n, a ≤ |∑ i ∈ range (k + 1), ξ i ω|} =
      {ω | ∃ k ≤ n, a ^ 2 ≤ (∑ i ∈ range (k + 1), ξ i ω) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [sq_le_sq, abs_of_pos ha]
  rw [hset]
  refine h1.trans_eq ?_
  congr 2
  have h2 : Var[∑ i ∈ range (n + 1), ξ i; μ] = ∑ i ∈ range (n + 1), Var[ξ i; μ] :=
    IndepFun.variance_sum (fun i _ ↦ hL2 i) fun i _ j _ hij ↦ hind.indepFun hij
  rw [← h2, variance_eq_integral (Finset.aemeasurable_sum _ fun i _ ↦ (hξ i).aemeasurable)]
  have h3 : ∫ ω, (∑ i ∈ range (n + 1), ξ i) ω ∂μ = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hL2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ h0 i
  rw [h3]
  simp only [Finset.sum_apply, sub_zero]

end RWRETrees
