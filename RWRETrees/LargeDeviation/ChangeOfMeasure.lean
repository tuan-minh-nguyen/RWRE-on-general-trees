module

public import Mathlib

/-! # Change of measure for independent random variables

For independent random variables `Y_i` and densities `D_i` with `E[D_i(Y_i)] = 1`, let
`P' = ∏_{i ∈ F} D_i(Y_i) P` for a finite set `F` of indices. Under `P'` the random variables `Y_i`
are still independent, and the law of `Y_i` has density `D_i` for `i ∈ F` and is unchanged for
`i ∉ F`. This is used with exponential densities in the proof of Proposition 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace RWRETrees

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- The measure `∏_{i ∈ F} D_i(Y_i) P`. -/
noncomputable def productTilt (μ : Measure Ω) (Y : ι → Ω → ℝ) (D : ι → ℝ → ℝ≥0∞) (F : Finset ι) :
    Measure Ω := μ.withDensity fun ω ↦ ∏ i ∈ F, D i (Y i ω)

variable {μ : Measure Ω} {Y : ι → Ω → ℝ} {D : ι → ℝ → ℝ≥0∞} {F : Finset ι}

theorem measurable_prod_comp (hY : ∀ i, Measurable (Y i)) (hD : ∀ i, Measurable (D i))
    (F : Finset ι) : Measurable fun ω ↦ ∏ i ∈ F, D i (Y i ω) :=
  Finset.measurable_fun_prod _ fun i _ ↦ (hD i).comp (hY i)

open scoped Classical in
/-- Expectations of products under the new measure. -/
theorem lintegral_prod_productTilt (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hD : ∀ i, Measurable (D i)) (h1 : ∀ i ∈ F, ∫⁻ ω, D i (Y i ω) ∂μ = 1) (S : Finset ι)
    {g : ι → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ ω, ∏ i ∈ S, g i (Y i ω) ∂productTilt μ Y D F =
      ∏ i ∈ S, if i ∈ F then ∫⁻ ω, D i (Y i ω) * g i (Y i ω) ∂μ else ∫⁻ ω, g i (Y i ω) ∂μ := by
  set h : ι → ℝ → ℝ≥0∞ := fun i y ↦ (if i ∈ F then D i y else 1) * if i ∈ S then g i y else 1
    with hh
  have hhm : ∀ i, Measurable (h i) := fun i ↦ by
    refine Measurable.mul ?_ ?_
    · split_ifs
      exacts [hD i, measurable_const]
    · split_ifs
      exacts [hg i, measurable_const]
  have hprod : ∀ ω, (∏ i ∈ F, D i (Y i ω)) * ∏ i ∈ S, g i (Y i ω) =
      ∏ i ∈ F ∪ S, h i (Y i ω) := fun ω ↦ by
    rw [hh, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  rw [productTilt, lintegral_withDensity_eq_lintegral_mul _ (measurable_prod_comp hY hD F)
    (measurable_prod_comp hY hg S)]
  simp only [Pi.mul_apply, hprod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (F ∪ S) (fun i ω ↦ h i (Y i ω))
    (hind.comp h hhm) fun i ↦ (hhm i).comp (hY i)]
  rw [← Finset.prod_subset Finset.subset_union_right]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [hh, if_pos hi]
    split_ifs
    · rfl
    · simp only [one_mul]
  · intro i hi hiS
    have hiF : i ∈ F := (Finset.mem_union.1 hi).resolve_right hiS
    simp only [hh, if_neg hiS, if_pos hiF, mul_one]
    exact h1 i hiF

variable (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hD : ∀ i, Measurable (D i))
  (h1 : ∀ i ∈ F, ∫⁻ ω, D i (Y i ω) ∂μ = 1)

include hY hind hD h1

theorem isProbabilityMeasure_productTilt : IsProbabilityMeasure (productTilt μ Y D F) := by
  classical
  refine ⟨?_⟩
  have h := lintegral_prod_productTilt hY hind hD h1 ∅ (g := fun _ _ ↦ 1) fun _ ↦ measurable_const
  simpa using h

/-- The probability of an event for a single variable. -/
theorem productTilt_preimage {i : ι} (hi : i ∈ F) {B : Set ℝ} (hB : MeasurableSet B) :
    productTilt μ Y D F (Y i ⁻¹' B) = ∫⁻ ω in Y i ⁻¹' B, D i (Y i ω) ∂μ := by
  classical
  have h := lintegral_prod_productTilt hY hind hD h1 {i} (g := fun _ ↦ B.indicator 1)
    fun _ ↦ measurable_one.indicator hB
  simp only [Finset.prod_singleton, if_pos hi] at h
  rw [← lintegral_indicator_one (hY i hB), ← lintegral_indicator (hY i hB)]
  refine h.trans (lintegral_congr fun ω ↦ ?_)
  by_cases hω : Y i ω ∈ B
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (by exact hω), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (by exact hω), mul_zero]

/-- The random variables stay independent under the new measure. -/
theorem iIndepFun_productTilt : iIndepFun Y (productTilt μ Y D F) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  set B' : ι → Set ℝ := fun i ↦ if i ∈ S then B i else Set.univ with hB'
  have hB'm : ∀ i, MeasurableSet (B' i) := fun i ↦ by
    simp only [hB']
    split_ifs with hi
    exacts [hB i hi, .univ]
  have hkey : ∀ S' : Finset ι, productTilt μ Y D F (⋂ i ∈ S', Y i ⁻¹' B' i) =
      ∫⁻ ω, ∏ i ∈ S', (B' i).indicator 1 (Y i ω) ∂productTilt μ Y D F := fun S' ↦ by
    rw [← lintegral_indicator_one (Finset.measurableSet_biInter _ fun i _ ↦ hY i (hB'm i))]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ∀ i ∈ S', Y i ω ∈ B' i
    · rw [Set.indicator_of_mem (by simpa using hω), Pi.one_apply]
      exact (Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (hω i hi) _).symm
    · rw [Set.indicator_of_notMem (by simpa using hω)]
      push Not at hω
      obtain ⟨i, hi, hi'⟩ := hω
      exact (Finset.prod_eq_zero hi (Set.indicator_of_notMem hi' _)).symm
  have h2 : ∀ i ∈ S, Y i ⁻¹' B i = Y i ⁻¹' B' i := fun i hi ↦ by simp only [hB', if_pos hi]
  have h3 : (⋂ i ∈ S, Y i ⁻¹' B i) = ⋂ i ∈ S, Y i ⁻¹' B' i := Set.iInter₂_congr h2
  have hg : ∀ i, Measurable ((B' i).indicator (1 : ℝ → ℝ≥0∞)) := fun i ↦
    measurable_one.indicator (hB'm i)
  rw [h3, hkey, lintegral_prod_productTilt hY hind hD h1 S hg]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have h4 := hkey {i}
  rw [lintegral_prod_productTilt hY hind hD h1 {i} hg] at h4
  simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton] at h4
  rw [h2 i hi, h4]

end RWRETrees
