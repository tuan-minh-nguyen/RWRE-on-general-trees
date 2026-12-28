module

public import RWRETrees
public import StatementCheck.Definitions

/-! # The dictionary for sums of independent random variables

In the library the function `ψ_j` in (21) has real values, and the integrability of `e^{x Y_j}` is a separate
condition. In `Definitions.lean` the function takes values in `(-∞, ∞]`.

* `psi_lt_top_iff`: for `j ≥ 1` the number `ψ_j(x)` is finite if and only if `e^{x Y_j}` is integrable.
* `toReal_psi`: the real function in the library is the real part of `ψ_j`.
* `boundedPsi`: the condition (26).
* `rateFunction_eq`: under this condition the function `I` in (25) is finite, and it is that of the
  library. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}

/-- The expectation of a non-negative function as an integral with values in `[0, ∞]`. -/
theorem ofReal_integral_le (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  by_cases h : Integrable f P
  · exact (ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall hf)).le
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact zero_le

theorem integrable_of_lintegral_lt_top {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P < ∞) : Integrable f P :=
  (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (Eventually.of_forall hf0)).1 h.ne

variable [IsProbabilityMeasure P] (hY : ∀ j, Measurable (Y j))

/-- If `e^{x Y_j}` is integrable, then `ψ_j(x)` is a real number. -/
theorem psi_eq_coe {j : ℕ} {x : ℝ} (h : Integrable (fun ω ↦ Real.exp (x * Y j ω)) P) :
    StatementCheck.psi P Y j x = (RWRETrees.psi P Y j x : ℝ) := by
  rw [StatementCheck.psi, RWRETrees.psi, ← ofReal_integral_eq_lintegral_ofReal h
    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
  have h1 : 0 < ∫ ω, Real.exp (x * Y j ω) ∂P := mgf_pos h
  rw [ENNReal.log_ofReal_of_pos h1, EReal.coe_mul, EReal.coe_coe_eq_natCast]
  rfl

include hY in
omit [IsProbabilityMeasure P] in
theorem psi_eq_top {j : ℕ} (hj : j ≠ 0) {x : ℝ} (h : ¬Integrable (fun ω ↦ Real.exp (x * Y j ω)) P) :
    StatementCheck.psi P Y j x = ⊤ := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (x * Y j ω)) ∂P = ∞ := by
    by_contra h2
    exact h (integrable_of_lintegral_lt_top ((hY j).const_mul x).exp (fun ω ↦ (Real.exp_pos _).le)
      (lt_top_iff_ne_top.2 h2))
  rw [StatementCheck.psi, h1, ENNReal.log_top, EReal.mul_top_of_pos]
  exact_mod_cast Nat.pos_of_ne_zero hj

include hY in
/-- For `j ≥ 1` the number `ψ_j(x)` is finite if and only if `e^{x Y_j}` is integrable. -/
theorem psi_lt_top_iff {j : ℕ} (hj : j ≠ 0) {x : ℝ} :
    StatementCheck.psi P Y j x < ⊤ ↔ Integrable (fun ω ↦ Real.exp (x * Y j ω)) P := by
  constructor
  · intro h
    by_contra h1
    exact h.ne (psi_eq_top hY hj h1)
  · intro h
    rw [psi_eq_coe h]
    exact EReal.coe_lt_top _

include hY in
/-- The function `ψ_j` of the library. -/
theorem toReal_psi (j : ℕ) (x : ℝ) : (StatementCheck.psi P Y j x).toReal = RWRETrees.psi P Y j x := by
  by_cases h : Integrable (fun ω ↦ Real.exp (x * Y j ω)) P
  · rw [psi_eq_coe h, EReal.toReal_coe]
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [StatementCheck.psi, RWRETrees.psi]
    · rw [psi_eq_top hY hj h, EReal.toReal_top, RWRETrees.psi, cgf, mgf, integral_undef h, Real.log_zero,
        mul_zero]

include hY in
/-- The function `ψ_j` is finite in a neighbourhood of `x`. -/
theorem mem_interior_of_eventually {j : ℕ} (hj : j ≠ 0) {x : ℝ}
    (h : ∀ᶠ y in 𝓝 x, StatementCheck.psi P Y j y < ⊤) : x ∈ interior (integrableExpSet (Y j) P) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h] with y hy
  exact (psi_lt_top_iff hY hj).1 hy

include hY in
/-- **The condition (26)** in the form in which it is used in the library. -/
theorem boundedPsi (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    limsup (fun j ↦ (StatementCheck.psi P Y j x).abs) atTop < ∞) : BoundedPsi P Y := by
  intro x hx
  obtain ⟨B, hB1, hB2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (h x hx)
  refine ⟨B, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hB1, eventually_ne_atTop 0] with j hj hj0
  have h1 : Integrable (fun ω ↦ Real.exp (x * Y j ω)) P := by
    by_contra h2
    rw [psi_eq_top hY hj0 h2, EReal.abs_top] at hj
    exact absurd hj (by simp)
  refine ⟨h1, ?_⟩
  rw [psi_eq_coe h1, EReal.abs_def] at hj
  have h3 := (ENNReal.ofReal_lt_coe_iff (abs_nonneg _)).1 hj
  exact h3.le

theorem coe_liminf_psi (h : BoundedPsi P Y) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    liminf (fun j ↦ StatementCheck.psi P Y j x) atTop =
      ((liminf (fun j ↦ RWRETrees.psi P Y j x) atTop : ℝ) : EReal) := by
  obtain ⟨B, hB⟩ := h x hx
  have h1 : liminf (fun j ↦ StatementCheck.psi P Y j x) atTop =
      liminf (fun j ↦ ((RWRETrees.psi P Y j x : ℝ) : EReal)) atTop :=
    liminf_congr (hB.mono fun j hj ↦ psi_eq_coe hj.1)
  rw [h1]
  exact ((EReal.coe_strictMono.monotone).map_liminf_of_continuousAt (fun j ↦ RWRETrees.psi P Y j x)
    continuous_coe_real_ereal.continuousAt (h.isBoundedUnder_le hx).isCoboundedUnder_ge
      (h.isBoundedUnder_ge hx)).symm

/-- Under the condition (26) the function `I` in (25) is finite, and it is that of the library. -/
theorem rateFunction_eq (h : BoundedPsi P Y) (y : ℝ) :
    rateFunction P Y y = ((rate P Y y : ℝ) : EReal) := by
  have h1 : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
      ((x * y : ℝ) : EReal) - liminf (fun j ↦ StatementCheck.psi P Y j x) atTop =
        ((x * y - liminf (fun j ↦ RWRETrees.psi P Y j x) atTop : ℝ) : EReal) := fun x hx ↦ by
    rw [coe_liminf_psi h hx, EReal.coe_sub]
  rw [rateFunction, biSup_congr h1]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
  · exact EReal.coe_le_coe_iff.2 (h.le_rate hx y)
  · have hne : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    set S : EReal := ⨆ (x : ℝ) (_ : x ∈ Set.Ioo (0 : ℝ) 1),
      ((x * y - liminf (fun j ↦ RWRETrees.psi P Y j x) atTop : ℝ) : EReal) with hS
    have h2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ((x * y - liminf (fun j ↦ RWRETrees.psi P Y j x) atTop : ℝ) : EReal) ≤ S := fun x hx ↦
      le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Set.Ioo (0 : ℝ) 1) ↦
        ((x * y - liminf (fun j ↦ RWRETrees.psi P Y j x) atTop : ℝ) : EReal)) x hx
    clear hS
    clear_value S
    induction S with
    | bot =>
      exact absurd (h2 (1 / 2) (by norm_num)) (not_le.2 (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe s =>
      refine EReal.coe_le_coe_iff.2 (ciSup_le fun x ↦ ?_)
      exact EReal.coe_le_coe_iff.1 (h2 x x.2)

end StatementCheck
