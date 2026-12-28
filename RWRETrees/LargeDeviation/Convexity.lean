module

public import RWRETrees.LargeDeviation.Functional

/-! # Convexity of the cumulant generating functions

* `convexOn_cgf`: the cumulant generating function is convex on the interior of its domain.
* `cgf_le_mul_cgf`: the inequality `log E[e^{x Y}] ≤ (x / y) log E[e^{y Y}]` for `0 < x ≤ y`.
* `iteratedDeriv_two_cgf_le`: the bound for the second derivative in the proof of Theorem 4.3.
* `exists_uniform_bound`: uniform bounds for `ψ_j`, `ψ_j'` and `ψ_j''` on compact subintervals of
  `(0, 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem differentiableOn_cgf : DifferentiableOn ℝ (cgf X μ) (interior (integrableExpSet X μ)) :=
  fun _ hx ↦ (analyticAt_cgf hx).differentiableAt.differentiableWithinAt

/-- The cumulant generating function is convex on the interior of its domain. -/
theorem convexOn_cgf : ConvexOn ℝ (interior (integrableExpSet X μ)) (cgf X μ) := by
  refine convexOn_of_deriv2_nonneg' convex_integrableExpSet.interior differentiableOn_cgf
    (fun x hx ↦ (analyticAt_cgf hx).deriv.differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  have h := variance_tilted_mul hx
  rw [iteratedDeriv_eq_iterate] at h
  rw [← h]
  exact variance_nonneg _ _

/-- The graph of a convex function lies above its tangents. -/
theorem add_deriv_mul_le {f : ℝ → ℝ} {D : Set ℝ} (hf : ConvexOn ℝ D f)
    (hd : ∀ x ∈ D, DifferentiableAt ℝ f x) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    f x + deriv f x * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | h | h
  · have h1 := hf.deriv_le_slope hx hy h (hd x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · subst h
    simp
  · have h1 := hf.slope_le_deriv hy hx h (hd x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

variable [IsProbabilityMeasure μ]

/-- By Jensen's inequality, `E[e^{x Y}] ≤ E[e^{y Y}]^(x / y)` for `0 < x ≤ y`. -/
theorem mgf_le_rpow {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : Integrable (fun ω ↦ Real.exp (y * X ω)) μ) :
    Integrable (fun ω ↦ Real.exp (x * X ω)) μ ∧ mgf X μ x ≤ mgf X μ y ^ (x / y) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hp0 : 0 ≤ x / y := (div_pos hx hy0).le
  have hp1 : x / y ≤ 1 := (div_le_one hy0).2 hxy
  have h1 : ∀ ω, Real.exp (y * X ω) ^ (x / y) = Real.exp (x * X ω) := fun ω ↦ by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hint : Integrable (fun ω ↦ Real.exp (x * X ω)) μ := by
    have h2 : (0 : ℝ) ∈ integrableExpSet X μ := by simp [integrableExpSet]
    exact convex_integrableExpSet.ordConnected.out h2 hy ⟨hx.le, hxy⟩
  refine ⟨hint, ?_⟩
  have h2 := (Real.concaveOn_rpow hp0 hp1).le_map_integral (μ := μ)
    (f := fun ω ↦ Real.exp (y * X ω))
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hy
    (hint.congr (Eventually.of_forall fun ω ↦ (h1 ω).symm))
  simp only [h1] at h2
  exact h2

theorem cgf_le_mul_cgf {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : Integrable (fun ω ↦ Real.exp (y * X ω)) μ) : cgf X μ x ≤ x / y * cgf X μ y := by
  obtain ⟨h1, h2⟩ := mgf_le_rpow hx hxy hy
  rw [cgf, cgf, ← Real.log_rpow (mgf_pos hy)]
  exact Real.log_le_log (mgf_pos h1) h2

theorem sq_le_exp_add_exp_neg (z : ℝ) : z ^ 2 ≤ Real.exp z + Real.exp (-z) - 2 := by
  have h1 : |z / 2| ≤ |Real.sinh (z / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have h2 := sq_le_sq.2 h1
  have h3 : Real.exp z + Real.exp (-z) - 2 = 4 * Real.sinh (z / 2) ^ 2 := by
    have h4 : Real.exp z = Real.exp (z / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h5 : Real.exp (-z) = Real.exp (-(z / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h6 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [h4, h5, Real.sinh_eq]
    linear_combination 2 * h6
  rw [h3]
  linarith

/-- The bound for the second derivative: `h² (log E[e^{x Y}])'' ≤ e^{Λ(x + h) - Λ(x)} +
e^{Λ(x - h) - Λ(x)} - 2`, for `Λ(x) = log E[e^{x Y}]`. -/
theorem iteratedDeriv_two_cgf_le {x h : ℝ} (hh : 0 < h)
    (hx : x ∈ interior (integrableExpSet X μ)) (h1 : x + h ∈ integrableExpSet X μ)
    (h2 : x - h ∈ integrableExpSet X μ) : h ^ 2 * iteratedDeriv 2 (cgf X μ) x ≤
      Real.exp (cgf X μ (x + h) - cgf X μ x) + Real.exp (cgf X μ (x - h) - cgf X μ x) - 2 := by
  have hxi : Integrable (fun ω ↦ Real.exp (x * X ω)) μ :=
    interior_subset (s := integrableExpSet X μ) hx
  have hprob : IsProbabilityMeasure (μ.tilted (x * X ·)) := isProbabilityMeasure_tilted hxi
  have hmgf := mgf_pos hxi
  have hexp : ∀ s : ℝ, x + s ∈ integrableExpSet X μ →
      Integrable (fun ω ↦ Real.exp (s * X ω)) (μ.tilted (x * X ·)) ∧
        ∫ ω, Real.exp (s * X ω) ∂μ.tilted (x * X ·) =
          Real.exp (cgf X μ (x + s) - cgf X μ x) := by
    intro s hs
    have h3 : ∀ ω, Real.exp (x * X ω) * Real.exp (s * X ω) = Real.exp ((x + s) * X ω) :=
      fun ω ↦ by
        rw [← Real.exp_add]
        ring_nf
    constructor
    · rw [integrable_tilted_iff hxi]
      simp only [smul_eq_mul, h3]
      exact hs
    · rw [integral_tilted_mul_eq_mgf]
      simp only [smul_eq_mul, div_mul_eq_mul_div, h3]
      rw [integral_div, Real.exp_sub, exp_cgf hs, exp_cgf hxi]
      rfl
  obtain ⟨h3, h4⟩ := hexp h h1
  obtain ⟨h5, h6⟩ := hexp (-h) (by rwa [← sub_eq_add_neg])
  have hL2 := memLp_tilted_mul hx 2
  rw [← variance_tilted_mul hx]
  calc h ^ 2 * Var[X; μ.tilted (x * X ·)]
      ≤ h ^ 2 * ∫ ω, X ω ^ 2 ∂μ.tilted (x * X ·) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact variance_le_expectation_sq hL2.aestronglyMeasurable
    _ = ∫ ω, (h * X ω) ^ 2 ∂μ.tilted (x * X ·) := by
        rw [← integral_const_mul]
        simp only [mul_pow]
    _ ≤ ∫ ω, (Real.exp (h * X ω) + Real.exp (-h * X ω) - 2) ∂μ.tilted (x * X ·) := by
        refine integral_mono ?_ ((h3.add h5).sub (integrable_const _)) fun ω ↦ ?_
        · simp only [mul_pow]
          exact hL2.integrable_sq.const_mul _
        · have := sq_le_exp_add_exp_neg (h * X ω)
          rwa [← neg_mul] at this
    _ = _ := by
        have h7 := integral_sub (h3.add h5) (integrable_const (μ := μ.tilted (x * X ·)) (2 : ℝ))
        simp only [Pi.add_apply] at h7
        rw [h7, integral_add h3 h5, h4, h6, ← sub_eq_add_neg]
        simp

theorem natCast_mul_exp_div_sub_one_le {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 ≤ c) :
    (j : ℝ) * (Real.exp (c / j) - 1) ≤ c * Real.exp c := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 := Real.add_one_le_exp (-(c / j))
  have h2 : Real.exp (c / j) - 1 ≤ c / j * Real.exp (c / j) := by
    rw [Real.exp_neg] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (c / j)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h3
    linarith
  calc (j : ℝ) * (Real.exp (c / j) - 1) ≤ j * (c / j * Real.exp (c / j)) :=
        mul_le_mul_of_nonneg_left h2 hj0.le
    _ = c * Real.exp (c / j) := by field_simp
    _ ≤ c * Real.exp c := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_self hc hj1)) hc

variable {P : Measure Ω} {Y : ℕ → Ω → ℝ}

theorem convexOn_psi (j : ℕ) : ConvexOn ℝ (interior (integrableExpSet (Y j) P)) (psi P Y j) :=
  convexOn_cgf.smul (Nat.cast_nonneg j)

theorem differentiableAt_psi (j : ℕ) :
    ∀ x ∈ interior (integrableExpSet (Y j) P), DifferentiableAt ℝ (psi P Y j) x := fun _ hx ↦
  (analyticAt_cgf hx).differentiableAt.const_mul _

/-- The assumption (26) of Theorem 4.3: `limsup_j |ψ_j(x)| < ∞` for each `x ∈ (0, 1)`. In
particular `ψ_j(x)` is finite for all sufficiently large `j`. -/
def BoundedPsi (P : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop := ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ,
  ∀ᶠ j in atTop, Integrable (fun ω ↦ Real.exp (x * Y j ω)) P ∧ |psi P Y j x| ≤ B

/-- On each compact subinterval of `(0, 1)` there are uniform bounds for `ψ_j`, `ψ_j'` and `ψ_j''`
for all sufficiently large `j`. -/
theorem exists_uniform_bound [IsProbabilityMeasure P] (h : BoundedPsi P Y) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ x ∈ Set.Icc δ (1 - δ),
      x ∈ interior (integrableExpSet (Y j) P) ∧ |psi P Y j x| ≤ B ∧ |deriv (psi P Y j) x| ≤ B ∧
        deriv (deriv (psi P Y j)) x ≤ B := by
  set a := δ / 4 with ha
  have ha0 : 0 < a := by positivity
  have hδa : δ = 4 * a := by rw [ha]; ring
  obtain ⟨_, h₀⟩ := h a ⟨ha0, by linarith⟩
  obtain ⟨_, h₀'⟩ := h (1 - a) ⟨by linarith, by linarith⟩
  obtain ⟨B₁, h₁⟩ := h (2 * a) ⟨by linarith, by linarith⟩
  obtain ⟨B₂, h₂⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨B₃, h₃⟩ := h (1 - 2 * a) ⟨by linarith, by linarith⟩
  set B₀ := max (max B₁ B₂) (max B₃ 0) with hB₀
  have hB₀0 : 0 ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
  set c := 6 * B₀ with hc
  have hc0 : 0 ≤ c := by positivity
  set B := max (3 * B₀) (max (c / a) (2 * (c * Real.exp c) / a ^ 2)) with hB
  refine ⟨B, le_max_of_le_left (by positivity), ?_⟩
  filter_upwards [h₀, h₀', h₁, h₂, h₃, eventually_ge_atTop 1] with j hj₀ hj₀' hj₁ hj₂ hj₃ hj1
  have hB1 : |psi P Y j (2 * a)| ≤ B₀ := hj₁.2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB2 : |psi P Y j (1 / 2)| ≤ B₀ := hj₂.2.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hB3 : |psi P Y j (1 - 2 * a)| ≤ B₀ :=
    hj₃.2.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hsub : Set.Icc a (1 - a) ⊆ integrableExpSet (Y j) P :=
    convex_integrableExpSet.ordConnected.out hj₀.1 hj₀'.1
  have hint : ∀ x, a < x → x < 1 - a → x ∈ interior (integrableExpSet (Y j) P) := fun x h1 h2 ↦
    interior_maximal (Set.Ioo_subset_Icc_self.trans hsub) isOpen_Ioo ⟨h1, h2⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hconv := convexOn_psi (P := P) (Y := Y) j
  have hdiff := differentiableAt_psi (P := P) (Y := Y) j
  -- the bound for `ψ_j` on `[2 a, 1 - 2 a]`
  have hupper : ∀ x ∈ Set.Icc (2 * a) (1 - 2 * a), psi P Y j x ≤ B₀ := by
    intro x hx
    have h4 := hconv.le_on_segment (hint (2 * a) (by linarith) (by linarith))
      (hint (1 - 2 * a) (by linarith) (by linarith))
      (z := x) (by rw [segment_eq_Icc (by linarith)]; exact hx)
    exact h4.trans (max_le ((le_abs_self _).trans hB1) ((le_abs_self _).trans hB3))
  have hψ : ∀ x ∈ Set.Icc (2 * a) (1 - 2 * a), |psi P Y j x| ≤ 3 * B₀ := by
    intro x hx
    have h4 := hconv.2 (hint x (by linarith [hx.1]) (by linarith [hx.2]))
      (hint (1 - x) (by linarith [hx.2]) (by linarith [hx.1]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h4
    rw [show 1 / 2 * x + 1 / 2 * (1 - x) = 1 / 2 by ring] at h4
    have h5 := hupper (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h6 := hupper x hx
    have h7 := (abs_le.1 hB2).1
    rw [abs_le]
    constructor <;> linarith
  -- the bound for `ψ_j'` on `[3 a, 1 - 3 a]`
  have hψ' : ∀ x ∈ Set.Icc (3 * a) (1 - 3 * a), |deriv (psi P Y j) x| ≤ c / a := by
    intro x hx
    have hx0 := hint x (by linarith [hx.1]) (by linarith [hx.2])
    have h4 := add_deriv_mul_le hconv hdiff hx0
      (hint (x + a) (by linarith [hx.1]) (by linarith [hx.2]))
    have h5 := add_deriv_mul_le hconv hdiff hx0
      (hint (x - a) (by linarith [hx.1]) (by linarith [hx.2]))
    have h6 := abs_le.1 (hψ x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h7 := abs_le.1 (hψ (x + a) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h8 := abs_le.1 (hψ (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [abs_le, neg_le, le_div_iff₀ ha0, le_div_iff₀ ha0]
    constructor <;> linarith
  intro x hx
  have hx1 : x ∈ Set.Icc (3 * a) (1 - 3 * a) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx2 : x ∈ Set.Icc (2 * a) (1 - 2 * a) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxi := hint x (by linarith [hx.1]) (by linarith [hx.2])
  refine ⟨hxi, (hψ x hx2).trans (le_max_left _ _),
    (hψ' x hx1).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  -- the bound for `ψ_j''`
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  rw [deriv_deriv_psi, le_div_iff₀ (by positivity)]
  have h4 := iteratedDeriv_two_cgf_le ha0 hxi
    (interior_subset (hint (x + a) (by linarith [hx.1]) (by linarith [hx.2])))
    (interior_subset (hint (x - a) (by linarith [hx.1]) (by linarith [hx.2])))
  have h5 : ∀ y ∈ Set.Icc (2 * a) (1 - 2 * a), cgf (Y j) P y - cgf (Y j) P x ≤ c / j := by
    intro y hy
    rw [le_div_iff₀ hj0]
    have h6 := (abs_le.1 (hψ x hx2)).1
    have h7 := (abs_le.1 (hψ y hy)).2
    simp only [psi] at h6 h7
    nlinarith
  have h6 := h5 (x + a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h7 := h5 (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h8 := natCast_mul_exp_div_sub_one_le hj1 hc0
  have h9 : a ^ 2 * iteratedDeriv 2 (cgf (Y j) P) x ≤ 2 * (Real.exp (c / j) - 1) := by
    have h10 := Real.exp_le_exp.2 h6
    have h11 := Real.exp_le_exp.2 h7
    linarith
  calc (j : ℝ) * iteratedDeriv 2 (cgf (Y j) P) x * a ^ 2
      = j * (a ^ 2 * iteratedDeriv 2 (cgf (Y j) P) x) := by ring
    _ ≤ j * (2 * (Real.exp (c / j) - 1)) := mul_le_mul_of_nonneg_left h9 hj0.le
    _ ≤ 2 * (c * Real.exp c) := by linarith

end RWRETrees
