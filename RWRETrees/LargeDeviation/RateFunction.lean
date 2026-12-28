module

public import RWRETrees.LargeDeviation.Convexity

/-! # The rate function of Theorem 4.3

* `rate P Y`: the function `I(y) = sup_{0 < x < 1} (x y - liminf_j ψ_j(x))` in (25).
* `BoundedPsi.rate_nonneg`, `BoundedPsi.exists_rate_le`, `BoundedPsi.convexOn_rate`,
  `BoundedPsi.continuous_rate`: the function `I` is nonnegative, of linear growth, convex and
  continuous.
* `BoundedPsi.exists_tilt`: the choice of the parameter `λ` in (28).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The rate function `I(y) = sup_{0 < x < 1} (x y - liminf_j ψ_j(x))` in (25). -/
noncomputable def rate (P : Measure Ω) (Y : ℕ → Ω → ℝ) (y : ℝ) : ℝ :=
  ⨆ x : Set.Ioo (0 : ℝ) 1, ((x : ℝ) * y - liminf (fun j ↦ psi P Y j x) atTop)

theorem deriv_le_deriv_of_convexOn {f : ℝ → ℝ} {D : Set ℝ} (hf : ConvexOn ℝ D f)
    (hd : ∀ x ∈ D, DifferentiableAt ℝ f x) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≤ y) :
    deriv f x ≤ deriv f y := by
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  · have h1 := add_deriv_mul_le hf hd hx hy
    have h2 := add_deriv_mul_le hf hd hy hx
    have h3 : 0 ≤ (deriv f y - deriv f x) * (y - x) := by linarith
    linarith [nonneg_of_mul_nonneg_left h3 (sub_pos.2 h)]

/-- The position of `v` relative to the derivative at a maximum of `x v - f(x)` on an interval. -/
theorem exists_max_tilt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x) (v : ℝ) :
    ∃ lam ∈ Set.Icc a b, (∀ x ∈ Set.Icc a b, x * v - f x ≤ lam * v - f lam) ∧
      (deriv f lam = v ∨ (lam = a ∧ v ≤ deriv f lam) ∨ (lam = b ∧ deriv f lam ≤ v)) := by
  have hcont : ContinuousOn (fun x ↦ x * v - f x) (Set.Icc a b) :=
    ((continuous_id.mul continuous_const).continuousOn).sub
      fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨lam, hlam, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab.le) hcont
  have hderiv : HasDerivAt (fun x ↦ x * v - f x) (v - deriv f lam) lam := by
    have h1 := (hasDerivAt_id lam).mul_const v
    rw [one_mul] at h1
    exact h1.sub (hd lam hlam).hasDerivAt
  refine ⟨lam, hlam, fun x hx ↦ hmax hx, ?_⟩
  have hloc : IsLocalMaxOn (fun x ↦ x * v - f x) (Set.Icc a b) lam := hmax.localize
  have hcone : ∀ y ∈ Set.Icc a b, (y - lam) * (v - deriv f lam) ≤ 0 := by
    intro y hy
    have h1 := hloc.hasFDerivWithinAt_nonpos (hderiv.hasFDerivAt.hasFDerivWithinAt)
      (y := y - lam) (mem_posTangentConeAt_of_segment_subset (by
        rw [add_sub_cancel]
        exact (convex_Icc a b).segment_subset hlam hy))
    simpa using h1
  rcases hlam.1.eq_or_lt with h1 | h1
  · right; left
    refine ⟨h1.symm, ?_⟩
    have h2 := hcone b ⟨hab.le, le_rfl⟩
    by_contra! h3
    have h4 : 0 < (b - lam) * (v - deriv f lam) := mul_pos (by linarith) (by linarith)
    linarith
  · rcases hlam.2.eq_or_lt with h2 | h2
    · right; right
      refine ⟨h2, ?_⟩
      have h3 := hcone a ⟨le_rfl, hab.le⟩
      by_contra! h4
      have h5 : 0 < (lam - a) * (deriv f lam - v) := mul_pos (by linarith) (by linarith)
      nlinarith
    · left
      have h3 := hcone a ⟨le_rfl, hab.le⟩
      have h4 := hcone b ⟨hab.le, le_rfl⟩
      rcases lt_trichotomy (deriv f lam) v with h5 | h5 | h5
      · have : 0 < (b - lam) * (v - deriv f lam) := mul_pos (by linarith) (by linarith)
        linarith
      · exact h5
      · have : 0 < (lam - a) * (deriv f lam - v) := mul_pos (by linarith) (by linarith)
        nlinarith

namespace BoundedPsi

variable {P : Measure Ω} {Y : ℕ → Ω → ℝ} (h : BoundedPsi P Y)

include h

theorem isBoundedUnder_le {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsBoundedUnder (· ≤ ·) atTop fun j ↦ psi P Y j x := by
  obtain ⟨B, hB⟩ := h x hx
  exact ⟨B, eventually_map.2 (hB.mono fun j hj ↦ (abs_le.1 hj.2).2)⟩

theorem isBoundedUnder_ge {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsBoundedUnder (· ≥ ·) atTop fun j ↦ psi P Y j x := by
  obtain ⟨B, hB⟩ := h x hx
  exact ⟨-B, eventually_map.2 (hB.mono fun j hj ↦ (abs_le.1 hj.2).1)⟩

theorem le_liminf_of_eventually {x c : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ᶠ j in atTop, c ≤ psi P Y j x) : c ≤ liminf (fun j ↦ psi P Y j x) atTop :=
  le_liminf_of_le (h.isBoundedUnder_le hx).isCoboundedUnder_ge hc

theorem liminf_le_of_eventually {x c : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ᶠ j in atTop, psi P Y j x ≤ c) : liminf (fun j ↦ psi P Y j x) atTop ≤ c := by
  refine liminf_le_of_le (h.isBoundedUnder_ge hx) fun b hb ↦ ?_
  obtain ⟨j, hj1, hj2⟩ := (hb.and hc).exists
  exact hj1.trans hj2

variable [IsProbabilityMeasure P]

/-- A uniform lower bound for `liminf_j ψ_j(x)`, from the tangent of `ψ_j` at `1 / 2`. -/
theorem exists_le_liminf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
    -C ≤ liminf (fun j ↦ psi P Y j x) atTop := by
  obtain ⟨B, hB0, hB⟩ := exists_uniform_bound h (δ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨2 * B, by positivity, fun x hx ↦ h.le_liminf_of_eventually hx ?_⟩
  set δ := min x (1 - x) / 2 with hδ
  have hδ0 : 0 < δ := by
    have := lt_min hx.1 (sub_pos.2 hx.2)
    positivity
  have h1 := min_le_left x (1 - x)
  have h2 := min_le_right x (1 - x)
  obtain ⟨B', -, hB'⟩ := exists_uniform_bound h hδ0 (by linarith)
  filter_upwards [hB, hB'] with j hj hj'
  obtain ⟨h3, h4, h5, -⟩ := hj (1 / 2) ⟨by norm_num, by norm_num⟩
  have h6 := (hj' x ⟨by linarith, by linarith⟩).1
  have h7 := add_deriv_mul_le (convexOn_psi j) (differentiableAt_psi j) h3 h6
  have h8 : |deriv (psi P Y j) (1 / 2) * (x - 1 / 2)| ≤ B * 1 := by
    rw [abs_mul]
    refine mul_le_mul h5 ?_ (abs_nonneg _) hB0
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have h9 := (abs_le.1 h4).1
  have h10 := (abs_le.1 h8).1
  linarith

theorem bddAbove_rate (y : ℝ) : BddAbove (Set.range fun x : Set.Ioo (0 : ℝ) 1 ↦
    (x : ℝ) * y - liminf (fun j ↦ psi P Y j x) atTop) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_le_liminf
  refine ⟨|y| + C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := hC x x.2
  have h2 : (x : ℝ) * y ≤ |y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos x.2.1]
    exact mul_le_of_le_one_left (abs_nonneg y) x.2.2.le
  simp only
  linarith

/-- The linear growth of the rate function. -/
theorem exists_rate_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, rate P Y y ≤ C + |y| := by
  obtain ⟨C, hC0, hC⟩ := h.exists_le_liminf
  refine ⟨C, hC0, fun y ↦ ?_⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  refine ciSup_le fun x ↦ ?_
  have h1 := hC x x.2
  have h2 : (x : ℝ) * y ≤ |y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_pos x.2.1]
    exact mul_le_of_le_one_left (abs_nonneg y) x.2.2.le
  linarith

theorem le_rate {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    x * y - liminf (fun j ↦ psi P Y j x) atTop ≤ rate P Y y :=
  le_ciSup (h.bddAbove_rate y) ⟨x, hx⟩

/-- The rate function is nonnegative, since `ψ_j(x) ≤ 2 x ψ_j(1 / 2)` for `0 < x < 1 / 2`. -/
theorem rate_nonneg (y : ℝ) : 0 ≤ rate P Y y := by
  obtain ⟨B, hB⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have hB0 : 0 ≤ B := by
    obtain ⟨j, hj⟩ := hB.exists
    exact (abs_nonneg _).trans hj.2
  have hx : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), -(x * (|y| + 2 * B)) ≤ rate P Y y := by
    intro x hx
    have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    refine le_trans ?_ (h.le_rate hx1 y)
    have h1 : liminf (fun j ↦ psi P Y j x) atTop ≤ 2 * x * B := by
      refine h.liminf_le_of_eventually hx1 ?_
      filter_upwards [hB] with j hj
      have h2 := cgf_le_mul_cgf hx.1 hx.2.le hj.1
      have h3 := (abs_le.1 hj.2).2
      calc psi P Y j x = j * cgf (Y j) P x := rfl
        _ ≤ j * (x / (1 / 2) * cgf (Y j) P (1 / 2)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)
        _ = 2 * x * psi P Y j (1 / 2) := by
            rw [psi]
            ring
        _ ≤ 2 * x * B := mul_le_mul_of_nonneg_left h3 (by linarith [hx.1])
    have h2 : -(x * |y|) ≤ x * y := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le y) hx.1.le
      linarith
    linarith
  by_contra! hneg
  set M := |y| + 2 * B + 1 with hM
  have hM0 : 0 < M := by positivity
  set x := min (1 / 4) (-rate P Y y / (2 * M)) with hx'
  have hx0 : 0 < x := lt_min (by norm_num) (div_pos (neg_pos.2 hneg) (by positivity))
  have h1 := hx x ⟨hx0, (min_le_left _ _).trans_lt (by norm_num)⟩
  have h2 : x * (|y| + 2 * B) ≤ x * M := mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have h3 : x * M ≤ -rate P Y y / 2 := by
    calc x * M ≤ -rate P Y y / (2 * M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le
      _ = -rate P Y y / 2 := by field_simp
  linarith

theorem convexOn_rate : ConvexOn ℝ Set.univ (rate P Y) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  refine ciSup_le fun x ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (h.le_rate x.2 v) ha
  have h2 := mul_le_mul_of_nonneg_left (h.le_rate x.2 w) hb
  simp only [smul_eq_mul]
  have h3 : (x : ℝ) * (a * v + b * w) - liminf (fun j ↦ psi P Y j x) atTop =
      a * (x * v - liminf (fun j ↦ psi P Y j x) atTop) +
        b * (x * w - liminf (fun j ↦ psi P Y j x) atTop) := by
    have : b = 1 - a := by linarith
    rw [this]
    ring
  rw [h3]
  exact add_le_add h1 h2

theorem continuous_rate : Continuous (rate P Y) :=
  continuousOn_univ.1 (h.convexOn_rate.continuousOn isOpen_univ)

/-- The lower limit is attained uniformly on compact subintervals of `(0, 1)`. -/
theorem eventually_liminf_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc δ (1 - δ),
      liminf (fun j ↦ psi P Y j x) atTop - η ≤ psi P Y j x := by
  obtain ⟨B, hB0, hB⟩ := exists_uniform_bound h hδ0 hδ1
  set τ := η / (4 * (B + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hBτ : B * τ ≤ η / 4 := by
    calc B * τ ≤ (B + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ0.le
      _ = η / 4 := by
          rw [hτ]
          field_simp
  have hmem : ∀ x ∈ Set.Icc δ (1 - δ), x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- `ψ_j` is Lipschitz continuous with constant `B`
  have hLip : ∀ᶠ j in atTop, ∀ x ∈ Set.Icc δ (1 - δ), ∀ y ∈ Set.Icc δ (1 - δ), |x - y| ≤ τ →
      psi P Y j y ≤ psi P Y j x + η / 4 := by
    filter_upwards [hB] with j hj x hx y hy hxy
    have h1 := (convex_Icc δ (1 - δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ differentiableAt_psi j z (hj z hz).1) (fun z hz ↦ (hj z hz).2.2.1) hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm y x] at h1
    have h2 := (abs_le.1 (h1.trans ((mul_le_mul_of_nonneg_left hxy hB0).trans hBτ))).2
    linarith
  refine isCompact_Icc.induction_on (p := fun s ↦ ∀ᶠ j in atTop, ∀ x ∈ s,
    liminf (fun j ↦ psi P Y j x) atTop - η ≤ psi P Y j x) (by simp) ?_ ?_ ?_
  · exact fun s t hst ht ↦ ht.mono fun j hj x hx ↦ hj x (hst hx)
  · intro s t hs ht
    filter_upwards [hs, ht] with j hj1 hj2 x hx
    exact hx.elim (hj1 x) (hj2 x)
  · intro x hx
    refine ⟨Set.Icc δ (1 - δ) ∩ Metric.closedBall x τ,
      inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x hτ0), ?_⟩
    have h1 : ∀ᶠ j in atTop, liminf (fun j ↦ psi P Y j x) atTop - η / 4 < psi P Y j x :=
      eventually_lt_of_lt_liminf (by linarith) (h.isBoundedUnder_ge (hmem x hx))
    filter_upwards [h1, hLip] with j hj1 hj2 y hy
    have hxy : |y - x| ≤ τ := by simpa [Real.dist_eq] using hy.2
    have h2 := hj2 y hy.1 x hx hxy
    have h3 : liminf (fun j ↦ psi P Y j y) atTop ≤
        liminf (fun j ↦ psi P Y j x) atTop + η / 2 := by
      by_contra! hlt
      -- `ψ_j(x)` is larger than its lower limit by `η / 4` for all large `j`
      have h4 : liminf (fun j ↦ psi P Y j x) atTop + η / 4 ≤
          liminf (fun j ↦ psi P Y j x) atTop := by
        refine h.le_liminf_of_eventually (hmem x hx) ?_
        filter_upwards [hLip, eventually_lt_of_lt_liminf hlt
          (h.isBoundedUnder_ge (hmem y hy.1))] with i hi1 hi2
        have := hi1 x hx y hy.1 (by rwa [abs_sub_comm])
        linarith
      linarith
    linarith

/-- The choice of the parameter `λ` in (28). For each `η > 0` there is `δ > 0` such that for all
sufficiently large `j` and each `v` there is `λ ∈ [δ, 1 - δ]` with
`λ ψ_j'(λ) - ψ_j(λ) - min (ψ_j'(λ) - v) 0 ≤ I(v) + η (1 + |v|)`. -/
theorem exists_tilt {η : ℝ} (hη : 0 < η) : ∃ δ B : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 ≤ B ∧
    ∀ᶠ j in atTop, (∀ x ∈ Set.Icc δ (1 - δ), x ∈ interior (integrableExpSet (Y j) P) ∧
      deriv (deriv (psi P Y j)) x ≤ B) ∧
      ∀ v : ℝ, ∃ lam ∈ Set.Icc δ (1 - δ), lam * deriv (psi P Y j) lam - psi P Y j lam -
        min (deriv (psi P Y j) lam - v) 0 ≤ rate P Y v + η * (1 + |v|) := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_uniform_bound h (δ := 1 / 4) (by norm_num) (by norm_num)
  -- choose `δ` with `δ (1 + |ψ_j'(1 / 2)|) ≤ η / 2`
  set δ := min (1 / 4) (η / (2 * (1 + B₁))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδη : δ * (1 + B₁) ≤ η / 2 := by
    calc δ * (1 + B₁) ≤ η / (2 * (1 + B₁)) * (1 + B₁) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = η / 2 := by field_simp
  obtain ⟨B, hB0, hB⟩ := exists_uniform_bound h hδ0 (by linarith)
  refine ⟨δ, B, hδ0, by linarith, hB0, ?_⟩
  filter_upwards [hB₁, hB, h.eventually_liminf_le hδ0 (by linarith) (half_pos hη)]
    with j hj₁ hj hjlim
  refine ⟨fun x hx ↦ ⟨(hj x hx).1, (hj x hx).2.2.2⟩, fun v ↦ ?_⟩
  obtain ⟨lam, hlam, hmax, hcases⟩ := exists_max_tilt (f := psi P Y j) (a := δ) (b := 1 - δ)
    (by linarith) (fun x hx ↦ differentiableAt_psi j x (hj x hx).1) v
  refine ⟨lam, hlam, ?_⟩
  have hhalf := (hj₁ (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hlami := (hj lam hlam).1
  have hconv := convexOn_psi (P := P) (Y := Y) j
  have hdiff := differentiableAt_psi (P := P) (Y := Y) j
  -- `λ v - ψ_j(λ) ≤ I(v) + η / 2`
  have h1 : lam * v - psi P Y j lam ≤ rate P Y v + η / 2 := by
    have h2 := h.le_rate (x := lam) ⟨by linarith [hlam.1], by linarith [hlam.2]⟩ v
    have h3 := hjlim lam hlam
    linarith
  -- the boundary terms
  have h2 : δ * |deriv (psi P Y j) (1 / 2) - v| ≤ η / 2 + η * |v| := by
    have h3 : |deriv (psi P Y j) (1 / 2) - v| ≤ B₁ + |v| :=
      (abs_sub _ _).trans (add_le_add hhalf.2.2.1 le_rfl)
    have h4 : δ * |v| ≤ η * |v| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg v)
      have : δ * 1 ≤ δ * (1 + B₁) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hδ0.le
    have h6 : 0 ≤ δ := hδ0.le
    nlinarith
  rcases hcases with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3, sub_self, min_self, sub_zero]
    have := mul_nonneg hη.le (abs_nonneg v)
    linarith
  · have h5 : deriv (psi P Y j) lam ≤ deriv (psi P Y j) (1 / 2) :=
      deriv_le_deriv_of_convexOn hconv hdiff hlami hhalf.1 (by linarith)
    rw [min_eq_right (by linarith), sub_zero]
    have h6 : δ * (deriv (psi P Y j) lam - v) ≤ δ * |deriv (psi P Y j) (1 / 2) - v| := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_abs_self _)) hδ0.le
      linarith
    have h7 : lam * deriv (psi P Y j) lam - psi P Y j lam =
        lam * v - psi P Y j lam + δ * (deriv (psi P Y j) lam - v) := by
      rw [h3]
      ring
    linarith
  · have h5 : deriv (psi P Y j) (1 / 2) ≤ deriv (psi P Y j) lam :=
      deriv_le_deriv_of_convexOn hconv hdiff hhalf.1 hlami (by linarith)
    rw [min_eq_left (by linarith)]
    have h6 : δ * (v - deriv (psi P Y j) lam) ≤ δ * |deriv (psi P Y j) (1 / 2) - v| := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (neg_le_abs _)) hδ0.le
      linarith
    have h7 : lam * deriv (psi P Y j) lam - psi P Y j lam - (deriv (psi P Y j) lam - v) =
        lam * v - psi P Y j lam + δ * (v - deriv (psi P Y j) lam) := by
      rw [h3]
      ring
    linarith

end BoundedPsi

end RWRETrees
