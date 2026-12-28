module

public import StatementCheck.Drift
public import StatementCheck.Reinforced

/-! # The theorems of Section 1.1

This file contains Theorem 1.1, Corollary 1.2 and Theorems 1.4, 1.5 and 1.6. The statements use Mathlib
and the definitions in `Definitions.lean`, so that they can be compared with the manuscript line by line.
Every proof is an application of the corresponding theorem of the library `RWRETrees`.

In all statements `G` is an infinite locally finite tree with the root `ρ`, and `V` carries the `σ`-field of
all subsets. The parameters `br_r(𝒯)` and `gr_p(𝒯)`, the exponents `q̄` and `q̲`, and the functions `φ̄` and
`φ̲` take values in `[-∞, ∞]`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace StatementCheck

/-! ### Theorem 1.1 and Corollary 1.2 -/

/-- **Theorem 1.1.** (Criteria for recurrence and transience.) -/
theorem theorem_1_1
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env) :
    -- the process is a.s. recurrent if `br_r(𝒯) < q̄`
    ((branchingRuinNumber G ρ : EReal) < upperQ G ρ P env → ∀ᵐ ω ∂P, IsRecurrent G (env ω)) ∧
    -- it is a.s. transient if `br_r(𝒯) > q̲` and `φ̄(x) < ∞` for every `x ∈ [0, 1)`
    ((branchingRuinNumber G ρ : EReal) > lowerQ G ρ P env →
      (∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi G ρ P env x < ⊤) → ∀ᵐ ω ∂P, IsTransient G (env ω)) := by
  have h := represents_ofGraph G isTree ρ
  have hE := h.isRandomEnv isRandomEnvironment
  have h1 := h.branchingRuinNumber_eq
  have h2 := h.upperQ_eq isRandomEnvironment
  have h3 := h.lowerQ_eq isRandomEnvironment
  have h4 := h.upperPhi_eq isRandomEnvironment
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2 h3 h4
  rw [h1, h2, h3]
  simp only [h4]
  refine ⟨fun hq ↦ ?_, fun hq hφ ↦ ?_⟩
  · filter_upwards [hE.criterion.1 hq] with ω hω
    exact (h.isRecurrent_iff _).2 hω
  · filter_upwards [hE.criterion.2 hq hφ] with ω hω
    exact (h.isTransient_iff _).2 hω

/-- **Corollary 1.2.** (Sharp phase transition.) -/
theorem corollary_1_2
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- a proper, lower semicontinuous, convex function `φ : ℝ → (-∞, ∞]` with `φ(0) = 0`, finite on `[0, 1]`
    (φ : ℝ → EReal) (_φ_proper : ∀ x, φ x ≠ ⊥) (_φ_lsc : LowerSemicontinuous φ)
    (_φ_convex : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (_φ_zero : φ 0 = 0)
    (φ_finite : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x < ⊤)
    -- the condition (5)
    (condition_5 : ∀ x, φ x < ⊤ → lowerPhi G ρ P env x = φ x ∧ upperPhi G ρ P env x = φ x)
    -- the number `q = sup_{x ∈ [0, 1]} (x - φ(x))`
    (q : EReal) (q_def : q = ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - φ x)) :
    ((branchingRuinNumber G ρ : EReal) > q → ∀ᵐ ω ∂P, IsTransient G (env ω)) ∧
    ((branchingRuinNumber G ρ : EReal) < q → ∀ᵐ ω ∂P, IsRecurrent G (env ω)) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  have h2 := h.lowerPhi_eq isRandomEnvironment
  have h3 := h.upperPhi_eq isRandomEnvironment
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2 h3
  simp only [h2, h3] at condition_5
  have h4 := (h.isRandomEnv isRandomEnvironment).sharp_criterion φ_finite condition_5
  rw [h1, q_def]
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · filter_upwards [h4.1 hq] with ω hω
    exact (h.isTransient_iff _).2 hω
  · filter_upwards [h4.2 hq] with ω hω
    exact (h.isRecurrent_iff _).2 hω

/-! ### Theorem 1.4 -/

/-- If `gr_p(𝒯) < ∞`, then `br_r(𝒯)` and `gr_p(𝒯)` are real numbers. -/
theorem coe_toReal_of_grp_lt_top {V : Type*} [Infinite V] {T : RWRETrees.RootedTree V} (h : T.grp < ⊤) :
    ((T.brr : EReal) = (T.brr.toReal : ℝ)) ∧ T.grp = (T.grp.toReal : ℝ) :=
  ⟨(T.coe_brr_toReal h).symm, (T.coe_grp_toReal h).symm⟩

theorem coe_threshold (b g : ℝ) : ((2 * b - g - 3 : ℝ) : EReal) = 2 * (b : EReal) - g - 3 := by
  rw [EReal.coe_sub, EReal.coe_sub, EReal.coe_mul]
  rfl

/-- **Theorem 1.4(a).** -/
theorem theorem_1_4_a
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (growth_finite : growthExponent G ρ < ⊤)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- Assumption 1.3(a)-(c)
    (α : ℝ) (assumption_a : MeanCondition G ρ P env α) (assumption_b : MomentCondition G ρ P env)
    (assumption_c : VarianceCondition G ρ P env) :
    -- the phase transition between transience and recurrence
    ((α : EReal) < (branchingRuinNumber G ρ : EReal) - 1 → ∀ᵐ ω ∂P, IsTransient G (env ω)) ∧
    ((α : EReal) > (branchingRuinNumber G ρ : EReal) - 1 → ∀ᵐ ω ∂P, IsRecurrent G (env ω)) ∧
    -- the phase transition between null recurrence and positive recurrence
    ((branchingRuinNumber G ρ : EReal) - 1 < α → (α : EReal) < growthExponent G ρ + 1 →
      ∀ᵐ ω ∂P, IsNullRecurrent G (env ω)) ∧
    ((α : EReal) > growthExponent G ρ + 1 → ∀ᵐ ω ∂P, IsPositiveRecurrent G (env ω)) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  have h2 := h.growthExponent_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2
  rw [h2] at growth_finite
  have h3 := (h.asymptoticDrift isRandomEnvironment assumption_a assumption_b
    assumption_c).recurrence_transience (h.isRandomEnv isRandomEnvironment) growth_finite
  obtain ⟨h4, h5⟩ := coe_toReal_of_grp_lt_top growth_finite
  rw [h1, h2, h4, h5]
  refine ⟨fun hα ↦ ?_, fun hα ↦ ?_, fun hα hα' ↦ ?_, fun hα ↦ ?_⟩
  · filter_upwards [h3.1 (by exact_mod_cast hα)] with ω hω
    exact (h.isTransient_iff _).2 hω
  · filter_upwards [h3.2.1 (by exact_mod_cast hα)] with ω hω
    exact (h.isRecurrent_iff _).2 hω
  · filter_upwards [h3.2.2.1 (by exact_mod_cast hα) (by exact_mod_cast hα')] with ω hω
    exact (h.isNullRecurrent_iff _).2 hω
  · filter_upwards [h3.2.2.2 (by exact_mod_cast hα)] with ω hω
    exact (h.isPositiveRecurrent_iff _).2 hω

/-- **Theorem 1.4(b).** -/
theorem theorem_1_4_b
    -- the tree, with the conditions (6) and (7)
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (growth_finite : growthExponent G ρ < ⊤)
    (condition_6 : GrowthCondition G ρ) (condition_7 : DepthCondition G ρ)
    -- the random environment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- Assumption 1.3
    (α : ℝ) (assumption_a : MeanCondition G ρ P env α) (assumption_b : MomentCondition G ρ P env)
    (assumption_c : VarianceCondition G ρ P env) (assumption_d : CoreVarianceCondition G ρ P env) :
    -- the phase transition between strong transience and weak transience
    ((α : EReal) < 2 * (branchingRuinNumber G ρ : EReal) - growthExponent G ρ - 3 →
      ∀ᵐ ω ∂P, IsStronglyTransient G ρ (env ω)) ∧
    (2 * (branchingRuinNumber G ρ : EReal) - growthExponent G ρ - 3 < α →
      (α : EReal) < (branchingRuinNumber G ρ : EReal) - 1 →
        ∀ᵐ ω ∂P, IsWeaklyTransient G ρ (env ω)) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  have h2 := h.growthExponent_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2
  rw [h2] at growth_finite
  have h3 := (h.asymptoticDrift isRandomEnvironment assumption_a assumption_b
    assumption_c).strong_weak_transience (h.isRandomEnv isRandomEnvironment) growth_finite
      (h.hasSmallCoreVariance isRandomEnvironment assumption_d) (h.hasRegularCore condition_6 condition_7)
  obtain ⟨h4, h5⟩ := coe_toReal_of_grp_lt_top growth_finite
  rw [h1, h2, h4, h5, ← coe_threshold]
  refine ⟨fun hα ↦ ?_, fun hα hα' ↦ ?_⟩
  · filter_upwards [h3.1 (by exact_mod_cast hα)] with ω hω
    exact (h.isStronglyTransient_iff _).2 hω
  · filter_upwards [h3.2 (by exact_mod_cast hα) (by exact_mod_cast hα')] with ω hω
    exact (h.isWeaklyTransient_iff _).2 hω

/-! ### Theorem 1.5 -/

/-- **Theorem 1.5**, for the edge-reinforced random walk `Y`. -/
theorem theorem_1_5
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the edge-reinforced random walk with the parameters `δ(v) > 0`
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (δ : V → ℝ)
    (δ_pos : ∀ v, 0 < δ v) (Y : ℕ → Ω → V) (isEdgeReinforcedWalk : IsEdgeReinforcedWalk G ρ P δ Y)
    -- `max_{|v| = n} |n δ(v) - β| → 0` for some `β > 0`
    (β : ℝ) (β_pos : 0 < β)
    (limit : Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |n * δ v - β|) atTop (𝓝 0))
    -- the number `q_β`
    (q : ℝ) (q_def : q = if β ≤ 1 / 3 then 1 - β else (1 + β) ^ 2 / (8 * β)) :
    -- `Y` is a.s. recurrent if `br_r(𝒯) < q_β`: every vertex is visited infinitely often
    (branchingRuinNumber G ρ < ENNReal.ofReal q → ∀ᵐ ω ∂P, ∀ v, ∃ᶠ n in atTop, Y n ω = v) ∧
    -- `Y` is a.s. transient if `br_r(𝒯) > q_β`: every vertex is visited finitely often
    (branchingRuinNumber G ρ > ENNReal.ofReal q → ∀ᵐ ω ∂P, ∀ v, ∀ᶠ n in atTop, Y n ω ≠ v) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  have h2 := (h.isERRW isEdgeReinforcedWalk).recurrence_transience δ_pos β_pos
    (h.eventually_abs_le (f := fun n v ↦ n * δ v - β) limit)
  rw [h1, q_def]
  exact h2

/-! ### Theorem 1.6 -/

/-- **Theorem 1.6**, for the vertex-reinforced jump process `Z`. The process has the positions `X_n` and
the holding times `S_n`. By Lemma 7.1 it is a.s. non-explosive under these assumptions. -/
theorem theorem_1_6
    -- the tree
    {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] (G : SimpleGraph V)
    [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (branchingNumber_finite : branchingNumber G ρ < ∞)
    -- the vertex-reinforced jump process with the initial values `ℓ_v > 0`
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ℓ : V → ℝ)
    (ℓ_pos : ∀ v, 0 < ℓ v) (Z : ℝ → Ω → V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ)
    (isVertexReinforcedJumpProcess : IsVertexReinforcedJumpProcess G ρ P ℓ Z X S)
    -- `max_{|v| = n} |ℓ_v / √n - γ| → 0` for some `γ > 0`
    (γ : ℝ) (γ_pos : 0 < γ)
    (limit : Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |ℓ v / √n - γ|) atTop (𝓝 0)) :
    -- `Z` is a.s. recurrent if `br_r(𝒯) < 1 / (8 γ²)`: every vertex is visited at arbitrarily large times
    (branchingRuinNumber G ρ < ENNReal.ofReal (1 / (8 * γ ^ 2)) →
      ∀ᵐ ω ∂P, ∀ v, ∀ t, ∃ s ≥ t, Z s ω = v) ∧
    -- `Z` is a.s. transient if `br_r(𝒯) > 1 / (8 γ²)`: every vertex is not visited after some time
    (branchingRuinNumber G ρ > ENNReal.ofReal (1 / (8 * γ ^ 2)) →
      ∀ᵐ ω ∂P, ∀ v, ∃ t, ∀ s ≥ t, Z s ω ≠ v) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  have h2 := h.branchingNumber_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2
  rw [h2] at branchingNumber_finite
  have h3 := (h.isVRJP isVertexReinforcedJumpProcess).recurrence_transience ℓ_pos branchingNumber_finite
    γ_pos (h.eventually_abs_le (f := fun n v ↦ ℓ v / √n - γ) limit)
  rw [h1]
  exact h3

end StatementCheck
