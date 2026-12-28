module

public import RWRETrees.Reinforced.DirichletEnv

/-! # The edge-reinforced random walk

* `IsERRW T δ μ Y`: the process `Y = (Y_n)` on the probability space `(Ω, μ)` is an edge-reinforced
  random walk on `T` with the reinforcement parameters `δ(v)`, i.e. it starts at the root and has the
  transition law (8).
* `errwParam T δ`: the parameters of the Dirichlet random environment in (59).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} [MeasurableSpace V] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Processes with given conditional laws -/

omit [MeasurableSpace Ω] in
/-- The σ-field `𝒢_n = σ(Y_1, …, Y_n)`. -/
abbrev history (Y : ℕ → Ω → V) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (Y k) inferInstance

theorem history_le {Y : ℕ → Ω → V} (hY : ∀ n, Measurable (Y n)) (n : ℕ) :
    history Y n ≤ ‹MeasurableSpace Ω› := iSup₂_le fun k _ ↦ (hY k).comap_le

variable [DiscreteMeasurableSpace V]

/-- The probabilities of the paths of a process with given conditional laws. -/
theorem map_cyl_succ_of_condProb {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → V}
    (hY : ∀ n, Measurable (Y n)) {v : V} (h0 : ∀ᵐ x ∂μ, Y 0 x = v) {p : (ℕ → V) → ℕ → V → ℝ}
    (hp : ∀ b b' n y, (∀ k ≤ n, b k = b' k) → p b n y = p b' n y)
    (h : ∀ n y, μ⟦Y (n + 1) ⁻¹' {y} | history Y n⟧ =ᵐ[μ] fun x ↦ p (fun k ↦ Y k x) n y)
    {b : ℕ → V} (hb : b 0 = v) (n : ℕ) :
    μ.map (fun x k ↦ Y k x) (cyl b (n + 1)) =
      μ.map (fun x k ↦ Y k x) (cyl b n) * ENNReal.ofReal (p b n (b (n + 1))) := by
  have hYm : Measurable fun x k ↦ Y k x := measurable_pi_iff.2 hY
  rw [Measure.map_apply hYm (measurableSet_cyl _ _), Measure.map_apply hYm (measurableSet_cyl _ _)]
  set A : Set Ω := {x | ∀ k ∈ Finset.Icc 1 n, Y k x = b k} with hA
  have hAm : MeasurableSet[history Y n] A := by
    have h1 : A = ⋂ k ∈ Finset.Icc 1 n, Y k ⁻¹' {b k} := by
      ext x
      simp [hA]
    rw [h1]
    refine Finset.measurableSet_biInter _ fun k hk ↦ ?_
    exact (le_iSup₂ (f := fun k (_ : k ∈ Finset.Icc 1 n) ↦
      MeasurableSpace.comap (Y k) inferInstance) k hk) _ ⟨{b k}, measurableSet_singleton _, rfl⟩
  have hAm' : MeasurableSet A := history_le hY n _ hAm
  have hB : MeasurableSet (Y (n + 1) ⁻¹' {b (n + 1)}) := hY _ (measurableSet_singleton _)
  have hAe : ∀ᵐ x ∂μ, x ∈ A ↔ ∀ k ≤ n, Y k x = b k := by
    filter_upwards [h0] with x hx
    constructor
    · intro h1 k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [hx, hb]
      · exact h1 k (Finset.mem_Icc.2 ⟨hk0, hk⟩)
    · exact fun h1 k hk ↦ h1 k (Finset.mem_Icc.1 hk).2
  have h1 : μ ((fun x k ↦ Y k x) ⁻¹' cyl b n) = μ A := by
    refine measure_congr ?_
    filter_upwards [hAe] with x hx
    exact propext hx.symm
  have h2 : μ ((fun x k ↦ Y k x) ⁻¹' cyl b (n + 1)) = μ (A ∩ Y (n + 1) ⁻¹' {b (n + 1)}) := by
    refine measure_congr ?_
    filter_upwards [hAe] with x hx
    refine propext ?_
    change (∀ k ≤ n + 1, Y k x = b k) ↔ x ∈ A ∧ Y (n + 1) x = b (n + 1)
    rw [hx]
    constructor
    · exact fun h3 ↦ ⟨fun k hk ↦ h3 k (by omega), h3 _ le_rfl⟩
    · rintro ⟨h3, h4⟩ k hk
      rcases Nat.le_succ_iff.1 hk with hk | rfl
      exacts [h3 k hk, h4]
  -- integrate the conditional probability over `A`
  have h3 := setIntegral_condExp (μ := μ) (history_le hY n)
    (f := (Y (n + 1) ⁻¹' {b (n + 1)}).indicator fun _ ↦ (1 : ℝ))
    ((integrable_const _).indicator hB) hAm
  have h4 : ∫ x in A, (μ⟦Y (n + 1) ⁻¹' {b (n + 1)} | history Y n⟧) x ∂μ =
      ∫ _ in A, p b n (b (n + 1)) ∂μ := by
    refine setIntegral_congr_ae hAm' ?_
    filter_upwards [h n (b (n + 1)), hAe] with x hx hx' hxA
    rw [hx]
    exact hp _ _ _ _ (hx'.1 hxA)
  rw [h4, setIntegral_const, setIntegral_indicator hB, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one] at h3
  rw [h1, h2, ← ENNReal.ofReal_toReal (measure_ne_top μ A),
    ← ENNReal.ofReal_toReal (measure_ne_top μ (A ∩ _)), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact congrArg ENNReal.ofReal h3.symm

/-! ### The edge-reinforced random walk -/

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
open scoped Classical in
/-- The transition probability in (8): for a walk with the past `b_0, …, b_n`, the probability to move
from `b_n` to the neighbour `y` is proportional to `1 + δ(b_n) Ξ_n(b_n, y)`. -/
noncomputable def errwProb (T : RootedTree V) (δ : V → ℝ) (b : ℕ → V) (n : ℕ) (y : V) : ℝ :=
  if y ∈ T.nbrs (b n) then (1 + δ (b n) * traversals b n (b n) y) /
    ∑ v ∈ T.nbrs (b n), (1 + δ (b n) * traversals b n (b n) v) else 0

/-- The process `Y` is an edge-reinforced random walk on `T` with the reinforcement parameters `δ(v)`:
it starts at the root, and the conditional law of `Y_{n+1}` given `𝒢_n = σ(Y_1, …, Y_n)` is given
by (8). -/
structure IsERRW (T : RootedTree V) (δ : V → ℝ) (μ : Measure Ω) (Y : ℕ → Ω → V) : Prop where
  measurable : ∀ n, Measurable (Y n)
  start : ∀ᵐ x ∂μ, Y 0 x = T.root
  step : ∀ n y, μ⟦Y (n + 1) ⁻¹' {y} | history Y n⟧ =ᵐ[μ] fun x ↦ errwProb T δ (fun k ↦ Y k x) n y

variable {T : RootedTree V} {δ : V → ℝ}

omit [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem errwProb_nonneg (hδ : ∀ v, 0 < δ v) (b : ℕ → V) (n : ℕ) (y : V) : 0 ≤ errwProb T δ b n y := by
  classical
  have h1 : ∀ v, 0 ≤ 1 + δ (b n) * traversals b n (b n) v := fun v ↦ by
    have := hδ (b n)
    positivity
  rw [errwProb]
  split_ifs
  exacts [div_nonneg (h1 y) (Finset.sum_nonneg fun v _ ↦ h1 v), le_rfl]

theorem errwProb_congr {b b' : ℕ → V} {n : ℕ} (h : ∀ k ≤ n, b k = b' k) (y : V) :
    errwProb T δ b n y = errwProb T δ b' n y := by
  classical
  simp only [errwProb, h n le_rfl, traversals_congr h]

open scoped Classical in
/-- The parameters of the Dirichlet distribution in (59): `(1 + δ(v)) / (2 δ(v))` for the parent of `v`
and `1 / (2 δ(v))` for the children of `v`. Since the root is its own parent in the encoding of `T`,
all the parameters at the root are `1 / (2 δ(ρ))`. -/
noncomputable def errwParam (T : RootedTree V) (δ : V → ℝ) (v u : V) : ℝ :=
  if u = T.parent v then (1 + δ v) / (2 * δ v) else 1 / (2 * δ v)

theorem errwParam_pos (hδ : ∀ v, 0 < δ v) (v u : V) : 0 < errwParam T δ v u := by
  have := hδ v
  rw [errwParam]
  split_ifs <;> positivity

theorem errwParam_parent (v : V) : errwParam T δ v (T.parent v) = (1 + δ v) / (2 * δ v) := if_pos rfl

theorem errwParam_child {v u : V} (h : u ∈ T.children v) : errwParam T δ v u = 1 / (2 * δ v) := by
  classical
  have h1 : u ≠ T.parent v := fun h' ↦ T.parent_notMem_children v (h' ▸ h)
  rw [errwParam, if_neg h1]

end RWRETrees
