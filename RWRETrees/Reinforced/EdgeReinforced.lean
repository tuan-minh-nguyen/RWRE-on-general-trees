module

public import RWRETrees.Reinforced.DirichletEnv

/-! # The edge-reinforced random walk

* `IsERRW T δ μ Y`: the process `Y = (Y_n)` on the probability space `(Ω, μ)` is an edge-reinforced
  random walk on `T` with the reinforcement parameters `δ(v)`, i.e. it starts at the root and has the
  transition law (8).
* `errwParam T δ`: the parameters of the Dirichlet random environment in (59).
* `IsERRW.map_eq_annealedLaw`: Lemma 6.1. The edge-reinforced random walk is a random walk in the
  Dirichlet random environment.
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

/-- The urn at the current position `x = b_n`: the weight of the colour `y` is
`1 + δ(x) Ξ_n(x, y) = 2 δ(x) (a_{x,y} + N_n(x, y))`, where `N_n(x, y)` is the number of draws of `y`. -/
theorem one_add_mul_traversals (hδ : ∀ v, 0 < δ v) {b : ℕ → V} (h0 : b 0 = T.root) {n : ℕ}
    (hb : ∀ k < n, b (k + 1) ∈ T.nbrs (b k)) {y : V} (hy : y ∈ T.nbrs (b n)) :
    1 + δ (b n) * traversals b n (b n) y =
      2 * δ (b n) * (errwParam T δ (b n) y + stepCount b n (b n) y) := by
  classical
  have h1 := hδ (b n)
  rw [traversals_eq h0 hb hy, errwParam]
  split_ifs with h
  · push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

/-- The transition probability (8) is the probability to draw the colour `y` from the urn at the
current position. -/
theorem errwProb_eq (hδ : ∀ v, 0 < δ v) {b : ℕ → V} (h0 : b 0 = T.root) {n : ℕ}
    (hb : ∀ k < n, b (k + 1) ∈ T.nbrs (b k)) {y : V} (hy : y ∈ T.nbrs (b n)) :
    errwProb T δ b n y = (errwParam T δ (b n) y + stepCount b n (b n) y) /
      ∑ v ∈ T.nbrs (b n), (errwParam T δ (b n) v + stepCount b n (b n) v) := by
  classical
  have h1 := hδ (b n)
  rw [errwProb, if_pos hy, one_add_mul_traversals hδ h0 hb hy,
    Finset.sum_congr rfl fun v hv ↦ one_add_mul_traversals hδ h0 hb hv, ← Finset.mul_sum,
    mul_div_mul_left _ _ (by positivity)]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : ℕ → Ω → V} {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
  {env : Ω' → Env T}

/-- **Lemma 6.1.** The edge-reinforced random walk is a random walk in the Dirichlet random environment
(59): its law is the annealed law of the walk in this environment. -/
theorem IsERRW.map_eq_annealedLaw (hY : IsERRW T δ μ Y) (hδ : ∀ v, 0 < δ v)
    (henv : IsDirichletEnv P env (errwParam T δ)) :
    μ.map (fun x n ↦ Y n x) = annealedLaw P env T.root := by
  have := T.countable
  have hYm : Measurable fun x n ↦ Y n x := measurable_pi_iff.2 hY.measurable
  have := Measure.isProbabilityMeasure_map (μ := μ) hYm.aemeasurable
  refine ext_of_cyl fun b n ↦ ?_
  have hle : ∀ (ν : Measure (ℕ → V)) (n : ℕ), ν (cyl b (n + 1)) ≤ ν (cyl b n) := fun ν n ↦
    measure_mono fun x hx k hk ↦ hx k (hk.trans (Nat.le_succ n))
  by_cases h0 : b 0 = T.root
  swap
  · -- paths which do not start at the root
    have h1 : cyl b n ⊆ {x | x 0 ≠ T.root} := fun x hx ↦ by
      change x 0 ≠ T.root
      rwa [hx 0 (Nat.zero_le n)]
    have hm : MeasurableSet {x : ℕ → V | x 0 = T.root} := Env.measurableSet_setOf_eq 0 T.root
    have hm' : MeasurableSet {x : ℕ → V | x 0 ≠ T.root} := hm.compl
    have h2 : μ.map (fun x n ↦ Y n x) {x | x 0 ≠ T.root} = 0 := by
      rw [Measure.map_apply hYm hm']
      exact hY.start
    have h3 : annealedLaw P env T.root {x | x 0 ≠ T.root} = 0 :=
      ae_annealedLaw (p := fun x ↦ x 0 = T.root) henv.measurable hm
        (Eventually.of_forall fun x ↦ (env x).law_ae_zero T.root)
    rw [measure_mono_null h1 h2, measure_mono_null h1 h3]
  -- induction over the length of the path
  suffices h : μ.map (fun x n ↦ Y n x) (cyl b n) = annealedLaw P env T.root (cyl b n) ∧
      ((¬∀ k < n, b (k + 1) ∈ T.nbrs (b k)) → annealedLaw P env T.root (cyl b n) = 0) from h.1
  induction n with
  | zero =>
    refine ⟨?_, fun h ↦ absurd (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) h⟩
    rw [annealedLaw_cyl henv.measurable h0, Measure.map_apply hYm (measurableSet_cyl _ _)]
    simp only [Finset.range_zero, Finset.prod_empty, lintegral_const, measure_univ, mul_one]
    rw [(prob_compl_eq_zero_iff (hYm (measurableSet_cyl _ _))).1]
    have h1 : ((fun x n ↦ Y n x) ⁻¹' cyl b 0)ᶜ ⊆ {x | ¬Y 0 x = T.root} := fun x hx hx' ↦ hx fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      change Y 0 x = b 0
      rw [h0]
      exact hx'
    exact measure_mono_null h1 hY.start
  | succ n ih =>
    have h1 := map_cyl_succ_of_condProb hY.measurable hY.start
      (fun b b' n y h ↦ errwProb_congr h y) hY.step h0 n
    by_cases h2 : ∀ k < n + 1, b (k + 1) ∈ T.nbrs (b k)
    · -- a nearest-neighbour path
      refine ⟨?_, fun h ↦ absurd h2 h⟩
      have h3 := henv.annealedLaw_cyl_succ (fun v u _ ↦ errwParam_pos hδ v u) h2
      rw [h0] at h3
      rw [h1, h3, ih.1, errwProb_eq hδ h0 (fun k hk ↦ h2 k (hk.trans (Nat.lt_succ_self n)))
        (h2 n (Nat.lt_succ_self n))]
    · -- a path with a jump
      have h3 : annealedLaw P env T.root (cyl b (n + 1)) = 0 := by
        by_cases h4 : ∀ k < n, b (k + 1) ∈ T.nbrs (b k)
        · have h5 : b (n + 1) ∉ T.nbrs (b n) := fun h5 ↦ h2 fun k hk ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
            exacts [h4 k hk, h5]
          rw [annealedLaw_cyl henv.measurable h0]
          refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
          exact Finset.prod_eq_zero (Finset.self_mem_range_succ n)
            (by rw [(env x).eq_zero _ _ h5, ENNReal.ofReal_zero])
        · exact le_antisymm ((hle _ n).trans_eq (ih.2 h4)) zero_le
      refine ⟨?_, fun _ ↦ h3⟩
      rw [h3]
      by_cases h4 : ∀ k < n, b (k + 1) ∈ T.nbrs (b k)
      · have h5 : b (n + 1) ∉ T.nbrs (b n) := fun h5 ↦ h2 fun k hk ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          exacts [h4 k hk, h5]
        rw [h1, errwProb, if_neg h5, ENNReal.ofReal_zero, mul_zero]
      · exact le_antisymm ((hle _ n).trans_eq (ih.1.trans (ih.2 h4))) zero_le

/-- A property which holds almost surely for the walk in almost every Dirichlet environment holds almost
surely for the edge-reinforced random walk. -/
theorem IsERRW.ae_of_ae_env (hY : IsERRW T δ μ Y) (hδ : ∀ v, 0 < δ v)
    (henv : IsDirichletEnv P env (errwParam T δ)) {p : (ℕ → V) → Prop} (hp : MeasurableSet {y | p y})
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂(env x).law T.root, p y) : ∀ᵐ x ∂μ, p fun n ↦ Y n x := by
  have hYm : Measurable fun x n ↦ Y n x := measurable_pi_iff.2 hY.measurable
  have h1 := ae_annealedLaw henv.measurable hp h
  rw [← hY.map_eq_annealedLaw hδ henv] at h1
  exact ae_of_ae_map hYm.aemeasurable h1

end RWRETrees
