module

public import StatementCheck.Gaussian
public import StatementCheck.HalfLine
public import StatementCheck.Reinforced

/-! # The hypotheses of the theorems are satisfied by the processes of the manuscript

The theorems in `Theorems.lean` and `Lemmas.lean` are statements on random environments and on processes
that satisfy the definitions in `Definitions.lean`. In this file we prove that such environments and
processes exist, and that the vertex-reinforced jump process in `Definitions.lean` has the transition law
in the manuscript.

* `exists_isEdgeReinforcedWalk`, `exists_isVertexReinforcedJumpProcess`, `exists_isMixture` and
  `exists_dirichletEnvironment`: on each infinite locally finite tree there are an edge-reinforced random
  walk, a vertex-reinforced jump process, a mixture of Markov jump processes as in Lemma 7.2 and a
  Dirichlet random environment as in Lemma 6.1.
* `vertexReinforcedJumpProcess_transition_law`: on the event `Z_t ∼ v` we have
  `P(Z_{t+h} = v ∣ ℋ_t) = L(v, t) h + o(h)`.
* `example_after_theorem_1_4`: the example after Theorem 1.4, in which `B_e` has the normal distribution
  with mean `-α / |e|` and variance `1 / |e|² + 1{log₂ |e| ∈ ℕ} / √|e|`. It satisfies Assumption 1.3 on each
  tree, but neither of the two criteria in Theorem 1.1.
* `halfLine_example`: on the half-line `ℕ` the conditions (6) and (7) are satisfied, and
  `br_r(𝒯) = gr_p(𝒯) = 0`. Hence all phases in Theorem 1.4 occur for the environments in this example. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Nat

namespace StatementCheck

universe u

/-! ### Existence of the reinforced processes -/

/-- For all positive parameters `δ(v)` there is an edge-reinforced random walk. -/
theorem exists_isEdgeReinforcedWalk {V : Type u} [Infinite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    (δ : V → ℝ) (δ_pos : ∀ v, 0 < δ v) :
    ∃ (P : Measure (ℕ → V)) (Y : ℕ → (ℕ → V) → V), IsProbabilityMeasure P ∧
      IsEdgeReinforcedWalk G ρ P δ Y := by
  have h := represents_ofGraph G isTree ρ
  obtain ⟨μ, hμ, hY⟩ := RWRETrees.exists_isERRW (RWRETrees.RootedTree.ofGraph G isTree ρ) δ_pos
  exact ⟨μ, _, hμ, h.isERRW_iff.2 hY⟩

/-- For all positive initial values `ℓ_v` there is a vertex-reinforced jump process. -/
theorem exists_isVertexReinforcedJumpProcess {V : Type u} [Infinite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    (ℓ : V → ℝ) (ℓ_pos : ∀ v, 0 < ℓ v) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → V) (X : ℕ → Ω → V)
      (S : ℕ → Ω → ℝ), IsProbabilityMeasure P ∧ IsVertexReinforcedJumpProcess G ρ P ℓ Z X S := by
  have h := represents_ofGraph G isTree ρ
  obtain ⟨μ, Z, X, S, hμ, hZ⟩ :=
    RWRETrees.exists_isVRJP (RWRETrees.RootedTree.ofGraph G isTree ρ) ℓ_pos
  exact ⟨_, _, μ, Z, X, S, hμ, h.isVRJP_iff.2 hZ⟩

/-- For all positive initial values `ℓ_v` there is a mixture of Markov jump processes as in Lemma 7.2. -/
theorem exists_isMixture {V : Type u} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (ℓ : V → ℝ)
    (ℓ_pos : ∀ v, 0 < ℓ v) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Λ : V → Ω → ℝ) (Υ : ℝ → Ω → V)
      (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ), IsProbabilityMeasure P ∧ IsMixture G ρ P ℓ Λ Υ X S := by
  have h := represents_ofGraph G isTree ρ
  obtain ⟨P, Λ, X, S, hP, hX⟩ :=
    RWRETrees.exists_isMixedJumpProcess (RWRETrees.RootedTree.ofGraph G isTree ρ) ℓ_pos
  refine ⟨_, _, P, _, fun t ω ↦ (RWRETrees.jumpPath (fun k ↦ X k ω) (fun k ↦ S k ω) t).getD ρ, X, S, hP,
    h.isMixture hX ?_⟩
  filter_upwards [hX.process.time_pos] with ω hω
  exact (RWRETrees.isJumpPath_getD _ hω _).eq

/-- For all positive parameters `a_{v,u}` there is a random environment such that the vectors
`(ω_{v,u})_{u ∈ 𝒩_v}` have the Dirichlet distributions with the parameters `(a_{v,u})_{u ∈ 𝒩_v}`. -/
theorem exists_dirichletEnvironment {V : Type u} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (a : V → V → ℝ) (a_pos : ∀ v, ∀ u ∈ G.neighborFinset v, 0 < a v u) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (env : Ω → V → V → ℝ),
      IsProbabilityMeasure P ∧ IsRandomEnvironment G P env ∧
        ∀ v, P.map (fun ω (u : G.neighborFinset v) ↦ env ω v u) =
          dirichletLaw fun u : G.neighborFinset v ↦ a v u := by
  obtain ⟨ρ⟩ : Nonempty V := inferInstance
  have h := represents_ofGraph G isTree ρ
  set T := RWRETrees.RootedTree.ofGraph G isTree ρ with hT
  obtain ⟨P, hP, hE⟩ := RWRETrees.exists_isDirichletEnv T (a := a) fun v u hu ↦
    a_pos v u (by rwa [h.neighborFinset])
  refine ⟨_, _, P, fun ω v u ↦ (RWRETrees.vectorEnv T ω).prob v u, hP, ⟨fun ω ↦ ⟨fun v u _ ↦ ?_,
    fun v ↦ ?_⟩, fun v u _ ↦ hE.measurable v u, ?_, ?_⟩, fun v ↦ ?_⟩
  · exact (RWRETrees.vectorEnv T ω).nonneg v u
  · rw [h.neighborFinset]
    exact (RWRETrees.vectorEnv T ω).sum_eq_one v
  · exact hE.indep.comp (fun v (y : V → ℝ) (u : G.neighborFinset v) ↦ y u) fun v ↦
      measurable_pi_iff.2 fun u ↦ measurable_pi_apply _
  · filter_upwards [hE.pos] with ω hω v u hu
    exact hω v u (by rwa [← h.neighborFinset])
  · have h1 : ∀ s : Finset V, s = T.nbrs v →
        P.map (fun ω (u : s) ↦ (RWRETrees.vectorEnv T ω).prob v u) = dirichletLaw fun u : s ↦ a v u := by
      rintro _ rfl
      rw [dirichletLaw_eq]
      exact hE.law v
    exact h1 _ (h.neighborFinset v)

/-! ### The transition law of the vertex-reinforced jump process -/

/-- **The transition law of the vertex-reinforced jump process** in Section 1.1. In `Definitions.lean` the
process is described by its positions and its holding times. The process that is defined in this way has
the transition law in the manuscript: conditional on the event `Z_t ∼ v`,
`P(Z_{t+h} = v ∣ ℋ_t) = L(v, t) h + o(h)` almost surely as `h → 0`, where `ℋ_t = σ(Z_s : s ∈ [0, t])`. The
limit is taken along an arbitrary sequence `h_0, h_1, …` of positive numbers. By Lemma 7.1 the process does
not explode under the assumptions of Theorem 1.6. -/
theorem vertexReinforcedJumpProcess_transition_law {V : Type u} [Infinite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ℓ : V → ℝ)
    (ℓ_pos : ∀ v, 0 < ℓ v) (Z : ℝ → Ω → V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ)
    (isVertexReinforcedJumpProcess : IsVertexReinforcedJumpProcess G ρ P ℓ Z X S)
    (measurable : ∀ t, Measurable (Z t))
    (nonexplosive : ∀ᵐ ω ∂P, Tendsto (fun n ↦ jumpTime (fun k ↦ S k ω) n) atTop atTop)
    (t : ℝ) (t_nonneg : 0 ≤ t) (v : V) (h : ℕ → ℝ) (h_pos : ∀ k, 0 < h k)
    (h_tendsto : Tendsto h atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, G.Adj (Z t ω) v →
      Tendsto (fun k ↦ (P⟦{ω | Z (t + h k) ω = v} | ⨆ s ∈ Set.Icc (0 : ℝ) t,
        MeasurableSpace.comap (Z s) inferInstance⟧) ω / h k) atTop
          (𝓝 (localTime ℓ (fun s ↦ Z s ω) v t)) :=
  (represents_ofGraph G isTree ρ).transition_law ℓ_pos isVertexReinforcedJumpProcess measurable
    nonexplosive t_nonneg v h_pos h_tendsto

/-! ### The example after Theorem 1.4 -/

open scoped Classical in
/-- The variance `1 / n² + 1{log₂ n ∈ ℕ} / √n` in the example after Theorem 1.4. -/
noncomputable def exampleVariance (n : ℕ) : ℝ :=
  1 / (n : ℝ) ^ 2 + if ∃ k : ℕ, n = 2 ^ k then 1 / √n else 0

theorem exampleVariance_nonneg (n : ℕ) : 0 ≤ exampleVariance n := by
  rw [exampleVariance]
  split_ifs <;> positivity

theorem summable_exampleVariance : Summable exampleVariance := by
  classical
  refine (Real.summable_one_div_nat_pow.2 one_lt_two).add ?_
  have h1 : Function.Injective fun k : ℕ ↦ 2 ^ k := Nat.pow_right_injective le_rfl
  refine (h1.summable_iff fun n hn ↦ if_neg fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩).1 ?_
  have h2 : ((fun n : ℕ ↦ if ∃ k : ℕ, n = 2 ^ k then 1 / √(n : ℝ) else 0) ∘ fun k : ℕ ↦ 2 ^ k) =
      fun k ↦ (1 / √2) ^ k := by
    funext k
    have h3 : (2 : ℝ) ^ k = (√2 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [Function.comp_apply, if_pos ⟨k, rfl⟩, Nat.cast_pow, Nat.cast_ofNat, one_div_pow, h3,
      Real.sqrt_sq (by positivity)]
  rw [h2]
  refine summable_geometric_of_lt_one (by positivity) ?_
  rw [div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

theorem frequently_le_mul_exampleVariance (M : ℝ) : ∃ᶠ n : ℕ in atTop, M ≤ n * exampleVariance n := by
  rw [frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := exists_nat_gt (M ^ 2)
  set k := max N K with hk
  refine ⟨2 ^ k, (le_max_left N K).trans Nat.lt_two_pow_self.le, ?_⟩
  have h1 : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have h2 : M ≤ √((2 ^ k : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le (hK.le.trans ?_)
    exact_mod_cast (le_max_right N K).trans Nat.lt_two_pow_self.le
  have h3 : ((2 ^ k : ℕ) : ℝ) * (1 / √((2 ^ k : ℕ) : ℝ)) = √((2 ^ k : ℕ) : ℝ) := by
    rw [mul_one_div, Real.div_sqrt]
  rw [exampleVariance, if_pos ⟨k, rfl⟩, mul_add, h3]
  have h4 : 0 ≤ ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ) ^ 2) := by positivity
  linarith

open scoped Classical in
/-- **The example after Theorem 1.4.** On each tree and for each `α ∈ ℝ` there is a random environment such
that `B_e = log A_e` has the normal distribution with mean `-α / |e|` and variance
`1 / |e|² + 1{log₂ |e| ∈ ℕ} / √|e|` if `|e| ≥ 2`. It satisfies Assumption 1.3, but neither of the two criteria
in Theorem 1.1. -/
theorem example_after_theorem_1_4 {V : Type u} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V) (α : ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (env : Ω → V → V → ℝ),
      IsProbabilityMeasure P ∧ IsRandomEnvironment G P env ∧
      -- the distribution of `B_e`
      (∀ v, 2 ≤ G.dist ρ v → P.map (logRatio G ρ env v) = gaussianReal (-α / G.dist ρ v)
        (Real.toNNReal (1 / (G.dist ρ v : ℝ) ^ 2 +
          if ∃ k : ℕ, G.dist ρ v = 2 ^ k then 1 / √(G.dist ρ v) else 0))) ∧
      -- Assumption 1.3
      MeanCondition G ρ P env α ∧ MomentCondition G ρ P env ∧ VarianceCondition G ρ P env ∧
      CoreVarianceCondition G ρ P env ∧
      -- neither of the two criteria in Theorem 1.1
      ¬(branchingRuinNumber G ρ : EReal) < upperQ G ρ P env ∧
      ¬((branchingRuinNumber G ρ : EReal) > lowerQ G ρ P env ∧
        ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi G ρ P env x < ⊤) := by
  have h := represents_ofGraph G isTree ρ
  refine ⟨_, _, gaussianFamily V, gaussianEnv G ρ (fun v ↦ -α / G.dist ρ v)
    fun v ↦ √(exampleVariance (G.dist ρ v)), inferInstance, h.isRandomEnvironment_gaussianEnv _ _,
    fun v hv ↦ ?_, h.meanCondition_gaussianEnv _ α,
    h.momentCondition_gaussianEnv _ summable_exampleVariance.tendsto_atTop_zero,
    h.varianceCondition_gaussianEnv _ exampleVariance_nonneg summable_exampleVariance,
    h.coreVarianceCondition_gaussianEnv _ exampleVariance_nonneg summable_exampleVariance, ?_, ?_⟩
  · rw [← exampleVariance]
    refine (h.hasLaw_logRatio_gaussianEnv _ _ hv).map_eq.trans ?_
    congr 1
    refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ (exampleVariance_nonneg _)]
    exact Real.sq_sqrt (exampleVariance_nonneg _)
  · rw [not_lt]
    exact (h.upperQ_gaussianEnv_le α exampleVariance_nonneg frequently_le_mul_exampleVariance).trans
      (EReal.coe_ennreal_nonneg _)
  · rintro ⟨-, h1⟩
    have h2 := h1 (1 / 2) (by norm_num)
    have h3 := h.upperPhi_gaussianEnv_eq_top α exampleVariance_nonneg frequently_le_mul_exampleVariance
      (x := 1 / 2) (by norm_num)
    exact h2.ne h3

/-- **The half-line.** On the half-line `ℕ` with the root `0`, for each `α ∈ ℝ`, there is a random environment
that satisfies all assumptions in Theorem 1.4, and `br_r(𝒯) = gr_p(𝒯) = 0`. Hence all phases in this theorem
occur: the walk is transient for `α < -1`, null recurrent for `-1 < α < 1` and positive recurrent for `α > 1`,
and it is strongly transient for `α < -3` and weakly transient for `-3 < α < -1`. -/
theorem halfLine_example (α : ℝ) :
    ∃ _ : (SimpleGraph.hasse ℕ).LocallyFinite,
      (SimpleGraph.hasse ℕ).IsTree ∧ branchingRuinNumber (SimpleGraph.hasse ℕ) 0 = 0 ∧
      growthExponent (SimpleGraph.hasse ℕ) 0 = 0 ∧ GrowthCondition (SimpleGraph.hasse ℕ) 0 ∧
      DepthCondition (SimpleGraph.hasse ℕ) 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (env : Ω → ℕ → ℕ → ℝ),
        IsProbabilityMeasure P ∧ IsRandomEnvironment (SimpleGraph.hasse ℕ) P env ∧
        MeanCondition (SimpleGraph.hasse ℕ) 0 P env α ∧ MomentCondition (SimpleGraph.hasse ℕ) 0 P env ∧
        VarianceCondition (SimpleGraph.hasse ℕ) 0 P env ∧
        CoreVarianceCondition (SimpleGraph.hasse ℕ) 0 P env := by
  let _ := locallyFinite_hasse
  obtain ⟨h1, h2, h3, h4, h5⟩ := halfLine_conditions
  obtain ⟨Ω, _, P, env, h6, h7, -, h8, h9, h10, h11, -⟩ :=
    example_after_theorem_1_4 (SimpleGraph.hasse ℕ) h1 0 α
  exact ⟨locallyFinite_hasse, h1, h2, h3, h4, h5, Ω, _, P, env, h6, h7, h8, h9, h10, h11⟩

end StatementCheck
