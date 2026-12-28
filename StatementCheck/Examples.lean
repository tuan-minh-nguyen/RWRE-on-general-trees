module

public import StatementCheck.BinaryTree
public import StatementCheck.Gaussian
public import StatementCheck.HalfLine
public import StatementCheck.SimpleWalk
public import StatementCheck.Theorems

/-! # The hypotheses of the theorems are satisfied by the processes of the manuscript

The theorems in `Theorems.lean` and `Lemmas.lean` are statements on random environments and on processes
that satisfy the definitions in `Definitions.lean`. In this file we prove that such environments and
processes exist, and that the vertex-reinforced jump process in `Definitions.lean` has the transition law
in the manuscript.

* `exists_isEdgeReinforcedWalk`, `exists_isVertexReinforcedJumpProcess`, `exists_isMixture` and
  `exists_dirichletEnvironment`: on each infinite locally finite tree there are an edge-reinforced random
  walk, a vertex-reinforced jump process, a mixture of Markov jump processes as in Lemma 7.2 and a
  Dirichlet random environment as in Lemma 6.1. The parameters can be chosen as in Theorems 1.5 and 1.6
  (`exists_reinforcement_parameters`, `exists_initial_values`).
* `vertexReinforcedJumpProcess_transition_law`: if the process does not explode, then
  `P(Z_{t+h} = v ∣ ℋ_t) = L(v, t) h + o(h)` on the event `Z_t ∼ v`.
* `simpleRandomWalk_example`: the simple random walk satisfies the hypotheses of Corollary 1.2 with `φ = 0` and
  `q = 1`.
* `example_after_theorem_1_4`: the example after Theorem 1.4, in which `B_e` has the normal distribution
  with mean `-α / |e|` and variance `1 / |e|² + 1{log₂ |e| ∈ ℕ} / √|e|`. It satisfies Assumption 1.3, but
  neither of the two criteria in Theorem 1.1. Such environments exist on each tree
  (`exists_example_after_theorem_1_4`).
* `halfLine_example`: on the half-line `ℕ` we have `br(𝒯) = 1` and `br_r(𝒯) = gr_p(𝒯) = 0`, and the conditions
  (6) and (7) are satisfied. Hence all phases in Theorem 1.4 occur for the environments in the previous
  example.
* `binaryTree_example`: for the binary tree `br(𝒯) = 2` and `br_r(𝒯) = ∞`. -/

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

/-- For each `β > 0` there are positive numbers `δ(v)` that satisfy the hypothesis of Theorem 1.5, for example
`δ(v) = β / |v|` for `v ≠ ρ`. -/
theorem exists_reinforcement_parameters {V : Type*} (G : SimpleGraph V) (ρ : V) (β : ℝ) (β_pos : 0 < β) :
    ∃ δ : V → ℝ, (∀ v, 0 < δ v) ∧
      Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |n * δ v - β|) atTop (𝓝 0) := by
  refine ⟨fun v ↦ if G.dist ρ v = 0 then 1 else β / G.dist ρ v, fun v ↦ ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · exact one_pos
    · have h1 : 0 < G.dist ρ v := Nat.pos_of_ne_zero h
      positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : ∀ v : {v // G.dist ρ v = n},
        |(n : ℝ) * (if G.dist ρ v = 0 then 1 else β / G.dist ρ v) - β| = 0 := fun v ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [if_neg (by rw [v.2]; omega), v.2, mul_div_cancel₀ _ hn0, sub_self, abs_zero]
    simp only [h1]
    exact Real.iSup_const_zero.symm

/-- For each `γ > 0` there are positive numbers `ℓ_v` that satisfy the hypothesis of Theorem 1.6, for example
`ℓ_v = γ √|v|` for `v ≠ ρ`. -/
theorem exists_initial_values {V : Type*} (G : SimpleGraph V) (ρ : V) (γ : ℝ) (γ_pos : 0 < γ) :
    ∃ ℓ : V → ℝ, (∀ v, 0 < ℓ v) ∧
      Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n}, |ℓ v / √n - γ|) atTop (𝓝 0) := by
  refine ⟨fun v ↦ if G.dist ρ v = 0 then 1 else γ * √(G.dist ρ v), fun v ↦ ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · exact one_pos
    · have h1 : 0 < G.dist ρ v := Nat.pos_of_ne_zero h
      positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : ∀ v : {v // G.dist ρ v = n},
        |(if G.dist ρ v = 0 then 1 else γ * √(G.dist ρ v)) / √n - γ| = 0 := fun v ↦ by
      have hn0 : √(n : ℝ) ≠ 0 := by
        have h2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        positivity
      rw [if_neg (by rw [v.2]; omega), v.2, mul_div_assoc, div_self hn0, mul_one, sub_self, abs_zero]
    simp only [h1]
    exact Real.iSup_const_zero.symm

/-! ### The transition law of the vertex-reinforced jump process -/

/-- **The transition law of the vertex-reinforced jump process** in Section 1.1. In `Definitions.lean` the
process is described by its positions and its holding times. If the process that is defined in this way does
not explode, then it has the transition law in the manuscript: conditional on the event `Z_t ∼ v`,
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

/-! ### The simple random walk -/

/-- **The simple random walk** is the random walk in the environment with `ω_{v,u} = 1 / deg(v)`. It satisfies
the hypotheses of Corollary 1.2 with `φ = 0` and `q = 1`. Hence it is transient if `br_r(𝒯) > 1`, and recurrent
if `br_r(𝒯) < 1`. -/
theorem simpleRandomWalk_example {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) :
    IsRandomEnvironment G (Measure.dirac ()) (fun _ v _ ↦ 1 / (G.degree v : ℝ)) ∧
    (∀ x, lowerPhi G ρ (Measure.dirac ()) (fun _ v _ ↦ 1 / (G.degree v : ℝ)) x = 0 ∧
      upperPhi G ρ (Measure.dirac ()) (fun _ v _ ↦ 1 / (G.degree v : ℝ)) x = 0) ∧
    ((branchingRuinNumber G ρ : EReal) > 1 → IsTransient G fun v _ ↦ 1 / (G.degree v : ℝ)) ∧
    ((branchingRuinNumber G ρ : EReal) < 1 → IsRecurrent G fun v _ ↦ 1 / (G.degree v : ℝ)) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.isRandomEnvironment_simpleWalk
  have h2 : ∀ x, lowerPhi G ρ (Measure.dirac ()) (fun _ ↦ simpleWalk G) x = 0 := h.lowerPhi_simpleWalk
  have h3 : ∀ x, upperPhi G ρ (Measure.dirac ()) (fun _ ↦ simpleWalk G) x = 0 := h.upperPhi_simpleWalk
  have h4 := corollary_1_2 G isTree ρ (Measure.dirac ()) _ h1 (fun _ ↦ 0) (fun _ ↦ EReal.zero_ne_bot)
    lowerSemicontinuous_const ?_ rfl (fun _ _ ↦ EReal.zero_lt_top) (fun x _ ↦ ⟨h2 x, h3 x⟩) 1
      iSup_sub_zero.symm
  · refine ⟨h1, fun x ↦ ⟨h2 x, h3 x⟩, fun hb ↦ ?_, fun hb ↦ ?_⟩
    · have h5 : IsTransient G (simpleWalk G) := by simpa using h4.1 hb
      exact h5
    · have h5 : IsRecurrent G (simpleWalk G) := by simpa using h4.2 hb
      exact h5
  · rw [show {p : ℝ × ℝ | (0 : EReal) ≤ p.2} = {p : ℝ × ℝ | 0 ≤ p.2} from
      Set.ext fun p ↦ EReal.coe_nonneg]
    exact convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0

/-! ### The example after Theorem 1.4 -/

open scoped Classical in
theorem summable_exampleVariance :
    Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 + if ∃ k : ℕ, n = 2 ^ k then 1 / √(n : ℝ) else 0 := by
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

open scoped Classical in
theorem frequently_le_mul_exampleVariance (M : ℝ) : ∃ᶠ n : ℕ in atTop,
    M ≤ n * (1 / (n : ℝ) ^ 2 + if ∃ k : ℕ, n = 2 ^ k then 1 / √(n : ℝ) else 0) := by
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
  rw [if_pos ⟨k, rfl⟩, mul_add, h3]
  have h4 : 0 ≤ ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ) ^ 2) := by positivity
  linarith

open scoped Classical in
/-- **The example after Theorem 1.4.** Suppose that `B_e = log A_e` has the normal distribution with mean
`-α / |e|` and variance `1 / |e|² + 1{log₂ |e| ∈ ℕ} / √|e|` for all edges `e` with `|e| ≥ 2`. The manuscript does
not specify the distribution of `B_e` for `|e| = 1`; here it has a finite variance. Then the formula for
`log E[A_e^x]` in the manuscript holds, and Assumption 1.3 is satisfied, but neither of the two criteria in
Theorem 1.1. -/
theorem example_after_theorem_1_4 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- the variance of `B_e` for `|e| = n`
    (w : ℕ → ℝ) (w_def : ∀ n, w n = 1 / (n : ℝ) ^ 2 + if ∃ k : ℕ, n = 2 ^ k then 1 / √n else 0)
    -- the distribution of `B_e`
    (α : ℝ) (law : ∀ v, 2 ≤ G.dist ρ v →
      P.map (logRatio G ρ env v) = gaussianReal (-α / G.dist ρ v) (Real.toNNReal (w (G.dist ρ v))))
    (evariance_lt_top : ∀ v, G.dist ρ v = 1 → eVar[logRatio G ρ env v; P] < ∞) :
    -- the formula for `log E[A_e^x]`
    (∀ v, 2 ≤ G.dist ρ v → ∀ x : ℝ,
      ENNReal.log (∫⁻ ω, ENNReal.ofReal (ratio G ρ (env ω) v ^ x) ∂P) =
        ((-α * x / G.dist ρ v + x ^ 2 / 2 * w (G.dist ρ v) : ℝ) : EReal)) ∧
    -- Assumption 1.3
    (MeanCondition G ρ P env α ∧ MomentCondition G ρ P env ∧ VarianceCondition G ρ P env ∧
      CoreVarianceCondition G ρ P env) ∧
    -- neither of the two criteria in Theorem 1.1
    ¬(branchingRuinNumber G ρ : EReal) < upperQ G ρ P env ∧
    ¬((branchingRuinNumber G ρ : EReal) > lowerQ G ρ P env ∧
      ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi G ρ P env x < ⊤) := by
  have h := represents_ofGraph G isTree ρ
  have hw : ∀ n, 0 ≤ w n := fun n ↦ by
    rw [w_def]
    split_ifs <;> positivity
  have hE : HasGaussianLogs G (RWRETrees.RootedTree.ofGraph G isTree ρ).root P env α w := by
    rw [RWRETrees.RootedTree.root_ofGraph]
    exact ⟨law, evariance_lt_top⟩
  have hsum : Summable w := by
    rw [show w = _ from funext w_def]
    exact summable_exampleVariance
  have hfreq : ∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M ≤ n * w n := fun M ↦ by
    simp only [w_def]
    exact frequently_le_mul_exampleVariance M
  have h1 := fun v hv x ↦ hE.log_moment h hw isRandomEnvironment (v := v) hv x
  have h2 := hE.meanCondition hw
  have h3 := hE.momentCondition hw hsum.tendsto_atTop_zero
  have h4 := hE.varianceCondition h hw hsum
  have h5 := hE.coreVarianceCondition h hw hsum
  have h6 := hE.upperQ_le h hw isRandomEnvironment hfreq
  have h7 := hE.upperPhi_eq_top h hw isRandomEnvironment hfreq (x := 1 / 2) (by norm_num)
  rw [RWRETrees.RootedTree.root_ofGraph] at h2 h3 h4 h5 h6 h7
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  refine ⟨h1, ⟨h2, h3, h4, h5⟩, not_lt.2 (h6.trans (EReal.coe_ennreal_nonneg _)), ?_⟩
  rintro ⟨-, h8⟩
  exact (h8 (1 / 2) (by norm_num)).ne h7

/-- Environments as in the example after Theorem 1.4 exist on each tree and for each `α ∈ ℝ`: the numbers `w_n ≥ 0`
can even be arbitrary. -/
theorem exists_example_after_theorem_1_4 {V : Type u} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V) (w : ℕ → ℝ) (w_nonneg : ∀ n, 0 ≤ w n) (α : ℝ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (env : Ω → V → V → ℝ),
      IsProbabilityMeasure P ∧ IsRandomEnvironment G P env ∧
      (∀ v, 2 ≤ G.dist ρ v →
        P.map (logRatio G ρ env v) = gaussianReal (-α / G.dist ρ v) (Real.toNNReal (w (G.dist ρ v)))) ∧
      ∀ v, G.dist ρ v = 1 → eVar[logRatio G ρ env v; P] < ∞ := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.hasGaussianLogs_gaussianEnv α w_nonneg
  exact ⟨_, _, gaussianFamily V, _, inferInstance, h.isRandomEnvironment_gaussianEnv _ _, h1.law,
    h1.evariance_lt_top⟩

/-! ### The half-line and the binary tree -/

/-- **The half-line.** On the half-line `ℕ` with the root `0`, for each `α ∈ ℝ`, there is a random environment
that satisfies all assumptions in Theorem 1.4. We have `br(𝒯) = 1` and `br_r(𝒯) = gr_p(𝒯) = 0`. Hence all phases
in this theorem occur: the walk is transient for `α < -1`, null recurrent for `-1 < α < 1` and positive recurrent for `α > 1`,
and it is strongly transient for `α < -3` and weakly transient for `-3 < α < -1`. -/
theorem halfLine_example (α : ℝ) :
    ∃ _ : (SimpleGraph.hasse ℕ).LocallyFinite,
      (SimpleGraph.hasse ℕ).IsTree ∧ branchingNumber (SimpleGraph.hasse ℕ) 0 = 1 ∧
      branchingRuinNumber (SimpleGraph.hasse ℕ) 0 = 0 ∧
      growthExponent (SimpleGraph.hasse ℕ) 0 = 0 ∧ GrowthCondition (SimpleGraph.hasse ℕ) 0 ∧
      DepthCondition (SimpleGraph.hasse ℕ) 0 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (env : Ω → ℕ → ℕ → ℝ),
        IsProbabilityMeasure P ∧ IsRandomEnvironment (SimpleGraph.hasse ℕ) P env ∧
        MeanCondition (SimpleGraph.hasse ℕ) 0 P env α ∧ MomentCondition (SimpleGraph.hasse ℕ) 0 P env ∧
        VarianceCondition (SimpleGraph.hasse ℕ) 0 P env ∧
        CoreVarianceCondition (SimpleGraph.hasse ℕ) 0 P env := by
  classical
  let _ := locallyFinite_hasse
  obtain ⟨h1, hbr, h2, h3, h4, h5⟩ := halfLine_conditions
  have hw : ∀ n : ℕ, 0 ≤ 1 / (n : ℝ) ^ 2 + if ∃ k : ℕ, n = 2 ^ k then 1 / √(n : ℝ) else 0 := fun n ↦ by
    split_ifs <;> positivity
  obtain ⟨Ω, _, P, env, h6, h7, h8, h9⟩ :=
    exists_example_after_theorem_1_4 (SimpleGraph.hasse ℕ) h1 0 _ hw α
  obtain ⟨-, ⟨h10, h11, h12, h13⟩, -⟩ := example_after_theorem_1_4 (SimpleGraph.hasse ℕ) h1 0 P env h7 _
    (fun _ ↦ rfl) α h8 h9
  exact ⟨locallyFinite_hasse, h1, hbr, h2, h3, h4, h5, Ω, _, P, env, h6, h7, h10, h11, h12, h13⟩

/-- **The binary tree.** Its vertices are the finite words in two letters, the root is the empty word, and the
children of the word `u` are the words `b u`, where `b` is a letter. We have `br(𝒯) = 2` and `br_r(𝒯) = ∞`. -/
theorem binaryTree_example : ∃ G : SimpleGraph (List Bool),
    (∀ u v, G.Adj u v ↔ (∃ b, v = b :: u) ∨ ∃ b, u = b :: v) ∧ Nonempty G.LocallyFinite ∧ G.IsTree ∧
      branchingNumber G [] = 2 ∧ branchingRuinNumber G [] = ⊤ := by
  have h := represents_binaryTree
  refine ⟨binaryGraph, fun u v ↦ Iff.rfl, ⟨fun v ↦ ?_⟩, h.isTree, ?_, ?_⟩
  · exact Fintype.ofFinset (binaryTree.nbrs v) fun u ↦ by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm]
      exact (h u v).symm
  · exact h.branchingNumber_eq.trans br_binaryTree
  · exact h.branchingRuinNumber_eq.trans brr_binaryTree

end StatementCheck
