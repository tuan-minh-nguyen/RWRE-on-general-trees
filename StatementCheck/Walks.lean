module

public import StatementCheck.Trees

/-! # The dictionary for random walks in an environment

In the library an environment on a rooted tree `T` is a term of the type `Env T`, and the quenched law
`P_{ω,v}` is the law `Env.law` of a Markov chain. In this file we compare these notions with the
definitions in `Definitions.lean`.

* `existsUnique_isQuenchedLaw`: for each environment `ω` and each starting point `v₀` there is exactly
  one quenched law, so that `quenchedLaw G ω v₀` is well-defined.
* `quenchedLaw_eq`: it is the law of the library.
* `isRandomEnv`, `upperPhi_eq`, `lowerPhi_eq`, …: random environments and the exponents of the moments. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V}

namespace Represents

open scoped Classical in
/-- The environment of the library that is given by the function `ω`. -/
noncomputable def toEnv [G.LocallyFinite] (h : Represents T G) (ω : V → V → ℝ)
    (hω : IsEnvironment G ω) : Env T where
  prob v u := if u ∈ T.nbrs v then ω v u else 0
  nonneg v u := by
    split_ifs with hu
    · exact hω.nonneg v u (by rwa [h.neighborFinset])
    · exact le_rfl
  eq_zero v u hu := if_neg hu
  sum_eq_one v := by
    rw [← hω.sum_eq_one v, h.neighborFinset]
    exact Finset.sum_congr rfl fun u hu ↦ if_pos hu

variable [G.LocallyFinite] (h : Represents T G) {ω : V → V → ℝ} (hω : IsEnvironment G ω)

theorem toEnv_prob {v u : V} (hu : u ∈ T.nbrs v) : (h.toEnv ω hω).prob v u = ω v u := if_pos hu

theorem toEnv_pos (hpos : ∀ v, ∀ u ∈ G.neighborFinset v, 0 < ω v u) : (h.toEnv ω hω).Pos :=
  fun v u hu ↦ by
    rw [h.toEnv_prob hω hu]
    exact hpos v u (by rwa [h.neighborFinset])

/-! ### The quenched law -/

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem isQuenchedLaw_law (v₀ : V) : IsQuenchedLaw G ω v₀ ((h.toEnv ω hω).law v₀) := by
  classical
  refine ⟨inferInstance, ?_, fun n a ha ↦ ?_⟩
  · exact (mem_ae_iff_prob_eq_one (Env.measurableSet_setOf_eq 0 v₀)).1
      ((h.toEnv ω hω).law_ae_zero v₀)
  · have h1 : {x : ℕ → V | ∀ i ≤ n, x i = a i} ∩ {x | x (n + 1) = a (n + 1)} = cyl a (n + 1) :=
      (cyl_succ a n).symm
    have h2 : MeasurableSet {x : ℕ → V | ∀ i ≤ n, x i = a i} := measurableSet_cyl a n
    rw [ProbabilityTheory.cond_apply h2, h1, Env.law_cyl_succ, ← mul_assoc]
    change ((h.toEnv ω hω).law v₀ (cyl a n))⁻¹ * (h.toEnv ω hω).law v₀ (cyl a n) * _ = _
    have h3 : (h.toEnv ω hω).law v₀ (cyl a n) ≠ 0 := ha
    rw [ENNReal.inv_mul_cancel h3 (measure_ne_top _ _), one_mul]
    congr 1
    simp only [toEnv, G.adj_comm (a n), h (a (n + 1)) (a n)]

theorem isQuenchedLaw_iff {v₀ : V} {Q : Measure (ℕ → V)} :
    IsQuenchedLaw G ω v₀ Q ↔ Q = (h.toEnv ω hω).law v₀ := by
  classical
  constructor
  · intro hQ
    have := T.countable
    have := hQ.isProbabilityMeasure
    refine ext_of_cyl fun a n ↦ ?_
    have hstart : ∀ᵐ x ∂Q, x 0 = v₀ :=
      (mem_ae_iff_prob_eq_one (Env.measurableSet_setOf_eq 0 v₀)).2 hQ.start
    induction n with
    | zero =>
      have h1 : ∀ {Q' : Measure (ℕ → V)} [IsProbabilityMeasure Q'], (∀ᵐ x ∂Q', x 0 = v₀) →
          Q' (cyl a 0) = if a 0 = v₀ then 1 else 0 := by
        intro Q' _ hR
        split_ifs with h0
        · rw [← mem_ae_iff_prob_eq_one (measurableSet_cyl a 0)]
          filter_upwards [hR] with x hx i hi
          rw [Nat.le_zero.1 hi, hx, h0]
        · rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hR] with x hx hx'
          exact h0 ((hx' 0 le_rfl).symm.trans hx)
      rw [h1 hstart, h1 ((h.toEnv ω hω).law_ae_zero v₀)]
    | succ n ih =>
      rw [Env.law_cyl_succ, ← ih]
      by_cases h0 : Q (cyl a n) = 0
      · rw [h0, zero_mul]
        exact measure_mono_null (by rw [cyl_succ]; exact Set.inter_subset_left) h0
      · have h1 := hQ.step n a h0
        have h2 := ProbabilityTheory.cond_mul_eq_inter (measurableSet_cyl a n) (t := {x | x (n + 1) =
          a (n + 1)}) (μ := Q)
        rw [cyl_succ, ← h2, mul_comm]
        congr 1
        refine h1.trans (congrArg ENNReal.ofReal ?_)
        simp only [toEnv, G.adj_comm (a n), h (a (n + 1)) (a n)]
  · rintro rfl
    exact h.isQuenchedLaw_law hω v₀

/-- The quenched law is the law in the library. -/
theorem quenchedLaw_eq (v₀ : V) : quenchedLaw G ω v₀ = (h.toEnv ω hω).law v₀ :=
  (h.isQuenchedLaw_iff hω).1 (Classical.epsilon_spec ⟨_, h.isQuenchedLaw_law hω v₀⟩)

theorem isRecurrent_iff : IsRecurrent G ω ↔ (h.toEnv ω hω).IsRecurrent := by
  simp only [IsRecurrent, h.quenchedLaw_eq hω, Env.IsRecurrent]

theorem isTransient_iff : IsTransient G ω ↔ (h.toEnv ω hω).IsTransient := by
  simp only [IsTransient, h.quenchedLaw_eq hω, Env.IsTransient]

theorem isPositiveRecurrent_iff : IsPositiveRecurrent G ω ↔ (h.toEnv ω hω).IsPositiveRecurrent := by
  simp only [IsPositiveRecurrent, h.quenchedLaw_eq hω, h.isRecurrent_iff hω, Env.IsPositiveRecurrent,
    Env.meanReturn]
  rfl

theorem isNullRecurrent_iff : IsNullRecurrent G ω ↔ (h.toEnv ω hω).IsNullRecurrent := by
  simp only [IsNullRecurrent, h.quenchedLaw_eq hω, h.isRecurrent_iff hω, Env.IsNullRecurrent,
    Env.meanReturn]
  rfl

theorem isStronglyTransient_iff :
    IsStronglyTransient G T.root ω ↔ (h.toEnv ω hω).IsStronglyTransient := by
  simp only [IsStronglyTransient, h.quenchedLaw_eq hω, h.isTransient_iff hω, Env.IsStronglyTransient]
  rfl

theorem isWeaklyTransient_iff : IsWeaklyTransient G T.root ω ↔ (h.toEnv ω hω).IsWeaklyTransient := by
  simp only [IsWeaklyTransient, h.isTransient_iff hω, h.isStronglyTransient_iff hω, Env.IsWeaklyTransient]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-! ### Random environments -/

/-- The numbers `A_e(ω)` are those of the library. -/
theorem ratio_eq {v : V} (hv : v ≠ T.root) : ratio G T.root ω v = (h.toEnv ω hω).ratio v := by
  classical
  rw [ratio, h.dist_root]
  have h1 := T.level_parent_add_one hv
  by_cases hp : T.parent v = T.root
  · rw [hp, T.level_root] at h1
    rw [if_neg (by omega), Env.ratio, if_pos hp, h.toEnv_prob hω]
    have h2 := T.mem_nbrs_of_mem_children (T.mem_children_parent hv)
    rwa [hp] at h2
  · have h2 : 0 < T.level (T.parent v) := T.level_pos_iff.2 hp
    rw [if_pos (by omega), Env.ratio, if_neg hp, h.parent_eq hv, h.parent_eq hp,
      h.toEnv_prob hω (T.mem_nbrs_of_mem_children (T.mem_children_parent hv)),
      h.toEnv_prob hω (T.parent_mem_nbrs hp)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {env : Ω → V → V → ℝ}

/-- The random environment of the library that is given by `env`. -/
noncomputable def toEnvs (henv : IsRandomEnvironment G P env) (x : Ω) : Env T :=
  h.toEnv (env x) (henv.isEnvironment x)

theorem isRandomEnv (henv : IsRandomEnvironment G P env) : IsRandomEnv P (h.toEnvs henv) := by
  classical
  refine ⟨fun v u ↦ ?_, ?_, ?_⟩
  · by_cases hu : u ∈ T.nbrs v
    · simp only [toEnvs, h.toEnv_prob _ hu]
      exact henv.measurable v u (by rwa [h.neighborFinset])
    · simp only [toEnvs, (h.toEnv _ _).eq_zero v u hu]
      exact measurable_const
  · -- the vector of all transition probabilities at `v` is a function of `(ω_{v,u})_{u ∼ v}`
    let g : ∀ v, (G.neighborFinset v → ℝ) → V → ℝ := fun v y u ↦
      if hu : u ∈ G.neighborFinset v then y ⟨u, hu⟩ else 0
    have hg : ∀ v, Measurable (g v) := fun v ↦ by
      refine measurable_pi_iff.2 fun u ↦ ?_
      by_cases hu : u ∈ G.neighborFinset v
      · simp only [g, dif_pos hu]
        exact measurable_pi_apply _
      · simp only [g, dif_neg hu]
        exact measurable_const
    have h1 := henv.indep.comp g hg
    refine h1.congr fun v ↦ Eventually.of_forall fun x ↦ ?_
    funext u
    simp only [Function.comp_apply, g, toEnvs, toEnv, h.neighborFinset]
    split_ifs <;> rfl
  · filter_upwards [henv.pos] with x hx
    exact h.toEnv_pos _ hx

theorem logMoment_eq (henv : IsRandomEnvironment G P env) (x : ℝ) {v : V} (hv : v ≠ T.root) :
    logMoment G T.root P env x v = edgeLog P (h.toEnvs henv) x v := by
  rw [logMoment, edgeLog, h.dist_root, edgeMoment]
  simp only [h.ratio_eq (henv.isEnvironment _) hv]
  rfl

theorem biSup_logMoment_eq (henv : IsRandomEnvironment G P env) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ⨆ (v : V) (_ : G.dist T.root v = n), logMoment G T.root P env x v =
      ⨆ e ∈ T.levelSet n, edgeLog P (h.toEnvs henv) x e := by
  refine iSup_congr fun v ↦ iSup_congr_Prop (by rw [h.dist_root, T.mem_levelSet]) fun hv ↦ ?_
  rw [T.mem_levelSet] at hv
  exact h.logMoment_eq henv x (T.level_pos_iff.1 (by omega))

theorem biInf_logMoment_eq (henv : IsRandomEnvironment G P env) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ⨅ (v : V) (_ : G.dist T.root v = n), logMoment G T.root P env x v =
      ⨅ e ∈ T.levelSet n, edgeLog P (h.toEnvs henv) x e := by
  refine iInf_congr fun v ↦ iInf_congr_Prop (by rw [h.dist_root, T.mem_levelSet]) fun hv ↦ ?_
  rw [T.mem_levelSet] at hv
  exact h.logMoment_eq henv x (T.level_pos_iff.1 (by omega))

theorem upperPhi_eq (henv : IsRandomEnvironment G P env) (x : ℝ) :
    StatementCheck.upperPhi G T.root P env x = RWRETrees.upperPhi P (h.toEnvs henv) x := by
  rw [StatementCheck.upperPhi, RWRETrees.upperPhi]
  refine limsup_congr ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact h.biSup_logMoment_eq henv x hn

theorem lowerPhi_eq (henv : IsRandomEnvironment G P env) (x : ℝ) :
    StatementCheck.lowerPhi G T.root P env x = RWRETrees.lowerPhi P (h.toEnvs henv) x := by
  rw [StatementCheck.lowerPhi, RWRETrees.lowerPhi]
  refine liminf_congr ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact h.biInf_logMoment_eq henv x hn

theorem upperQ_eq (henv : IsRandomEnvironment G P env) :
    StatementCheck.upperQ G T.root P env = RWRETrees.upperQ P (h.toEnvs henv) := by
  simp only [StatementCheck.upperQ, RWRETrees.upperQ, h.upperPhi_eq henv]

theorem lowerQ_eq (henv : IsRandomEnvironment G P env) :
    StatementCheck.lowerQ G T.root P env = RWRETrees.lowerQ P (h.toEnvs henv) := by
  simp only [StatementCheck.lowerQ, RWRETrees.lowerQ, h.lowerPhi_eq henv]

end Represents

/-- **The quenched law is well-defined**: in each environment on a locally finite tree there is exactly
one law of the walk started from `v₀`. -/
theorem existsUnique_isQuenchedLaw [G.LocallyFinite] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (hG : G.IsTree) {ω : V → V → ℝ} (hω : IsEnvironment G ω) (v₀ : V) :
    ∃! Q, IsQuenchedLaw G ω v₀ Q :=
  have h := represents_ofGraph G hG v₀
  ⟨_, h.isQuenchedLaw_law hω v₀, fun _ hQ ↦ (h.isQuenchedLaw_iff hω).1 hQ⟩

end StatementCheck
