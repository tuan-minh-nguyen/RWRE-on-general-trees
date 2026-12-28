module

public import StatementCheck.Boundary
public import StatementCheck.Drift
public import StatementCheck.Flows
public import StatementCheck.Reinforced
public import StatementCheck.Sums

/-! # The lemmas and propositions of the manuscript

This file contains the numbered statements of Sections 2–7 and of the appendix, and the formula for the
Hausdorff dimension in Section 2.2. The statements use Mathlib and the definitions in `Definitions.lean`.
Every proof is an application of the corresponding theorem of the library `RWRETrees`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace StatementCheck

/-! ### Section 2.1: conductances, flows and the Lyapunov function -/

/-- **Proposition 2.1.** In the environment `ω` the process is the random walk with the conductances
`c_ω(e)` in (9). -/
theorem proposition_2_1 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V)
    -- the environment, with `ω_{v,u} > 0` for neighbours `u, v`
    (ω : V → V → ℝ) (isEnvironment : IsEnvironment G ω) (ω_pos : ∀ v u, G.Adj v u → 0 < ω v u)
    -- the conductances
    (c : Sym2 V → ℝ) (c_def : ∀ v, v ≠ ρ → c (edge G ρ v) = conductance G ρ ω v) :
    ∀ v u, G.Adj v u → ω v u = c s(v, u) / ∑ w ∈ G.neighborFinset v, c s(v, w) := by
  have h := represents_ofGraph G isTree ρ
  refine (h.hasConductance_iff isEnvironment fun v hv ↦ (c_def v hv).trans
    (h.conductance_eq isEnvironment v)).1 (RWRETrees.Env.hasConductance_cond
      (h.toEnv_pos isEnvironment fun v u hu ↦ ?_))
  exact ω_pos v u ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)

/-- **Proposition 2.2.** The process is `P_{ω,v₀}`-almost surely transient if and only if there is a unit
flow `θ` with `sup_v f_{ω,θ}(v) < ∞`. -/
theorem proposition_2_2 {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    (ω : V → V → ℝ) (isEnvironment : IsEnvironment G ω) (ω_pos : ∀ v u, G.Adj v u → 0 < ω v u)
    (v₀ : V) :
    (∀ᵐ x ∂quenchedLaw G ω v₀, ∀ v, ∀ᶠ n in atTop, x n ≠ v) ↔
      ∃ θ, IsFlow G ρ θ ∧ strength G ρ θ = 1 ∧
        BddAbove (Set.range (lyapunov G ρ (conductance G ρ ω) θ)) := by
  have h := represents_ofGraph G isTree ρ
  have hpos : (h.toEnv ω isEnvironment).Pos := h.toEnv_pos isEnvironment fun v u hu ↦
    ω_pos v u ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)
  have h1 := h.exists_flow_iff (c := conductance G ρ ω) (c' := (h.toEnv ω isEnvironment).cond)
    fun v _ ↦ h.conductance_eq isEnvironment v
  refine Iff.trans ?_ ((RWRETrees.Env.isTransient_iff_exists_flow hpos).trans h1.symm)
  rw [h.quenchedLaw_eq isEnvironment]
  constructor
  · intro h2
    -- the walk is transient or recurrent, and it is not recurrent
    refine ((h.toEnv ω isEnvironment).isTransient_or_isRecurrent hpos).resolve_right fun h3 ↦ ?_
    obtain ⟨x, hx, hx'⟩ := (h2.and (h3 v₀)).exists
    exact hx' ρ (hx ρ)
  · exact fun h2 ↦ h2 v₀

/-! ### Section 2.2: the geometry of the tree -/

/-- **The Hausdorff dimension of the boundary** (Section 2.2): `dim_H(∂𝒯) = br_r(𝒯)`. Here `D` is a metric
space whose points are the infinite self-avoiding paths from the root, with the metric `d`. -/
theorem hausdorff_dimension {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V) (D : Type*) [MetricSpace D] (e : D ≃ {ξ : ℕ → V // IsRay G ρ ξ})
    (dist_def : ∀ x y, IsBoundaryDist (e x).1 (e y).1 (dist x y)) :
    dimH (Set.univ : Set D) = branchingRuinNumber G ρ := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  borelize (RWRETrees.RootedTree.ofGraph G isTree ρ).Ray
  rw [h1, ← RWRETrees.RootedTree.dimH_eq_brr]
  exact (h.isometryEquiv e dist_def).dimH_univ

/-- **Proposition 2.3.** -/
theorem proposition_2_3 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V)
    -- a unit flow `θ` and conductances `c(e) > 0` with `∑_e θ(e)² / c(e) < ∞`
    (θ : V → V → ℝ) (isFlow : IsFlow G ρ θ) (unit : strength G ρ θ = 1)
    (c : V → ℝ) (c_pos : ∀ v, v ≠ ρ → 0 < c v)
    (summable : Summable fun v : {v // v ≠ ρ} ↦ flowAt G ρ θ v ^ 2 / c v)
    -- a cutset `π` with `|e| ≥ n` for `e ∈ π`
    (n : ℕ) (π : Set (Sym2 V)) (isCutset : IsCutset G ρ π) (_far : ∀ e ∈ π, n ≤ edgeDist G ρ e) :
    -- `∑_e θ(e)² / c(e) ≥ (∑_{e ∈ π} (∑_{σ ≤ e} c(σ)⁻¹)⁻¹)⁻¹`
    ∑' v : {v // v ≠ ρ}, flowAt G ρ θ v ^ 2 / c v ≥
      (∑' v : {v // v ≠ ρ ∧ edge G ρ v ∈ π},
        (∑ k ∈ Finset.range (G.dist ρ v), (c ((parent G ρ)^[k] v))⁻¹)⁻¹)⁻¹ := by
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  have h := represents_ofGraph G isTree ρ
  set T := RWRETrees.RootedTree.ofGraph G isTree ρ with hT
  -- the vertices `v` with `{v⁻¹, v} ∈ π` form a cutset in the sense of the library
  have hcut : T.IsCutset {v | v ≠ ρ ∧ edge G ρ v ∈ π} := by
    obtain ⟨σ, hσ, hσπ⟩ : ∃ σ, T.IsCutset σ ∧ edge G ρ '' σ = π := h.exists_isCutset isCutset
    have h1 : {v | v ≠ ρ ∧ edge G ρ v ∈ π} = σ := by
      ext v
      constructor
      · rintro ⟨hv, hv'⟩
        rw [← hσπ] at hv'
        obtain ⟨u, hu, huv⟩ := hv'
        rwa [← h.edge_injOn (hσ.ne_root hu) hv huv]
      · intro hv
        exact ⟨hσ.ne_root hv, by rw [← hσπ]; exact ⟨v, hv, rfl⟩⟩
    rwa [h1]
  have h2 : ∀ e : T.Edge, h.toFlow isFlow e ^ 2 / c e = flowAt G ρ θ e ^ 2 / c e := fun e ↦ by
    rw [show h.toFlow isFlow e = flowAt G ρ θ e from h.toFlow_apply isFlow e.2]
  have h3 := RWRETrees.RootedTree.Flow.le_energy (θ := h.toFlow isFlow)
    ((h.strength_toFlow isFlow).trans unit) c_pos ((summable_congr h2).2 summable) hcut
  rw [tsum_congr h2] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1
  refine tsum_congr fun v ↦ ?_
  congr 1
  exact h.sum_path (fun u ↦ (c u)⁻¹) v

/-- **Proposition 2.4.** -/
theorem proposition_2_4 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V)
    -- a number `λ` and a unit flow `θ` with `sup_v ∑_{e ∈ 𝒫_v} θ(e) |e|^(λ - 1) < ∞`
    (lam : ℝ) (θ : V → V → ℝ) (isFlow : IsFlow G ρ θ) (unit : strength G ρ θ = 1)
    (bounded : BddAbove (Set.range fun v ↦ ∑ k ∈ Finset.range (G.dist ρ v),
      flowAt G ρ θ ((parent G ρ)^[k] v) * (G.dist ρ ((parent G ρ)^[k] v) : ℝ) ^ (lam - 1))) :
    (branchingRuinNumber G ρ : EReal) ≥ lam := by
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  have h2 : ∀ v, ∑ k ∈ Finset.range (G.dist ρ v),
      flowAt G ρ θ ((parent G ρ)^[k] v) * (G.dist ρ ((parent G ρ)^[k] v) : ℝ) ^ (lam - 1) =
      ∑ u ∈ (RWRETrees.RootedTree.ofGraph G isTree ρ).path v,
        h.toFlow isFlow u * ((RWRETrees.RootedTree.ofGraph G isTree ρ).level u : ℝ) ^ (lam - 1) := by
    intro v
    refine (h.sum_path (fun u ↦ flowAt G ρ θ u * (G.dist ρ u : ℝ) ^ (lam - 1)) v).trans ?_
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [h.toFlow_apply isFlow (RWRETrees.RootedTree.mem_path _ |>.1 hu).1]
    rfl
  simp only [h2] at bounded
  have h3 := RWRETrees.RootedTree.le_brr_of_bddAbove ((h.strength_toFlow isFlow).trans unit) bounded
  rw [h1]
  have h4 : ((ENNReal.ofReal lam : ℝ≥0∞) : EReal) ≤
      ((RWRETrees.RootedTree.ofGraph G isTree ρ).brr : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 h3
  refine le_trans ?_ h4
  rw [EReal.coe_ennreal_ofReal]
  exact EReal.coe_le_coe_iff.2 (le_max_left _ _)

/-- **Proposition 2.5.** -/
theorem proposition_2_5 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V) :
    branchingRuinNumber G ρ = sSup {r : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ r = ENNReal.ofReal lam ∧
      ∃ θ, IsFlow G ρ θ ∧ (∃ v, v ≠ ρ ∧ flowAt G ρ θ v ≠ 0) ∧
        ∀ v, v ≠ ρ → flowAt G ρ θ v ≤ (G.dist ρ v : ℝ) ^ (-lam)} := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  set T := RWRETrees.RootedTree.ofGraph G isTree ρ with hT
  rw [h1, RWRETrees.RootedTree.brr_eq_iSup_flow]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun lam ↦ iSup_le fun hlam ↦ iSup_le fun ⟨θ, ⟨e, he⟩, hθ⟩ ↦ le_sSup ?_
    refine ⟨lam, hlam, rfl, ofFlow θ, h.isFlow_ofFlow θ, ?_, fun v hv ↦ ?_⟩
    · by_cases he0 : e = T.root
      · -- the value of the flow at the root is the sum of the values at the children
        rw [he0, ← θ.node_law] at he
        obtain ⟨w, hw, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
        have hw0 := RWRETrees.RootedTree.ne_root_of_mem_children hw
        exact ⟨w, hw0, by rwa [← h.flowAt_ofFlow θ hw0] at hw'⟩
      · exact ⟨e, he0, by rwa [← h.flowAt_ofFlow θ he0] at he⟩
    · rw [show flowAt G ρ (ofFlow θ) v = θ v from h.flowAt_ofFlow θ hv]
      exact hθ v hv
  · refine sSup_le ?_
    rintro _ ⟨lam, hlam, rfl, θ, hθ, ⟨v, hv, hv'⟩, hle⟩
    refine le_iSup_of_le lam (le_iSup_of_le hlam (le_iSup_of_le ⟨h.toFlow hθ, ⟨v, ?_⟩, fun u hu ↦ ?_⟩
      le_rfl))
    · rwa [h.toFlow_apply hθ hv]
    · rw [h.toFlow_apply hθ hu]
      exact hle u hu

/-! ### Section 2.3: conditioned random walks -/

/-- **Proposition 2.6.** For `B ∈ ℱ_{τ_W}` we have `P_{ω,v}(B ∣ τ_W < ∞) = P_{ω̃,v}(B)`, where `ω̃` is the
environment (18). -/
theorem proposition_2_6 {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ω : V → V → ℝ) (isEnvironment : IsEnvironment G ω)
    -- a set `W` with `h_ω^W(v) > 0` for `v ∉ W`
    (W : Set V) (hitProb_pos : ∀ v, v ∉ W → 0 < hitProb G ω W v) :
    IsEnvironment G (doobTransform G ω W) ∧
    -- an event `B` in the `σ`-field `ℱ_{τ_W}`
    ∀ (v : V) (B : Set (ℕ → V)), MeasurableSet B →
      (∀ n, MeasurableSet[⨆ i ∈ Finset.Iic n, MeasurableSpace.comap (fun x : ℕ → V ↦ x i) inferInstance]
        (B ∩ {x | ∃ i ≤ n, x i ∈ W})) →
      ProbabilityTheory.cond (quenchedLaw G ω v) {x | ∃ n, x n ∈ W} B =
        quenchedLaw G (doobTransform G ω W) v B := by
  obtain ⟨ρ⟩ : Nonempty V := inferInstance
  have h := represents_ofGraph G isTree ρ
  have hE := h.isEnvironment_doobTransform isEnvironment hitProb_pos
  refine ⟨hE, fun v B hB hBn ↦ ?_⟩
  have h1 : ∀ v ∉ W, 0 < (h.toEnv ω isEnvironment).hit W ∅ v := fun v hv ↦ by
    rw [← h.hitProb_eq isEnvironment]
    exact hitProb_pos v hv
  rw [h.quenchedLaw_eq isEnvironment, h.quenchedLaw_eq hE, h.toEnv_doobTransform isEnvironment
    hitProb_pos h1]
  have h2 : ({x | ∃ n, x n ∈ W} : Set (ℕ → V)) = {x | RWRETrees.hitTime W x < ⊤} := by
    ext x
    exact RWRETrees.hitTime_lt_top_iff.symm
  rw [h2]
  refine RWRETrees.Env.cond_law_eq_doob_law v hB fun n ↦ ?_
  have h3 : {x : ℕ → V | RWRETrees.hitTime W x ≤ n} = {x | ∃ i ≤ n, x i ∈ W} := by
    ext x
    exact RWRETrees.hitTime_le_iff
  have h4 : RWRETrees.pastField V n =
      ⨆ i ∈ Finset.Iic n, MeasurableSpace.comap (fun x : ℕ → V ↦ x i) inferInstance := by
    simp only [RWRETrees.pastField, inferInstance, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, iSup_subtype]
    rfl
  rw [h3, h4]
  exact hBn n

/-- **Proposition 2.7.** -/
theorem proposition_2_7 {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    (ω : V → V → ℝ) (isEnvironment : IsEnvironment G ω) (ω_pos : ∀ v u, G.Adj v u → 0 < ω v u) :
    -- with `h_ω(v) = P_{ω,v}(τ < ∞)`
    IsStronglyTransient G ρ ω ↔ IsTransient G ω ∧
      Summable fun v : {v // v ≠ ρ} ↦
        conductance G ρ ω v * hitProb G ω {ρ} v * hitProb G ω {ρ} (parent G ρ v) := by
  have h := represents_ofGraph G isTree ρ
  have hpos : (h.toEnv ω isEnvironment).Pos := h.toEnv_pos isEnvironment fun v u hu ↦
    ω_pos v u ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)
  refine (h.isStronglyTransient_iff isEnvironment).trans
    ((RWRETrees.Env.isStronglyTransient_iff hpos).trans (and_congr
      (h.isTransient_iff isEnvironment).symm ?_))
  refine summable_congr fun v ↦ ?_
  have h1 := h.conductance_eq isEnvironment v
  have h2 := h.parent_eq v.2
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2
  rw [h1, h2, h.hitProb_eq isEnvironment, h.hitProb_eq isEnvironment]
  rfl

/-! ### Section 3: quasi-independent percolation -/

/-- **Lemma 3.1.** The adapted conductances `ĉ(e)` have values in `[0, ∞]`; for example, `ĉ(e) = ∞` for the edges at
the root if they are open almost surely. Therefore the transience of the random walk with these conductances is
expressed by the criterion in Proposition 2.2: there is a unit flow `θ` such that the sums
`∑_{e ∈ 𝒫_v} θ(e) / ĉ(e)` are bounded. Here `θ(e) / ∞ = 0`, `0 / 0 = 0`, and `θ(e) / 0 = ∞` if `θ(e) > 0`. If
`0 < ĉ(e) < ∞` for all edges, then this is the usual notion of transience by `isTransient_conductanceEnv_iff`. -/
theorem lemma_3_1 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V)
    -- a quasi-independent percolation, where `O` is the random set of the open edges
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (O : Ω → Set (Sym2 V))
    (measurable : ∀ e ∈ G.edgeSet, MeasurableSet {ω | e ∈ O ω})
    (isQuasiIndependent : IsQuasiIndependent G ρ Q O)
    -- the random walk with the adapted conductances is transient
    (transient : ∃ θ, IsFlow G ρ θ ∧ strength G ρ θ = 1 ∧ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v,
      ∑ k ∈ Finset.range (G.dist ρ v), ENNReal.ofReal (flowAt G ρ θ ((parent G ρ)^[k] v)) /
        adaptedConductance G ρ Q O ((parent G ρ)^[k] v) ≤ C) :
    0 < Q {ω | (cluster G ρ (O ω)).Infinite} := by
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  have h := represents_ofGraph G isTree ρ
  obtain ⟨θ, hθ, hθ1, C, hC, hb⟩ := transient
  have h1 := RWRETrees.Percolation.measure_infinite_cluster_pos (h.measurableSet_open measurable)
    (h.isQuasiIndependent_iff.1 isQuasiIndependent) (θ := h.toFlow hθ) ((h.strength_toFlow hθ).trans hθ1)
      hC.ne fun v ↦ ?_
  · have h2 : ∀ ω, cluster G ρ (O ω) = _ := fun ω ↦ h.cluster_eq (O ω)
    simp only [h2]
    exact h1
  · refine le_trans (le_of_eq ?_) (hb v)
    have h3 := h.sum_path
      (fun u ↦ ENNReal.ofReal (flowAt G ρ θ u) / adaptedConductance G ρ Q O u) v
    simp only [RWRETrees.RootedTree.root_ofGraph] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he0 := (RWRETrees.RootedTree.mem_path _ |>.1 he).1
    rw [h.toFlow_apply hθ he0, ← h.adaptedConductance_eq he0]
    rfl

/-- **Proposition 2.2 for the random walk with given conductances `c(e) ∈ (0, ∞)`**, in the form in which it is used
in Lemma 3.1. -/
theorem isTransient_conductanceEnv_iff {V : Type*} [Infinite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    (c : Sym2 V → ℝ) (c_pos : ∀ e ∈ G.edgeSet, 0 < c e) :
    IsTransient G (conductanceEnv G c) ↔
      ∃ θ, IsFlow G ρ θ ∧ strength G ρ θ = 1 ∧ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v,
        ∑ k ∈ Finset.range (G.dist ρ v), ENNReal.ofReal (flowAt G ρ θ ((parent G ρ)^[k] v)) /
          ENNReal.ofReal (c (edge G ρ ((parent G ρ)^[k] v))) ≤ C := by
  have h := represents_ofGraph G isTree ρ
  have hE := h.isEnvironment_conductanceEnv c_pos
  have hc : ∀ v, v ≠ ρ → 0 < c (edge G ρ v) := fun v hv ↦ h.pos_of_forall_edgeSet c_pos hv
  have h1 := (h.isTransient_iff hE).trans (RWRETrees.Env.HasConductance.isTransient_iff_exists_flow
    ((h.hasConductance_iff hE (c := fun v ↦ c (edge G ρ v)) fun v _ ↦ rfl).2 fun v u _ ↦ rfl) hc)
  refine h1.trans ((h.exists_flow_iff fun v _ ↦ rfl).symm.trans (exists_congr fun θ ↦
    and_congr_right fun hθ ↦ and_congr_right fun _ ↦ ?_))
  -- the sums are the values of the Lyapunov function
  have h2 : ∀ v, ∑ k ∈ Finset.range (G.dist ρ v), ENNReal.ofReal (flowAt G ρ θ ((parent G ρ)^[k] v)) /
      ENNReal.ofReal (c (edge G ρ ((parent G ρ)^[k] v))) =
        ENNReal.ofReal (lyapunov G ρ (fun v ↦ c (edge G ρ v)) θ v) := fun v ↦ by
    have h3 := h.sum_path
      (fun u ↦ ENNReal.ofReal (flowAt G ρ θ u) / ENNReal.ofReal (c (edge G ρ u))) v
    have h4 := h.sum_path (fun u ↦ flowAt G ρ θ u / c (edge G ρ u)) v
    simp only [RWRETrees.RootedTree.root_ofGraph] at h3 h4
    rw [lyapunov, h3, h4, ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun u hu ↦
        (ENNReal.ofReal_div_of_pos (hc u (RWRETrees.RootedTree.mem_path _ |>.1 hu).1)).symm
    · intro u hu
      have hu0 : u ≠ ρ := (RWRETrees.RootedTree.mem_path _ |>.1 hu).1
      exact div_nonneg (hθ.nonneg u hu0) (hc u hu0).le
  simp only [h2]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨ENNReal.ofReal S, ENNReal.ofReal_lt_top, fun v ↦ ENNReal.ofReal_le_ofReal (hS ⟨v, rfl⟩)⟩
  · rintro ⟨C, hC, hb⟩
    refine ⟨C.toReal, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hC.ne).1 (hb v)

/-- **Lemma 3.1 for conductances in `(0, ∞)`.** If the random walk with the adapted conductances is transient, then
the cluster of the root is infinite with positive probability. -/
theorem lemma_3_1_of_isTransient {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- a quasi-independent percolation, where `O` is the random set of the open edges
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (O : Ω → Set (Sym2 V))
    (measurable : ∀ e ∈ G.edgeSet, MeasurableSet {ω | e ∈ O ω})
    (isQuasiIndependent : IsQuasiIndependent G ρ Q O)
    -- the adapted conductances
    (c : Sym2 V → ℝ) (c_pos : ∀ e ∈ G.edgeSet, 0 < c e)
    (c_def : ∀ v, v ≠ ρ → ENNReal.ofReal (c (edge G ρ v)) = adaptedConductance G ρ Q O v)
    -- the random walk with these conductances is transient
    (transient : IsTransient G (conductanceEnv G c)) :
    0 < Q {ω | (cluster G ρ (O ω)).Infinite} := by
  obtain ⟨θ, hθ, hθ1, C, hC, hb⟩ := (isTransient_conductanceEnv_iff G isTree ρ c c_pos).1 transient
  refine lemma_3_1 G isTree ρ Q O measurable isQuasiIndependent ⟨θ, hθ, hθ1, C, hC, fun v ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hb v)
  have h := represents_ofGraph G isTree ρ
  have h3 := h.sum_path
    (fun u ↦ ENNReal.ofReal (flowAt G ρ θ u) / adaptedConductance G ρ Q O u) v
  have h4 := h.sum_path
    (fun u ↦ ENNReal.ofReal (flowAt G ρ θ u) / ENNReal.ofReal (c (edge G ρ u))) v
  simp only [RWRETrees.RootedTree.root_ofGraph] at h3 h4
  rw [h3, h4]
  exact Finset.sum_congr rfl fun u hu ↦ by
    rw [c_def u (RWRETrees.RootedTree.mem_path _ |>.1 hu).1]

/-- **Proposition 3.2.** In part (b) there is an event `B` with positive probability on which the cluster `𝒦_ρ` is
infinite and has an infinite subtree `𝒯*` with `br(𝒯*) > b`. The tree `𝒯*` is given by its set `S` of vertices. -/
theorem proposition_3_2 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V)
    -- a percolation, where `O` is the random set of the open edges, and a number `p ∈ (0, 1]`
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q] (O : Ω → Set (Sym2 V))
    (measurable : ∀ e ∈ G.edgeSet, MeasurableSet {ω | e ∈ O ω}) (p : ℝ) (p_pos : 0 < p) (_p_le : p ≤ 1)
    -- the first condition
    (lower : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ e ∈ G.edgeSet, n₀ ≤ edgeDist G ρ e →
      Q.real {ω | e ∈ O ω} ≥ p - ε)
    -- the second condition
    (independent : ∀ u : ℕ → V, (∀ n, u n ≠ ρ) → (∀ i j, i ≠ j → parent G ρ (u i) ≠ parent G ρ (u j)) →
      iIndepSet (fun n ↦ {ω | edge G ρ (u n) ∈ O ω}) Q) :
    IsQuasiIndependent G ρ Q O ∧
    -- (a)
    ((∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ e ∈ G.edgeSet, n₀ ≤ edgeDist G ρ e → Q.real {ω | e ∈ O ω} ≤ p + ε) →
      ENNReal.ofReal p < (branchingNumber G ρ)⁻¹ → ∀ᵐ ω ∂Q, (cluster G ρ (O ω)).Finite) ∧
    -- (b)
    (ENNReal.ofReal p > (branchingNumber G ρ)⁻¹ → (∀ e ∈ G.edgeSet, 0 < Q.real {ω | e ∈ O ω}) →
      ∀ b : ℝ, 1 < b → ENNReal.ofReal b < ENNReal.ofReal p * branchingNumber G ρ →
        ∃ B : Set Ω, MeasurableSet B ∧ 0 < Q B ∧ ∀ ω ∈ B, (cluster G ρ (O ω)).Infinite ∧
          ∃ (S : Set V) (root_mem : ρ ∈ S), S ⊆ cluster G ρ (O ω) ∧ S.Infinite ∧
            (G.induce S).IsTree ∧ branchingNumber (G.induce S) ⟨ρ, root_mem⟩ > ENNReal.ofReal b) := by
  have h := represents_ofGraph G isTree ρ
  set T := RWRETrees.RootedTree.ofGraph G isTree ρ with hT
  have hbr : branchingNumber G ρ = T.br := h.branchingNumber_eq
  have hcl : ∀ ω, cluster G ρ (O ω) = T.cluster {v | v ≠ T.root ∧ edge G T.root v ∈ O ω} :=
    fun ω ↦ h.cluster_eq (O ω)
  have hO := h.measurableSet_open measurable
  have hedge : ∀ v, v ≠ T.root → edge G T.root v ∈ G.edgeSet := fun v hv ↦
    h.mem_edgeSet_iff.2 ⟨v, hv, rfl⟩
  have hopen : ∀ v, v ≠ T.root → RWRETrees.Percolation.openProb Q
      (fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}) v = Q.real {ω | edge G T.root v ∈ O ω} :=
    fun v hv ↦ Represents.openProb_eq hv
  have hlow : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e → p - ε ≤
      RWRETrees.Percolation.openProb Q (fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}) e := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := lower ε hε
    refine ⟨n₀, fun e he hle ↦ ?_⟩
    rw [hopen e he]
    exact hn₀ _ (hedge e he) (by rwa [show edgeDist G ρ (edge G T.root e) = T.level e from
      h.edgeDist_edge he])
  have hind : RWRETrees.Percolation.HasIndependentOpenings T Q
      fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω} := by
    intro u hu hu'
    have h1 := independent u hu fun i j hij h2 ↦ hu' i j hij (by
      have h3 := h.parent_eq (hu i)
      have h4 := h.parent_eq (hu j)
      rw [← h3, ← h4]
      exact h2)
    have h2 : (fun n ↦ {ω | u n ∈ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}}) =
        fun n ↦ {ω | edge G ρ (u n) ∈ O ω} := by
      funext n
      ext ω
      exact and_iff_right (hu n)
    rw [h2]
    exact h1
  rw [hbr]
  simp only [hcl]
  refine ⟨h.isQuasiIndependent_iff.2 (RWRETrees.Percolation.isQuasiIndependent p_pos hlow hind),
    fun hup hlt ↦ ?_, fun hgt hpos b hb1 hb ↦ ?_⟩
  · refine RWRETrees.Percolation.ae_finite_cluster p_pos (fun ε hε ↦ ?_) hind hlt
    obtain ⟨n₀, hn₀⟩ := hup ε hε
    refine ⟨n₀, fun e he hle ↦ ?_⟩
    rw [hopen e he]
    exact hn₀ _ (hedge e he) (by rwa [show edgeDist G ρ (edge G T.root e) = T.level e from
      h.edgeDist_edge he])
  · obtain ⟨B, hBm, hB, hB'⟩ := RWRETrees.Percolation.exists_event_subtree p_pos hlow hO hind
      (fun e he ↦ by rw [hopen e he]; exact hpos _ (hedge e he)) hb1 hb
    refine ⟨B, hBm, hB, fun ω hω ↦ ?_⟩
    obtain ⟨h2, S, hSsub, hS, hSinf, hSbr⟩ := hB' ω hω
    have h3 := h.represents_restrict hS
    refine ⟨h2, S, hS.root_mem, hSsub, hSinf, h3.isTree, ?_⟩
    have h4 : branchingNumber (G.induce S) ⟨ρ, hS.root_mem⟩ = (T.restrict S hS).br :=
      h3.branchingNumber_eq
    rw [h4]
    exact hSbr

/-! ### Section 4.1: functional large deviation bounds -/

/-- **Proposition 4.1.** The inequality holds for every function `γ` on `[0, 1]`. -/
theorem proposition_4_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    -- independent random variables `Y_1, Y_2, …`
    (Y : ℕ → Ω → ℝ) (measurable : ∀ j, Measurable (Y j)) (independent : iIndepFun Y P)
    -- integers `N ≥ 1` and `n ≥ 2`, and `λ > 0` with `E[e^{λ (S_{N n} - S_N)}] < ∞`
    (N n : ℕ) (_N_pos : 1 ≤ N) (n_ge : 2 ≤ n) (lam : ℝ) (lam_pos : 0 < lam)
    (finite : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (partialSum Y (N * n) ω - partialSum Y N ω))) ∂P < ∞)
    (γ : ℝ → ℝ) :
    P {ω | ⨆ t ∈ Set.Icc (0 : ℝ) 1, ((rescaledSum Y N n t ω - γ t : ℝ) : EReal) ≥ 0} ≤
      ⨆ t ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) ^ (-lam * γ t)) *
        ∫⁻ ω, ENNReal.ofReal
          (Real.exp (lam * (partialSum Y ⌊(N : ℝ) * (n : ℝ) ^ t⌋₊ ω - partialSum Y N ω))) ∂P := by
  have hS : ∀ k, Measurable (partialSum Y k) := fun k ↦
    Finset.measurable_fun_sum _ fun j _ ↦ measurable j
  have h1 := integrable_of_lintegral_lt_top (((hS _).sub (hS _)).const_mul lam).exp
    (fun ω ↦ (Real.exp_pos _).le) finite
  refine (RWRETrees.measure_sup_rescaled_le measurable independent n_ge lam_pos h1 γ).trans
    (iSup₂_mono fun t _ ↦ ?_)
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact ofReal_integral_le _ fun ω ↦ (Real.exp_pos _).le

/-- **Proposition 4.2.** The bound for `n` depends only on `C`, `η` and `ε`. -/
theorem proposition_4_2 (C η ε : ℝ) (η_pos : 0 < η) (ε_pos : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ 1,
      -- independent random variables `Y_1, Y_2, …`
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ),
      (∀ j, Measurable (Y j)) → iIndepFun Y P →
      -- numbers `λ_j` such that `ψ_j` is finite in a neighbourhood of `λ_j`
      ∀ lam : ℕ → ℝ, (∀ j ∈ Finset.Ioc N (N * n), ∀ᶠ x in 𝓝 (lam j), psi P Y j x < ⊤) →
      -- the first and the second derivatives of `ψ_j` at `λ_j`
      ∀ ψ' ψ'' : ℕ → ℝ, (∀ j, ψ' j = deriv (fun x ↦ (psi P Y j x).toReal) (lam j)) →
      (∀ j, ψ'' j = deriv (deriv fun x ↦ (psi P Y j x).toReal) (lam j)) →
      ∑ j ∈ Finset.Ioc N (N * n), (1 + lam j ^ 2) * ψ'' j / j ≤ C * Real.log n →
      ∀ γ : ℝ → ℝ, (∀ t, γ t = 1 / Real.log n * ∑ j ∈ Finset.Ioc N ⌊(N : ℝ) * (n : ℝ) ^ t⌋₊, ψ' j / j) →
      P {ω | ⨆ t ∈ Set.Icc (0 : ℝ) 1, ((|rescaledSum Y N n t ω - γ t| : ℝ) : EReal) < (η : EReal)} ≥
        ENNReal.ofReal ((n : ℝ) ^ (-ε) * Real.exp
          (-∑ j ∈ Finset.Ioc N (N * n), (lam j * ψ' j - (psi P Y j (lam j)).toReal) / j)) := by
  obtain ⟨n₀, hn₀⟩ := RWRETrees.le_measure_sup_rescaled C η_pos ε_pos
  refine ⟨n₀, fun n hn N hN Ω _ P _ Y hY hind lam hlam ψ' ψ'' hψ' hψ'' hC γ hγ ↦ ?_⟩
  have h1 : ∀ j, (fun x ↦ (psi P Y j x).toReal) = RWRETrees.psi P Y j := fun j ↦
    funext fun x ↦ toReal_psi hY j x
  simp only [h1] at hψ' hψ''
  simp only [hψ'] at hγ
  simp only [hψ''] at hC
  have h2 := hn₀ n hn N hN hY hind lam (fun j hj ↦ mem_interior_of_eventually hY
    (by rw [Finset.mem_Ioc] at hj; omega) (hlam j hj)) hC
  simp only [hψ', toReal_psi hY, hγ]
  refine le_trans h2 (le_of_eq ?_)
  simp only [one_div, inv_mul_eq_div]
  rfl

/-- **Theorem 4.3.** -/
theorem theorem_4_3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    -- independent random variables `Y_1, Y_2, …`
    (Y : ℕ → Ω → ℝ) (measurable : ∀ j, Measurable (Y j)) (independent : iIndepFun Y P)
    -- the condition (26)
    (condition_26 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, limsup (fun j ↦ (psi P Y j x).abs) atTop < ∞)
    -- a uniform random variable on `(0, 1)`, independent of `Y_1, Y_2, …`
    (U : Ω → ℝ) (U_measurable : Measurable U) (U_law : P.map U = volume.restrict (Set.Ioo 0 1))
    (U_independent : IndepFun U (fun ω j ↦ Y j ω) P) :
    -- the function `I` is finite and non-negative
    (∀ y, 0 ≤ rateFunction P Y y ∧ rateFunction P Y y < ⊤) ∧
    -- an absolutely continuous function `γ` on `[0, 1]` with `γ(0) = 0`
    ∀ γ : ℝ → ℝ, AbsolutelyContinuousOnInterval γ 0 1 → γ 0 = 0 →
      IntervalIntegrable (fun t ↦ (rateFunction P Y (deriv γ t)).toReal) volume 0 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N ≥ 1,
        P {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, rescaledSum Y N n t ω ≥ γ t + Real.log (U ω) / Real.log n} ≥
          ENNReal.ofReal
            ((n : ℝ) ^ (-(∫ t in (0 : ℝ)..1, (rateFunction P Y (deriv γ t)).toReal) - ε)) := by
  have h := boundedPsi measurable condition_26
  simp only [rateFunction_eq h, EReal.toReal_coe]
  refine ⟨fun y ↦ ⟨EReal.coe_nonneg.2 (h.rate_nonneg y), EReal.coe_lt_top _⟩, fun γ hγ hγ0 ↦
    ⟨h.intervalIntegrable_rate_deriv hγ, fun ε hε ↦ ?_⟩⟩
  exact h.path_laplace hγ measurable independent hγ0 U_measurable U_law U_independent hε

/-- **Proposition 4.4.** The constant `C_{λ,b}` depends only on `λ` and `b`. -/
theorem proposition_4_4 (lam b : ℝ) (lam_pos : 0 < lam) (lam_lt : lam < 1) (b_lt : b < lam) :
    ∃ C_lam_b : ℝ, 0 < C_lam_b ∧
      -- independent random variables `Y_1, Y_2, …`
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ),
      (∀ j, Measurable (Y j)) → iIndepFun Y P →
      ∀ (n : ℕ) (C : ℝ), 2 ≤ n → ∫⁻ ω, ENNReal.ofReal (Real.exp (Y 1 ω)) ∂P < ∞ →
      (∀ k, 1 ≤ k → k ≤ n → ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (partialSum Y k ω - Y 1 ω))) ∂P ≤
        ENNReal.ofReal (C * (k : ℝ) ^ b)) →
      -- `E[κ_n] ≤ C_{λ,b} C E[e^{Y_1}] n^(b - λ)`, where `κ_n = (∑_{k = 1}^{n - 1} e^{-S_k})⁻¹`
      ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (n - 1), Real.exp (-partialSum Y k ω))⁻¹ ∂P ≤
        ENNReal.ofReal (C_lam_b * C) * (∫⁻ ω, ENNReal.ofReal (Real.exp (Y 1 ω)) ∂P) *
          ENNReal.ofReal ((n : ℝ) ^ (b - lam)) := by
  obtain ⟨C', hC', h⟩ := RWRETrees.lintegral_kappa_le lam_pos lam_lt b_lt
  refine ⟨C', hC', fun P _ Y hY hind n C hn _ hC ↦ ?_⟩
  exact h hY hind hn fun k hk ↦ hC k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2

/-! ### Sections 4.2 and 4.4: the tree `𝒯^{n₀}` -/

/-- **Lemma 4.5.** We have `br(𝒯^{n₀}) = n₀^{br_r(𝒯)}`, where the right-hand side is written as
`exp(br_r(𝒯) log n₀)` with values in `[0, ∞]`. The graph `𝒯^{n₀}` is a tree. -/
theorem lemma_4_5 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V) (n₀ : ℕ) (n₀_ge : 2 ≤ n₀) :
    (powerGraph G ρ n₀).IsTree ∧ branchingNumber (powerGraph G ρ n₀) ⟨ρ, Or.inl rfl⟩ =
      EReal.exp ((branchingRuinNumber G ρ : EReal) * (Real.log n₀ : EReal)) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := represents_power isTree ρ n₀_ge
  have h2 : branchingNumber (powerGraph G ρ n₀) ⟨ρ, Or.inl rfl⟩ = _ := h1.branchingNumber_eq
  have h3 : branchingRuinNumber G ρ = _ := h.branchingRuinNumber_eq
  refine ⟨h1.isTree, ?_⟩
  rw [h2, h3]
  exact RWRETrees.RootedTree.br_power n₀_ge

/-- **Lemma 4.6.** In Section 4.4 it is assumed that `br_r(𝒯) > q̲` and that `φ̄(x) < ∞` for
`x ∈ [0, 1)`. -/
theorem lemma_4_6 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (env : Ω → V → V → ℝ) (isRandomEnvironment : IsRandomEnvironment G P env)
    (lowerQ_lt : (branchingRuinNumber G ρ : EReal) > lowerQ G ρ P env)
    (upperPhi_lt : ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi G ρ P env x < ⊤)
    -- uniform random variables `U_u` on `(0, 1)`, independent of the environment
    (U : V → Ω → ℝ) (U_measurable : ∀ u, Measurable (U u))
    (U_law : ∀ u, P.map (U u) = volume.restrict (Set.Ioo 0 1))
    (U_independent : ∀ u, IndepFun (U u) (fun x (p : {p : V × V // G.Adj p.1 p.2}) ↦ env x p.1.1 p.1.2) P) :
    -- for every `ε > 0` and all sufficiently large `n₀`
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n₀ : ℕ in atTop,
      -- for every edge `σ = {u, v}` of `𝒯^{n₀}` with `n₀ ≤ |u| < |v|`
      ∀ u v : PowerVertex G ρ n₀, (powerGraph G ρ n₀).Adj u v → n₀ ≤ G.dist ρ (u : V) →
        G.dist ρ (u : V) < G.dist ρ (v : V) →
        P {x | ∀ w : V, IsAncestor G ρ w v → ¬IsAncestor G ρ w u →
          Real.log (conductance G ρ (env x) w / conductance G ρ (env x) u) ≥
            ∑ j ∈ Finset.Ioc (G.dist ρ (u : V)) (G.dist ρ w), (1 / j : ℝ) + Real.log (U u x)} ≥
        ENNReal.ofReal ((n₀ : ℝ) ^ (-(lowerQ G ρ P env).toReal - ε)) := by
  intro ε hε
  have h := represents_ofGraph G isTree ρ
  have hE := h.isRandomEnv isRandomEnvironment
  have h1 := h.lowerQ_eq isRandomEnvironment
  have h2 := h.upperPhi_eq isRandomEnvironment
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2
  simp only [h2] at upperPhi_lt
  have h3 : RWRETrees.lowerQ P (h.toEnvs isRandomEnvironment) ≤ ((lowerQ G ρ P env).toReal : ℝ) := by
    rw [h1]
    exact EReal.le_coe_toReal (by rw [← h1]; exact (lowerQ_lt.trans_le le_top).ne)
  -- the environment of the library is a function of the transition probabilities between neighbours
  have hU : ∀ u, IndepFun (U u) (fun x v ↦ (h.toEnvs isRandomEnvironment x).prob v) P := by
    classical
    intro u
    have h4 : Measurable fun (y : {p : V × V // G.Adj p.1 p.2} → ℝ) (v w : V) ↦
        if hvw : G.Adj v w then y ⟨(v, w), hvw⟩ else 0 := by
      refine measurable_pi_iff.2 fun v ↦ measurable_pi_iff.2 fun w ↦ ?_
      by_cases hvw : G.Adj v w
      · simp only [dif_pos hvw]
        exact measurable_pi_apply _
      · simp only [dif_neg hvw]
        exact measurable_const
    refine ((U_independent u).comp measurable_id h4).congr Filter.EventuallyEq.rfl
      (Eventually.of_forall fun x ↦ ?_)
    funext v w
    by_cases hvw : G.Adj v w
    · have hw : w ∈ (RWRETrees.RootedTree.ofGraph G isTree ρ).nbrs v := (h w v).1 hvw.symm
      simp only [Function.comp_apply, dif_pos hvw]
      exact (h.toEnv_prob (isRandomEnvironment.isEnvironment x) hw).symm
    · have hw : w ∉ (RWRETrees.RootedTree.ofGraph G isTree ρ).nbrs v := fun h5 ↦ hvw ((h w v).2 h5).symm
      simp only [Function.comp_apply, dif_neg hvw]
      exact (RWRETrees.Env.eq_zero _ v w hw).symm
  filter_upwards [hE.block_lower h3 upperPhi_lt U_measurable U_law hU hε, eventually_ge_atTop 2]
    with n₀ hn₀ hn₀2 u v huv hu hlt
  -- the edges of `𝒯^{n₀}`
  have huv' : IsAncestor G ρ u v ∧ G.dist ρ (v : V) = n₀ * G.dist ρ (u : V) := by
    rw [powerGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨_, (⟨h5, _⟩ | h5) | (⟨h5, _⟩ | h5)⟩
    · rw [h5, SimpleGraph.dist_self] at hu
      omega
    · exact h5.2.2
    · rw [h5, SimpleGraph.dist_self] at hlt
      omega
    · have h6 := h5.2.2.2
      nlinarith
  refine (hn₀ u v (h.isAncestor_iff.1 huv'.1) hu (huv'.2.trans (mul_comm _ _))).trans (measure_mono ?_)
  intro x hx w hw hwu
  have hw0 : w ≠ ρ := by
    rintro rfl
    exact hwu (h.isAncestor_iff.2 (RWRETrees.RootedTree.root_isAnc _ _))
  have h5 := hx w (RWRETrees.RootedTree.mem_path _ |>.2 ⟨hw0, h.isAncestor_iff.1 hw⟩) fun h6 ↦
    hwu (h.isAncestor_iff.2 (RWRETrees.RootedTree.mem_path _ |>.1 h6).2)
  have h6 := h.conductance_eq (isRandomEnvironment.isEnvironment x)
  simp only [RWRETrees.RootedTree.root_ofGraph] at h6
  rw [h6, h6]
  exact h5

/-! ### Section 5 -/

/-- **Proposition 5.1.** -/
theorem proposition_5_1 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V) (growth_finite : growthExponent G ρ < ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    -- Assumption 1.3(a)-(c)
    (α : ℝ) (assumption_a : MeanCondition G ρ P env α) (assumption_b : MomentCondition G ρ P env)
    (assumption_c : VarianceCondition G ρ P env) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ v, n ≤ G.dist ρ v →
      (G.dist ρ v : ℝ) ^ (-α - ε) ≤ conductance G ρ (env ω) v ∧
        conductance G ρ (env ω) v ≤ (G.dist ρ v : ℝ) ^ (-α + ε) := by
  intro ε hε
  have h := represents_ofGraph G isTree ρ
  have h1 := h.growthExponent_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  rw [h1] at growth_finite
  filter_upwards [(h.asymptoticDrift isRandomEnvironment assumption_a assumption_b
    assumption_c).ae_cond_bounds (h.isRandomEnv isRandomEnvironment) growth_finite hε] with ω hω
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, fun v hv ↦ ?_⟩
  have h2 := h.conductance_eq (isRandomEnvironment.isEnvironment ω) v
  simp only [RWRETrees.RootedTree.root_ofGraph] at h2
  rw [h2]
  exact hn v hv

/-- **Lemma 5.2.** -/
theorem lemma_5_2 {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the assumptions of Theorem 1.4(b)
    (growth_finite : growthExponent G ρ < ⊤) (condition_6 : GrowthCondition G ρ)
    (condition_7 : DepthCondition G ρ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env)
    (α : ℝ) (assumption_a : MeanCondition G ρ P env α) (assumption_b : MomentCondition G ρ P env)
    (assumption_c : VarianceCondition G ρ P env) (assumption_d : CoreVarianceCondition G ρ P env)
    -- `α < br_r(𝒯) - 1`
    (α_lt : (α : EReal) < (branchingRuinNumber G ρ : EReal) - 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist ρ v = n},
      |Real.log (hitProb G (env ω) {ρ} v) / Real.log n - (α - (branchingRuinNumber G ρ).toReal + 1)|)
        atTop (𝓝 0) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  have h2 := h.growthExponent_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2
  rw [h2] at growth_finite
  rw [h1] at α_lt ⊢
  rw [← RWRETrees.RootedTree.coe_brr_toReal _ growth_finite] at α_lt
  filter_upwards [(h.asymptoticDrift isRandomEnvironment assumption_a assumption_b
    assumption_c).ae_tendsto_hitRoot (h.isRandomEnv isRandomEnvironment) growth_finite
      (h.hasSmallCoreVariance isRandomEnvironment assumption_d) (h.hasRegularCore condition_6 condition_7)
        (by exact_mod_cast α_lt)] with ω hω
  refine hω.congr fun n ↦ (Equiv.iSup_congr (Equiv.subtypeEquivRight fun v ↦ ?_) fun v ↦ ?_).symm
  · rw [RWRETrees.RootedTree.mem_levelSet]
    rfl
  · have h3 := h.hitProb_eq (isRandomEnvironment.isEnvironment ω) {ρ} v
    rw [h3]
    rfl

/-! ### Section 6: the edge-reinforced random walk -/

open scoped Classical in
/-- The parameters (59) of the Dirichlet distribution of `(ω_{x,y})_{y ∈ 𝒩_x}`: `(1 + δ(x)) / (2 δ(x))` for
`y = x⁻¹`, and `1 / (2 δ(x))` for the children of `x`. All parameters at the root are `1 / (2 δ(ρ))`. -/
theorem errwParam_eq {V : Type*} {G : SimpleGraph V} {T : RWRETrees.RootedTree V} (h : Represents T G)
    (δ : V → ℝ) {x y : V} (hy : y ∈ T.nbrs x) :
    (if x ≠ T.root ∧ y = parent G T.root x then (1 + δ x) / (2 * δ x) else 1 / (2 * δ x)) =
      RWRETrees.errwParam T δ x y := by
  rw [RWRETrees.errwParam]
  by_cases hx : x = T.root
  · have h1 : y ≠ T.parent x := by
      rw [hx, T.parent_root]
      rw [hx, T.nbrs_root] at hy
      exact RWRETrees.RootedTree.ne_root_of_mem_children hy
    rw [if_neg (fun h2 ↦ h2.1 hx), if_neg h1]
  · rw [h.parent_eq hx]
    simp only [hx, ne_eq, not_false_eq_true, true_and]

open scoped Classical in
/-- **Lemma 6.1.** Let `env` be a random environment such that `(ω_{x,y})_{y ∈ 𝒩_x}` has the Dirichlet
distribution with the parameters (59) for each vertex `x`. Then the law of the edge-reinforced random walk is
the annealed law `P_ρ(B) = ∫ P_{ω,ρ}(B) dP(ω)` of the random walk in this environment. -/
theorem lemma_6_1 {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    -- the edge-reinforced random walk with the parameters `δ(v) > 0`
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (δ : V → ℝ)
    (δ_pos : ∀ v, 0 < δ v) (Y : ℕ → Ω → V) (isEdgeReinforcedWalk : IsEdgeReinforcedWalk G ρ P δ Y)
    -- the Dirichlet random environment
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (env : Ω' → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P' env)
    (env_law : ∀ x, P'.map (fun ω (y : G.neighborFinset x) ↦ env ω x y) =
      dirichletLaw fun y : G.neighborFinset x ↦
        if x ≠ ρ ∧ (y : V) = parent G ρ x then (1 + δ x) / (2 * δ x) else 1 / (2 * δ x))
    (B : Set (ℕ → V)) (measurableSet : MeasurableSet B) :
    P {ω | (fun n ↦ Y n ω) ∈ B} = ∫⁻ ω, quenchedLaw G (env ω) ρ B ∂P' := by
  have h := represents_ofGraph G isTree ρ
  set T := RWRETrees.RootedTree.ofGraph G isTree ρ with hT
  have hE := h.isRandomEnv isRandomEnvironment
  have hD : RWRETrees.IsDirichletEnv P' (h.toEnvs isRandomEnvironment) (RWRETrees.errwParam T δ) := by
    refine ⟨hE, fun v ↦ ?_⟩
    have h1 : ∀ s : Finset V, s = G.neighborFinset v →
        P'.map (fun ω (y : s) ↦ env ω v y) = dirichletLaw fun y : s ↦
          if v ≠ ρ ∧ (y : V) = parent G ρ v then (1 + δ v) / (2 * δ v) else 1 / (2 * δ v) := by
      rintro _ rfl
      exact env_law v
    have h2 := h1 (T.nbrs v) (h.neighborFinset v).symm
    have h3 : (fun ω (y : T.nbrs v) ↦ env ω v y) =
        fun ω (y : T.nbrs v) ↦ (h.toEnvs isRandomEnvironment ω).prob v y := by
      funext ω y
      exact (h.toEnv_prob (isRandomEnvironment.isEnvironment ω) y.2).symm
    have h4 : (fun y : T.nbrs v ↦ if v ≠ ρ ∧ (y : V) = parent G ρ v then (1 + δ v) / (2 * δ v)
        else 1 / (2 * δ v)) = fun y : T.nbrs v ↦ RWRETrees.errwParam T δ v y :=
      funext fun y ↦ errwParam_eq h δ y.2
    rw [h3, h4, dirichletLaw_eq] at h2
    exact h2
  have h5 := (h.isERRW isEdgeReinforcedWalk).map_eq_annealedLaw δ_pos hD
  have hY : Measurable fun ω n ↦ Y n ω := measurable_pi_iff.2 isEdgeReinforcedWalk.measurable
  have h6 := congrArg (fun μ : Measure (ℕ → V) ↦ μ B) h5
  beta_reduce at h6
  rw [Measure.map_apply hY measurableSet, RWRETrees.annealedLaw_apply hE.measurable _ measurableSet] at h6
  refine h6.trans (lintegral_congr fun ω ↦ ?_)
  rw [h.quenchedLaw_eq (isRandomEnvironment.isEnvironment ω)]
  rfl

/-! ### Section 7: the vertex-reinforced jump process -/

/-- **Lemma 7.1.** The process makes only finitely many jumps in each finite time interval: the jump times
`τ_n` tend to infinity. -/
theorem lemma_7_1 {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    (branchingNumber_finite : branchingNumber G ρ < ∞)
    -- the vertex-reinforced jump process with the initial values `ℓ_v > 0`
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ℓ : V → ℝ)
    (ℓ_pos : ∀ v, 0 < ℓ v) (Z : ℝ → Ω → V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ)
    (isVertexReinforcedJumpProcess : IsVertexReinforcedJumpProcess G ρ P ℓ Z X S)
    -- `max_{|v| = n} ℓ_v / n → 0`
    (limit : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ⨆ v : {v // G.dist ρ v = n}, ℓ v) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ jumpTime (fun k ↦ S k ω) n) atTop atTop := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingNumber_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  rw [h1] at branchingNumber_finite
  refine (h.isVRJP isVertexReinforcedJumpProcess).nonexplosive ℓ_pos branchingNumber_finite
    fun ε hε ↦ ?_
  filter_upwards [limit.eventually_lt_const hε, eventually_gt_atTop 0] with n hn hn0 v hv
  have hfin : Finite {v // G.dist ρ v = n} := h.finite_level n
  have h2 := le_ciSup (f := fun v : {v // G.dist ρ v = n} ↦ ℓ v) (Set.finite_range _).bddAbove ⟨v, hv⟩
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [one_div, inv_mul_lt_iff₀ hn0'] at hn
  rw [mul_comm]
  exact h2.trans hn.le

/-- **The two formulas for `D(t)`** in Section 7: almost surely
`∑_v (L(v, t)² - ℓ_v²) = 2 ∫_0^t L(Z_s, s) ds` for all times `t` before the explosion. -/
theorem clock_eq_integral {V : Type*} [MeasurableSpace V] (G : SimpleGraph V) [G.LocallyFinite] (ρ : V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ℓ : V → ℝ) (Z : ℝ → Ω → V) (X : ℕ → Ω → V)
    (S : ℕ → Ω → ℝ) (isVertexReinforcedJumpProcess : IsVertexReinforcedJumpProcess G ρ P ℓ Z X S) :
    ∀ᵐ ω ∂P, ∀ t, BeforeExplosion (fun k ↦ S k ω) t →
      clock ℓ (fun s ↦ Z s ω) t = 2 * ∫ s in (0 : ℝ)..t, localTime ℓ (fun s ↦ Z s ω) (Z s ω) s := by
  filter_upwards [isVertexReinforcedJumpProcess.time_pos, isVertexReinforcedJumpProcess.path]
    with ω h1 h2 t ht
  exact clock_eq_integral_of_path h1 h2 ht

/-- **Lemma 7.2.** Let `Z̃_t = Z_{D⁻¹(t)}` be the time-changed process, that is, `Z̃_t = Z_r` for the time `r`
with `D(r) = t`. The processes `Z̃` and `Υ` have the same finite-dimensional distributions. For times after
the explosion the processes have no value. -/
theorem lemma_7_2 {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V) (ℓ : V → ℝ) (ℓ_pos : ∀ v, 0 < ℓ v)
    -- the vertex-reinforced jump process
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ → Ω → V)
    (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ)
    (isVertexReinforcedJumpProcess : IsVertexReinforcedJumpProcess G ρ P ℓ Z X S)
    -- the mixture `Υ` of Markov jump processes
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Λ : V → Ω' → ℝ)
    (Υ : ℝ → Ω' → V) (X' : ℕ → Ω' → V) (S' : ℕ → Ω' → ℝ) (isMixture : IsMixture G ρ P' ℓ Λ Υ X' S') :
    ∀ {ι : Type*} [Finite ι] (t : ι → ℝ) (v : ι → V),
      P {ω | ∀ i, ∃ r, BeforeExplosion (fun k ↦ S k ω) r ∧ clock ℓ (fun s ↦ Z s ω) r = t i ∧
        Z r ω = v i} =
      P' {ω | ∀ i, BeforeExplosion (fun k ↦ S' k ω) (t i) ∧ Υ (t i) ω = v i} := fun t v ↦
  (represents_ofGraph G isTree ρ).finiteDim_eq ℓ_pos isVertexReinforcedJumpProcess isMixture t v

/-! ### Appendix A: Dirichlet series -/

/-- **Lemma A.1.** -/
theorem lemma_A_1 (a : ℕ → ℂ)
    -- `L` is the sum of the series `∑ a_k` if it converges, and `0` otherwise
    (L : ℂ) (L_def : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop (𝓝 L) ∨
      ((¬∃ l, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) atTop (𝓝 l)) ∧ L = 0))
    -- `σ = limsup_n log |∑_{k = 1}^n a_k - L| / log n`
    (σ : EReal) (σ_def : σ = limsup (fun n : ℕ ↦
      ENNReal.log (ENNReal.ofReal ‖∑ k ∈ Finset.Icc 1 n, a k - L‖) / (Real.log n : EReal)) atTop)
    (s : ℂ) :
    ((s.re : EReal) > σ →
      ∃ l, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ s) atTop (𝓝 l)) ∧
    ((s.re : EReal) < σ →
      ¬∃ l, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ s) atTop (𝓝 l)) := by
  classical
  have h1 : L = RWRETrees.seriesLimit a := by
    rw [RWRETrees.seriesLimit]
    rcases L_def with h2 | ⟨h2, rfl⟩
    · have h3 : ∃ l, Tendsto (RWRETrees.partialSum a) atTop (𝓝 l) := ⟨L, h2⟩
      rw [if_pos h3]
      exact h2.limUnder_eq.symm
    · have h3 : ¬∃ l, Tendsto (RWRETrees.partialSum a) atTop (𝓝 l) := h2
      rw [if_neg h3]
  have h2 : σ = RWRETrees.abscissa a := by
    rw [σ_def, h1, RWRETrees.abscissa]
    simp only [ofReal_norm]
    rfl
  rw [h2]
  exact ⟨RWRETrees.dirichletConverges_of_abscissa_lt, RWRETrees.not_dirichletConverges_of_lt_abscissa⟩

/-! ### Appendix B: the growth of the tree -/

/-- **Proposition B.1.** Here `D` is a metric space whose points are the infinite self-avoiding paths from the
root, with the metric `d` of Section 2.2. -/
theorem proposition_B_1 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V)
    -- there are no leaves, except possibly the root
    (no_leaves : ∀ v, v ≠ ρ → G.degree v ≠ 1)
    (D : Type*) [MetricSpace D] (e : D ≃ {ξ : ℕ → V // IsRay G ρ ξ})
    (dist_def : ∀ x y, IsBoundaryDist (e x).1 (e y).1 (dist x y)) :
    upperMinkowskiDimension D = growthExponent G ρ := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.growthExponent_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1
  rw [h1, ← RWRETrees.RootedTree.upperMinkowskiDim_eq_grp (h.children_nonempty no_leaves),
    upperMinkowskiDimension, RWRETrees.upperMinkowskiDim]
  refine limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [coveringNumber_eq (h.isometryEquiv e dist_def) (le_of_lt hε)]

/-- **Lemma B.2.** -/
theorem lemma_B_2 {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    (ρ : V) :
    (branchingRuinNumber G ρ : EReal) ≤
      liminf (fun n : ℕ ↦ ((Real.log (levelCard G ρ n) / Real.log n : ℝ) : EReal)) atTop ∧
    liminf (fun n : ℕ ↦ ((Real.log (levelCard G ρ n) / Real.log n : ℝ) : EReal)) atTop ≤
      growthExponent G ρ ∧
    growthExponent G ρ ≤
      limsup (fun n : ℕ ↦ ((Real.log (levelCard G ρ n) / Real.log n : ℝ) : EReal)) atTop := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.branchingRuinNumber_eq
  have h2 := h.growthExponent_eq
  have h3 := h.levelCard_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2 h3
  simp only [h1, h2, h3]
  exact ⟨RWRETrees.RootedTree.brr_le_liminf _, RWRETrees.RootedTree.liminf_le_grp _,
    RWRETrees.RootedTree.grp_le_limsup _⟩

/-- **The second formula in (3)**: `gr_p(𝒯) = limsup_n log (∑_{k = 1}^n M_k) / log n - 1`. -/
theorem growthExponent_eq_sub_one {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V) : growthExponent G ρ = limsup (fun n : ℕ ↦
      ((Real.log (∑ k ∈ Finset.Icc 1 n, (levelCard G ρ k : ℝ)) / Real.log n : ℝ) : EReal)) atTop - 1 := by
  have h := represents_ofGraph G isTree ρ
  have h2 := h.growthExponent_eq
  have h3 := h.levelCard_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h2 h3
  simp only [h2, h3]
  rw [← EReal.coe_one, ← EReal.add_sub_cancel_right (a := RWRETrees.RootedTree.grp _) (b := 1),
    EReal.coe_one, RWRETrees.RootedTree.grp_add_one_eq]

/-! ### Appendix C -/

/-- **Lemma C.1.** -/
theorem lemma_C_1 (s : ℝ) (hs : 1 < s) :
    Asymptotics.IsEquivalent atTop (fun x : ℝ ↦ ∑' n : ℕ, (x + (n + 1 : ℕ)) ^ (-s))
      fun x : ℝ ↦ (s - 1)⁻¹ * x ^ (-s + 1) :=
  RWRETrees.isEquivalent_tsum_add_rpow_neg hs

/-! ### Assertions in the text -/

/-- **The independence after (4)**: for each infinite self-avoiding path `ξ` from the root, the random variables
`A_e` for the edges `e` of this path are independent. The edge `{ξ_n, ξ_{n+1}}` is described by its endpoint
`ξ_{n+1}`. -/
theorem independent_on_ray {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ρ : V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env) (ξ : ℕ → V) (isRay : IsRay G ρ ξ) :
    iIndepFun (fun (n : ℕ) ω ↦ ratio G ρ (env ω) (ξ (n + 1))) P := by
  have h := represents_ofGraph G isTree ρ
  obtain ⟨η, rfl⟩ := h.isRay_iff.1 isRay
  refine (h.isRandomEnv isRandomEnvironment).iIndepFun_ratio (J := Set.univ) (e := fun n ↦ η (n + 1))
    (φ := fun _ y ↦ y) ?_ (fun _ ↦ measurable_id) (fun n _ ↦ ?_) (c := fun _ ↦ 0)
    fun n hn ↦ absurd (Set.mem_univ n) hn
  · intro i _ j _ hij
    simp only [RWRETrees.RootedTree.Ray.parent_succ] at hij
    exact isRay.injective hij
  · funext ω
    exact h.ratio_eq (isRandomEnvironment.isEnvironment ω) (η.succ_ne_root n)

/-- **The annealed law** (Section 1.1): `𝖯_{v₀}(B) = ∫ P_{ω,v₀}(B) dP(ω)` defines a probability measure on the space of the
nearest-neighbour trajectories. -/
theorem exists_annealedLaw {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (env : Ω → V → V → ℝ)
    (isRandomEnvironment : IsRandomEnvironment G P env) (v₀ : V) :
    ∃ μ : Measure (ℕ → V), IsProbabilityMeasure μ ∧
      (∀ B, MeasurableSet B → μ B = ∫⁻ ω, quenchedLaw G (env ω) v₀ B ∂P) ∧
      ∀ᵐ x ∂μ, x 0 = v₀ ∧ ∀ n, G.Adj (x n) (x (n + 1)) := by
  have h := represents_ofGraph G isTree v₀
  have hE := h.isRandomEnv isRandomEnvironment
  have h1 : ∀ᵐ x ∂(RWRETrees.annealedLaw P (h.toEnvs isRandomEnvironment) v₀),
      x 0 = v₀ ∧ ∀ n, G.Adj (x n) (x (n + 1)) := by
    have := (RWRETrees.RootedTree.ofGraph G isTree v₀).countable
    refine RWRETrees.ae_annealedLaw hE.measurable ?_ (ae_of_all _ fun ω ↦ ?_)
    · have h2 : MeasurableSet {x : ℕ → V | x 0 = v₀} :=
        measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
      have h3 : MeasurableSet {x : ℕ → V | ∀ n, G.Adj (x n) (x (n + 1))} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun n ↦ ?_
        have h4 : Measurable fun x : ℕ → V ↦ (x n, x (n + 1)) :=
          (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
        exact h4 (MeasurableSet.of_discrete (s := {p : V × V | G.Adj p.1 p.2}))
      exact h2.inter h3
    · filter_upwards [(h.toEnvs isRandomEnvironment ω).law_ae_zero v₀,
        (h.toEnvs isRandomEnvironment ω).law_ae_mem_nbrs v₀] with x h2 h3
      exact ⟨h2, fun n ↦ ((h (x (n + 1)) (x n)).2 (h3 n)).symm⟩
  refine ⟨_, RWRETrees.isProbabilityMeasure_annealedLaw hE.measurable v₀, fun B hB ↦ ?_, h1⟩
  rw [RWRETrees.annealedLaw_apply hE.measurable _ hB]
  refine lintegral_congr fun ω ↦ ?_
  rw [h.quenchedLaw_eq (isRandomEnvironment.isEnvironment ω)]
  rfl

/-- **The remark after Corollary 1.2**: if (5) holds and `φ(x) < ∞`, then `log E[A_e^x] → 0` as `|e| → ∞`. Here
`log E[A_e^x]` is the cumulant generating function of `log A_e`. -/
theorem log_moment_tendsto_zero {V : Type*} (G : SimpleGraph V) (ρ : V)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (env : Ω → V → V → ℝ)
    (φ : ℝ → EReal) (φ_proper : ∀ x, φ x ≠ ⊥)
    (condition_5 : ∀ x, φ x < ⊤ → lowerPhi G ρ P env x = φ x ∧ upperPhi G ρ P env x = φ x)
    (x : ℝ) (hx : φ x < ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ v, n₀ ≤ G.dist ρ v →
      ((-ε : ℝ) : EReal) ≤ ENNReal.log (∫⁻ ω, ENNReal.ofReal (ratio G ρ (env ω) v ^ x) ∂P) ∧
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (ratio G ρ (env ω) v ^ x) ∂P) ≤ (ε : EReal) := by
  obtain ⟨h1, h2⟩ := condition_5 x hx
  obtain ⟨M, hM, -⟩ := EReal.lt_iff_exists_real_btwn.1 hx
  obtain ⟨m, -, hm⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (φ_proper x))
  rw [← h2] at hM
  rw [← h1] at hm
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    ((eventually_lt_of_limsup_lt hM).and (eventually_lt_of_lt_liminf hm))
  obtain ⟨K, hK⟩ := exists_nat_gt ((|m| + |M|) / ε)
  refine ⟨max n₁ K, fun v hv ↦ ?_⟩
  obtain ⟨h3, h4⟩ := hn₁ _ (le_of_max_le_left hv)
  set d := G.dist ρ v with hd
  set L := ENNReal.log (∫⁻ ω, ENNReal.ofReal (ratio G ρ (env ω) v ^ x) ∂P) with hL
  -- `m < d L < M`, where `d = |v|`
  have h5 : (d : EReal) * L < M := lt_of_le_of_lt
    (le_iSup₂_of_le (f := fun (u : V) (_ : G.dist ρ u = d) ↦ logMoment G ρ P env x u) v hd.symm le_rfl) h3
  have h6 : (m : EReal) < (d : EReal) * L := lt_of_lt_of_le h4
    (iInf₂_le_of_le (f := fun (u : V) (_ : G.dist ρ u = d) ↦ logMoment G ρ P env x u) v hd.symm le_rfl)
  have h7 : |m| + |M| ≤ d * ε := by
    have h8 : (K : ℝ) ≤ d := by exact_mod_cast le_of_max_le_right hv
    rw [div_lt_iff₀ hε] at hK
    exact hK.le.trans (mul_le_mul_of_nonneg_right h8 hε.le)
  have h8 : (0 : EReal) ≤ (d : EReal) := by exact_mod_cast Nat.zero_le d
  constructor
  · by_contra h9
    refine absurd h6 (not_lt.2 ((mul_le_mul_of_nonneg_left (not_le.1 h9).le h8).trans ?_))
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have := neg_abs_le m
    have := abs_nonneg M
    linarith
  · by_contra h9
    refine absurd h5 (not_lt.2 (le_trans ?_ (mul_le_mul_of_nonneg_left (not_le.1 h9).le h8)))
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have := le_abs_self M
    have := abs_nonneg m
    linarith

/-- **The abscissa of convergence** (Section 1.1): the Dirichlet series `ℳ(s) = ∑ M_n / n^s` converges for
`Re s > gr_p(𝒯) + 1`, and it diverges for `Re s < gr_p(𝒯) + 1`. -/
theorem abscissa_of_convergence {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V) (s : ℂ) :
    ((s.re : EReal) > growthExponent G ρ + 1 → ∃ l, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (levelCard G ρ n : ℂ) / (n : ℂ) ^ s) atTop (𝓝 l)) ∧
    ((s.re : EReal) < growthExponent G ρ + 1 → ¬∃ l, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (levelCard G ρ n : ℂ) / (n : ℂ) ^ s) atTop (𝓝 l)) := by
  have h := represents_ofGraph G isTree ρ
  have h1 := h.growthExponent_eq
  have h2 := h.levelCard_eq
  simp only [RWRETrees.RootedTree.root_ofGraph] at h1 h2
  simp only [h1, h2, ← RWRETrees.RootedTree.abscissa_levelCard]
  exact ⟨RWRETrees.dirichletConverges_of_abscissa_lt, RWRETrees.not_dirichletConverges_of_lt_abscissa⟩

/-- **The function `h_ω^W` is harmonic** on `V ∖ W` (Section 2.3). -/
theorem hitProb_eq_sum {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : SimpleGraph V) [G.LocallyFinite] (isTree : G.IsTree) (ω : V → V → ℝ)
    (isEnvironment : IsEnvironment G ω) (W : Set V) (v : V) (hv : v ∉ W) :
    hitProb G ω W v = ∑ u ∈ G.neighborFinset v, ω v u * hitProb G ω W u := by
  obtain ⟨ρ⟩ : Nonempty V := inferInstance
  have h := represents_ofGraph G isTree ρ
  simp only [h.hitProb_eq isEnvironment]
  rw [RWRETrees.Env.hit_eq_sum _ hv (Set.notMem_empty v), h.neighborFinset]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [h.toEnv_prob isEnvironment hu]

/-- **The two inequalities in Definition 2 are equivalent.** -/
theorem isQuasiIndependent_iff_cond {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite]
    (isTree : G.IsTree) (ρ : V) {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (O : Ω → Set (Sym2 V)) (measurable : ∀ e ∈ G.edgeSet, MeasurableSet {ω | e ∈ O ω}) :
    IsQuasiIndependent G ρ Q O ↔ ∃ K : ℝ, 0 < K ∧ ∀ x y z, x ≠ ρ → y ≠ ρ → IsMeet G ρ z x y →
      (ProbabilityTheory.cond Q {ω | z ∈ cluster G ρ (O ω)}).real
          {ω | x ∈ cluster G ρ (O ω) ∧ y ∈ cluster G ρ (O ω)} ≤
        K * (ProbabilityTheory.cond Q {ω | z ∈ cluster G ρ (O ω)}).real {ω | x ∈ cluster G ρ (O ω)} *
          (ProbabilityTheory.cond Q {ω | z ∈ cluster G ρ (O ω)}).real {ω | y ∈ cluster G ρ (O ω)} := by
  have h := represents_ofGraph G isTree ρ
  have h1 : ∀ x, {ω | x ∈ cluster G ρ (O ω)} = _ := fun x ↦ h.setOf_mem_cluster_eq (O := O) x
  have hmeas : ∀ x, MeasurableSet {ω | x ∈ cluster G ρ (O ω)} := fun x ↦ by
    rw [h1]
    exact RWRETrees.Percolation.measurableSet_conn (h.measurableSet_open measurable) x
  -- if the vertex `z` lies on the path to `x`, and `x` is in the cluster, then `z` is in the cluster
  have hsub : ∀ {z x}, IsAncestor G ρ z x →
      {ω | x ∈ cluster G ρ (O ω)} ⊆ {ω | z ∈ cluster G ρ (O ω)} := fun {z x} hz ↦ by
    rw [h1, h1]
    exact RWRETrees.Percolation.conn_anti (h.isAncestor_iff.1 hz)
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
    forall_congr' fun z ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hz ↦ ?_
  have h2 : ∀ B : Set Ω, B ⊆ {ω | z ∈ cluster G ρ (O ω)} →
      (ProbabilityTheory.cond Q {ω | z ∈ cluster G ρ (O ω)}).real B =
        (Q.real {ω | z ∈ cluster G ρ (O ω)})⁻¹ * Q.real B := fun B hB ↦ by
    rw [Measure.real, ProbabilityTheory.cond_apply (hmeas z), Set.inter_eq_self_of_subset_right hB,
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  have h3 : {ω | x ∈ cluster G ρ (O ω) ∧ y ∈ cluster G ρ (O ω)} ⊆ {ω | z ∈ cluster G ρ (O ω)} :=
    fun ω hω ↦ hsub hz.1.1 hω.1
  rw [h2 _ h3, h2 _ (hsub hz.1.1), h2 _ (hsub hz.1.2)]
  rcases (measureReal_nonneg (μ := Q) (s := {ω | z ∈ cluster G ρ (O ω)})).eq_or_lt with h4 | h4
  · -- the event that `z` is in the cluster has probability zero
    have h5 : Q.real {ω | x ∈ cluster G ρ (O ω)} = 0 :=
      le_antisymm (h4 ▸ measureReal_mono (hsub hz.1.1)) measureReal_nonneg
    simp [← h4, h5]
  · have h6 : ∀ a b c d : ℝ, 0 < d → (a * d ≤ K * b * c ↔ d⁻¹ * a ≤ K * (d⁻¹ * b) * (d⁻¹ * c)) := by
      intro a b c d hd
      rw [show K * (d⁻¹ * b) * (d⁻¹ * c) = d⁻¹ * (d⁻¹ * (K * b * c)) by ring,
        mul_le_mul_iff_right₀ (inv_pos.2 hd), le_inv_mul_iff₀ hd, mul_comm]
    exact h6 _ _ _ _ h4

end StatementCheck
