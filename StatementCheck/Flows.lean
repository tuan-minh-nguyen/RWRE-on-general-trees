module

public import StatementCheck.Walks

/-! # The dictionary for flows, conductances and percolation

* `toFlow`, `ofFlow`: the flows of Definition 1, which are antisymmetric functions of the directed edges,
  and the flows of the library, which are functions of the edges.
* `conductance_eq`, `lyapunov_eq`: the conductances (9) and the Lyapunov function (10).
* `hitProb_eq`, `toEnv_doobTransform`: hitting probabilities and the Doob transform.
* `cluster_eq`: the cluster of the root in a percolation.
* `represents_restrict`, `represents_power`: subtrees, and the tree `𝒯^{n₀}`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V}

/-! ### Flows -/

open scoped Classical in
/-- The antisymmetric function of the directed edges that is given by a flow of the library. -/
noncomputable def ofFlow (θ : T.Flow) (v u : V) : ℝ :=
  if u ∈ T.children v then θ u else if v ∈ T.children u then -θ v else 0

theorem ofFlow_of_mem_children (θ : T.Flow) {v u : V} (hu : u ∈ T.children v) : ofFlow θ v u = θ u := by
  classical
  exact if_pos hu

theorem ofFlow_parent (θ : T.Flow) {v : V} (hv : v ≠ T.root) : ofFlow θ v (T.parent v) = -θ v := by
  classical
  rw [ofFlow, if_neg (T.parent_notMem_children v), if_pos (T.mem_children_parent hv)]

namespace Represents

variable (h : Represents T G)

include h in
theorem flowAt_ofFlow (θ : T.Flow) {v : V} (hv : v ≠ T.root) : flowAt G T.root (ofFlow θ) v = θ v := by
  rw [flowAt, h.parent_eq hv, ofFlow_of_mem_children θ (T.mem_children_parent hv)]

variable [G.LocallyFinite]

include h in
theorem sum_neighborFinset {v : V} (hv : v ≠ T.root) (f : V → ℝ) :
    ∑ u ∈ G.neighborFinset v, f u = f (T.parent v) + ∑ w ∈ T.children v, f w := by
  rw [h.neighborFinset, T.sum_nbrs_of_ne_root hv]

include h in
theorem isFlow_ofFlow (θ : T.Flow) : IsFlow G T.root (ofFlow θ) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [h.parent_eq hv, ofFlow_parent θ hv, ofFlow_of_mem_children θ (T.mem_children_parent hv)]
  · rw [h.sum_neighborFinset hv, ofFlow_parent θ hv,
      Finset.sum_congr rfl fun w hw ↦ ofFlow_of_mem_children θ hw, θ.node_law, neg_add_cancel]
  · exact (h.flowAt_ofFlow θ hv).ge.trans' (θ.nonneg v)

include h in
theorem strength_ofFlow (θ : T.Flow) : strength G T.root (ofFlow θ) = θ.strength := by
  rw [strength, h.neighborFinset, T.nbrs_root, θ.strength_eq_sum]
  exact Finset.sum_congr rfl fun w hw ↦ ofFlow_of_mem_children θ hw

open scoped Classical in
/-- The flow of the library that is given by a flow in the sense of Definition 1. -/
noncomputable def toFlow {θ : V → V → ℝ} (hθ : IsFlow G T.root θ) : T.Flow where
  toFun v := if v = T.root then strength G T.root θ else θ (T.parent v) v
  nonneg' v := by
    have h1 : ∀ w, w ≠ T.root → 0 ≤ θ (T.parent w) w := fun w hw ↦ by
      rw [← h.parent_eq hw]
      exact hθ.nonneg w hw
    split_ifs with hv
    · rw [strength, h.neighborFinset, T.nbrs_root]
      refine Finset.sum_nonneg fun w hw ↦ ?_
      have h2 := h1 w (RootedTree.ne_root_of_mem_children hw)
      rwa [RootedTree.parent_of_mem_children hw] at h2
    · exact h1 v hv
  node_law' v := by
    have h1 : ∀ w ∈ T.children v, (if w = T.root then strength G T.root θ else θ (T.parent w) w) =
        θ v w := fun w hw ↦ by
      rw [if_neg (RootedTree.ne_root_of_mem_children hw), RootedTree.parent_of_mem_children hw]
    rw [Finset.sum_congr rfl h1]
    split_ifs with hv
    · rw [hv, strength, h.neighborFinset, T.nbrs_root]
    · have h2 := hθ.node_law v hv
      have h3 := hθ.antisymm v hv
      rw [h.parent_eq hv] at h3
      rw [h.sum_neighborFinset hv, h3] at h2
      linarith

theorem toFlow_apply {θ : V → V → ℝ} (hθ : IsFlow G T.root θ) {v : V} (hv : v ≠ T.root) :
    h.toFlow hθ v = flowAt G T.root θ v := by
  classical
  rw [flowAt, h.parent_eq hv]
  exact if_neg hv

theorem strength_toFlow {θ : V → V → ℝ} (hθ : IsFlow G T.root θ) :
    (h.toFlow hθ).strength = strength G T.root θ := by
  classical
  exact if_pos rfl

/-! ### Conductances and the Lyapunov function -/

omit [G.LocallyFinite] in
include h in
theorem lyapunov_congr {c c' : V → ℝ} {θ : V → V → ℝ} {θ' : T.Flow} (hc : ∀ v, v ≠ T.root → c v = c' v)
    (hθ : ∀ v, v ≠ T.root → flowAt G T.root θ v = θ' v) (v : V) :
    lyapunov G T.root c θ v = T.lyapunov c' θ' v := by
  rw [lyapunov, RootedTree.lyapunov, h.sum_path (fun u ↦ flowAt G T.root θ u / c u) v]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := (T.mem_path.1 hu).1
  rw [hc u hu', hθ u hu']

include h in
/-- The condition in Proposition 2.2, in terms of the flows of the library. -/
theorem exists_flow_iff {c c' : V → ℝ} (hc : ∀ v, v ≠ T.root → c v = c' v) :
    (∃ θ, IsFlow G T.root θ ∧ strength G T.root θ = 1 ∧
      BddAbove (Set.range (lyapunov G T.root c θ))) ↔
      ∃ θ : T.Flow, θ.IsUnit ∧ BddAbove (Set.range (T.lyapunov c' θ)) := by
  constructor
  · rintro ⟨θ, hθ, h1, h2⟩
    refine ⟨h.toFlow hθ, (h.strength_toFlow hθ).trans h1, ?_⟩
    have h3 : T.lyapunov c' (h.toFlow hθ) = lyapunov G T.root c θ :=
      funext fun v ↦ (h.lyapunov_congr hc (fun u hu ↦ (h.toFlow_apply hθ hu).symm) v).symm
    rwa [h3]
  · rintro ⟨θ, h1, h2⟩
    refine ⟨ofFlow θ, h.isFlow_ofFlow θ, (h.strength_ofFlow θ).trans h1, ?_⟩
    have h3 : lyapunov G T.root c (ofFlow θ) = T.lyapunov c' θ :=
      funext fun v ↦ h.lyapunov_congr hc (fun u hu ↦ h.flowAt_ofFlow θ hu) v
    rwa [h3]

/-- The conductances (9) are those of the library. -/
theorem conductance_eq {ω : V → V → ℝ} (hω : IsEnvironment G ω) (v : V) :
    conductance G T.root ω v = (h.toEnv ω hω).cond v := by
  rw [conductance, Env.cond, h.prod_path (fun u ↦ ratio G T.root ω u) v]
  exact Finset.prod_congr rfl fun u hu ↦ h.ratio_eq hω (T.mem_path.1 hu).1

omit [G.LocallyFinite] in
include h in
/-- The conductance of the edge between two neighbours. -/
theorem edgeCond_eq {c : V → ℝ} {c' : Sym2 V → ℝ} (hc : ∀ v, v ≠ T.root → c' (edge G T.root v) = c v)
    {v u : V} (hu : u ∈ T.nbrs v) : T.edgeCond c v u = c' s(v, u) := by
  rcases T.mem_nbrs.1 hu with ⟨hv, rfl⟩ | h1
  · rw [T.edgeCond_parent, ← hc v hv, h.edge_eq hv, Sym2.eq_swap]
  · rw [T.edgeCond_of_mem_children c h1, ← hc u (RootedTree.ne_root_of_mem_children h1),
      h.edge_eq (RootedTree.ne_root_of_mem_children h1), RootedTree.parent_of_mem_children h1]

/-- An environment is that of the random walk with the conductances `c'` if and only if this holds in the
library. -/
theorem hasConductance_iff {ω : V → V → ℝ} (hω : IsEnvironment G ω) {c : V → ℝ} {c' : Sym2 V → ℝ}
    (hc : ∀ v, v ≠ T.root → c' (edge G T.root v) = c v) : (h.toEnv ω hω).HasConductance c ↔
      ∀ v u, G.Adj v u → ω v u = c' s(v, u) / ∑ w ∈ G.neighborFinset v, c' s(v, w) := by
  have h1 : ∀ v, ∑ w ∈ T.nbrs v, T.edgeCond c v w = ∑ w ∈ G.neighborFinset v, c' s(v, w) := fun v ↦ by
    rw [h.neighborFinset]
    exact Finset.sum_congr rfl fun w hw ↦ h.edgeCond_eq hc hw
  constructor
  · intro h2 v u huv
    have hu : u ∈ T.nbrs v := (h u v).1 huv.symm
    have h3 := h2 v u hu
    rwa [h.toEnv_prob hω hu, h.edgeCond_eq hc hu, h1] at h3
  · intro h2 v u hu
    rw [h.toEnv_prob hω hu, h.edgeCond_eq hc hu, h1]
    exact h2 v u ((h u v).2 hu).symm

omit [G.LocallyFinite] in
include h in
theorem pos_of_forall_edgeSet {c' : Sym2 V → ℝ} (hc' : ∀ e ∈ G.edgeSet, 0 < c' e) {v : V}
    (hv : v ≠ T.root) : 0 < c' (edge G T.root v) := hc' _ (h.mem_edgeSet_iff.2 ⟨v, hv, rfl⟩)

include h in
/-- The transition probabilities of the random walk with positive conductances form an environment. -/
theorem isEnvironment_conductanceEnv [Infinite V] {c' : Sym2 V → ℝ} (hc' : ∀ e ∈ G.edgeSet, 0 < c' e) :
    IsEnvironment G (conductanceEnv G c') := by
  have h1 : ∀ v, ∀ u ∈ G.neighborFinset v, 0 < c' s(v, u) := fun v u hu ↦
    hc' _ ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)
  have h2 : ∀ v, 0 < ∑ w ∈ G.neighborFinset v, c' s(v, w) := fun v ↦
    Finset.sum_pos (h1 v) (by rw [h.neighborFinset]; exact T.nbrs_nonempty v)
  refine ⟨fun v u hu ↦ (div_pos (h1 v u hu) (h2 v)).le, fun v ↦ ?_⟩
  simp only [conductanceEnv]
  rw [← Finset.sum_div, div_self (h2 v).ne']

/-! ### Hitting probabilities -/

section Hitting

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] {ω : V → V → ℝ} (hω : IsEnvironment G ω)

omit [G.LocallyFinite] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem setOf_exists_mem_eq (W : Set V) : {x : ℕ → V | ∃ n, x n ∈ W} = hitSet W ∅ := by
  rw [← setOf_hitTime_lt_top]
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hitTime_lt_top_iff]

theorem hitProb_eq (W : Set V) (v : V) : hitProb G ω W v = (h.toEnv ω hω).hit W ∅ v := by
  rw [hitProb, h.quenchedLaw_eq hω, setOf_exists_mem_eq, Env.hit]

include h hω in
theorem isEnvironment_doobTransform {W : Set V} (hW : ∀ v, v ∉ W → 0 < hitProb G ω W v) :
    IsEnvironment G (doobTransform G ω W) := by
  classical
  simp only [h.hitProb_eq hω] at hW
  have h1 : ∀ v, ∀ u ∈ G.neighborFinset v,
      doobTransform G ω W v u = ((h.toEnv ω hω).doob W hW).prob v u := fun v u hu ↦ by
    rw [h.neighborFinset] at hu
    simp only [doobTransform, Env.doob, h.hitProb_eq hω, h.toEnv_prob hω hu]
  refine ⟨fun v u hu ↦ ?_, fun v ↦ ?_⟩
  · rw [h1 v u hu]
    exact Env.nonneg _ v u
  · rw [Finset.sum_congr rfl (h1 v), h.neighborFinset]
    exact Env.sum_eq_one _ v

/-- The environment (18) is the Doob transform of the library. -/
theorem toEnv_doobTransform {W : Set V} (hW : ∀ v, v ∉ W → 0 < hitProb G ω W v)
    (hW' : ∀ v ∉ W, 0 < (h.toEnv ω hω).hit W ∅ v) :
    h.toEnv (doobTransform G ω W) (h.isEnvironment_doobTransform hω hW) =
      (h.toEnv ω hω).doob W hW' := by
  classical
  refine Env.ext fun v u ↦ ?_
  by_cases hu : u ∈ T.nbrs v
  · rw [h.toEnv_prob _ hu]
    simp only [doobTransform, Env.doob, h.hitProb_eq hω, h.toEnv_prob hω hu]
  · rw [Env.eq_zero _ v u hu, Env.eq_zero _ v u hu]

end Hitting

/-! ### Percolation -/

section Percolation

omit [G.LocallyFinite]

include h

/-- The cluster of the root is the cluster in the library, where the edge `{v⁻¹, v}` is described by `v`. -/
theorem cluster_eq (o : Set (Sym2 V)) :
    StatementCheck.cluster G T.root o = T.cluster {v | v ≠ T.root ∧ edge G T.root v ∈ o} := by
  have h0 : T.cluster {v | v ≠ T.root ∧ edge G T.root v ∈ o} = T.cluster {v | edge G T.root v ∈ o} := by
    ext x
    rw [RootedTree.mem_cluster, RootedTree.mem_cluster]
    exact forall₂_congr fun e he ↦ and_iff_right (T.mem_path.1 he).1
  rw [h0]
  ext x
  rw [StatementCheck.cluster, Set.mem_ofPred_eq, RootedTree.mem_cluster]
  constructor
  · rintro ⟨p⟩
    -- along a walk in the graph of the open edges, all edges on the path from the root are open
    suffices h1 : ∀ {a b : V} (p : (SimpleGraph.fromEdgeSet (o ∩ G.edgeSet)).Walk a b),
        (∀ e ∈ T.path a, edge G T.root e ∈ o) → ∀ e ∈ T.path b, edge G T.root e ∈ o from
      h1 p (by rw [T.path_root]; exact fun e he ↦ absurd he (Finset.notMem_empty e))
    clear p
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b hac p ih =>
      intro ha
      refine ih fun e he ↦ ?_
      rw [SimpleGraph.fromEdgeSet_adj] at hac
      rcases T.mem_nbrs.1 ((h a c).1 hac.1.2) with ⟨hc, h2⟩ | h2
      · classical
        rw [T.path_of_ne_root hc, Finset.mem_insert] at he
        rcases he with rfl | he
        · rw [h.edge_eq hc, ← h2]
          exact hac.1.1
        · rw [← h2] at he
          exact ha e he
      · exact ha e ((RootedTree.isAnc_of_mem_children h2).path_subset he)
  · intro hx
    induction x using T.induction with
    | root => exact SimpleGraph.Reachable.refl _
    | step x hx0 ih =>
      refine (ih fun e he ↦ hx e (T.path_parent_subset x he)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.fromEdgeSet_adj, ← h.edge_eq hx0]
      refine ⟨⟨hx x (T.self_mem_path hx0), h.mem_edgeSet_iff.2 ⟨x, hx0, rfl⟩⟩, fun h2 ↦ ?_⟩
      have h3 := T.level_parent_add_one hx0
      rw [h2] at h3
      omega

theorem isMeet_iff {x y z : V} : IsMeet G T.root z x y ↔ z = T.meet x y := by
  simp only [IsMeet, h.isAncestor_iff, h.dist_root]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact (RootedTree.isAnc_meet h1 h2).eq_of_level_le
      (h3 _ (T.meet_isAnc_left x y) (T.meet_isAnc_right x y))
  · rintro rfl
    exact ⟨⟨T.meet_isAnc_left x y, T.meet_isAnc_right x y⟩,
      fun w hw1 hw2 ↦ (RootedTree.isAnc_meet hw1 hw2).level_le⟩

variable {Ω : Type*} {O : Ω → Set (Sym2 V)}

theorem setOf_mem_cluster_eq (x : V) : {ω | x ∈ StatementCheck.cluster G T.root (O ω)} =
    Percolation.conn T (fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}) x := by
  ext ω
  rw [Set.mem_ofPred_eq, h.cluster_eq]
  rfl

variable [MeasurableSpace Ω] {Q : Measure Ω}

theorem isQuasiIndependent_iff : StatementCheck.IsQuasiIndependent G T.root Q O ↔
    Percolation.IsQuasiIndependent T Q fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω} := by
  have h1 : ∀ x y, {ω | x ∈ StatementCheck.cluster G T.root (O ω) ∧
      y ∈ StatementCheck.cluster G T.root (O ω)} =
      Percolation.conn T (fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}) x ∩
        Percolation.conn T (fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}) y := fun x y ↦ by
    rw [← h.setOf_mem_cluster_eq, ← h.setOf_mem_cluster_eq]
    rfl
  simp only [StatementCheck.IsQuasiIndependent, Percolation.IsQuasiIndependent, h1,
    h.setOf_mem_cluster_eq, h.isMeet_iff, Percolation.connProb]
  exact exists_congr fun K ↦ and_congr_right fun _ ↦ ⟨fun h2 x y hx hy ↦ h2 x y _ hx hy rfl,
    fun h2 x y z hx hy hz ↦ hz ▸ h2 x y hx hy⟩

theorem isAdapted_iff {c' : Sym2 V → ℝ} : StatementCheck.IsAdapted G T.root Q O c' ↔
    Percolation.IsAdapted T Q (fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω})
      fun v ↦ c' (edge G T.root v) := by
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_
  have h1 : {ω | v ∉ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}} = {ω | edge G T.root v ∉ O ω} := by
    ext ω
    exact not_congr (and_iff_right hv)
  rw [h.setOf_mem_cluster_eq, h.parent_eq hv, h.setOf_mem_cluster_eq, h1]
  rfl

/-- The events that the edges are open are measurable. -/
theorem measurableSet_open (hO : ∀ e ∈ G.edgeSet, MeasurableSet {ω | e ∈ O ω}) (v : V) :
    MeasurableSet {ω | v ∈ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}} := by
  by_cases hv : v = T.root
  · have h1 : {ω | v ∈ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}} = ∅ := by
      ext ω
      simp [hv]
    rw [h1]
    exact MeasurableSet.empty
  · have h1 : {ω | v ∈ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}} = {ω | edge G T.root v ∈ O ω} := by
      ext ω
      exact and_iff_right hv
    rw [h1]
    exact hO _ (h.mem_edgeSet_iff.2 ⟨v, hv, rfl⟩)

omit h in
theorem openProb_eq {v : V} (hv : v ≠ T.root) :
    Percolation.openProb Q (fun ω ↦ {v | v ≠ T.root ∧ edge G T.root v ∈ O ω}) v =
      Q.real {ω | edge G T.root v ∈ O ω} := by
  rw [Percolation.openProb]
  congr 1
  ext ω
  exact and_iff_right hv

end Percolation

/-! ### Subtrees and the tree `𝒯^{n₀}` -/

omit [G.LocallyFinite] in
include h in
/-- The graph induced on the vertex set of a subtree. -/
theorem represents_restrict {S : Set V} (hS : T.IsSubtree S) :
    Represents (T.restrict S hS) (G.induce S) := fun u v ↦ by
  rw [SimpleGraph.comap_adj, h, T.mem_nbrs, (T.restrict S hS).mem_nbrs, RootedTree.mem_restrict_children]
  refine or_congr (and_congr (not_congr ?_) ?_) Iff.rfl
  · exact ⟨fun h1 ↦ Subtype.ext h1, fun h1 ↦ congrArg Subtype.val h1⟩
  · exact ⟨fun h1 ↦ Subtype.ext h1, fun h1 ↦ congrArg Subtype.val h1⟩

omit [G.LocallyFinite] in
include h in
/-- The tree `𝒯^{n₀}`, for a vertex set that is described with the levels in the rooted tree. -/
theorem represents_power_aux {n₀ : ℕ} (hn : 2 ≤ n₀) :
    Represents (T.power n₀ hn) (SimpleGraph.fromRel fun u v : T.PowerVertex n₀ ↦
      ((u : V) = T.root ∧ T.level (v : V) = 1) ∨ ((u : V) ≠ T.root ∧ (v : V) ≠ T.root ∧
        IsAncestor G T.root (u : V) v ∧ T.level (v : V) = n₀ * T.level (u : V))) := by
  -- the children in the tree `𝒯^{n₀}`
  have hchild : ∀ u v : T.PowerVertex n₀, v ∈ (T.power n₀ hn).children u ↔
      (((u : V) = T.root ∧ T.level (v : V) = 1) ∨ ((u : V) ≠ T.root ∧ (v : V) ≠ T.root ∧
        IsAncestor G T.root (u : V) v ∧ T.level (v : V) = n₀ * T.level (u : V))) := by
    intro u v
    rw [(T.power n₀ hn).mem_children]
    have hroot : ∀ w : T.PowerVertex n₀, w = (T.power n₀ hn).root ↔ (w : V) = T.root := fun w ↦
      ⟨fun h1 ↦ congrArg Subtype.val h1, fun h1 ↦ Subtype.ext h1⟩
    rw [Ne, hroot]
    constructor
    · rintro ⟨hv, rfl⟩
      obtain ⟨k, hk⟩ := v.exists_level hv
      cases k with
      | zero =>
        rw [pow_zero] at hk
        exact Or.inl ⟨RootedTree.powerParent_of_level_one hn hk, hk⟩
      | succ k =>
        have h1 : (((T.power n₀ hn).parent v : T.PowerVertex n₀) : V) = T.anc v (n₀ ^ k) :=
          RootedTree.powerParent_of_level_succ hn hk
        have h2 : n₀ ^ k ≤ T.level (v : V) := by
          rw [hk]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 0 < n₀ ^ k := pow_pos (by omega) k
        rw [h1]
        refine Or.inr ⟨T.anc_ne_root h3 h2, hv, h.isAncestor_iff.2 (T.anc_isAnc _ _), ?_⟩
        rw [T.level_anc h2, hk, pow_succ, mul_comm]
    · rintro (⟨hu, hv⟩ | ⟨hu, hv, huv, hlev⟩)
      · have hv0 : (v : V) ≠ T.root := T.level_pos_iff.1 (by omega)
        refine ⟨hv0, Subtype.ext ?_⟩
        rw [hu]
        exact RootedTree.powerParent_of_level_one hn hv
      · refine ⟨hv, Subtype.ext ?_⟩
        obtain ⟨k, hk⟩ := u.exists_level hu
        have h1 : T.level (v : V) = n₀ ^ (k + 1) := by rw [hlev, hk, pow_succ, mul_comm]
        have h3 := (h.isAncestor_iff.1 huv).anc_eq
        rw [hk] at h3
        exact (RootedTree.powerParent_of_level_succ hn h1).trans h3
  intro u v
  rw [SimpleGraph.fromRel_adj, ← hchild, ← hchild, (T.power n₀ hn).mem_nbrs]
  constructor
  · rintro ⟨_, h1 | h1⟩
    · exact Or.inl ⟨RootedTree.ne_root_of_mem_children h1, (RootedTree.parent_of_mem_children h1).symm⟩
    · exact Or.inr h1
  · rintro (⟨h1, rfl⟩ | h1)
    · have h2 := (T.power n₀ hn).mem_children_parent h1
      refine ⟨fun h3 ↦ ?_, Or.inl h2⟩
      exact (T.power n₀ hn).notMem_children_self v (by rwa [h3] at h2)
    · refine ⟨fun h3 ↦ ?_, Or.inr h1⟩
      exact (T.power n₀ hn).notMem_children_self v (by rwa [h3] at h1)

end Represents

/-- The tree `𝒯^{n₀}` is that of the library. -/
theorem represents_power [G.LocallyFinite] (hG : G.IsTree) (ρ : V) {n₀ : ℕ} (hn : 2 ≤ n₀) :
    Represents ((RootedTree.ofGraph G hG ρ).power n₀ hn) (powerGraph G ρ n₀) :=
  (represents_ofGraph G hG ρ).represents_power_aux hn

end StatementCheck
