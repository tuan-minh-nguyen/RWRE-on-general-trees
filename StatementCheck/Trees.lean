module

public import RWRETrees
public import StatementCheck.Definitions

/-! # The dictionary for trees

The library `RWRETrees` describes a tree with a root by its parent map (`RootedTree`). In this file we
compare its notions with the definitions in `Definitions.lean`. We write `Represents T G` if the
neighbours in the rooted tree `T` are the neighbours in the graph `G`; the root is `T.root`. By
`represents_ofGraph` each locally finite tree `G` with a root `ρ` is represented by the rooted tree
`RootedTree.ofGraph G hG ρ`.

* `existsUnique_isParent`: each vertex `v ≠ ρ` has exactly one parent, so that `v⁻¹` is well-defined.
* `isCutset_iff`: a set of edges is a cutset if and only if each infinite self-avoiding path from the
  root uses exactly one of its edges, and each of its edges belongs to such a path.
* `branchingRuinNumber_eq`, `branchingNumber_eq`, `growthExponent_eq`: the parameters of the tree. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V}

/-- The neighbours in the rooted tree `T` are the neighbours in the graph `G`. -/
def Represents (T : RootedTree V) (G : SimpleGraph V) : Prop := ∀ u v, G.Adj u v ↔ u ∈ T.nbrs v

theorem represents_ofGraph (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree) (ρ : V) :
    Represents (RootedTree.ofGraph G hG ρ) G := fun u v ↦ by
  rw [RootedTree.mem_nbrs_ofGraph, G.adj_comm]

theorem minCut_congr {w w' : V → ℝ≥0∞} (hw : ∀ v, v ≠ T.root → w v = w' v) :
    T.minCut w = T.minCut w' :=
  iInf_congr fun _ ↦ iInf_congr fun hπ ↦ tsum_congr fun e ↦ hw e (hπ.ne_root e.2)

namespace Represents

variable (h : Represents T G)

include h

theorem dist_root (v : V) : G.dist T.root v = T.level v := RootedTree.dist_eq_level h v

theorem isTree : G.IsTree := RootedTree.isTree_of_adj_iff h

theorem neighborFinset [G.LocallyFinite] (v : V) : G.neighborFinset v = T.nbrs v := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, G.adj_comm, h u v]

/-! ### Parents and ancestors -/

theorem isParent_iff {u v : V} : IsParent G T.root u v ↔ v ∈ T.children u := by
  rw [IsParent, h.dist_root, h.dist_root, h u v, T.mem_nbrs]
  constructor
  · rintro ⟨⟨hv, rfl⟩ | h1, h2⟩
    · exact T.mem_children_parent hv
    · have := RootedTree.level_of_mem_children h1
      omega
  · intro h1
    exact ⟨Or.inl ⟨RootedTree.ne_root_of_mem_children h1, (RootedTree.parent_of_mem_children h1).symm⟩,
      RootedTree.level_of_mem_children h1⟩

theorem parent_eq {v : V} (hv : v ≠ T.root) : parent G T.root v = T.parent v := by
  have h1 : IsParent G T.root (parent G T.root v) v :=
    @Classical.epsilon_spec V (fun u ↦ IsParent G T.root u v)
      ⟨T.parent v, h.isParent_iff.2 (T.mem_children_parent hv)⟩
  exact (RootedTree.parent_of_mem_children (h.isParent_iff.1 h1)).symm

theorem edge_eq {v : V} (hv : v ≠ T.root) : edge G T.root v = s(T.parent v, v) := by
  rw [edge, h.parent_eq hv]

theorem iterate_parent_eq (v : V) {k : ℕ} (hk : k ≤ T.level v) :
    (parent G T.root)^[k] v = T.parent^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), h.parent_eq]
    rw [← T.level_pos_iff, T.level_iterate_parent]
    omega

theorem iterate_parent_eq_anc (v : V) {k : ℕ} (hk : k ≤ T.level v) :
    (parent G T.root)^[k] v = T.anc v (T.level v - k) := by
  rw [h.iterate_parent_eq v hk, RootedTree.anc]
  congr 1
  omega

@[to_additive]
theorem prod_path {M : Type*} [CommMonoid M] (f : V → M) (v : V) :
    ∏ k ∈ range (G.dist T.root v), f ((parent G T.root)^[k] v) = ∏ u ∈ T.path v, f u := by
  rw [h.dist_root, T.prod_path_eq_prod_Icc]
  refine Finset.prod_nbij' (fun k ↦ T.level v - k) (fun k ↦ T.level v - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · intro k hk
    rw [mem_Icc] at hk
    rw [mem_range]
    omega
  · intro k hk
    rw [mem_range] at hk
    omega
  · intro k hk
    rw [mem_Icc] at hk
    omega
  · intro k hk
    rw [mem_range] at hk
    rw [h.iterate_parent_eq_anc v hk.le]

theorem dist_le_of_isAnc {u v : V} (huv : T.IsAnc u v) : G.dist u v + T.level u ≤ T.level v := by
  induction v using T.induction with
  | root =>
    obtain rfl := (T.isAnc_root_iff).1 huv
    simp
  | step v hv ih =>
    by_cases huv' : u = v
    · subst huv'
      simp
    · have h1 := ih (huv.isAnc_parent huv')
      have h2 := T.level_parent_add_one hv
      have h3 : G.Adj (T.parent v) v := (h _ _).2 (T.parent_mem_nbrs hv)
      have h4 := h.isTree.connected.dist_triangle (u := u) (v := T.parent v) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h3] at h4
      omega

/-- If a walk of length `|v| - |u|` leads from `v` to `u`, then `u` is an ancestor of `v`. -/
theorem isAnc_of_walk {u v : V} (p : G.Walk v u) (hp : p.length + T.level u ≤ T.level v) :
    T.IsAnc u v := by
  induction p with
  | nil => exact T.isAnc_refl _
  | @cons v w u hvw p ih =>
    rw [SimpleGraph.Walk.length_cons] at hp
    rcases T.mem_nbrs.1 ((h v w).1 hvw) with ⟨hw, rfl⟩ | h1
    · -- the walk moves to a child
      exfalso
      have h2 := T.level_parent_add_one hw
      have h3 : T.level w ≤ T.level u + p.length := by
        clear ih hp hvw
        induction p with
        | nil => simp
        | @cons a c b hac p ih' =>
          rw [SimpleGraph.Walk.length_cons]
          rcases T.mem_nbrs.1 ((h a c).1 hac) with ⟨hc, rfl⟩ | h4
          · have h5 := T.level_parent_add_one hc
            by_cases hc' : c = T.root
            · exact absurd hc' hc
            · have := ih' hc h5
              omega
          · have h5 := RootedTree.level_of_mem_children h4
            by_cases hc' : c = T.root
            · subst hc'
              rw [T.level_root] at h5
              omega
            · have := ih' hc' (T.level_parent_add_one hc')
              omega
      omega
    · have h2 := RootedTree.level_of_mem_children h1
      exact (ih (by omega)).trans (RootedTree.isAnc_of_mem_children h1)

theorem isAncestor_iff {u v : V} : IsAncestor G T.root u v ↔ T.IsAnc u v := by
  rw [IsAncestor, h.dist_root, h.dist_root]
  constructor
  · intro h1
    obtain ⟨p, hp⟩ := (h.isTree.connected v u).exists_walk_length_eq_dist
    refine h.isAnc_of_walk p ?_
    rw [hp, SimpleGraph.dist_comm]
    omega
  · intro h1
    have h2 := h.dist_le_of_isAnc h1
    have h3 := h.isTree.connected.dist_triangle (u := T.root) (v := u) (w := v)
    rw [h.dist_root, h.dist_root] at h3
    omega

/-! ### Rays and cutsets -/

theorem isRay_iff {ξ : ℕ → V} : IsRay G T.root ξ ↔ ∃ η : T.Ray, ⇑η = ξ := by
  constructor
  · intro hξ
    have hmem : ∀ n, ξ (n + 1) ∈ T.children (ξ n) := by
      intro n
      induction n with
      | zero =>
        have h1 := (h _ _).1 (hξ.adj 0).symm
        rwa [hξ.zero, T.nbrs_root, ← hξ.zero] at h1
      | succ n ih =>
        rcases T.mem_nbrs.1 ((h _ _).1 (hξ.adj (n + 1)).symm) with ⟨_, h1⟩ | h1
        · rw [RootedTree.parent_of_mem_children ih] at h1
          exact absurd (hξ.injective h1) (by omega)
        · exact h1
    exact ⟨⟨ξ, hξ.zero, hmem⟩, rfl⟩
  · rintro ⟨η, rfl⟩
    refine ⟨η.apply_zero, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact ((h _ _).2 (T.mem_nbrs_of_mem_children (η.succ_mem i))).symm
    · have := congrArg T.level hij
      simpa using this

theorem edge_ray (η : T.Ray) (i : ℕ) : s(η i, η (i + 1)) = edge G T.root (η (i + 1)) := by
  rw [h.edge_eq (η.succ_ne_root i), η.parent_succ]

theorem edge_injOn : Set.InjOn (edge G T.root) {v | v ≠ T.root} := by
  intro u hu v hv huv
  rw [h.edge_eq hu, h.edge_eq hv, Sym2.eq_iff] at huv
  rcases huv with ⟨_, h1⟩ | ⟨h1, h2⟩
  · exact h1
  · have h3 := T.level_parent_add_one hu
    have h4 := T.level_parent_add_one hv
    rw [h1] at h3
    rw [← h2] at h4
    omega

theorem edgeDist_edge {v : V} (hv : v ≠ T.root) : edgeDist G T.root (edge G T.root v) = T.level v := by
  rw [h.edge_eq hv]
  change max (G.dist T.root (T.parent v)) (G.dist T.root v) = T.level v
  rw [h.dist_root, h.dist_root, T.level_parent]
  omega

theorem mem_edgeSet_iff {e : Sym2 V} : e ∈ G.edgeSet ↔ ∃ v, v ≠ T.root ∧ edge G T.root v = e := by
  constructor
  · induction e with
    | h u v =>
      intro he
      rw [SimpleGraph.mem_edgeSet] at he
      rcases T.mem_nbrs.1 ((h u v).1 he) with ⟨hv, h1⟩ | h1
      · exact ⟨v, hv, by rw [h.edge_eq hv, h1]⟩
      · refine ⟨u, RootedTree.ne_root_of_mem_children h1, ?_⟩
        rw [h.edge_eq (RootedTree.ne_root_of_mem_children h1), RootedTree.parent_of_mem_children h1,
          Sym2.eq_swap]
  · rintro ⟨v, hv, rfl⟩
    rw [h.edge_eq hv, SimpleGraph.mem_edgeSet]
    exact (h _ _).2 (T.parent_mem_nbrs hv)

theorem separates_iff {π : Set (Sym2 V)} :
    Separates G T.root π ↔ T.Separates {v | v ≠ T.root ∧ edge G T.root v ∈ π} := by
  constructor
  · intro hπ η
    obtain ⟨i, hi⟩ := hπ η (h.isRay_iff.2 ⟨η, rfl⟩)
    exact ⟨i, η.succ_ne_root i, by rwa [h.edge_ray] at hi⟩
  · intro hπ ξ hξ
    obtain ⟨η, rfl⟩ := h.isRay_iff.1 hξ
    obtain ⟨i, _, hi⟩ := hπ η
    exact ⟨i, by rwa [h.edge_ray]⟩

theorem isCutset_image {π : Set V} (hπ : T.IsCutset π) : IsCutset G T.root (edge G T.root '' π) := by
  have hne : ∀ v ∈ π, v ≠ T.root := fun v hv ↦ hπ.ne_root hv
  refine ⟨h.separates_iff.2 (hπ.separates.mono fun v hv ↦ ⟨hne v hv, v, hv, rfl⟩), fun σ hσ hσπ ↦ ?_⟩
  have h1 : {v | v ≠ T.root ∧ edge G T.root v ∈ σ} ⊆ π := by
    rintro v ⟨hv, hvσ⟩
    obtain ⟨u, hu, huv⟩ := hσπ hvσ
    rwa [← h.edge_injOn (hne u hu) hv huv]
  rintro _ ⟨v, hv, rfl⟩
  exact (hπ.le_of_le (h.separates_iff.1 hσ) h1 hv).2

theorem tsum_image {π : Set V} (hπ : ∀ v ∈ π, v ≠ T.root) (w : Sym2 V → ℝ≥0∞) :
    ∑' e : edge G T.root '' π, w e = ∑' v : π, w (edge G T.root v) :=
  _root_.tsum_image w (h.edge_injOn.mono hπ)

theorem cutsetInf_eq (w : Sym2 V → ℝ≥0∞) :
    cutsetInf G T.root w = T.minCut fun v ↦ w (edge G T.root v) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun π hπ ↦ (iInf₂_le _ (h.isCutset_image hπ)).trans_eq ?_
    exact h.tsum_image (fun v hv ↦ hπ.ne_root hv) w
  · refine le_iInf₂ fun π hπ ↦ ?_
    set σ : Set V := {v | v ≠ T.root ∧ edge G T.root v ∈ π} with hσ
    refine (RootedTree.minCut_le_of_separates (h.separates_iff.1 hπ.prop) _).trans ?_
    rw [← h.tsum_image (fun v hv ↦ hv.1) w]
    refine ENNReal.tsum_mono_subtype w ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hv.2

/-- A cutset is the set of the edges `{v⁻¹, v}` for the vertices `v` in a cutset of the library. -/
theorem exists_isCutset {π : Set (Sym2 V)} (hπ : IsCutset G T.root π) :
    ∃ σ, T.IsCutset σ ∧ edge G T.root '' σ = π := by
  set τ : Set V := {v | v ≠ T.root ∧ edge G T.root v ∈ π} with hτ
  obtain ⟨σ, hσ⟩ : ∃ σ, T.IsCutset σ ∧ σ ⊆ τ :=
    ⟨_, (h.separates_iff.1 hπ.prop).isCutset_cutsetOf, RootedTree.cutsetOf_subset _⟩
  have h1 : edge G T.root '' σ ⊆ π := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hσ.2 hv).2
  exact ⟨σ, hσ.1, le_antisymm h1 (hπ.le_of_le (h.isCutset_image hσ.1).prop h1)⟩

/-- A set of edges is a cutset if and only if every infinite self-avoiding path from the root uses
exactly one of its edges, and each of its edges is used by such a path. -/
theorem isCutset_iff {π : Set (Sym2 V)} : IsCutset G T.root π ↔
    (∀ ξ, IsRay G T.root ξ → ∃! i, s(ξ i, ξ (i + 1)) ∈ π) ∧
      ∀ e ∈ π, ∃ ξ, IsRay G T.root ξ ∧ ∃ i, s(ξ i, ξ (i + 1)) = e := by
  constructor
  · intro hπ
    obtain ⟨σ, hσ, h1⟩ := h.exists_isCutset hπ
    have hmem : ∀ v, v ≠ T.root → (edge G T.root v ∈ π ↔ v ∈ σ) := fun v hv ↦ by
      rw [← h1]
      constructor
      · rintro ⟨u, hu, huv⟩
        rwa [← h.edge_injOn (hσ.ne_root hu) hv huv]
      · exact fun hv' ↦ ⟨v, hv', rfl⟩
    refine ⟨fun ξ hξ ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨η, rfl⟩ := h.isRay_iff.1 hξ
      simp only [h.edge_ray]
      obtain ⟨n, hn, hn'⟩ := hσ.existsUnique η
      exact ⟨n, (hmem _ (η.succ_ne_root n)).2 hn, fun m hm ↦ hn' m ((hmem _ (η.succ_ne_root m)).1 hm)⟩
    · rw [← h1] at he
      obtain ⟨v, hv, rfl⟩ := he
      obtain ⟨η, hη⟩ := hσ.exists_ray hv
      have h2 := T.level_parent_add_one (hσ.ne_root hv)
      refine ⟨η, h.isRay_iff.2 ⟨η, rfl⟩, T.level (T.parent v), ?_⟩
      rw [h.edge_ray, h2, hη]
  · rintro ⟨h1, h2⟩
    refine ⟨fun ξ hξ ↦ (h1 ξ hξ).exists, fun τ hτ hτπ e he ↦ ?_⟩
    obtain ⟨ξ, hξ, i, rfl⟩ := h2 e he
    obtain ⟨j, hj⟩ := hτ ξ hξ
    rwa [(h1 ξ hξ).unique he (hτπ hj)]

/-! ### The growth of the tree -/

theorem branchingRuinNumber_eq : branchingRuinNumber G T.root = T.brr := by
  have h1 : ∀ lam : ℝ, cutsetInf G T.root (fun e ↦
      ENNReal.ofReal ((edgeDist G T.root e : ℝ) ^ (-lam))) = T.minCut (T.powWeight lam) := fun lam ↦ by
    rw [h.cutsetInf_eq]
    refine minCut_congr fun v hv ↦ ?_
    rw [h.edgeDist_edge hv, RootedTree.powWeight]
  simp only [branchingRuinNumber, RootedTree.brr, h1]

theorem branchingNumber_eq : branchingNumber G T.root = T.br := by
  have h1 : ∀ γ : ℝ, 1 ≤ γ → cutsetInf G T.root (fun e ↦
      ENNReal.ofReal (γ ^ (-(edgeDist G T.root e : ℝ)))) = T.minCut (T.expWeight γ) := fun γ hγ ↦ by
    rw [h.cutsetInf_eq]
    refine minCut_congr fun v hv ↦ ?_
    rw [h.edgeDist_edge hv, RootedTree.expWeight, Real.rpow_neg (by linarith), Real.rpow_natCast]
  rw [branchingNumber, RootedTree.br]
  exact iSup_congr fun γ ↦ iSup_congr fun hγ ↦ by rw [h1 γ hγ]

theorem setOf_dist_eq (n : ℕ) : {v | G.dist T.root v = n} = T.levelSet n := by
  ext v
  rw [Set.mem_ofPred_eq, h.dist_root, Finset.mem_coe, T.mem_levelSet]

theorem levelCard_eq (n : ℕ) : levelCard G T.root n = T.levelCard n := by
  rw [levelCard, h.setOf_dist_eq, Set.ncard_coe_finset, RootedTree.levelCard]

theorem growthExponent_eq : growthExponent G T.root = T.grp := by
  rw [growthExponent, RootedTree.grp]
  refine congrArg (fun f ↦ limsup f atTop) (funext fun n ↦ ?_)
  simp only [h.levelCard_eq]
  rw [one_div, inv_mul_eq_div]

theorem setOf_isAncestor_eq (v : V) : {u | IsAncestor G T.root u v} = {u | T.IsAnc u v} := by
  ext u
  exact h.isAncestor_iff

/-! ### The tree `𝒯_∞` -/

omit h in
theorem mem_removed_of_mem_children {n : ℕ} {v w : V} (hw : w ∈ T.children v) (hv : v ∈ T.removed n) :
    w ∈ T.removed n := by
  cases n with
  | zero => exact absurd hv (Set.notMem_empty v)
  | succ n => exact RootedTree.removed_subset_succ n (hv.2 w hw)

/-- The vertices that remain after `n` steps are those that the library does not remove in `n` steps. -/
theorem remaining_eq (n : ℕ) : remaining G T.root n = (T.removed n)ᶜ := by
  induction n with
  | zero => simp [remaining, RootedTree.removed]
  | succ n ih =>
    ext v
    rw [remaining, Set.mem_ofPred_eq, ih, Set.mem_compl_iff, Set.mem_compl_iff]
    by_cases hv : v = T.root
    · subst hv
      have h1 : ∀ m, T.root ∉ T.removed m := fun m hm ↦ by
        cases m with
        | zero => exact absurd hm (Set.notMem_empty _)
        | succ m => exact hm.1 rfl
      simp [h1]
    · -- the neighbours of `v` that remain are its parent and the children that are not removed
      by_cases hvn : v ∈ T.removed n
      · simp [hvn, RootedTree.removed_subset_succ n hvn]
      · have hp : T.parent v ∉ T.removed n := fun hp ↦
          hvn (mem_removed_of_mem_children (T.mem_children_parent hv) hp)
        have h1 : {u | u ∈ (T.removed n)ᶜ ∧ G.Adj v u} =
            {T.parent v} ∪ {w | w ∈ T.children v ∧ w ∉ T.removed n} := by
          ext u
          rw [Set.mem_ofPred_eq, G.adj_comm, h u v, T.mem_nbrs]
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, ⟨_, h2⟩ | h2⟩
            · exact Or.inl h2
            · exact Or.inr ⟨h2, h1⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hp, Or.inl ⟨hv, rfl⟩⟩
            · exact ⟨h2, Or.inr h1⟩
        have hfin : {w | w ∈ T.children v ∧ w ∉ T.removed n}.Finite :=
          (T.children v).finite_toSet.subset fun w hw ↦ hw.1
        have h2 : ({u | u ∈ (T.removed n)ᶜ ∧ G.Adj v u}.ncard ≠ 1) ↔
            ∃ w ∈ T.children v, w ∉ T.removed n := by
          rw [h1, Set.ncard_union_eq _ (Set.finite_singleton _) hfin, Set.ncard_singleton]
          · rw [Ne, Nat.add_eq_left, Set.ncard_eq_zero hfin, ← Ne, ← Set.nonempty_iff_ne_empty]
            rfl
          · rw [Set.disjoint_singleton_left]
            exact fun h' ↦ T.parent_notMem_children v h'.1
        rw [h2]
        simp only [hv, hvn, not_false_eq_true, false_or, true_and, RootedTree.removed, Set.mem_ofPred_eq,
          ne_eq, not_forall, exists_prop]

theorem coreVertices_eq [Infinite V] : coreVertices G T.root = T.core := by
  rw [coreVertices, RootedTree.core_eq_compl_iUnion_removed, Set.compl_iUnion]
  exact Set.iInter_congr h.remaining_eq

theorem coreDepth_eq [Infinite V] (v : V) : coreDepth G T.root v = T.level (T.coreAnc v) := by
  have h1 : IsGreatest (G.dist T.root '' {u | u ∈ coreVertices G T.root ∧ IsAncestor G T.root u v})
      (T.level (T.coreAnc v)) := by
    refine ⟨⟨T.coreAnc v, ⟨?_, ?_⟩, h.dist_root _⟩, ?_⟩
    · rw [h.coreVertices_eq]
      exact T.coreAnc_mem_core v
    · exact h.isAncestor_iff.2 (T.coreAnc_isAnc v)
    · rintro _ ⟨u, ⟨hu, huv⟩, rfl⟩
      rw [h.coreVertices_eq] at hu
      rw [h.dist_root]
      exact (T.isAnc_coreAnc hu (h.isAncestor_iff.1 huv)).level_le
  exact h1.csSup_eq

theorem coreChildCard_eq [Infinite V] (v : V) : coreChildCard G T.root v = #(T.coreChildren v) := by
  have h1 : {w | w ∈ coreVertices G T.root ∧ IsParent G T.root v w} = T.coreChildren v := by
    ext w
    rw [Set.mem_ofPred_eq, h.coreVertices_eq, h.isParent_iff, Finset.mem_coe, RootedTree.mem_coreChildren,
      and_comm]
  rw [coreChildCard, h1, Set.ncard_coe_finset]

theorem image_coreChildCard_eq [Infinite V] (k : ℕ) :
    coreChildCard G T.root '' {v | v ∈ coreVertices G T.root ∧ G.dist T.root v = k - 1} =
      (fun v ↦ #(T.coreChildren v)) '' T.coreLevel (k - 1) := by
  have h1 : {v | v ∈ coreVertices G T.root ∧ G.dist T.root v = k - 1} = T.coreLevel (k - 1) := by
    ext v
    rw [Set.mem_ofPred_eq, h.coreVertices_eq, h.dist_root, Finset.mem_coe, RootedTree.mem_coreLevel,
      and_comm]
  rw [h1]
  exact Set.image_congr fun v _ ↦ h.coreChildCard_eq v

theorem minChildCard_eq [Infinite V] (k : ℕ) : minChildCard G T.root k = T.minChildren k := by
  rw [minChildCard, h.image_coreChildCard_eq, RootedTree.minChildren]

theorem maxChildCard_eq [Infinite V] (k : ℕ) : maxChildCard G T.root k = T.maxChildren k := by
  rw [maxChildCard, h.image_coreChildCard_eq, RootedTree.maxChildren]

/-- The conditions (6) and (7) are those of the library. -/
theorem hasRegularCore [Infinite V] (h1 : GrowthCondition G T.root) (h2 : DepthCondition G T.root) :
    HasRegularCore T := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hL, hL'⟩ := h1
    simp only [h.minChildCard_eq, h.maxChildCard_eq] at hL hL'
    exact ⟨L, hL, hL'⟩
  · rw [DepthCondition] at h2
    refine h2.congr fun n ↦ ?_
    refine Equiv.iInf_congr (Equiv.subtypeEquivRight fun v ↦ ?_) fun v ↦ ?_
    · rw [h.dist_root, T.mem_levelSet]
    · rw [h.coreDepth_eq]
      rfl

end Represents

/-- In a tree each vertex `v ≠ ρ` has exactly one parent. Hence `parent G ρ v` is this vertex. -/
theorem existsUnique_isParent (hG : G.IsTree) {ρ v : V} (hv : v ≠ ρ) : ∃! u, IsParent G ρ u v :=
  existsUnique_parent hG hv

theorem isParent_parent (hG : G.IsTree) {ρ v : V} (hv : v ≠ ρ) : IsParent G ρ (parent G ρ v) v :=
  @Classical.epsilon_spec V (fun u ↦ IsParent G ρ u v) (existsUnique_isParent hG hv).exists

end StatementCheck
