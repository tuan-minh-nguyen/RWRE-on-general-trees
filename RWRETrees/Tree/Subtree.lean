module

public import RWRETrees.Tree.Growth

/-! # Subtrees

* `RootedTree.IsSubtree S`: the set `S` contains the root and the parent of each of its elements.
* `RootedTree.restrict S`: the subtree with vertex set `S`.
* `RootedTree.minCut_restrict`: the infimum over the cutsets of the subtree of `∑_{e ∈ π} w(e)` is
  equal to the infimum over the cutsets `π` of the tree of `∑_{e ∈ π ∩ S} w(e)`.
* `RootedTree.brr_restrict`, `RootedTree.br_restrict`: the branching-ruin number and the branching number of a
  subtree.
* `RootedTree.cluster O`: the cluster of the root for the set `O` of open edges.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace RWRETrees.RootedTree

variable {V : Type*} (T : RootedTree V)

/-- The set `S` is the vertex set of a subtree that contains the root. -/
structure IsSubtree (S : Set V) : Prop where
  root_mem : T.root ∈ S
  parent_mem : ∀ v ∈ S, T.parent v ∈ S

variable {T}

theorem IsSubtree.mem_of_isAnc {S : Set V} (h : T.IsSubtree S) {u v : V} (huv : T.IsAnc u v)
    (hv : v ∈ S) : u ∈ S := by
  rw [← huv.2, anc]
  generalize T.level v - T.level u = k
  induction k with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.parent_mem _ ih

theorem IsSubtree.path_subset {S : Set V} (h : T.IsSubtree S) {v : V} (hv : v ∈ S) :
    ∀ e ∈ T.path v, e ∈ S := fun _ he ↦ h.mem_of_isAnc (T.mem_path.1 he).2 hv

theorem isSubtree_univ : T.IsSubtree Set.univ := ⟨trivial, fun _ _ ↦ trivial⟩

variable (T) in
open scoped Classical in
/-- The subtree with vertex set `S`. -/
noncomputable def restrict (S : Set V) (hS : T.IsSubtree S) : RootedTree S where
  root := ⟨T.root, hS.root_mem⟩
  parent v := ⟨T.parent v, hS.parent_mem v v.2⟩
  level v := T.level v
  children v := (T.children v).subtype (· ∈ S)
  parent_root := Subtype.ext T.parent_root
  level_root := T.level_root
  level_parent_add_one := fun {v} hv ↦ T.level_parent_add_one fun h ↦ hv (Subtype.ext h)
  mem_children := fun {v w} ↦ by
    rw [Finset.mem_subtype, T.mem_children]
    exact and_congr (not_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩)
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

variable {S : Set V} {hS : T.IsSubtree S}

@[simp] theorem coe_restrict_root : ((T.restrict S hS).root : V) = T.root := rfl

@[simp] theorem restrict_level (v : S) : (T.restrict S hS).level v = T.level v := rfl

theorem mem_restrict_children {v w : S} :
    w ∈ (T.restrict S hS).children v ↔ (w : V) ∈ T.children v := by
  rw [(T.restrict S hS).mem_children, T.mem_children, Ne, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- A ray of the subtree is a ray of the tree. -/
noncomputable def Ray.ofRestrict (ξ : (T.restrict S hS).Ray) : T.Ray where
  toFun n := ξ n
  zero' := congrArg Subtype.val ξ.apply_zero
  succ_mem' n := mem_restrict_children.1 (ξ.succ_mem n)

@[simp] theorem Ray.ofRestrict_apply (ξ : (T.restrict S hS).Ray) (n : ℕ) :
    ξ.ofRestrict n = ξ n := rfl

/-- A ray of the tree which stays in `S` is a ray of the subtree. -/
noncomputable def Ray.toRestrict (hS : T.IsSubtree S) (ξ : T.Ray) (h : ∀ n, ξ n ∈ S) : (T.restrict S hS).Ray where
  toFun n := ⟨ξ n, h n⟩
  zero' := Subtype.ext ξ.apply_zero
  succ_mem' n := mem_restrict_children.2 (ξ.succ_mem n)

@[simp] theorem Ray.toRestrict_apply (ξ : T.Ray) (h : ∀ n, ξ n ∈ S) (n : ℕ) :
    ((ξ.toRestrict hS h n : S) : V) = ξ n := rfl

/-- Cutsets of a subtree and cutsets of the tree. -/
theorem minCut_restrict (hS : T.IsSubtree S) (w : V → ℝ≥0∞) :
    (T.restrict S hS).minCut (fun e ↦ w e) = T.minCut (S.indicator w) := by
  classical
  refine le_antisymm (le_iInf₂ fun π hπ ↦ ?_) (le_iInf₂ fun π hπ ↦ ?_)
  · -- `π ∩ S` separates the root from infinity in the subtree
    have h1 : (T.restrict S hS).Separates {e | (e : V) ∈ π} := fun ξ ↦ by
      obtain ⟨n, hn⟩ := hπ.separates ξ.ofRestrict
      exact ⟨n, hn⟩
    refine (minCut_le_of_separates h1 _).trans ?_
    rw [tsum_subtype π (S.indicator w), tsum_subtype {e : S | (e : V) ∈ π} fun e : S ↦ w e]
    have h2 : ∀ v, π.indicator (S.indicator w) v =
        S.indicator (fun v ↦ π.indicator w v) v := fun v ↦ by
      by_cases h3 : v ∈ π <;> by_cases h4 : v ∈ S <;> simp [h3, h4]
    simp only [h2]
    rw [← tsum_subtype S fun v ↦ π.indicator w v]
    refine le_of_eq (tsum_congr fun e ↦ ?_)
    by_cases h3 : (e : V) ∈ π
    · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (by exact h3)]
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem (by exact h3)]
  · -- `π` and the edges that leave `S` separate the root from infinity in the tree
    have h1 : T.Separates ((Subtype.val '' π) ∪ {e | e ∉ S}) := fun ξ ↦ by
      by_cases h : ∀ n, ξ n ∈ S
      · obtain ⟨n, hn⟩ := hπ.separates (ξ.toRestrict hS h)
        exact ⟨n, Or.inl ⟨_, hn, rfl⟩⟩
      · push Not at h
        obtain ⟨n, hn⟩ := h
        cases n with
        | zero => exact absurd (by rw [ξ.apply_zero]; exact hS.root_mem) hn
        | succ n => exact ⟨n, Or.inr hn⟩
    refine (minCut_le_of_separates h1 _).trans ?_
    rw [tsum_subtype ((Subtype.val '' π) ∪ {e | e ∉ S}) (S.indicator w),
      tsum_subtype π fun e : S ↦ w e]
    have h2 : ∀ v, ((Subtype.val '' π) ∪ {e | e ∉ S}).indicator (S.indicator w) v =
        S.indicator (fun v ↦ (Subtype.val '' π).indicator w v) v := fun v ↦ by
      by_cases h4 : v ∈ S
      · by_cases h3 : v ∈ Subtype.val '' π
        · rw [Set.indicator_of_mem (Set.mem_union_left _ h3), Set.indicator_of_mem h4, Set.indicator_of_mem h4,
            Set.indicator_of_mem h3]
        · rw [Set.indicator_of_notMem, Set.indicator_of_mem h4, Set.indicator_of_notMem h3]
          rintro (h5 | h5)
          exacts [h3 h5, h5 h4]
      · rw [Set.indicator_of_mem (Set.mem_union_right _ h4), Set.indicator_of_notMem h4,
          Set.indicator_of_notMem h4]
    simp only [h2]
    rw [← tsum_subtype S fun v ↦ (Subtype.val '' π).indicator w v]
    refine le_of_eq (tsum_congr fun e ↦ ?_)
    by_cases h3 : e ∈ π
    · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (Set.mem_image_of_mem _ h3)]
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem]
      rintro ⟨e', he', h5⟩
      exact h3 (Subtype.ext h5 ▸ he')

theorem restrict_powWeight (lam : ℝ) (e : S) :
    (T.restrict S hS).powWeight lam e = T.powWeight lam e := rfl

theorem restrict_expWeight (γ : ℝ) (e : S) :
    (T.restrict S hS).expWeight γ e = T.expWeight γ e := rfl

/-- The branching-ruin number of a subtree. -/
theorem brr_restrict (hS : T.IsSubtree S) : (T.restrict S hS).brr =
    ⨆ (lam : ℝ) (_ : 0 < lam) (_ : 0 < T.minCut (S.indicator (T.powWeight lam))), ENNReal.ofReal lam := by
  simp only [← minCut_restrict hS]
  rfl

/-- The branching number of a subtree. -/
theorem br_restrict (hS : T.IsSubtree S) : (T.restrict S hS).br =
    ⨆ (γ : ℝ) (_ : 1 ≤ γ) (_ : 0 < T.minCut (S.indicator (T.expWeight γ))), ENNReal.ofReal γ := by
  simp only [← minCut_restrict hS]
  rfl

theorem brr_restrict_univ : (T.restrict Set.univ isSubtree_univ).brr = T.brr := by
  rw [brr_restrict]
  simp only [Set.indicator_univ]
  rfl

theorem br_restrict_univ : (T.restrict Set.univ isSubtree_univ).br = T.br := by
  rw [br_restrict]
  simp only [Set.indicator_univ]
  rfl

theorem br_restrict_mono {S' : Set V} (hS : T.IsSubtree S) (hS' : T.IsSubtree S') (h : S ⊆ S') :
    (T.restrict S hS).br ≤ (T.restrict S' hS').br := by
  rw [br_restrict, br_restrict]
  exact iSup_mono fun γ ↦ iSup_mono fun _ ↦ iSup_mono' fun h1 ↦ ⟨h1.trans_le (minCut_mono fun e _ ↦
    Set.indicator_le_indicator_of_subset h (fun _ ↦ zero_le) e), le_rfl⟩

/-! ### Clusters -/

variable (T) in
/-- The cluster of the root, if `O` is the set of open edges: a vertex is connected to the root by
open edges if and only if all edges on its path from the root are open. -/
def cluster (O : Set V) : Set V := {x | ∀ e ∈ T.path x, e ∈ O}

theorem mem_cluster {O : Set V} {x : V} : x ∈ T.cluster O ↔ ∀ e ∈ T.path x, e ∈ O := Iff.rfl

theorem isSubtree_cluster (O : Set V) : T.IsSubtree (T.cluster O) :=
  ⟨fun e he ↦ by simp [T.path_root] at he, fun v hv e he ↦ hv e (T.path_parent_subset v he)⟩

theorem mem_cluster_iff_of_ne_root {O : Set V} {x : V} (hx : x ≠ T.root) :
    x ∈ T.cluster O ↔ T.parent x ∈ T.cluster O ∧ x ∈ O := by
  classical
  rw [mem_cluster, mem_cluster, T.path_of_ne_root hx]
  simp only [Finset.mem_insert, forall_eq_or_imp]
  exact and_comm

/-- The cluster of the root is infinite if and only if it contains a ray. -/
theorem infinite_cluster_iff {O : Set V} :
    (T.cluster O).Infinite ↔ ∃ ξ : T.Ray, ∀ n, ξ (n + 1) ∈ O := by
  constructor
  · intro h
    have h1 : {w | w ∈ T.cluster O ∧ T.IsAnc T.root w}.Infinite := by
      have : {w | w ∈ T.cluster O ∧ T.IsAnc T.root w} = T.cluster O := by
        ext w
        exact ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, T.root_isAnc w⟩⟩
      rwa [this]
    obtain ⟨ξ, -, hξ⟩ := T.exists_ray (isSubtree_cluster O).parent_mem h1
    exact ⟨ξ, fun n ↦ hξ (n + 1) _ (T.self_mem_path (ξ.succ_ne_root n))⟩
  · rintro ⟨ξ, hξ⟩
    have h1 : ∀ n, ξ n ∈ T.cluster O := fun n e he ↦ by
      obtain ⟨k, hk, rfl⟩ := ξ.mem_path_iff.1 he
      rw [Finset.mem_Icc] at hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact hξ m
    refine Set.infinite_of_injective_forall_mem (f := fun n ↦ ξ n) (fun m n h ↦ ?_) h1
    have := congrArg T.level h
    simpa using this

/-- The cluster of the root is infinite if and only if it reaches each level. -/
theorem infinite_cluster_iff_forall_level {O : Set V} :
    (T.cluster O).Infinite ↔ ∀ n, ∃ x ∈ T.levelSet n, x ∈ T.cluster O := by
  constructor
  · intro h n
    by_contra! hc
    refine h ((T.finite_level_lt n).subset fun x hx ↦ ?_)
    by_contra hlt
    exact hc (T.anc x n) (T.mem_levelSet.2 (T.level_anc (not_lt.1 hlt)))
      ((isSubtree_cluster O).mem_of_isAnc (T.anc_isAnc x n) hx)
  · intro h
    choose x hx hx' using h
    refine Set.infinite_of_injective_forall_mem (f := x) (fun m n hmn ↦ ?_) hx'
    rw [← T.mem_levelSet.1 (hx m), hmn, T.mem_levelSet.1 (hx n)]

end RWRETrees.RootedTree
