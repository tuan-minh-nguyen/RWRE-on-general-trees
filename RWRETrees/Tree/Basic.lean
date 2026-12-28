module

public import Mathlib

/-! # Rooted trees

A locally finite tree `𝒯 = (V, E)` with root `ρ` is described by its parent map `v ↦ v⁻¹`, by the
distance `|v|` of a vertex to the root, and by the finite sets of children. An edge `{v⁻¹, v}` is
identified with its lower endpoint `v ≠ ρ`, so that `|e| = |v|`; a sum over edges is a sum over
vertices different from the root. The file `RWRETrees/Tree/Graph.lean` shows that every locally
finite tree in the sense of `SimpleGraph.IsTree`, with a vertex chosen as the root, is of this form.

* `RootedTree`: rooted trees.
* `RootedTree.anc v k`: the ancestor of `v` at level `k`.
* `RootedTree.IsAnc u v`: the vertex `u` lies on the path from the root to `v`, written `u ≤ v` in
  the paper.
* `RootedTree.path v`: the set `𝒫_v` of edges on the path from the root to `v`.
* `RootedTree.levelSet n`: the vertices at distance `n` from the root. -/

@[expose] public section

open Finset

namespace RWRETrees

/-- A locally finite rooted tree, given by the parent of every vertex, the distance to the root and
the finite sets of children. The parent of the root is the root by convention. -/
structure RootedTree (V : Type*) where
  /-- The root `ρ`. -/
  root : V
  /-- The parent `v⁻¹` of `v`. -/
  parent : V → V
  /-- The distance `|v|` of `v` to the root. -/
  level : V → ℕ
  /-- The children of `v`. -/
  children : V → Finset V
  parent_root : parent root = root
  level_root : level root = 0
  level_parent_add_one : ∀ {v : V}, v ≠ root → level (parent v) + 1 = level v
  mem_children : ∀ {v w : V}, w ∈ children v ↔ w ≠ root ∧ parent w = v

namespace RootedTree

variable {V : Type*} (T : RootedTree V)

attribute [simp] parent_root level_root

/-! ### Levels -/

variable {T} in
theorem ne_root_of_mem_children {v w : V} (h : w ∈ T.children v) : w ≠ T.root :=
  (T.mem_children.1 h).1

variable {T} in
theorem parent_of_mem_children {v w : V} (h : w ∈ T.children v) : T.parent w = v :=
  (T.mem_children.1 h).2

theorem mem_children_parent {v : V} (h : v ≠ T.root) : v ∈ T.children (T.parent v) :=
  T.mem_children.2 ⟨h, rfl⟩

@[simp]
theorem level_eq_zero_iff {v : V} : T.level v = 0 ↔ v = T.root := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, T.level_root]⟩
  by_contra hv
  have := T.level_parent_add_one hv
  omega

theorem level_pos_iff {v : V} : 0 < T.level v ↔ v ≠ T.root := by
  rw [Nat.pos_iff_ne_zero, Ne, level_eq_zero_iff]

theorem level_parent (v : V) : T.level (T.parent v) = T.level v - 1 := by
  by_cases hv : v = T.root
  · simp [hv]
  · have := T.level_parent_add_one hv
    omega

variable {T} in
theorem level_of_mem_children {v w : V} (h : w ∈ T.children v) : T.level w = T.level v + 1 := by
  rw [← T.level_parent_add_one (ne_root_of_mem_children h), parent_of_mem_children h]

theorem parent_notMem_children (v : V) : T.parent v ∉ T.children v := by
  intro h
  have h1 := level_of_mem_children h
  rw [T.level_parent] at h1
  omega

theorem notMem_children_self (v : V) : v ∉ T.children v := by
  intro h
  have := level_of_mem_children h
  omega

/-- Induction along the tree: from the parent to the child. -/
@[elab_as_elim]
theorem induction {motive : V → Prop} (root : motive T.root)
    (step : ∀ v, v ≠ T.root → motive (T.parent v) → motive v) (v : V) : motive v := by
  induction hn : T.level v generalizing v with
  | zero => rwa [T.level_eq_zero_iff.1 hn]
  | succ n ih =>
    have hv : v ≠ T.root := T.level_pos_iff.1 (by omega)
    refine step v hv (ih _ ?_)
    have := T.level_parent_add_one hv
    omega

/-! ### Ancestors -/

theorem level_iterate_parent (v : V) (k : ℕ) : T.level (T.parent^[k] v) = T.level v - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', T.level_parent, ih]; omega

theorem iterate_parent_level (v : V) : T.parent^[T.level v] v = T.root := by
  rw [← T.level_eq_zero_iff, T.level_iterate_parent, Nat.sub_self]

/-- The ancestor of `v` at level `k`, for `k ≤ |v|`. -/
def anc (v : V) (k : ℕ) : V := T.parent^[T.level v - k] v

theorem level_anc {v : V} {k : ℕ} (h : k ≤ T.level v) : T.level (T.anc v k) = k := by
  rw [anc, T.level_iterate_parent]
  omega

@[simp]
theorem anc_level (v : V) : T.anc v (T.level v) = v := by simp [anc]

@[simp]
theorem anc_zero (v : V) : T.anc v 0 = T.root := by simp [anc, T.iterate_parent_level]

theorem anc_of_le {v : V} {k : ℕ} (h : T.level v ≤ k) : T.anc v k = v := by
  simp [anc, Nat.sub_eq_zero_of_le h]

theorem anc_ne_root {v : V} {k : ℕ} (hk : 0 < k) (h : k ≤ T.level v) : T.anc v k ≠ T.root := by
  rw [← T.level_pos_iff, T.level_anc h]
  exact hk

theorem parent_anc {v : V} {k : ℕ} (h : k < T.level v) :
    T.parent (T.anc v (k + 1)) = T.anc v k := by
  rw [anc, anc, ← Function.iterate_succ_apply' T.parent]
  congr 1
  omega

theorem anc_parent {v : V} {k : ℕ} (h : k < T.level v) : T.anc (T.parent v) k = T.anc v k := by
  rw [anc, anc, T.level_parent, ← Function.iterate_succ_apply T.parent]
  congr 1
  omega

theorem anc_anc {v : V} {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T.level v) :
    T.anc (T.anc v k) j = T.anc v j := by
  rw [anc, T.level_anc hk, anc, anc, ← Function.iterate_add_apply]
  congr 1
  omega

theorem anc_of_mem_children {v w : V} (h : w ∈ T.children v) {k : ℕ} (hk : k ≤ T.level v) :
    T.anc w k = T.anc v k := by
  have h1 := level_of_mem_children h
  rw [← T.anc_parent (by omega), parent_of_mem_children h]

/-- The vertex `u` lies on the path from the root to `v`; the paper writes `u ≤ v`. -/
def IsAnc (u v : V) : Prop := T.level u ≤ T.level v ∧ T.anc v (T.level u) = u

variable {T} in
theorem IsAnc.level_le {u v : V} (h : T.IsAnc u v) : T.level u ≤ T.level v := h.1

variable {T} in
theorem IsAnc.anc_eq {u v : V} (h : T.IsAnc u v) : T.anc v (T.level u) = u := h.2

@[refl]
theorem isAnc_refl (v : V) : T.IsAnc v v := ⟨le_rfl, T.anc_level v⟩

theorem root_isAnc (v : V) : T.IsAnc T.root v := ⟨by simp, by simp⟩

theorem anc_isAnc (v : V) (k : ℕ) : T.IsAnc (T.anc v k) v := by
  rcases le_total k (T.level v) with h | h
  · refine ⟨by rwa [T.level_anc h], ?_⟩
    rw [T.level_anc h]
  · rw [T.anc_of_le h]

theorem parent_isAnc (v : V) : T.IsAnc (T.parent v) v := by
  by_cases hv : v = T.root
  · rw [hv, T.parent_root]
  · have h := T.level_parent_add_one hv
    refine ⟨by omega, ?_⟩
    rw [← T.anc_parent (by omega), T.anc_level]

variable {T} in
theorem isAnc_of_mem_children {v w : V} (h : w ∈ T.children v) : T.IsAnc v w := by
  have := T.parent_isAnc w
  rwa [parent_of_mem_children h] at this

variable {T} in
@[trans]
theorem IsAnc.trans {u v w : V} (h1 : T.IsAnc u v) (h2 : T.IsAnc v w) : T.IsAnc u w := by
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← T.anc_anc h1.1 h2.1, h2.2, h1.2]

variable {T} in
theorem IsAnc.antisymm {u v : V} (h1 : T.IsAnc u v) (h2 : T.IsAnc v u) : u = v := by
  have h : T.level u = T.level v := le_antisymm h1.1 h2.1
  rw [← h1.2, h, T.anc_level]

variable {T} in
theorem IsAnc.eq_of_level_eq {u v : V} (h : T.IsAnc u v) (hl : T.level u = T.level v) : u = v := by
  rw [← h.2, hl, T.anc_level]

variable {T} in
theorem IsAnc.eq_of_level_le {u v : V} (h : T.IsAnc u v) (hl : T.level v ≤ T.level u) : u = v :=
  h.eq_of_level_eq (le_antisymm h.1 hl)

variable {T} in
/-- Two ancestors of the same vertex are comparable. -/
theorem IsAnc.of_level_le {u v w : V} (hu : T.IsAnc u w) (hv : T.IsAnc v w)
    (h : T.level u ≤ T.level v) : T.IsAnc u v := by
  refine ⟨h, ?_⟩
  conv_lhs => rw [← hv.2]
  rw [T.anc_anc h hv.1, hu.2]

variable {T} in
theorem IsAnc.isAnc_parent {u v : V} (h : T.IsAnc u v) (hne : u ≠ v) : T.IsAnc u (T.parent v) := by
  have hv : v ≠ T.root := by
    rintro rfl
    exact hne (h.eq_of_level_le (by simp))
  refine h.of_level_le (T.parent_isAnc v) ?_
  have h1 : T.level u ≠ T.level v := fun h' ↦ hne (h.eq_of_level_eq h')
  have h2 := T.level_parent_add_one hv
  have h3 := h.1
  omega

theorem isAnc_iff_eq_or_parent {u v : V} (hv : v ≠ T.root) :
    T.IsAnc u v ↔ u = v ∨ T.IsAnc u (T.parent v) := by
  constructor
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (h.isAnc_parent huv)
  · rintro (rfl | h)
    · exact T.isAnc_refl u
    · exact h.trans (T.parent_isAnc v)

theorem isAnc_root_iff {u : V} : T.IsAnc u T.root ↔ u = T.root := by
  constructor
  · intro h
    exact h.eq_of_level_le (by simp)
  · rintro rfl
    exact T.isAnc_refl _

variable {T} in
theorem IsAnc.anc_eq_anc {u v : V} (h : T.IsAnc u v) {k : ℕ} (hk : k ≤ T.level u) :
    T.anc v k = T.anc u k := by
  conv_rhs => rw [← h.2]
  rw [T.anc_anc hk h.1]

/-- A strict descendant of `u` is a descendant of a child of `u`. -/
theorem IsAnc.exists_mem_children {T : RootedTree V} {u v : V} (h : T.IsAnc u v) (hne : u ≠ v) :
    ∃ w ∈ T.children u, T.IsAnc w v := by
  have h1 : T.level u < T.level v :=
    lt_of_le_of_ne h.1 fun h' ↦ hne (h.eq_of_level_eq h')
  refine ⟨T.anc v (T.level u + 1), T.mem_children.2 ⟨T.anc_ne_root (by omega) h1, ?_⟩,
    T.anc_isAnc v _⟩
  rw [T.parent_anc h1, h.2]

/-! ### The path from the root -/

open scoped Classical in
/-- The set `𝒫_v` of the edges on the path from the root to `v`; each edge is given by its lower
endpoint. -/
noncomputable def path (v : V) : Finset V := (Icc 1 (T.level v)).image (T.anc v)

theorem mem_path {u v : V} : u ∈ T.path v ↔ u ≠ T.root ∧ T.IsAnc u v := by
  classical
  simp only [path, mem_image, mem_Icc]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨T.anc_ne_root h1 h2, T.anc_isAnc v k⟩
  · rintro ⟨h1, h2⟩
    exact ⟨T.level u, ⟨T.level_pos_iff.2 h1, h2.1⟩, h2.2⟩

@[simp]
theorem path_root : T.path T.root = ∅ := by simp [path]

theorem self_mem_path {v : V} (hv : v ≠ T.root) : v ∈ T.path v :=
  T.mem_path.2 ⟨hv, T.isAnc_refl v⟩

theorem root_notMem_path (v : V) : T.root ∉ T.path v := fun h ↦ (T.mem_path.1 h).1 rfl

theorem notMem_path_parent {v : V} (hv : v ≠ T.root) : v ∉ T.path (T.parent v) := by
  intro h
  have h1 := (T.mem_path.1 h).2.1
  have h2 := T.level_parent_add_one hv
  omega

open scoped Classical in
theorem path_of_ne_root {v : V} (hv : v ≠ T.root) :
    T.path v = insert v (T.path (T.parent v)) := by
  ext u
  rw [mem_insert, mem_path, mem_path, T.isAnc_iff_eq_or_parent hv]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨hv, Or.inl rfl⟩
    · exact ⟨h1, Or.inr h2⟩

variable {T} in
theorem IsAnc.path_subset {u v : V} (h : T.IsAnc u v) : T.path u ⊆ T.path v := by
  intro w hw
  rw [mem_path] at hw ⊢
  exact ⟨hw.1, hw.2.trans h⟩

theorem path_parent_subset (v : V) : T.path (T.parent v) ⊆ T.path v :=
  (T.parent_isAnc v).path_subset

theorem path_subset_of_mem {u v : V} (h : u ∈ T.path v) : T.path u ⊆ T.path v :=
  (T.mem_path.1 h).2.path_subset

theorem anc_injOn (v : V) : Set.InjOn (T.anc v) (Icc 1 (T.level v)) := by
  intro j hj k hk h
  rw [Finset.mem_coe, mem_Icc] at hj hk
  rw [← T.level_anc hj.2, h, T.level_anc hk.2]

@[simp]
theorem card_path (v : V) : #(T.path v) = T.level v := by
  classical
  rw [path, card_image_of_injOn (T.anc_injOn v), Nat.card_Icc, Nat.add_sub_cancel]

section BigOperators

variable {M : Type*} [CommMonoid M]

@[to_additive]
theorem prod_path_of_ne_root {v : V} (hv : v ≠ T.root) (f : V → M) :
    ∏ u ∈ T.path v, f u = (∏ u ∈ T.path (T.parent v), f u) * f v := by
  classical
  rw [T.path_of_ne_root hv, prod_insert (T.notMem_path_parent hv), mul_comm]

/-- A product over the path to `v`, by levels. -/
@[to_additive /-- A sum over the path to `v`, by levels. -/]
theorem prod_path_eq_prod_Icc (v : V) (f : V → M) :
    ∏ u ∈ T.path v, f u = ∏ k ∈ Icc 1 (T.level v), f (T.anc v k) := by
  classical
  rw [path, prod_image (T.anc_injOn v)]

@[to_additive]
theorem prod_path_of_mem_children {v w : V} (h : w ∈ T.children v) (f : V → M) :
    ∏ u ∈ T.path w, f u = (∏ u ∈ T.path v, f u) * f w := by
  rw [T.prod_path_of_ne_root (ne_root_of_mem_children h), parent_of_mem_children h]

end BigOperators

/-! ### The vertices at a given level -/

theorem children_disjoint {u v : V} (h : u ≠ v) : Disjoint (T.children u) (T.children v) := by
  rw [Finset.disjoint_left]
  intro w hu hv
  exact h ((parent_of_mem_children hu).symm.trans (parent_of_mem_children hv))

theorem pairwiseDisjoint_children (s : Set V) : s.PairwiseDisjoint T.children :=
  fun _ _ _ _ h ↦ T.children_disjoint h

/-- The set of the vertices at distance `n` from the root. -/
def levelSet : ℕ → Finset V
  | 0 => {T.root}
  | n + 1 => (levelSet n).disjiUnion T.children (T.pairwiseDisjoint_children _)

@[simp]
theorem levelSet_zero : T.levelSet 0 = {T.root} := rfl

theorem levelSet_succ (n : ℕ) : T.levelSet (n + 1) =
    (T.levelSet n).disjiUnion T.children (T.pairwiseDisjoint_children _) := rfl

@[simp]
theorem mem_levelSet {n : ℕ} {v : V} : v ∈ T.levelSet n ↔ T.level v = n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [levelSet_succ, mem_disjiUnion]
    constructor
    · rintro ⟨u, hu, hv⟩
      rw [level_of_mem_children hv, ih.1 hu]
    · intro h
      have hv : v ≠ T.root := T.level_pos_iff.1 (by omega)
      refine ⟨T.parent v, ih.2 ?_, T.mem_children_parent hv⟩
      have := T.level_parent_add_one hv
      omega

theorem levelSet_one : T.levelSet 1 = T.children T.root := by
  ext v
  rw [mem_levelSet]
  constructor
  · intro h
    have hv : v ≠ T.root := T.level_pos_iff.1 (by omega)
    refine T.mem_children.2 ⟨hv, T.level_eq_zero_iff.1 ?_⟩
    have := T.level_parent_add_one hv
    omega
  · intro h
    rw [level_of_mem_children h, T.level_root]

@[to_additive]
theorem prod_levelSet_succ {M : Type*} [CommMonoid M] (n : ℕ) (f : V → M) :
    ∏ w ∈ T.levelSet (n + 1), f w = ∏ v ∈ T.levelSet n, ∏ w ∈ T.children v, f w := by
  rw [levelSet_succ, prod_disjiUnion]

include T in
/-- A locally finite tree is countable. -/
theorem countable : Countable V := by
  have h : (Set.univ : Set V) = ⋃ n, (T.levelSet n : Set V) := by
    ext v
    simp
  rw [← Set.countable_univ_iff, h]
  exact Set.countable_iUnion fun n ↦ (T.levelSet n).countable_toSet

theorem finite_level_le (n : ℕ) : {v : V | T.level v ≤ n}.Finite := by
  have h : {v : V | T.level v ≤ n} = ⋃ k ∈ Iic n, (T.levelSet k : Set V) := by
    ext v
    simp
  rw [h]
  exact (Iic n).finite_toSet.biUnion fun k _ ↦ (T.levelSet k).finite_toSet

theorem finite_level_lt (n : ℕ) : {v : V | T.level v < n}.Finite :=
  (T.finite_level_le n).subset fun _ h ↦ Nat.le_of_lt h

/-! ### Neighbours -/

open scoped Classical in
/-- The set `𝒩_v` of the neighbours of `v`: the children of `v` and, if `v ≠ ρ`, the parent. -/
noncomputable def nbrs (v : V) : Finset V :=
  if v = T.root then T.children v else insert (T.parent v) (T.children v)

theorem nbrs_root : T.nbrs T.root = T.children T.root := by simp [nbrs]

theorem mem_nbrs {u v : V} :
    u ∈ T.nbrs v ↔ (v ≠ T.root ∧ u = T.parent v) ∨ u ∈ T.children v := by
  classical
  rw [nbrs]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem mem_nbrs_of_mem_children {u v : V} (h : u ∈ T.children v) : u ∈ T.nbrs v :=
  T.mem_nbrs.2 (Or.inr h)

theorem parent_mem_nbrs {v : V} (h : v ≠ T.root) : T.parent v ∈ T.nbrs v :=
  T.mem_nbrs.2 (Or.inl ⟨h, rfl⟩)

theorem mem_nbrs_comm {u v : V} : u ∈ T.nbrs v ↔ v ∈ T.nbrs u := by
  rw [mem_nbrs, mem_nbrs, T.mem_children, T.mem_children]
  constructor <;>
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2.symm⟩
    · exact Or.inl ⟨h1, h2.symm⟩

theorem ne_of_mem_nbrs {u v : V} (h : u ∈ T.nbrs v) : u ≠ v := by
  rintro rfl
  rcases T.mem_nbrs.1 h with ⟨h1, h2⟩ | h1
  · have h3 := T.level_parent_add_one h1
    rw [← h2] at h3
    omega
  · exact T.notMem_children_self u h1

@[to_additive]
theorem prod_nbrs_of_ne_root {M : Type*} [CommMonoid M] {v : V} (hv : v ≠ T.root) (f : V → M) :
    ∏ u ∈ T.nbrs v, f u = f (T.parent v) * ∏ u ∈ T.children v, f u := by
  classical
  rw [nbrs, if_neg hv, prod_insert (T.parent_notMem_children v)]

/-! ### Infinite trees -/

theorem levelSet_nonempty [Infinite V] (n : ℕ) : (T.levelSet n).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  refine Set.infinite_univ (α := V) ((T.finite_level_lt n).subset fun v _ ↦ ?_)
  by_contra hv
  have h1 : T.anc v n ∈ T.levelSet n := T.mem_levelSet.2 (T.level_anc (not_lt.1 hv))
  rw [h] at h1
  exact Finset.notMem_empty _ h1

/-- In an infinite tree each vertex has a neighbour. -/
theorem nbrs_nonempty [Infinite V] (v : V) : (T.nbrs v).Nonempty := by
  by_cases hv : v = T.root
  · subst hv
    rw [T.nbrs_root, ← T.levelSet_one]
    exact T.levelSet_nonempty 1
  · exact ⟨_, T.parent_mem_nbrs hv⟩

/-- The number `M_n` of vertices at distance `n` from the root. -/
def levelCard (n : ℕ) : ℕ := #(T.levelSet n)

theorem levelCard_pos [Infinite V] (n : ℕ) : 0 < T.levelCard n :=
  Finset.card_pos.2 (T.levelSet_nonempty n)

end RootedTree

end RWRETrees
