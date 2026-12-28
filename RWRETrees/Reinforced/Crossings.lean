module

public import RWRETrees.Tree.Basic

/-! # Crossings of the edges by a nearest-neighbour path

* `stepCount a n u v`: the number of steps from `u` to `v` of the path `a` up to time `n`.
* `traversals a n u v`: the number `Ξ_n({u, v}) = ∑_{k < n} 1{{a_k, a_{k+1}} = {u, v}}` of traversals
  of the edge `{u, v}` up to time `n`.
* `traversals_eq`: at the first visit to `x ≠ ρ` the path arrives from the parent of `x`, and between
  two consecutive visits to `x` it leaves and returns along the same edge. Hence, for a path from the
  root with `a_n = x` and for a neighbour `y` of `x`, `Ξ_n({x, y})` is twice the number of steps from
  `x` to `y`, plus one if `y` is the parent of `x`.
-/

@[expose] public section

open Finset

namespace RWRETrees

variable {V : Type*}

open scoped Classical in
/-- The number of steps from `u` to `v` of the path `a` up to time `n`. -/
noncomputable def stepCount (a : ℕ → V) (n : ℕ) (u v : V) : ℕ :=
  #{k ∈ range n | a k = u ∧ a (k + 1) = v}

open scoped Classical in
/-- The number `Ξ_n({u, v})` of traversals of the edge `{u, v}`, in either direction, up to time
`n`. -/
noncomputable def traversals (a : ℕ → V) (n : ℕ) (u v : V) : ℕ :=
  #{k ∈ range n | s(a k, a (k + 1)) = s(u, v)}

theorem stepCount_zero (a : ℕ → V) (u v : V) : stepCount a 0 u v = 0 := by simp [stepCount]

open scoped Classical in
theorem stepCount_succ (a : ℕ → V) (n : ℕ) (u v : V) :
    stepCount a (n + 1) u v = stepCount a n u v + if a n = u ∧ a (n + 1) = v then 1 else 0 := by
  rw [stepCount, stepCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

theorem traversals_eq_add (a : ℕ → V) (n : ℕ) {u v : V} (h : u ≠ v) :
    traversals a n u v = stepCount a n u v + stepCount a n v u := by
  classical
  rw [traversals, stepCount, stepCount, ← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, Sym2.eq_iff, ← and_or_left]
  · rw [Finset.disjoint_filter]
    rintro k _ ⟨h1, _⟩ ⟨h2, _⟩
    exact h (h1.symm.trans h2)

theorem stepCount_congr {a b : ℕ → V} {n : ℕ} (h : ∀ k ≤ n, a k = b k) (u v : V) :
    stepCount a n u v = stepCount b n u v := by
  classical
  rw [stepCount, stepCount]
  congr 1
  refine Finset.filter_congr fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [h k hk'.le, h (k + 1) hk']

theorem traversals_congr {a b : ℕ → V} {n : ℕ} (h : ∀ k ≤ n, a k = b k) (u v : V) :
    traversals a n u v = traversals b n u v := by
  classical
  rw [traversals, traversals]
  congr 1
  refine Finset.filter_congr fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [h k hk'.le, h (k + 1) hk']

variable {T : RootedTree V}

open scoped Classical in
/-- A nearest-neighbour path from the root crosses the edge `{v⁻¹, v}` alternately in the two
directions, first from `v⁻¹` to `v`. Hence the numbers of steps in the two directions differ by one if
the path is currently in the subtree above `v`, and they are equal otherwise. -/
theorem stepCount_parent_eq {a : ℕ → V} (h0 : a 0 = T.root) {n : ℕ}
    (ha : ∀ k < n, a (k + 1) ∈ T.nbrs (a k)) {v : V} (hv : v ≠ T.root) :
    stepCount a n (T.parent v) v =
      stepCount a n v (T.parent v) + if T.IsAnc v (a n) then 1 else 0 := by
  induction n with
  | zero =>
    have h1 : ¬T.IsAnc v (a 0) := by
      rw [h0, T.isAnc_root_iff]
      exact hv
    rw [stepCount_zero, stepCount_zero, if_neg h1]
  | succ n ih =>
    have h1 := ih fun k hk ↦ ha k (hk.trans (Nat.lt_succ_self n))
    rw [stepCount_succ, stepCount_succ, h1]
    rcases T.mem_nbrs.1 (ha n (Nat.lt_succ_self n)) with ⟨h2, h3⟩ | h2
    · -- a step to the parent
      have h4 : ¬(a n = T.parent v ∧ a (n + 1) = v) := by
        rintro ⟨h5, h6⟩
        rw [h3, h5] at h6
        have h7 := T.level_parent_add_one hv
        have h8 := T.level_parent (T.parent v)
        rw [h6] at h8
        omega
      have h5 : (a n = v ∧ a (n + 1) = T.parent v) ↔ v = a n := by
        constructor
        · exact fun h ↦ h.1.symm
        · rintro rfl
          exact ⟨rfl, h3⟩
      have h6 : T.IsAnc v (a n) ↔ v = a n ∨ T.IsAnc v (a (n + 1)) := by
        rw [h3]
        exact T.isAnc_iff_eq_or_parent h2
      have h7 : v = a n → ¬T.IsAnc v (a (n + 1)) := by
        intro h8 h9
        have h10 := h9.level_le
        have h11 := T.level_parent_add_one h2
        rw [h3, h8] at h10
        omega
      rw [if_neg h4]
      by_cases h8 : v = a n
      · rw [if_pos (h6.2 (Or.inl h8)), if_pos (h5.2 h8), if_neg (h7 h8)]
      · rw [if_neg fun h ↦ h8 (h5.1 h), if_congr (h6.trans (or_iff_right h8)) rfl rfl]
        ring
    · -- a step to a child
      have h3 := T.parent_of_mem_children h2
      have h2' := T.ne_root_of_mem_children h2
      have h4 : ¬(a n = v ∧ a (n + 1) = T.parent v) := by
        rintro ⟨h5, h6⟩
        have h7 := T.level_parent_add_one hv
        have h8 := T.level_of_mem_children h2
        rw [h6, h5] at h8
        omega
      have h5 : (a n = T.parent v ∧ a (n + 1) = v) ↔ v = a (n + 1) := by
        constructor
        · exact fun h ↦ h.2.symm
        · rintro rfl
          exact ⟨h3.symm, rfl⟩
      have h6 : T.IsAnc v (a (n + 1)) ↔ v = a (n + 1) ∨ T.IsAnc v (a n) := by
        rw [T.isAnc_iff_eq_or_parent h2', h3]
      have h7 : v = a (n + 1) → ¬T.IsAnc v (a n) := by
        intro h8 h9
        have h10 := h9.level_le
        have h11 := T.level_of_mem_children h2
        rw [h8] at h10
        omega
      rw [if_neg h4]
      by_cases h8 : v = a (n + 1)
      · rw [if_pos (h6.2 (Or.inl h8)), if_pos (h5.2 h8), if_neg (h7 h8)]
      · rw [if_neg fun h ↦ h8 (h5.1 h), if_congr (h6.trans (or_iff_right h8)) rfl rfl]
        ring

open scoped Classical in
/-- The relation between the number of traversals of the edges at the current position `x = a_n` and
the numbers of steps from `x` to its neighbours. -/
theorem traversals_eq {a : ℕ → V} (h0 : a 0 = T.root) {n : ℕ}
    (ha : ∀ k < n, a (k + 1) ∈ T.nbrs (a k)) {y : V} (hy : y ∈ T.nbrs (a n)) :
    traversals a n (a n) y = 2 * stepCount a n (a n) y + if y = T.parent (a n) then 1 else 0 := by
  rw [traversals_eq_add a n (T.ne_of_mem_nbrs hy).symm]
  rcases T.mem_nbrs.1 hy with ⟨h1, rfl⟩ | h1
  · rw [stepCount_parent_eq h0 ha h1, if_pos (T.isAnc_refl _), if_pos rfl]
    ring
  · have h2 := T.parent_of_mem_children h1
    have h3 := stepCount_parent_eq h0 ha (T.ne_root_of_mem_children h1)
    have h4 : ¬T.IsAnc y (a n) := fun h ↦ by
      have h5 := h.level_le
      have h6 := T.level_of_mem_children h1
      omega
    have h5 : y ≠ T.parent (a n) := fun h ↦ T.parent_notMem_children (a n) (h ▸ h1)
    rw [h2, if_neg h4, add_zero] at h3
    rw [← h3, if_neg h5]
    ring

end RWRETrees
