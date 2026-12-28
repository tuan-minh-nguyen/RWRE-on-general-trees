module

public import RWRETrees.Tree.Basic

/-! # The last common vertex of two paths

* `RootedTree.meet x y`: the last common vertex `x ∧ y` of the paths from the root to `x` and `y`.
* `RootedTree.isAnc_meet_iff`: the common ancestors of `x` and `y` are the ancestors of `x ∧ y`.
-/

@[expose] public section

open Finset

namespace RWRETrees.RootedTree

variable {V : Type*} (T : RootedTree V)

open scoped Classical in
/-- The last common vertex `x ∧ y` of the paths from the root to `x` and to `y`. -/
noncomputable def meet (x y : V) : V :=
  T.anc x (Nat.findGreatest (fun k ↦ T.anc x k = T.anc y k) (min (T.level x) (T.level y)))

theorem meet_isAnc_left (x y : V) : T.IsAnc (T.meet x y) x := T.anc_isAnc _ _

theorem meet_eq_anc_right (x y : V) : ∃ k, k ≤ T.level x ∧ k ≤ T.level y ∧ T.meet x y = T.anc x k ∧
    T.meet x y = T.anc y k := by
  classical
  set n := min (T.level x) (T.level y) with hn
  set k := Nat.findGreatest (fun k ↦ T.anc x k = T.anc y k) n with hk
  have h1 : k ≤ n := Nat.findGreatest_le n
  have h2 : T.anc x k = T.anc y k :=
    Nat.findGreatest_spec (P := fun k ↦ T.anc x k = T.anc y k) (Nat.zero_le n) (by simp)
  exact ⟨k, h1.trans (min_le_left _ _), h1.trans (min_le_right _ _), rfl, h2⟩

theorem meet_isAnc_right (x y : V) : T.IsAnc (T.meet x y) y := by
  obtain ⟨k, -, -, -, h⟩ := T.meet_eq_anc_right x y
  rw [h]
  exact T.anc_isAnc _ _

variable {T} in
theorem isAnc_meet {u x y : V} (hx : T.IsAnc u x) (hy : T.IsAnc u y) : T.IsAnc u (T.meet x y) := by
  classical
  have h1 : T.level u ≤ min (T.level x) (T.level y) := le_min hx.1 hy.1
  have h2 : T.level u ≤ Nat.findGreatest (fun k ↦ T.anc x k = T.anc y k)
      (min (T.level x) (T.level y)) := Nat.le_findGreatest h1 (by rw [hx.2, hy.2])
  refine hx.of_level_le (T.meet_isAnc_left x y) ?_
  rw [meet, T.level_anc ((Nat.findGreatest_le _).trans (min_le_left _ _))]
  exact h2

theorem isAnc_meet_iff {u x y : V} : T.IsAnc u (T.meet x y) ↔ T.IsAnc u x ∧ T.IsAnc u y :=
  ⟨fun h ↦ ⟨h.trans (T.meet_isAnc_left x y), h.trans (T.meet_isAnc_right x y)⟩,
    fun h ↦ isAnc_meet h.1 h.2⟩

theorem path_meet [DecidableEq V] (x y : V) : T.path (T.meet x y) = T.path x ∩ T.path y := by
  ext u
  rw [Finset.mem_inter, T.mem_path, T.mem_path, T.mem_path, T.isAnc_meet_iff]
  tauto

variable {T} in
theorem meet_eq_left {x y : V} (h : T.IsAnc x y) : T.meet x y = x :=
  (T.meet_isAnc_left x y).antisymm (isAnc_meet (T.isAnc_refl x) h)

variable {T} in
theorem meet_eq_right {x y : V} (h : T.IsAnc y x) : T.meet x y = y :=
  (T.meet_isAnc_right x y).antisymm (isAnc_meet h (T.isAnc_refl y))

end RWRETrees.RootedTree
