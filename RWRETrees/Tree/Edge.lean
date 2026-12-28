module

public import RWRETrees.Tree.Basic

/-! # Sums over the edges of a tree

The edges of a rooted tree are identified with their lower endpoints, that is, with the vertices
other than the root. -/

@[expose] public section

open scoped ENNReal

namespace RWRETrees.RootedTree

variable {V : Type*} (T : RootedTree V)

/-- The edges of the tree, identified with their lower endpoints. -/
abbrev Edge : Type _ := {v : V // v ≠ T.root}

theorem tsum_edge (f : V → ℝ≥0∞) :
    ∑' e : T.Edge, f e = ∑' v, {v | v ≠ T.root}.indicator f v := tsum_subtype _ f

theorem tsum_sum_children (f : V → ℝ≥0∞) :
    ∑' v, ∑ w ∈ T.children v, f w = ∑' e : T.Edge, f e := by
  classical
  have h1 : ∀ v, ∑ w ∈ T.children v, f w = ∑' w, if w ∈ T.children v then f w else 0 := by
    intro v
    rw [tsum_eq_sum (s := T.children v) fun w hw ↦ if_neg hw]
    exact Finset.sum_congr rfl fun w hw ↦ (if_pos hw).symm
  simp only [h1]
  rw [ENNReal.tsum_comm, tsum_edge]
  refine tsum_congr fun w ↦ ?_
  by_cases hw : w = T.root
  · rw [Set.indicator_of_notMem (by simpa using hw)]
    simp [T.mem_children, hw]
  · rw [Set.indicator_of_mem hw, tsum_eq_single (T.parent w), if_pos (T.mem_children_parent hw)]
    intro v hv
    exact if_neg fun h ↦ hv (T.parent_of_mem_children h).symm

theorem summable_edge_iff {f : V → ℝ} (hf : ∀ v, v ≠ T.root → 0 ≤ f v) :
    Summable (fun e : T.Edge ↦ f e) ↔ ∑' e : T.Edge, ENNReal.ofReal (f e) ≠ ∞ := by
  refine ⟨fun h ↦ h.tsum_ofReal_ne_top, fun h ↦ ?_⟩
  refine (ENNReal.summable_toReal h).congr fun e ↦ ?_
  exact ENNReal.toReal_ofReal (hf e e.2)

theorem sum_path_le_tsum_edge (f : V → ℝ≥0∞) (v : V) :
    ∑ σ ∈ T.path v, f σ ≤ ∑' e : T.Edge, f e := by
  rw [tsum_edge]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (T.path v))
  exact Finset.sum_congr rfl fun σ hσ ↦ (Set.indicator_of_mem (T.mem_path.1 hσ).1 _).symm

/-- Sums over the edges, level by level. -/
theorem tsum_edge_eq_tsum_levelSet (f : V → ℝ≥0∞) :
    ∑' e : T.Edge, f e = ∑' n : ℕ, ∑ v ∈ T.levelSet (n + 1), f v := by
  rw [← T.tsum_sum_children]
  have h1 : ∀ n, ∑ v ∈ T.levelSet (n + 1), f v =
      ∑ v ∈ T.levelSet n, ∑ w ∈ T.children v, f w := fun n ↦ T.sum_levelSet_succ n f
  simp only [h1]
  set g : V → ℝ≥0∞ := fun v ↦ ∑ w ∈ T.children v, f w
  have h2 : ∀ n, ∑ v ∈ T.levelSet n, g v = ∑' v, (T.levelSet n : Set V).indicator g v := by
    intro n
    rw [tsum_eq_sum (s := T.levelSet n) fun v hv ↦ Set.indicator_of_notMem (by simpa using hv) _]
    exact Finset.sum_congr rfl fun v hv ↦ (Set.indicator_of_mem (by simpa using hv) _).symm
  simp only [h2]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v ↦ ?_
  rw [tsum_eq_single (T.level v), Set.indicator_of_mem (by simp [T.mem_levelSet])]
  intro n hn
  exact Set.indicator_of_notMem (by simpa [T.mem_levelSet] using Ne.symm hn) _

end RWRETrees.RootedTree
