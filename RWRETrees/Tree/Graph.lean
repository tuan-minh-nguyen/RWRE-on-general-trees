module

public import RWRETrees.Tree.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Trees as graphs

The manuscript considers an infinite locally finite tree `𝒯 = (V, E)` with a root `ρ`. In Mathlib this
is a graph `G : SimpleGraph V` with `G.IsTree` and `G.LocallyFinite`, and the distance `|v|` is
`G.dist ρ v`.

* `existsUnique_parent`: each vertex `v ≠ ρ` has exactly one neighbour `v⁻¹` with
  `|v| = |v⁻¹| + 1`.
* `RootedTree.ofGraph`: the rooted tree given by `G` and `ρ`.
* `RootedTree.nbrs_ofGraph`: its neighbours are the neighbours in the graph `G`.
* `RootedTree.isTree_of_adj_iff`: conversely, the graph defined by the neighbours of a rooted tree is a
  tree, and `RootedTree.dist_eq_level`: its distance to the root is `|v|`. -/

@[expose] public section

open Finset

namespace RWRETrees

variable {V : Type*} {G : SimpleGraph V}

/-- In a tree each vertex `v ≠ ρ` has exactly one neighbour that is closer to `ρ`. -/
theorem existsUnique_parent (hG : G.IsTree) {ρ v : V} (hv : v ≠ ρ) :
    ∃! u, G.Adj u v ∧ G.dist ρ v = G.dist ρ u + 1 := by
  -- each such neighbour is the last but one vertex of the path from `ρ` to `v`
  obtain ⟨p, hp, hp'⟩ := hG.connected.exists_path_of_dist ρ v
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
  have huniq : ∀ u, G.Adj u v → G.dist ρ v = G.dist ρ u + 1 → u = p.penultimate := by
    intro u hu hu'
    obtain ⟨q, hq, hq'⟩ := hG.connected.exists_path_of_dist ρ u
    have h1 : (q.concat hu).IsPath := by
      refine SimpleGraph.Walk.isPath_of_length_eq_dist _ ?_
      rw [SimpleGraph.Walk.length_concat, hq', hu']
    have h2 : p = q.concat hu := (hG.existsUnique_path ρ v).unique hp h1
    rw [h2, SimpleGraph.Walk.penultimate_concat]
  refine ⟨p.penultimate, ⟨p.adj_penultimate hnil, ?_⟩, fun u hu ↦ huniq u hu.1 hu.2⟩
  rcases hG.dist_eq_dist_add_one_of_adj ρ (p.adj_penultimate hnil) with h | h
  · -- the distance of the last but one vertex is at most `|v| - 1`
    exfalso
    have h1 : G.dist ρ p.penultimate ≤ p.dropLast.length := SimpleGraph.dist_le _
    have h2 := p.length_dropLast_add_one hnil
    omega
  · exact h

open scoped Classical in
/-- The rooted tree given by a locally finite tree `G` and a vertex `ρ`. -/
noncomputable def RootedTree.ofGraph (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree) (ρ : V) :
    RootedTree V where
  root := ρ
  parent v := if h : v = ρ then ρ else (existsUnique_parent hG h).choose
  level v := G.dist ρ v
  children v := (G.neighborFinset v).filter fun w ↦ G.dist ρ w = G.dist ρ v + 1
  parent_root := dif_pos rfl
  level_root := SimpleGraph.dist_self
  level_parent_add_one := by
    intro v hv
    rw [dif_neg hv]
    exact (existsUnique_parent hG hv).choose_spec.1.2.symm
  mem_children := by
    intro v w
    rw [mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩
      have hw : w ≠ ρ := by
        rintro rfl
        rw [SimpleGraph.dist_self] at h2
        omega
      refine ⟨hw, ?_⟩
      rw [dif_neg hw]
      exact ((existsUnique_parent hG hw).choose_spec.2 v ⟨h1, h2⟩).symm
    · rintro ⟨hw, h⟩
      rw [dif_neg hw] at h
      have h1 := (existsUnique_parent hG hw).choose_spec.1
      rw [h] at h1
      exact h1

namespace RootedTree

variable [G.LocallyFinite] (hG : G.IsTree) (ρ : V)

@[simp] theorem root_ofGraph : (ofGraph G hG ρ).root = ρ := rfl

@[simp] theorem level_ofGraph (v : V) : (ofGraph G hG ρ).level v = G.dist ρ v := rfl

theorem parent_ofGraph_spec {v : V} (hv : v ≠ ρ) : G.Adj ((ofGraph G hG ρ).parent v) v ∧
    G.dist ρ v = G.dist ρ ((ofGraph G hG ρ).parent v) + 1 := by
  classical
  have h : (ofGraph G hG ρ).parent v = (existsUnique_parent hG hv).choose := dif_neg hv
  rw [h]
  exact (existsUnique_parent hG hv).choose_spec.1

/-- The parent of `v ≠ ρ` is the only neighbour of `v` that is closer to the root. -/
theorem eq_parent_ofGraph {u v : V} (hv : v ≠ ρ) (h : G.Adj u v)
    (hd : G.dist ρ v = G.dist ρ u + 1) : u = (ofGraph G hG ρ).parent v :=
  (existsUnique_parent hG hv).unique ⟨h, hd⟩ (parent_ofGraph_spec hG ρ hv)

theorem mem_children_ofGraph {v w : V} : w ∈ (ofGraph G hG ρ).children v ↔
    G.Adj v w ∧ G.dist ρ w = G.dist ρ v + 1 := by
  classical
  have h : (ofGraph G hG ρ).children v =
    (G.neighborFinset v).filter fun w ↦ G.dist ρ w = G.dist ρ v + 1 := rfl
  rw [h, mem_filter, SimpleGraph.mem_neighborFinset]

theorem mem_nbrs_ofGraph {v w : V} : w ∈ (ofGraph G hG ρ).nbrs v ↔ G.Adj v w := by
  rw [mem_nbrs, mem_children_ofGraph]
  constructor
  · rintro (⟨hv, rfl⟩ | h)
    · exact (parent_ofGraph_spec hG ρ hv).1.symm
    · exact h.1
  · intro h
    rcases hG.dist_eq_dist_add_one_of_adj ρ h with h' | h'
    · have hv : v ≠ ρ := by
        rintro rfl
        rw [SimpleGraph.dist_self] at h'
        omega
      exact Or.inl ⟨hv, eq_parent_ofGraph hG ρ hv h.symm h'⟩
    · exact Or.inr ⟨h, h'⟩

/-- The neighbours of a vertex in the rooted tree are its neighbours in the graph. -/
theorem nbrs_ofGraph (v : V) : (ofGraph G hG ρ).nbrs v = G.neighborFinset v := by
  ext w
  rw [mem_nbrs_ofGraph, SimpleGraph.mem_neighborFinset]

/-! ### The graph of a rooted tree -/

section OfRootedTree

variable {G : SimpleGraph V} {T : RootedTree V} (hadj : ∀ u v, G.Adj u v ↔ u ∈ T.nbrs v)

include hadj

/-- Along a walk of length `n` from the root the level is at most `n`. -/
theorem level_le_length {v : V} (p : G.Walk v T.root) : T.level v ≤ p.length := by
  suffices h : ∀ {a b : V} (p : G.Walk a b), T.level a ≤ T.level b + p.length by
    simpa using h p
  intro a b p
  induction p with
  | nil => simp
  | @cons a c b h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases T.mem_nbrs.1 ((hadj a c).1 h) with ⟨_, rfl⟩ | h1
    · have := T.level_parent c
      omega
    · have := level_of_mem_children h1
      omega

theorem exists_walk_root (v : V) : ∃ p : G.Walk v T.root, p.length = T.level v := by
  induction v using T.induction with
  | root => exact ⟨.nil, by simp⟩
  | step v hv ih =>
    obtain ⟨p, hp⟩ := ih
    have h1 : G.Adj v (T.parent v) := (hadj _ _).2 (T.mem_nbrs_of_mem_children (T.mem_children_parent hv))
    refine ⟨.cons h1 p, ?_⟩
    rw [SimpleGraph.Walk.length_cons, hp, T.level_parent_add_one hv]

theorem reachable_root (v : V) : G.Reachable v T.root := ⟨(exists_walk_root hadj v).choose⟩

/-- The distance to the root in the graph is the level. -/
theorem dist_eq_level (v : V) : G.dist T.root v = T.level v := by
  rw [SimpleGraph.dist_comm]
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_root hadj v
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := (reachable_root hadj v).exists_walk_length_eq_dist
    rw [← hp]
    exact level_le_length hadj p

/-- The graph defined by the neighbours of a rooted tree is a tree. -/
theorem isTree_of_adj_iff : G.IsTree := by
  classical
  have : Nonempty V := ⟨T.root⟩
  refine ⟨⟨fun u v ↦ (reachable_root hadj u).trans (reachable_root hadj v).symm⟩, ?_⟩
  intro v c hc
  -- consider a vertex of the cycle with the largest level
  obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image T.level
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hm
  have hc' := hc.rotate hm
  set d := c.rotate m hm with hd
  have hdmax : ∀ u ∈ d.support, T.level u ≤ T.level m := fun u hu ↦ by
    refine hmax u (List.mem_toFinset.2 ?_)
    exact (c.mem_support_rotate_iff m hm).1 hu
  -- both neighbours of this vertex in the cycle are its parent
  have hpar : ∀ u, G.Adj m u → T.level u ≤ T.level m → u = T.parent m := fun u hu hl ↦ by
    rcases T.mem_nbrs.1 ((hadj u m).1 hu.symm) with ⟨_, h⟩ | h
    · exact h
    · have := level_of_mem_children h
      omega
  have h1 : d.snd = T.parent m :=
    hpar _ (d.adj_snd hc'.not_nil) (hdmax _ (d.getVert_mem_support 1))
  have h2 : d.penultimate = T.parent m :=
    hpar _ (d.adj_penultimate hc'.not_nil).symm (hdmax _ (d.getVert_mem_support _))
  exact hc'.snd_ne_penultimate (h1.trans h2.symm)

end OfRootedTree

end RootedTree

end RWRETrees
