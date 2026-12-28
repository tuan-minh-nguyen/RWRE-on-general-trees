module

public import RWRETrees.Walk.Recurrence

/-! # Conductances

Conductances are functions `c : V → ℝ`; the value `c v` is the conductance of the edge `{v⁻¹, v}`.

* `Env.ratio ω v`: the ratio `A_e` in (4), for the edge `e = {v⁻¹, v}`.
* `Env.cond ω v`: the conductance `c_ω(e) = ∏_{σ ≤ e} A_σ` in (9).
* `Env.HasConductance ω c`: the walk in the environment `ω` is the random walk with conductances `c`.
* `Env.hasConductance_cond`: Proposition 2.1.
* `Env.ofConductance`: the environment of the random walk with given conductances.
-/

@[expose] public section

open Finset

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

namespace RootedTree

variable (T)

open scoped Classical in
/-- The conductance `c(v, u)` of the edge between two neighbours `v` and `u`. -/
noncomputable def edgeCond (c : V → ℝ) (v u : V) : ℝ := if u ∈ T.children v then c u else c v

theorem edgeCond_of_mem_children (c : V → ℝ) {v u : V} (h : u ∈ T.children v) :
    T.edgeCond c v u = c u := by
  classical
  exact if_pos h

theorem edgeCond_parent (c : V → ℝ) (v : V) : T.edgeCond c v (T.parent v) = c v := by
  classical
  exact if_neg (T.parent_notMem_children v)

theorem edgeCond_comm (c : V → ℝ) {v u : V} (h : u ∈ T.nbrs v) :
    T.edgeCond c v u = T.edgeCond c u v := by
  rcases T.mem_nbrs.1 h with ⟨hv, rfl⟩ | h1
  · rw [edgeCond_parent, T.edgeCond_of_mem_children c (T.mem_children_parent hv)]
  · rw [T.edgeCond_of_mem_children c h1]
    conv_rhs => rw [← T.parent_of_mem_children h1]
    rw [edgeCond_parent]

/-- The total conductance `∑_{w ∼ v} c(v, w)` of the edges at `v`. -/
noncomputable def mass (c : V → ℝ) (v : V) : ℝ := ∑ w ∈ T.nbrs v, T.edgeCond c v w

theorem mass_root (c : V → ℝ) : T.mass c T.root = ∑ w ∈ T.children T.root, c w := by
  rw [mass, nbrs_root]
  exact Finset.sum_congr rfl fun w hw ↦ T.edgeCond_of_mem_children c hw

theorem mass_of_ne_root (c : V → ℝ) {v : V} (hv : v ≠ T.root) :
    T.mass c v = c v + ∑ w ∈ T.children v, c w := by
  rw [mass, T.sum_nbrs_of_ne_root hv, edgeCond_parent]
  congr 1
  exact Finset.sum_congr rfl fun w hw ↦ T.edgeCond_of_mem_children c hw

theorem edgeCond_pos {c : V → ℝ} (hc : ∀ v, v ≠ T.root → 0 < c v) {v u : V} (h : u ∈ T.nbrs v) :
    0 < T.edgeCond c v u := by
  rcases T.mem_nbrs.1 h with ⟨hv, rfl⟩ | h1
  · rw [edgeCond_parent]
    exact hc v hv
  · rw [T.edgeCond_of_mem_children c h1]
    exact hc u (T.ne_root_of_mem_children h1)

theorem mass_pos {c : V → ℝ} (hc : ∀ v, v ≠ T.root → 0 < c v) {v : V} (h : (T.nbrs v).Nonempty) :
    0 < T.mass c v :=
  Finset.sum_pos (fun _ hu ↦ T.edgeCond_pos hc hu) h

end RootedTree

namespace Env

theorem nbrs_nonempty (ω : Env T) (v : V) : (T.nbrs v).Nonempty := by
  by_contra h
  have h1 := ω.sum_eq_one v
  rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at h1
  exact zero_ne_one h1

/-- The walk in the environment `ω` is the random walk with conductances `c`. -/
def HasConductance (ω : Env T) (c : V → ℝ) : Prop :=
  ∀ v, ∀ u ∈ T.nbrs v, ω.prob v u = T.edgeCond c v u / ∑ w ∈ T.nbrs v, T.edgeCond c v w

theorem HasConductance.prob_mul_mass {ω : Env T} {c : V → ℝ} (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) {v u : V} (hu : u ∈ T.nbrs v) :
    ω.prob v u * T.mass c v = T.edgeCond c v u := by
  rw [h v u hu]
  exact div_mul_cancel₀ _ (T.mass_pos hc (ω.nbrs_nonempty v)).ne'

/-- The walk with conductances `c` is reversible. -/
theorem HasConductance.detailed_balance {ω : Env T} {c : V → ℝ} (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) (v u : V) :
    T.mass c v * ω.prob v u = T.mass c u * ω.prob u v := by
  by_cases hu : u ∈ T.nbrs v
  · rw [mul_comm, h.prob_mul_mass hc hu, T.edgeCond_comm c hu, mul_comm,
      h.prob_mul_mass hc (T.mem_nbrs_comm.1 hu)]
  · rw [ω.eq_zero v u hu, ω.eq_zero u v fun h' ↦ hu (T.mem_nbrs_comm.1 h'), mul_zero, mul_zero]

theorem HasConductance.pos {ω : Env T} {c : V → ℝ} (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) : ω.Pos := fun v u hu ↦ by
  rw [h v u hu]
  exact div_pos (T.edgeCond_pos hc hu) (T.mass_pos hc (ω.nbrs_nonempty v))

/-- Multiplying the conductances by a constant does not change the walk. -/
theorem HasConductance.const_mul {ω : Env T} {c : V → ℝ} (h : ω.HasConductance c) {a : ℝ}
    (ha : a ≠ 0) : ω.HasConductance fun v ↦ a * c v := by
  have h1 : ∀ v u, T.edgeCond (fun v ↦ a * c v) v u = a * T.edgeCond c v u := by
    intro v u
    by_cases hu : u ∈ T.children v
    · rw [T.edgeCond_of_mem_children _ hu, T.edgeCond_of_mem_children _ hu]
    · classical
      rw [RootedTree.edgeCond, RootedTree.edgeCond, if_neg hu, if_neg hu]
  intro v u hu
  simp only [h1, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ ha]
  exact h v u hu

/-- The environment of the random walk with conductances `c`. -/
noncomputable def ofConductance (T : RootedTree V) (hT : ∀ v, (T.nbrs v).Nonempty) (c : V → ℝ)
    (hc : ∀ v, v ≠ T.root → 0 < c v) : Env T where
  prob v u := by
    classical exact if u ∈ T.nbrs v then T.edgeCond c v u / T.mass c v else 0
  nonneg v u := by
    classical
    split_ifs with h
    · exact (div_pos (T.edgeCond_pos hc h) (T.mass_pos hc (hT v))).le
    · exact le_rfl
  eq_zero v u h := by
    classical
    exact if_neg h
  sum_eq_one v := by
    classical
    rw [Finset.sum_congr rfl fun u hu ↦ if_pos hu, ← Finset.sum_div]
    exact div_self (T.mass_pos hc (hT v)).ne'

theorem hasConductance_ofConductance (hT : ∀ v, (T.nbrs v).Nonempty) {c : V → ℝ}
    (hc : ∀ v, v ≠ T.root → 0 < c v) : (ofConductance T hT c hc).HasConductance c := by
  classical
  exact fun v u hu ↦ if_pos hu

/-! ### The conductances of an environment -/

open scoped Classical in
/-- The ratio `A_e` in (4), for the edge `e = {v⁻¹, v}`. -/
noncomputable def ratio (ω : Env T) (v : V) : ℝ :=
  if T.parent v = T.root then ω.prob T.root v
  else ω.prob (T.parent v) v / ω.prob (T.parent v) (T.parent (T.parent v))

theorem ratio_of_mem_children_root (ω : Env T) {w : V} (h : w ∈ T.children T.root) :
    ω.ratio w = ω.prob T.root w := by
  classical
  exact if_pos (T.parent_of_mem_children h)

theorem ratio_of_mem_children (ω : Env T) {v w : V} (hv : v ≠ T.root) (h : w ∈ T.children v) :
    ω.ratio w = ω.prob v w / ω.prob v (T.parent v) := by
  classical
  rw [ratio, T.parent_of_mem_children h, if_neg hv]

theorem ratio_pos {ω : Env T} (hω : ω.Pos) {v : V} (hv : v ≠ T.root) : 0 < ω.ratio v := by
  have h := T.mem_children_parent hv
  by_cases hp : T.parent v = T.root
  · rw [hp] at h
    rw [ω.ratio_of_mem_children_root h]
    exact hω _ _ (T.mem_nbrs_of_mem_children h)
  · rw [ω.ratio_of_mem_children hp h]
    exact div_pos (hω _ _ (T.mem_nbrs_of_mem_children h)) (hω _ _ (T.parent_mem_nbrs hp))

theorem ratio_nonneg (ω : Env T) (v : V) : 0 ≤ ω.ratio v := by
  classical
  rw [ratio]
  split_ifs
  · exact ω.nonneg _ _
  · exact div_nonneg (ω.nonneg _ _) (ω.nonneg _ _)

/-- The conductance `c_ω(e)` in (9), for the edge `e = {v⁻¹, v}`. -/
noncomputable def cond (ω : Env T) (v : V) : ℝ := ∏ u ∈ T.path v, ω.ratio u

theorem cond_pos {ω : Env T} (hω : ω.Pos) (v : V) : 0 < ω.cond v :=
  Finset.prod_pos fun _ hu ↦ ratio_pos hω (T.mem_path.1 hu).1

theorem cond_root (ω : Env T) : ω.cond T.root = 1 := by rw [cond, T.path_root, Finset.prod_empty]

theorem cond_of_mem_children (ω : Env T) {v w : V} (h : w ∈ T.children v) :
    ω.cond w = ω.cond v * ω.ratio w := T.prod_path_of_mem_children h _

theorem mass_cond_root (ω : Env T) : T.mass ω.cond T.root = 1 := by
  rw [T.mass_root, ← ω.sum_eq_one T.root, T.nbrs_root]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [ω.cond_of_mem_children hw, ω.cond_root, one_mul, ω.ratio_of_mem_children_root hw]

theorem mass_cond {ω : Env T} (hω : ω.Pos) {v : V} (hv : v ≠ T.root) :
    T.mass ω.cond v = ω.cond v / ω.prob v (T.parent v) := by
  have hp := (hω v _ (T.parent_mem_nbrs hv)).ne'
  have h1 := ω.sum_eq_one v
  rw [T.sum_nbrs_of_ne_root hv] at h1
  rw [T.mass_of_ne_root _ hv, Finset.sum_congr rfl fun w hw ↦ by
    rw [ω.cond_of_mem_children hw, ω.ratio_of_mem_children hv hw], ← Finset.mul_sum,
    ← Finset.sum_div, eq_sub_of_add_eq' h1]
  field_simp
  ring

/-- **Proposition 2.1.** The walk in the environment `ω` is the random walk with conductances
`c_ω`. -/
theorem hasConductance_cond {ω : Env T} (hω : ω.Pos) : ω.HasConductance ω.cond := by
  intro v u hu
  change _ = _ / T.mass ω.cond v
  by_cases hv : v = T.root
  · subst hv
    rw [ω.mass_cond_root, div_one]
    rw [T.nbrs_root] at hu
    rw [T.edgeCond_of_mem_children _ hu, ω.cond_of_mem_children hu, ω.cond_root, one_mul,
      ω.ratio_of_mem_children_root hu]
  · have hp := (hω v _ (T.parent_mem_nbrs hv)).ne'
    have hc := (cond_pos hω v).ne'
    rw [mass_cond hω hv]
    rcases T.mem_nbrs.1 hu with ⟨-, rfl⟩ | h1
    · rw [T.edgeCond_parent]
      field_simp
    · rw [T.edgeCond_of_mem_children _ h1, ω.cond_of_mem_children h1, ω.ratio_of_mem_children hv h1]
      field_simp

end Env

end RWRETrees
