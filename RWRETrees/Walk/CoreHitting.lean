module

public import RWRETrees.Tree.Core
public import RWRETrees.Walk.DoobTransform

/-! # Hitting probabilities and finite branches

For `N ≥ 1` let `B_N` be the set of vertices of `𝒯_∞` at level `N`, and let
`h_{ω,N}(v) = P_{ω,v}(τ < τ_{B_N})`.

* `RootedTree.coreSet T N`: the set `B_N`.
* `Env.hit_parent_eq_one`: the walk returns almost surely from finite branches.
* `Env.hitRoot_coreAnc`: `h_ω(v) = h_ω(v_*)`.
* `Env.hit_eq_div`: the identity (52).
* `Env.hit_parent_sub_eq`: the recursion (56).
* `Env.tendsto_hit_coreSet`: `h_{ω,N}(v) → h_ω(v)` as `N → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

variable (T) in
/-- The set `B_N` of vertices of `𝒯_∞` at level `N`. -/
def RootedTree.coreSet (N : ℕ) : Set V := {w | w ∈ T.core ∧ T.level w = N}

namespace Env

theorem notMem_coreSet {N : ℕ} {v : V} (h : T.level v < N) : v ∉ T.coreSet N := fun h' ↦ by
  have := h'.2
  omega

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] {ω : Env T}

/-- The walk started from a vertex `w ∉ V_∞` hits the parent of `w` almost surely, and it does so
before it hits `B`, if `B` has no elements among the descendants of `w`. -/
theorem hit_parent_eq_one (hω : ω.Pos) {B : Set V} {w : V} (hw : w ∉ T.core) (hw0 : w ≠ T.root)
    (hB : ∀ b ∈ B, ¬T.IsAnc w b) (hp : T.parent w ∉ B) : ω.hit {T.parent w} B w = 1 := by
  classical
  rw [RootedTree.mem_core, Set.not_infinite] at hw
  induction hc : hw.toFinset.card using Nat.strong_induction_on generalizing w with
  | _ c ih =>
    have hlev := T.level_pos_iff.2 hw0
    have hwB : w ∉ B := fun h ↦ hB w h (T.isAnc_refl w)
    have hwp : w ≠ T.parent w := fun h ↦ by
      have := congrArg T.level h
      rw [T.level_parent] at this
      omega
    -- the children of `w`
    have h1 : ∀ x ∈ T.children w, ω.hit {T.parent w} B x = ω.hit {T.parent w} B w := by
      intro x hx
      have hsub : {y | T.IsAnc x y} ⊆ {y | T.IsAnc w y} := fun y hy ↦
        (RootedTree.isAnc_of_mem_children hx).trans hy
      have hfin := hw.subset hsub
      have h2 : ω.hit {T.parent x} B x = 1 := by
        refine ih _ ?_ hfin (RootedTree.ne_root_of_mem_children hx)
          (fun b hb h3 ↦ hB b hb ((RootedTree.isAnc_of_mem_children hx).trans h3))
          (by rwa [RootedTree.parent_of_mem_children hx]) rfl
        rw [← hc]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
          (Set.Finite.toFinset_subset_toFinset.2 hsub) |>.2 ⟨w, ?_, fun h3 ↦ ?_⟩)
        · exact hw.mem_toFinset.2 (T.isAnc_refl w)
        · have h4 : T.IsAnc x w := hfin.mem_toFinset.1 h3
          have := h4.level_le
          rw [RootedTree.level_of_mem_children hx] at this
          omega
      rw [RootedTree.parent_of_mem_children hx] at h2
      rw [ω.hit_eq_mul (RootedTree.isAnc_of_mem_children hx) (W := {T.parent w}) fun q hq h3 ↦ ?_,
        h2, one_mul]
      rw [Set.mem_singleton_iff] at hq
      have := h3.level_le
      rw [hq, T.level_parent] at this
      omega
    have h2 := ω.hit_eq_sum (W := {T.parent w}) (B := B) (v := w) (by simpa using hwp) hwB
    rw [T.sum_nbrs_of_ne_root hw0, ω.hit_eq_one (Set.mem_singleton _) hp, mul_one,
      Finset.sum_congr rfl fun x hx ↦ by rw [h1 x hx], ← Finset.sum_mul] at h2
    have h3 := ω.sum_eq_one w
    rw [T.sum_nbrs_of_ne_root hw0] at h3
    have h4 := hω w _ (T.parent_mem_nbrs hw0)
    have h5 : ω.prob w (T.parent w) * (ω.hit {T.parent w} B w - 1) = 0 := by
      have h6 : ∑ x ∈ T.children w, ω.prob w x = 1 - ω.prob w (T.parent w) := by linarith
      rw [h6] at h2
      linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 h4.ne'
    · linarith

/-- The walk started from `v` hits `v_*` almost surely, and `h_ω(v) = h_ω(v_*)`. -/
theorem hitRoot_coreAnc [Infinite V] (hω : ω.Pos) (v : V) :
    ω.hitRoot (T.coreAnc v) = ω.hitRoot v := by
  induction v using T.induction with
  | root => rw [RootedTree.coreAnc_of_mem_core RootedTree.root_mem_core]
  | step v hv ih =>
    by_cases hvc : v ∈ T.core
    · rw [RootedTree.coreAnc_of_mem_core hvc]
    · -- the parent of `v` has the same closest ancestor in `V_∞`
      have h1 : T.coreAnc v = T.coreAnc (T.parent v) := by
        have h2 := RootedTree.coreAnc_isAnc (T := T) v
        have h3 : T.coreAnc v ≠ v := fun h ↦ hvc (h ▸ RootedTree.coreAnc_mem_core v)
        refine (RootedTree.isAnc_coreAnc (RootedTree.coreAnc_mem_core v)
          (h2.isAnc_parent h3)).antisymm ?_
        exact RootedTree.isAnc_coreAnc (RootedTree.coreAnc_mem_core _)
          ((RootedTree.coreAnc_isAnc _).trans (T.parent_isAnc v))
      have h2 : ω.hitRoot v = ω.hit {T.parent v} ∅ v * ω.hitRoot (T.parent v) := by
        refine ω.hit_eq_mul (T.parent_isAnc v) fun w hw h ↦ ?_
        rw [Set.mem_singleton_iff] at hw
        rw [hw, T.isAnc_root_iff] at h
        rw [hw, h]
      rw [h1, ih, h2, hit_parent_eq_one hω hvc hv (fun b hb ↦ absurd hb (Set.notMem_empty b))
        (Set.notMem_empty _), one_mul]

/-! ### The hitting probabilities `h_{ω,N}` -/

variable {N : ℕ}

/-- The strong Markov property (52), for the probabilities `h_{ω,N}`. -/
theorem hit_root_eq_mul (ω : Env T) (B : Set V) {u v : V} (huv : T.IsAnc u v) :
    ω.hit {T.root} B v = ω.hit {u} B v * ω.hit {T.root} B u := by
  refine ω.hit_eq_mul huv fun w hw h ↦ ?_
  rw [Set.mem_singleton_iff] at hw
  rw [hw, T.isAnc_root_iff] at h
  rw [hw, h]

theorem hit_coreSet_pos (hω : ω.Pos) {v : V} (hv : T.level v < N) :
    0 < ω.hit {T.root} (T.coreSet N) v := by
  induction v using T.induction with
  | root =>
    rw [ω.hit_eq_one (Set.mem_singleton _) (notMem_coreSet hv)]
    exact zero_lt_one
  | step v hv0 ih =>
    rw [ω.hit_eq_sum (by simpa using hv0) (notMem_coreSet hv)]
    have h1 := ih (by rw [T.level_parent]; omega)
    exact (mul_pos (hω v _ (T.parent_mem_nbrs hv0)) h1).trans_le (Finset.single_le_sum
      (f := fun w ↦ ω.prob v w * ω.hit {T.root} (T.coreSet N) w)
      (fun w _ ↦ mul_nonneg (ω.nonneg v w) (ω.hit_nonneg w)) (T.parent_mem_nbrs hv0))

theorem hit_coreSet_eq_zero {v : V} (hv : v ∈ T.core) (hvN : T.level v = N) (W : Set V) :
    ω.hit W (T.coreSet N) v = 0 := ω.hit_eq_zero ⟨hv, hvN⟩

/-- **The identity (52).** -/
theorem hit_eq_div (hω : ω.Pos) {u v : V} (huv : T.IsAnc u v) (hu : T.level u < N) :
    ω.hit {u} (T.coreSet N) v =
      ω.hit {T.root} (T.coreSet N) v / ω.hit {T.root} (T.coreSet N) u := by
  rw [ω.hit_root_eq_mul _ huv, mul_div_cancel_right₀ _ (hit_coreSet_pos hω hu).ne']

/-- For a child `w ∉ V_∞` of `u` we have `h_{ω,N}(w) = h_{ω,N}(u)`. -/
theorem hit_coreSet_eq_of_notMem_core (hω : ω.Pos) {u w : V} (hw : w ∈ T.children u)
    (hwc : w ∉ T.core) (hu : T.level u < N) :
    ω.hit {T.root} (T.coreSet N) w = ω.hit {T.root} (T.coreSet N) u := by
  have h1 := hit_parent_eq_one hω (B := T.coreSet N) hwc (RootedTree.ne_root_of_mem_children hw)
    (fun b hb h ↦ hwc (RootedTree.mem_core_of_isAnc h hb.1))
    (by rw [RootedTree.parent_of_mem_children hw]; exact notMem_coreSet hu)
  rw [RootedTree.parent_of_mem_children hw] at h1
  rw [ω.hit_root_eq_mul _ (RootedTree.isAnc_of_mem_children hw), h1, one_mul]

/-- From `u ∈ V_∞` the walk can reach level `N` of `𝒯_∞` without visiting `u⁻¹`. -/
theorem hit_parent_lt_one (hω : ω.Pos) {u : V} (hu : u ∈ T.core) (hu0 : u ≠ T.root)
    (huN : T.level u ≤ N) : ω.hit {T.parent u} (T.coreSet N) u < 1 := by
  induction hk : N - T.level u generalizing u with
  | zero =>
    rw [hit_coreSet_eq_zero hu (by omega)]
    exact zero_lt_one
  | succ k ih =>
    have hlt : T.level u < N := by omega
    have hlev := T.level_pos_iff.2 hu0
    obtain ⟨w, hw, hwc⟩ := RootedTree.exists_child_mem_core hu
    have hwl := RootedTree.level_of_mem_children hw
    have h1 := ih hwc (RootedTree.ne_root_of_mem_children hw) (by omega) (by omega)
    rw [RootedTree.parent_of_mem_children hw] at h1
    have hup : u ≠ T.parent u := fun h ↦ by
      have := congrArg T.level h
      rw [T.level_parent] at this
      omega
    have h2 : ω.hit {T.parent u} (T.coreSet N) w < 1 := by
      rw [ω.hit_eq_mul (RootedTree.isAnc_of_mem_children hw) fun q hq h3 ↦ ?_]
      · exact (mul_le_of_le_one_right (ω.hit_nonneg _) (ω.hit_le_one _)).trans_lt h1
      · rw [Set.mem_singleton_iff] at hq
        have := h3.level_le
        rw [hq, T.level_parent] at this
        omega
    rw [ω.hit_eq_sum (by simpa using hup) (notMem_coreSet hlt)]
    have h3 : ∑ x ∈ T.nbrs u, ω.prob u x * ω.hit {T.parent u} (T.coreSet N) x <
        ∑ x ∈ T.nbrs u, ω.prob u x := by
      have hwn := T.mem_nbrs_of_mem_children hw
      refine Finset.sum_lt_sum (fun x _ ↦ mul_le_of_le_one_right (ω.nonneg u x) (ω.hit_le_one x))
        ⟨w, hwn, ?_⟩
      exact mul_lt_of_lt_one_right (hω u w hwn) h2
    exact h3.trans_eq (ω.sum_eq_one u)

/-- The probabilities `h_{ω,N}` decrease strictly along the edges of `𝒯_∞`. -/
theorem hit_coreSet_lt_parent (hω : ω.Pos) {u : V} (hu : u ∈ T.core) (hu0 : u ≠ T.root)
    (huN : T.level u ≤ N) :
    ω.hit {T.root} (T.coreSet N) u < ω.hit {T.root} (T.coreSet N) (T.parent u) := by
  have hlev := T.level_pos_iff.2 hu0
  have h1 := hit_coreSet_pos (N := N) hω (v := T.parent u) (by rw [T.level_parent]; omega)
  rw [ω.hit_root_eq_mul _ (T.parent_isAnc u)]
  exact mul_lt_of_lt_one_left h1 (hit_parent_lt_one hω hu hu0 huN)

/-- **The recursion (56)**: `h_{ω,N}(u⁻¹) - h_{ω,N}(u) = ∑_w A_w (h_{ω,N}(u) - h_{ω,N}(w))`, where the
sum is over the children of `u` in `𝒯_∞`. -/
theorem hit_parent_sub_eq (hω : ω.Pos) {u : V} (hu0 : u ≠ T.root) (huN : T.level u < N) :
    ω.hit {T.root} (T.coreSet N) (T.parent u) - ω.hit {T.root} (T.coreSet N) u =
      ∑ w ∈ T.coreChildren u, ω.ratio w *
        (ω.hit {T.root} (T.coreSet N) u - ω.hit {T.root} (T.coreSet N) w) := by
  classical
  set H := ω.hit {T.root} (T.coreSet N) with hH
  have hp := hω u _ (T.parent_mem_nbrs hu0)
  have h1 : H u = ∑ x ∈ T.nbrs u, ω.prob u x * H x :=
    ω.hit_eq_sum (by simpa using hu0) (notMem_coreSet huN)
  have h2 := ω.sum_eq_one u
  rw [T.sum_nbrs_of_ne_root hu0] at h1 h2
  have h3 : ω.prob u (T.parent u) * (H (T.parent u) - H u) =
      ∑ w ∈ T.children u, ω.prob u w * (H u - H w) := by
    have h4 : ∑ w ∈ T.children u, ω.prob u w * (H u - H w) =
        (∑ w ∈ T.children u, ω.prob u w) * H u - ∑ w ∈ T.children u, ω.prob u w * H w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [h4]
    have h5 : ∑ w ∈ T.children u, ω.prob u w = 1 - ω.prob u (T.parent u) := by linarith
    rw [h5]
    linarith
  have h4 : ∑ w ∈ T.children u, ω.prob u w * (H u - H w) =
      ∑ w ∈ T.coreChildren u, ω.prob u w * (H u - H w) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hw' ↦ ?_).symm
    have hwc : w ∉ T.core := fun h ↦ hw' (Finset.mem_filter.2 ⟨hw, h⟩)
    rw [hH, hit_coreSet_eq_of_notMem_core hω hw hwc huN, sub_self, mul_zero]
  rw [h4] at h3
  have h5 : H (T.parent u) - H u =
      (∑ w ∈ T.coreChildren u, ω.prob u w * (H u - H w)) / ω.prob u (T.parent u) := by
    rw [← h3, mul_div_cancel_left₀ _ hp.ne']
  rw [h5, Finset.sum_div]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [ω.ratio_of_mem_children hu0 (RootedTree.mem_coreChildren.1 hw).1]
  ring

/-- `h_{ω,N}(v) → h_ω(v)` as `N → ∞`. -/
theorem tendsto_hit_coreSet (ω : Env T) (v : V) :
    Tendsto (fun N ↦ ω.hit {T.root} (T.coreSet N) v) atTop (𝓝 (ω.hitRoot v)) := by
  -- up to time `n` the walk does not reach level `N` if `N > |v| + n`
  have h1 : ∀ n : ℕ, ∀ v : V, ∀ N, T.level v + n < N →
      ω.hitLe {T.root} (T.coreSet N) n v = ω.hitLe {T.root} ∅ n v := by
    intro n
    induction n with
    | zero =>
      intro v N hN
      by_cases hv : v ∈ ({T.root} : Set V)
      · rw [ω.hitLe_eq_one hv (notMem_coreSet (by omega)), ω.hitLe_eq_one hv (Set.notMem_empty _)]
      · rw [ω.hitLe_zero hv, ω.hitLe_zero hv]
    | succ n ih =>
      intro v N hN
      by_cases hv : v ∈ ({T.root} : Set V)
      · rw [ω.hitLe_eq_one hv (notMem_coreSet (by omega)), ω.hitLe_eq_one hv (Set.notMem_empty _)]
      · rw [ω.hitLe_succ hv (notMem_coreSet (by omega)), ω.hitLe_succ hv (Set.notMem_empty _)]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [ih u N]
        rcases T.mem_nbrs.1 hu with ⟨-, rfl⟩ | hu
        · rw [T.level_parent]
          omega
        · rw [RootedTree.level_of_mem_children hu]
          omega
  have h2 : ∀ N, ω.hit {T.root} (T.coreSet N) v ≤ ω.hitRoot v := fun N ↦
    measureReal_mono fun x ⟨i, hi, _⟩ ↦ ⟨i, hi, fun j _ ↦ Set.notMem_empty _⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun N ↦ (h2 N).trans_lt ha⟩
  obtain ⟨n, hn⟩ := ((ω.tendsto_hitLe v).eventually_const_lt ha).exists
  filter_upwards [eventually_gt_atTop (T.level v + n)] with N hN
  rw [← h1 n v N hN] at hn
  exact hn.trans_le (ω.hitLe_le_hit n v)

end Env

end RWRETrees
