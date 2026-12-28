module

public import RWRETrees.Tree.Ray

/-! # The metric on the boundary of a tree

For distinct rays `ξ, η` with the last common edge `e` let `d(ξ, η) = 1 / |e|`, and let `d(ξ, η) = 1` if
the rays have no common edge.

* `RootedTree.Ray.commonLevel ξ η`: the level of the last common vertex of `ξ` and `η`.
* the instance `MetricSpace T.Ray` for the metric `d`.
* `RootedTree.Ray.dist_le_inv_iff`: for `n ≥ 2` we have `d(ξ, η) ≤ 1 / n` if and only if `ξ_n = η_n`.
-/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology

namespace RWRETrees.RootedTree.Ray

variable {V : Type*} {T : RootedTree V}

/-- The level of the last common vertex of two distinct rays. This is the level `|e|` of the last
common edge `e`, and it is zero if the rays have no common edge. -/
noncomputable def commonLevel (ξ η : T.Ray) : ℕ :=
  PiNat.firstDiff (E := fun _ ↦ V) (fun n ↦ ξ n) (fun n ↦ η n) - 1

theorem coe_ne {ξ η : T.Ray} (h : ξ ≠ η) : (fun n ↦ ξ n : ℕ → V) ≠ fun n ↦ η n := fun h' ↦
  h (Ray.ext fun n ↦ congrFun h' n)

theorem firstDiff_pos {ξ η : T.Ray} (h : ξ ≠ η) :
    0 < PiNat.firstDiff (E := fun _ ↦ V) (fun n ↦ ξ n) (fun n ↦ η n) := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have h1 := PiNat.apply_firstDiff_ne (E := fun _ ↦ V) (coe_ne h)
  rw [h0] at h1
  exact h1 (by simp only [apply_zero])

/-- Two distinct rays agree at level `n` if and only if `n` is at most the level of their last common
vertex. -/
theorem apply_eq_iff {ξ η : T.Ray} (h : ξ ≠ η) {n : ℕ} : ξ n = η n ↔ n ≤ ξ.commonLevel η := by
  have h0 := firstDiff_pos h
  constructor
  · intro h1
    by_contra! hlt
    have h2 : PiNat.firstDiff (E := fun _ ↦ V) (fun n ↦ ξ n) (fun n ↦ η n) ≤ n := by
      rw [commonLevel] at hlt
      omega
    refine PiNat.apply_firstDiff_ne (E := fun _ ↦ V) (coe_ne h) ?_
    rw [← ξ.anc_apply h2, ← η.anc_apply h2, h1]
  · intro h1
    exact PiNat.apply_eq_of_lt_firstDiff (E := fun _ ↦ V) (x := fun n ↦ ξ n) (y := fun n ↦ η n)
      (by rw [commonLevel] at h1; omega)

theorem commonLevel_comm (ξ η : T.Ray) : ξ.commonLevel η = η.commonLevel ξ := by
  rw [commonLevel, commonLevel, PiNat.firstDiff_comm]

open scoped Classical in
/-- The distance `d(ξ, η) = 1 / |e|`, where `e` is the last common edge of `ξ` and `η`, and `d(ξ, η) = 1`
if the rays have no common edge. -/
noncomputable instance : Dist T.Ray where
  dist ξ η := if ξ = η then 0 else if ξ.commonLevel η = 0 then 1 else (ξ.commonLevel η : ℝ)⁻¹

open scoped Classical in
theorem dist_def (ξ η : T.Ray) : dist ξ η =
    if ξ = η then 0 else if ξ.commonLevel η = 0 then 1 else (ξ.commonLevel η : ℝ)⁻¹ := rfl

theorem dist_of_ne {ξ η : T.Ray} (h : ξ ≠ η) :
    dist ξ η = ((max 1 (ξ.commonLevel η) : ℕ) : ℝ)⁻¹ := by
  classical
  rw [dist_def, if_neg h]
  split_ifs with h0
  · simp [h0]
  · rw [max_eq_right (by omega)]

theorem dist_self' (ξ : T.Ray) : dist ξ ξ = 0 := by
  classical
  rw [dist_def, if_pos rfl]

theorem dist_pos' {ξ η : T.Ray} (h : ξ ≠ η) : 0 < dist ξ η := by
  rw [dist_of_ne h]
  have : 0 < max 1 (ξ.commonLevel η) := by omega
  positivity

theorem dist_comm' (ξ η : T.Ray) : dist ξ η = dist η ξ := by
  by_cases h : ξ = η
  · rw [h]
  · rw [dist_of_ne h, dist_of_ne (Ne.symm h), commonLevel_comm]

/-- The distance is an ultrametric. -/
theorem dist_le_max' (ξ η ζ : T.Ray) : dist ξ ζ ≤ max (dist ξ η) (dist η ζ) := by
  by_cases h : ξ = ζ
  · rw [h, dist_self']
    by_cases h' : ζ = η
    · rw [h', dist_self', max_self]
    · exact (dist_pos' h').le.trans (le_max_left _ _)
  by_cases h1 : ξ = η
  · rw [h1]
    exact le_max_right _ _
  by_cases h2 : η = ζ
  · rw [h2]
    exact le_max_left _ _
  have h3 := PiNat.min_firstDiff_le (E := fun _ ↦ V) (fun n ↦ ξ n) (fun n ↦ η n) (fun n ↦ ζ n)
    (coe_ne h)
  have h4 : min (ξ.commonLevel η) (η.commonLevel ζ) ≤ ξ.commonLevel ζ := by
    rw [commonLevel, commonLevel, commonLevel]
    omega
  rw [dist_of_ne h, dist_of_ne h1, dist_of_ne h2]
  rcases min_le_iff.1 h4 with h5 | h5
  · refine le_trans (inv_anti₀ ?_ ?_) (le_max_left _ _)
    · have : 0 < max 1 (ξ.commonLevel η) := by omega
      exact_mod_cast this
    · exact_mod_cast max_le_max le_rfl h5
  · refine le_trans (inv_anti₀ ?_ ?_) (le_max_right _ _)
    · have : 0 < max 1 (η.commonLevel ζ) := by omega
      exact_mod_cast this
    · exact_mod_cast max_le_max le_rfl h5

/-- The boundary of the tree with the metric `d`. -/
noncomputable instance : MetricSpace T.Ray where
  dist_self := dist_self'
  dist_comm := dist_comm'
  dist_triangle ξ η ζ := (dist_le_max' ξ η ζ).trans (max_le_add_of_nonneg
    (by
      by_cases h : ξ = η
      · rw [h, dist_self']
      · exact (dist_pos' h).le)
    (by
      by_cases h : η = ζ
      · rw [h, dist_self']
      · exact (dist_pos' h).le))
  eq_of_dist_eq_zero {ξ η} h := by
    by_contra hne
    exact (dist_pos' hne).ne' h

theorem dist_le_one (ξ η : T.Ray) : dist ξ η ≤ 1 := by
  by_cases h : ξ = η
  · rw [h, dist_self]
    exact zero_le_one
  · rw [dist_of_ne h]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast le_max_left _ _)

/-- For `n ≥ 2` we have `d(ξ, η) ≤ 1 / n` if and only if `ξ` and `η` agree at level `n`. -/
theorem dist_le_inv_iff {ξ η : T.Ray} {n : ℕ} (hn : 2 ≤ n) : dist ξ η ≤ (n : ℝ)⁻¹ ↔ ξ n = η n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases h : ξ = η
  · rw [h, dist_self]
    exact ⟨fun _ ↦ rfl, fun _ ↦ (inv_pos.2 hn0).le⟩
  · have h1 : (0 : ℝ) < (max 1 (ξ.commonLevel η) : ℕ) := by
      have : 0 < max 1 (ξ.commonLevel η) := by omega
      exact_mod_cast this
    rw [dist_of_ne h, inv_le_inv₀ h1 hn0, Nat.cast_le, apply_eq_iff h]
    omega

/-- If two rays agree at level `n ≥ 1`, then `d(ξ, η) ≤ 1 / n`. -/
theorem dist_le_inv_of_eq {ξ η : T.Ray} {n : ℕ} (hn : 1 ≤ n) (h : ξ n = η n) :
    dist ξ η ≤ (n : ℝ)⁻¹ := by
  rcases hn.eq_or_lt with rfl | hn
  · simpa using dist_le_one ξ η
  · exact (dist_le_inv_iff hn).2 h

/-- The distances are of the form `1 / m`: if `d(ξ, η) < 1 / n` with `n ≥ 1`, then
`d(ξ, η) ≤ 1 / (n + 1)`. -/
theorem dist_le_of_lt {ξ η : T.Ray} {n : ℕ} (hn : 1 ≤ n) (h : dist ξ η < (n : ℝ)⁻¹) :
    dist ξ η ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hne : ξ = η
  · rw [hne, dist_self]
    positivity
  · have h1 : (0 : ℝ) < (max 1 (ξ.commonLevel η) : ℕ) := by
      have : 0 < max 1 (ξ.commonLevel η) := by omega
      exact_mod_cast this
    rw [dist_of_ne hne] at h ⊢
    rw [inv_lt_inv₀ h1 hn0, Nat.cast_lt] at h
    exact inv_anti₀ (by positivity) (by exact_mod_cast h)

end RWRETrees.RootedTree.Ray
