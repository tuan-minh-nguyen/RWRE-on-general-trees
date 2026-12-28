module

public import RWRETrees.Reinforced.TimeChange

/-! # The clock of the time change

For a path `z = (z_t)` and initial values `ℓ_v` let `L(v, t) = ℓ_v + ∫_0^t 1{z_s = v} ds` and
`D(t) = ∑_v (L(v, t)^2 - ℓ_v^2)`.

* `occupation ℓ z v t`: the number `L(v, t)`.
* `clock ℓ z t`: the number `D(t)`.
* `IsJumpPath z x s`: the path `z` has the positions `x_n` and the holding times `s_n`.
* `IsJumpPath.occupation_eq`: at the `n`-th jump time `L(v, τ_n)` is the number `vrjpWeight ℓ x s n v`, and
  `L(v, t)` does not change between two jumps for `v ≠ z_t`.
* `IsJumpPath.jumpTime_le_clock`, `IsJumpPath.clock_lt_jumpTime`: the time-changed path `t ↦ z_{D^{-1}(t)}` has
  the positions `x_n` and the holding times `timeChange ℓ x s n`.
* `jumpPath x s t`: the state at time `t` of the path with the positions `x` and the holding times `s`.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {ℓ : V → ℝ}

open scoped Classical in
/-- The number `L(v, t) = ℓ_v + ∫_0^t 1{z_s = v} ds`. -/
noncomputable def occupation (ℓ : V → ℝ) (z : ℝ → V) (v : V) (t : ℝ) : ℝ :=
  ℓ v + ∫ s in (0 : ℝ)..t, if z s = v then 1 else 0

/-- The clock `D(t) = ∑_v (L(v, t)^2 - ℓ_v^2)`. -/
noncomputable def clock (ℓ : V → ℝ) (z : ℝ → V) (t : ℝ) : ℝ :=
  ∑' v, (occupation ℓ z v t ^ 2 - ℓ v ^ 2)

/-- The path `z` has the positions `x_n` and the holding times `s_n > 0`: it is at `x_n` between the time
`τ_n` of the `n`-th jump and the time `τ_{n+1}` of the next jump. -/
structure IsJumpPath (z : ℝ → V) (x : ℕ → V) (s : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < s n
  eq : ∀ n t, jumpTime s n ≤ t → t < jumpTime s (n + 1) → z t = x n

variable {z : ℝ → V} {x : ℕ → V} {s : ℕ → ℝ}

namespace IsJumpPath

open scoped Classical in
/-- The time spent at `v` between the `n`-th jump and the time `t` before the next jump. -/
theorem integral_eq (h : IsJumpPath z x s) (v : V) (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t ≤ jumpTime s (n + 1)) :
    IntervalIntegrable (fun r ↦ if z r = v then (1 : ℝ) else 0) volume (jumpTime s n) t ∧
      ∫ r in jumpTime s n..t, (if z r = v then (1 : ℝ) else 0) =
        if x n = v then t - jumpTime s n else 0 := by
  have h3 : ∀ᵐ r, r ∈ Set.uIoc (jumpTime s n) t →
      (if x n = v then (1 : ℝ) else 0) = if z r = v then 1 else 0 := by
    have h4 : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff]
    filter_upwards [h4] with r hr hr'
    rw [Set.uIoc_of_le h1] at hr'
    rw [h.eq n r hr'.1.le ((lt_of_le_of_ne hr'.2 hr).trans_le h2)]
  constructor
  · exact (intervalIntegrable_const (c := if x n = v then (1 : ℝ) else 0)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 h3)
  · rw [← intervalIntegral.integral_congr_ae h3, intervalIntegral.integral_const]
    split_ifs
    · rw [smul_eq_mul, mul_one]
    · rw [smul_zero]

open scoped Classical in
/-- `L(v, t) = L(v, τ_n) + 1{z_t = v} (t - τ_n)` for `τ_n ≤ t ≤ τ_{n+1}`. -/
theorem occupation_eq (h : IsJumpPath z x s) (v : V) (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t ≤ jumpTime s (n + 1)) : occupation ℓ z v t =
      vrjpWeight ℓ x s n v + if x n = v then t - jumpTime s n else 0 := by
  have key : ∀ n, IntervalIntegrable (fun r ↦ if z r = v then (1 : ℝ) else 0) volume 0 (jumpTime s n) ∧
      ∫ r in (0 : ℝ)..jumpTime s n, (if z r = v then (1 : ℝ) else 0) =
        ∑ k ∈ range n, if x k = v then s k else 0 := by
    intro n
    induction n with
    | zero =>
      rw [jumpTime_zero]
      exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ n ih =>
      have hle : jumpTime s n ≤ jumpTime s (n + 1) := by
        rw [jumpTime_succ]
        linarith [h.pos n]
      obtain ⟨h3, h4⟩ := h.integral_eq v n hle le_rfl
      refine ⟨ih.1.trans h3, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 h3, ih.2, h4, Finset.sum_range_succ,
        jumpTime_succ, add_sub_cancel_left]
  obtain ⟨h3, h4⟩ := h.integral_eq v n h1 h2
  rw [occupation, ← intervalIntegral.integral_add_adjacent_intervals (key n).1 h3, (key n).2, h4,
    vrjpWeight, add_assoc]

/-- At the time of the `n`-th jump. -/
theorem occupation_jumpTime (h : IsJumpPath z x s) (v : V) (n : ℕ) :
    occupation ℓ z v (jumpTime s n) = vrjpWeight ℓ x s n v := by
  classical
  have h1 := h.occupation_eq (ℓ := ℓ) v n le_rfl (by
    rw [jumpTime_succ]
    linarith [h.pos n])
  rw [h1, sub_self]
  simp

/-- Between two jumps the number `L(v, t)` changes only for `v = z_t`. In particular the jump rates are
constant between two jumps. -/
theorem occupation_of_ne (h : IsJumpPath z x s) {v : V} (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t ≤ jumpTime s (n + 1)) (hv : v ≠ x n) :
    occupation ℓ z v t = vrjpWeight ℓ x s n v := by
  classical
  rw [h.occupation_eq v n h1 h2, if_neg hv.symm, add_zero]

/-- The clock between two jumps. -/
theorem clock_eq (h : IsJumpPath z x s) (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t ≤ jumpTime s (n + 1)) : clock ℓ z t = jumpTime (timeChange ℓ x s) n +
      ((vrjpWeight ℓ x s n (x n) + (t - jumpTime s n)) ^ 2 - vrjpWeight ℓ x s n (x n) ^ 2) := by
  classical
  have h3 : ∀ v, occupation ℓ z v t ^ 2 - ℓ v ^ 2 =
      (∑ k ∈ range n, if x k = v then timeChange ℓ x s k else 0) + if x n = v then
        ((vrjpWeight ℓ x s n (x n) + (t - jumpTime s n)) ^ 2 - vrjpWeight ℓ x s n (x n) ^ 2)
          else 0 := by
    intro v
    have h4 := h.occupation_eq (ℓ := ℓ) v n h1 h2
    have h5 := vrjpWeight_sq (ℓ := ℓ) x s n v
    by_cases hv : x n = v
    · subst hv
      rw [if_pos rfl] at h4 ⊢
      have h6 : occupation ℓ z (x n) t = vrjpWeight ℓ x s n (x n) + (t - jumpTime s n) := by
        convert! h4
      rw [h6]
      have h7 : vrjpWeight ℓ x s n (x n) ^ 2 - ℓ (x n) ^ 2 =
          ∑ k ∈ range n, if x k = x n then timeChange ℓ x s k else 0 := by
        rw [h5]
        ring
      rw [← h7]
      ring
    · rw [h.occupation_of_ne n h1 h2 (Ne.symm hv), if_neg hv, h5]
      ring
  have hs1 : ∀ (k : ℕ) (c : ℝ), HasSum (fun v ↦ if x k = v then c else 0) c := fun k c ↦ by
    have h4 := hasSum_ite_eq (x k) c
    simpa only [eq_comm] using h4
  have h4 : HasSum (fun v ↦ (∑ k ∈ range n, if x k = v then timeChange ℓ x s k else 0) + if x n = v then
      ((vrjpWeight ℓ x s n (x n) + (t - jumpTime s n)) ^ 2 - vrjpWeight ℓ x s n (x n) ^ 2) else 0)
      (jumpTime (timeChange ℓ x s) n + ((vrjpWeight ℓ x s n (x n) + (t - jumpTime s n)) ^ 2 -
        vrjpWeight ℓ x s n (x n) ^ 2)) :=
    (hasSum_sum fun k _ ↦ hs1 k _).add (hs1 n _)
  rw [clock]
  simp only [h3]
  exact h4.tsum_eq

variable (hℓ : ∀ v, 0 < ℓ v)
include hℓ

/-- **The time change**, first part: `D(τ_n) ≤ D(t)` for `τ_n ≤ t`. -/
theorem jumpTime_le_clock (h : IsJumpPath z x s) (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t < jumpTime s (n + 1)) : jumpTime (timeChange ℓ x s) n ≤ clock ℓ z t := by
  have h3 : 0 < vrjpWeight ℓ x s n (x n) :=
    (hℓ _).trans_le (le_vrjpWeight x (fun k _ ↦ (h.pos k).le) _)
  rw [h.clock_eq n h1 h2.le, le_add_iff_nonneg_right, sub_nonneg]
  exact pow_le_pow_left₀ h3.le (by linarith) 2

/-- **The time change**, second part: `D(t) < D(τ_{n+1})` for `t < τ_{n+1}`. Hence the path
`t ↦ z_{D^{-1}(t)}` has the positions `x_n` and the holding times `D(τ_{n+1}) - D(τ_n)`, which are the numbers
`timeChange ℓ x s n`. -/
theorem clock_lt_jumpTime (h : IsJumpPath z x s) (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t < jumpTime s (n + 1)) : clock ℓ z t < jumpTime (timeChange ℓ x s) (n + 1) := by
  have h3 : 0 < vrjpWeight ℓ x s n (x n) :=
    (hℓ _).trans_le (le_vrjpWeight x (fun k _ ↦ (h.pos k).le) _)
  rw [h.clock_eq n h1 h2.le, jumpTime_succ, add_lt_add_iff_left, timeChange, sub_lt_sub_iff_right]
  rw [jumpTime_succ] at h2
  exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

/-- The holding times of the time-changed path are positive. -/
theorem timeChange_pos (h : IsJumpPath z x s) (n : ℕ) : 0 < timeChange ℓ x s n := by
  have h3 : 0 < vrjpWeight ℓ x s n (x n) :=
    (hℓ _).trans_le (le_vrjpWeight x (fun k _ ↦ (h.pos k).le) _)
  rw [timeChange, sub_pos]
  exact pow_lt_pow_left₀ (by linarith [h.pos n]) h3.le two_ne_zero

end IsJumpPath

/-! ### The path with given positions and holding times -/

open scoped Classical in
/-- The state at time `t ≥ 0` of the path with the positions `x_n` and the holding times `s_n`: it is `x_n` if
`τ_n ≤ t < τ_{n+1}`, and `none` if `t` is not smaller than the explosion time. -/
noncomputable def jumpPath (x : ℕ → V) (s : ℕ → ℝ) (t : ℝ) : Option V :=
  if h : ∃ n, jumpTime s n ≤ t ∧ t < jumpTime s (n + 1) then some (x (Nat.find h)) else none

theorem eq_of_jumpTime (hs : ∀ n, 0 < s n) {n m : ℕ} {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t < jumpTime s (n + 1)) (h3 : jumpTime s m ≤ t) (h4 : t < jumpTime s (m + 1)) : n = m := by
  have hmono := jumpTime_strictMono hs
  exact le_antisymm (Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 (h1.trans_lt h4)))
    (Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 (h3.trans_lt h2)))

theorem jumpPath_eq (x : ℕ → V) (hs : ∀ n, 0 < s n) {n : ℕ} {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t < jumpTime s (n + 1)) : jumpPath x s t = some (x n) := by
  classical
  have hex : ∃ n, jumpTime s n ≤ t ∧ t < jumpTime s (n + 1) := ⟨n, h1, h2⟩
  rw [jumpPath, dif_pos hex]
  have h3 := Nat.find_spec hex
  rw [eq_of_jumpTime hs h3.1 h3.2 h1 h2]

theorem isJumpPath_getD (x : ℕ → V) (hs : ∀ n, 0 < s n) (v : V) :
    IsJumpPath (fun t ↦ (jumpPath x s t).getD v) x s :=
  ⟨hs, fun n t h1 h2 ↦ by rw [jumpPath_eq x hs h1 h2, Option.getD_some]⟩

/-- **The time-changed path**: `z_{D^{-1}(r)} = z_t` for `r = D(t)`, where `t` is a time before the explosion. -/
theorem IsJumpPath.jumpPath_clock (hℓ : ∀ v, 0 < ℓ v) (h : IsJumpPath z x s) {n : ℕ} {t : ℝ}
    (h1 : jumpTime s n ≤ t) (h2 : t < jumpTime s (n + 1)) :
    jumpPath x (timeChange ℓ x s) (clock ℓ z t) = some (z t) := by
  rw [jumpPath_eq x (h.timeChange_pos hℓ) (h.jumpTime_le_clock hℓ n h1 h2)
    (h.clock_lt_jumpTime hℓ n h1 h2), h.eq n t h1 h2]

end RWRETrees
