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
* `IsJumpPath.clock_eq_integral`: the formula `D(t) = 2 ∫_0^t L(z_s, s) ds`.
* `IsJumpPath.jumpTime_le_clock`, `IsJumpPath.clock_lt_jumpTime`: the time-changed path `t ↦ z_{D^{-1}(t)}` has
  the positions `x_n` and the holding times `timeChange ℓ x s n`.
* `jumpPath x s t`: the state at time `t` of the path with the positions `x` and the holding times `s`.
* `IsJumpPath.jumpPath_timeChange_eq_some_iff`: the state at time `t` of the time-changed path is `z_r`, where
  `D(r) = t`.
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

/-- The integral of `L(z_r, r)` between the `n`-th jump and the time `t` before the next jump. -/
theorem integral_occupation_eq (h : IsJumpPath z x s) (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t ≤ jumpTime s (n + 1)) :
    IntervalIntegrable (fun r ↦ occupation ℓ z (z r) r) volume (jumpTime s n) t ∧
      2 * ∫ r in jumpTime s n..t, occupation ℓ z (z r) r =
        (vrjpWeight ℓ x s n (x n) + (t - jumpTime s n)) ^ 2 - vrjpWeight ℓ x s n (x n) ^ 2 := by
  classical
  set L := vrjpWeight ℓ x s n (x n) with hL
  have h3 : ∀ᵐ r, r ∈ Set.uIoc (jumpTime s n) t →
      L + (r - jumpTime s n) = occupation ℓ z (z r) r := by
    have h4 : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff]
    filter_upwards [h4] with r hr hr'
    rw [Set.uIoc_of_le h1] at hr'
    have h5 : r < jumpTime s (n + 1) := (lt_of_le_of_ne hr'.2 hr).trans_le h2
    have h6 := h.occupation_eq (ℓ := ℓ) (x n) n hr'.1.le h5.le
    rw [if_pos rfl] at h6
    rw [h.eq n r hr'.1.le h5]
    exact h6.symm
  have h4 : Continuous fun r : ℝ ↦ L + (r - jumpTime s n) := by fun_prop
  refine ⟨(h4.intervalIntegrable _ _).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 h3), ?_⟩
  have h5 : ∀ r ∈ Set.uIcc (jumpTime s n) t,
      HasDerivAt (fun r ↦ (L + (r - jumpTime s n)) ^ 2 / 2) (L + (r - jumpTime s n)) r := fun r _ ↦ by
    have h6 := ((((hasDerivAt_id r).sub_const (jumpTime s n)).const_add L).pow 2).div_const 2
    simpa using h6
  rw [← intervalIntegral.integral_congr_ae h3,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h5 (h4.intervalIntegrable _ _), sub_self, add_zero]
  ring

/-- **The clock as an integral**: `∑_v (L(v, t)^2 - ℓ_v^2) = 2 ∫_0^t L(z_r, r) dr`. -/
theorem clock_eq_integral (h : IsJumpPath z x s) (n : ℕ) {t : ℝ} (h1 : jumpTime s n ≤ t)
    (h2 : t ≤ jumpTime s (n + 1)) : clock ℓ z t = 2 * ∫ r in (0 : ℝ)..t, occupation ℓ z (z r) r := by
  have key : ∀ n, IntervalIntegrable (fun r ↦ occupation ℓ z (z r) r) volume 0 (jumpTime s n) ∧
      2 * ∫ r in (0 : ℝ)..jumpTime s n, occupation ℓ z (z r) r = jumpTime (timeChange ℓ x s) n := by
    intro n
    induction n with
    | zero =>
      rw [jumpTime_zero, jumpTime_zero]
      exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ n ih =>
      have hle : jumpTime s n ≤ jumpTime s (n + 1) := by
        rw [jumpTime_succ]
        linarith [h.pos n]
      obtain ⟨h3, h4⟩ := h.integral_occupation_eq (ℓ := ℓ) n hle le_rfl
      refine ⟨ih.1.trans h3, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 h3, mul_add, ih.2, h4, jumpTime_succ,
        jumpTime_succ, add_sub_cancel_left]
      rfl
  obtain ⟨h3, h4⟩ := h.integral_occupation_eq (ℓ := ℓ) n h1 h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (key n).1 h3, mul_add, (key n).2, h4,
    h.clock_eq n h1 h2]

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

/-- A path with the positions `x_n` and the holding times `s_n` is at `v` at the time `t`, before the
explosion. -/
theorem IsJumpPath.jumpPath_eq_some_iff (h : IsJumpPath z x s) {t : ℝ} {v : V} :
    jumpPath x s t = some v ↔ (0 ≤ t ∧ ∃ n, t < jumpTime s n) ∧ z t = v := by
  classical
  constructor
  · intro h1
    rw [jumpPath] at h1
    split_ifs at h1 with hex
    · obtain ⟨h2, h3⟩ := Nat.find_spec hex
      refine ⟨⟨?_, _, h3⟩, ?_⟩
      · exact (Finset.sum_nonneg fun k _ ↦ (h.pos k).le).trans h2
      · rw [h.eq _ t h2 h3]
        exact Option.some.inj h1
  · rintro ⟨⟨h1, hex⟩, rfl⟩
    -- the last jump before the time `t`
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
      have h2 := Nat.find_spec hex
      rw [h0, jumpTime_zero] at h2
      exact absurd h1 h2.not_ge
    have h2 := Nat.find_spec hex
    rw [hn] at h2
    have h3 : jumpTime s n ≤ t := not_lt.1 (Nat.find_min hex (m := n) (by omega))
    rw [jumpPath_eq x h.pos h3 h2, h.eq n t h3 h2]

/-- **The time-changed path** is at `v` at the time `t` if and only if `D(r) = t` and `z_r = v` for some time `r`
before the explosion, that is, `z_{D^{-1}(t)} = v`. -/
theorem IsJumpPath.jumpPath_timeChange_eq_some_iff (hℓ : ∀ v, 0 < ℓ v) (h : IsJumpPath z x s) {t : ℝ}
    {v : V} : jumpPath x (timeChange ℓ x s) t = some v ↔
      ∃ r, (0 ≤ r ∧ ∃ n, r < jumpTime s n) ∧ clock ℓ z r = t ∧ z r = v := by
  classical
  constructor
  · intro h1
    rw [jumpPath] at h1
    split_ifs at h1 with hex
    · obtain ⟨h2, h3⟩ := Nat.find_spec hex
      set n := Nat.find hex with hn
      -- solve the equation `D(r) = t` between the two jumps
      set L := vrjpWeight ℓ x s n (x n) with hL
      have hL0 : 0 < L := (hℓ _).trans_le (le_vrjpWeight x (fun k _ ↦ (h.pos k).le) _)
      set a := √(t - jumpTime (timeChange ℓ x s) n + L ^ 2) with ha
      have ha2 : a ^ 2 = t - jumpTime (timeChange ℓ x s) n + L ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_nonneg L])
      have hLa : L ≤ a := Real.le_sqrt_of_sq_le (by linarith)
      have haL : a < L + s n := by
        refine lt_of_pow_lt_pow_left₀ 2 (by linarith [h.pos n]) ?_
        rw [jumpTime_succ, timeChange, ← hL] at h3
        rw [ha2]
        linarith
      have h4 : jumpTime s n ≤ jumpTime s n + (a - L) := by linarith
      have h5 : jumpTime s n + (a - L) < jumpTime s (n + 1) := by
        rw [jumpTime_succ]
        linarith
      refine ⟨jumpTime s n + (a - L), ⟨?_, _, h5⟩, ?_, ?_⟩
      · exact (Finset.sum_nonneg fun k _ ↦ (h.pos k).le).trans h4
      · rw [h.clock_eq n h4 h5.le, ← hL]
        have h6 : L + (jumpTime s n + (a - L) - jumpTime s n) = a := by ring
        rw [h6, ha2]
        ring
      · rw [h.eq n _ h4 h5]
        exact Option.some.inj h1
  · rintro ⟨r, hr, rfl, rfl⟩
    have h1 := h.jumpPath_eq_some_iff.2 ⟨hr, rfl⟩
    rw [jumpPath] at h1
    split_ifs at h1 with hex
    · obtain ⟨h2, h3⟩ := Nat.find_spec hex
      exact h.jumpPath_clock hℓ h2 h3

end RWRETrees
