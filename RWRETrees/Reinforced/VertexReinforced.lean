module

public import RWRETrees.Markov.JumpPath
public import RWRETrees.Tree.Growth

/-! # The vertex-reinforced jump process

* `vrjpWeight ℓ x s n v`: the number `L(v, τ_n) = ℓ_v + ∫_0^{τ_n} 1{Z_s = v} ds` for the jump process with
  the positions `x_k` and the holding times `s_k`, where `τ_n` is the time of the `n`-th jump.
* `IsVRJP T ℓ μ Z X S`: the process `Z = (Z_t)` is a vertex-reinforced jump process on `T` with the
  initial values `ℓ_v`, the sequence of positions `X = (X_n)` and the sequence of holding times
  `S = (S_n)`: it starts at the root, and it jumps from `Z_t` to a neighbour `v` with the rate `L(v, t)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*}

open scoped Classical in
/-- The number `L(v, τ_n) = ℓ_v + ∑_{k < n} 1{x_k = v} s_k`: the initial value plus the time spent at `v`
before the `n`-th jump. -/
noncomputable def vrjpWeight (ℓ : V → ℝ) (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ) (v : V) : ℝ :=
  ℓ v + ∑ k ∈ range n, if x k = v then s k else 0

variable {ℓ : V → ℝ}

theorem vrjpWeight_zero (x : ℕ → V) (s : ℕ → ℝ) (v : V) : vrjpWeight ℓ x s 0 v = ℓ v := by
  simp [vrjpWeight]

theorem vrjpWeight_succ_self (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ) :
    vrjpWeight ℓ x s (n + 1) (x n) = vrjpWeight ℓ x s n (x n) + s n := by
  rw [vrjpWeight, vrjpWeight, Finset.sum_range_succ, if_pos rfl, add_assoc]

theorem vrjpWeight_succ_of_ne (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ) {v : V} (h : v ≠ x n) :
    vrjpWeight ℓ x s (n + 1) v = vrjpWeight ℓ x s n v := by
  rw [vrjpWeight, vrjpWeight, Finset.sum_range_succ, if_neg h.symm, add_zero]

theorem le_vrjpWeight (x : ℕ → V) {s : ℕ → ℝ} {n : ℕ} (hs : ∀ k < n, 0 ≤ s k) (v : V) :
    ℓ v ≤ vrjpWeight ℓ x s n v := by
  rw [vrjpWeight, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  split_ifs
  exacts [hs k (Finset.mem_range.1 hk), le_rfl]

theorem vrjpWeight_le (x : ℕ → V) {s : ℕ → ℝ} {n : ℕ} (hs : ∀ k < n, 0 ≤ s k) (v : V) :
    vrjpWeight ℓ x s n v ≤ ℓ v + jumpTime s n := by
  rw [vrjpWeight, jumpTime, add_le_add_iff_left]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  split_ifs
  exacts [le_rfl, hs k (Finset.mem_range.1 hk)]

theorem vrjpWeight_of_notMem (x : ℕ → V) (s : ℕ → ℝ) {n : ℕ} {v : V} (h : ∀ k < n, x k ≠ v) :
    vrjpWeight ℓ x s n v = ℓ v := by
  rw [vrjpWeight, Finset.sum_eq_zero fun k hk ↦ if_neg (h k (Finset.mem_range.1 hk)), add_zero]

theorem vrjpWeight_congr {x x' : ℕ → V} {s s' : ℕ → ℝ} {n : ℕ} (hx : ∀ k ≤ n, x k = x' k)
    (hs : ∀ k < n, s k = s' k) : vrjpWeight ℓ x s n = vrjpWeight ℓ x' s' n := by
  classical
  funext v
  rw [vrjpWeight, vrjpWeight]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [hx k hk'.le, hs k hk']

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem isRate_vrjpWeight (ℓ : V → ℝ) : IsRate fun _ : Unit ↦ vrjpWeight ℓ where
  measurable n u := by
    classical
    simp only [vrjpWeight]
    refine measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦ ?_)
    have h1 : Measurable fun h : Unit × (ℕ → V) × (ℕ → ℝ) ↦ h.2.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    exact Measurable.ite (h1 (measurableSet_singleton u))
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)) measurable_const
  congr _ _ _ _ _ _ hx hs := vrjpWeight_congr hx hs

/-- `Z` is a vertex-reinforced jump process on `T` with the initial values `ℓ_v`. Here `X_n` is the
position after the `n`-th jump, `S_n` is the holding time at this position, and `τ_n = S_0 + … + S_{n-1}`
is the time of the `n`-th jump. The process starts at the root. Given the history up to the `n`-th jump,
it jumps to the neighbour `u` of `X_n` with the rate `L(u, τ_n)`: this rate does not change before the
next jump, because the process does not visit `u` between the two jumps. -/
structure IsVRJP {Ω : Type*} [MeasurableSpace Ω] (T : RootedTree V) (ℓ : V → ℝ) (μ : Measure Ω)
    (Z : ℝ → Ω → V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) : Prop where
  measurable_pos : ∀ n, Measurable (X n)
  measurable_time : ∀ n, Measurable (S n)
  start : ∀ᵐ y ∂μ, X 0 y = T.root
  time_pos : ∀ᵐ y ∂μ, ∀ n, 0 < S n y
  step : ∀ n u t, 0 ≤ t → μ⟦{y | X (n + 1) y = u} ∩ {y | t < S n y} | jumpHistory X S n⟧ =ᵐ[μ]
    fun y ↦ jumpTail T (X n y) (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n) u t
  path : ∀ᵐ y ∂μ, ∀ n t, jumpTime (fun k ↦ S k y) n ≤ t → t < jumpTime (fun k ↦ S k y) (n + 1) →
    Z t y = X n y

variable {Ω : Type*} [MeasurableSpace Ω] {T : RootedTree V} {μ : Measure Ω} {Z : ℝ → Ω → V}
  {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}

omit [DiscreteMeasurableSpace V] in
/-- The vertex-reinforced jump process as a jump process without a random parameter. -/
theorem IsVRJP.isJumpProcess (h : IsVRJP T ℓ μ Z X S) :
    IsJumpProcess T μ (fun _ ↦ ()) X S fun _ : Unit ↦ vrjpWeight ℓ where
  measurable_param := measurable_const
  measurable_pos := h.measurable_pos
  measurable_time := h.measurable_time
  start := h.start
  time_pos := h.time_pos
  step n u t ht := by
    rw [MeasurableSpace.comap_const, bot_sup_eq]
    exact h.step n u t ht

omit [DiscreteMeasurableSpace V] in
theorem IsVRJP.ae_pos (h : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v) :
    ∀ᵐ y ∂μ, ∀ n u, 0 < vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u := by
  filter_upwards [h.time_pos] with y hy n u
  exact (hℓ u).trans_le (le_vrjpWeight _ (fun k _ ↦ (hy k).le) u)

/-! ### Paths of nearest-neighbour processes -/

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- A nearest-neighbour path from the root to a vertex above `u` visits `u`. -/
theorem exists_eq_of_isAnc {x : ℕ → V} (h0 : x 0 = T.root) {n : ℕ}
    (hx : ∀ k < n, x (k + 1) ∈ T.nbrs (x k)) {u : V} (hu : T.IsAnc u (x n)) : ∃ k ≤ n, x k = u := by
  induction n with
  | zero =>
    rw [h0, T.isAnc_root_iff] at hu
    exact ⟨0, le_rfl, h0.trans hu.symm⟩
  | succ n ih =>
    have ih' := ih fun k hk ↦ hx k (hk.trans (Nat.lt_succ_self n))
    have h1 : T.IsAnc u (x n) → ∃ k ≤ n + 1, x k = u := fun h ↦ by
      obtain ⟨k, hk, hk'⟩ := ih' h
      exact ⟨k, hk.trans (Nat.le_succ n), hk'⟩
    rcases T.mem_nbrs.1 (hx n (Nat.lt_succ_self n)) with ⟨_, h2⟩ | h2
    · rw [h2] at hu
      exact h1 (hu.trans (T.parent_isAnc _))
    · rcases (T.isAnc_iff_eq_or_parent (T.ne_root_of_mem_children h2)).1 hu with h3 | h3
      · exact ⟨n + 1, le_rfl, h3.symm⟩
      · rw [T.parent_of_mem_children h2] at h3
        exact h1 h3

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The process can first visit a vertex `v ≠ ρ` only by a jump from `v⁻¹`. -/
theorem eq_parent_of_first_visit {x : ℕ → V} (h0 : x 0 = T.root) {n : ℕ}
    (hx : ∀ k < n, x (k + 1) ∈ T.nbrs (x k)) {v : V} (hv : v ∈ T.nbrs (x n)) (hnv : ∀ k ≤ n, x k ≠ v) :
    x n = T.parent v := by
  rcases T.mem_nbrs.1 hv with ⟨_, rfl⟩ | h1
  · obtain ⟨k, hk, hk'⟩ := exists_eq_of_isAnc h0 hx (T.parent_isAnc (x n))
    exact absurd hk' (hnv k hk)
  · exact (T.parent_of_mem_children h1).symm

end RWRETrees
