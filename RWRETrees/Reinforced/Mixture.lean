module

public import RWRETrees.Distributions.InverseGaussian
public import RWRETrees.Reinforced.TimeChange

/-! # The time-changed vertex-reinforced jump process as a mixture of Markov jump processes

* `mixRate T ℓ lam v u`: the rate of the jump from `v` to `u` in Lemma 7.2, for given values `lam` of the
  random variables `Λ_v`.
* `mixDensity_eq`: the density of the holding times of the Markov jump process with these rates, as a
  product over the edges.
* `newDensity_eq`: the density of the holding times of the time-changed vertex-reinforced jump process, as
  a product over the edges.
* `lintegral_mixDensity`: the expectation of the first density over independent random variables
  `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})` is the second density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {ℓ : V → ℝ}

/-! ### Steps of nearest-neighbour paths and sums over the edges -/

/-- A step from `a` to a neighbour `b` changes the set of the edges between the root and the current
position by one edge `e`. -/
theorem exists_edge_of_step {a b : V} (h : b ∈ T.nbrs a) : ∃ e, e ≠ T.root ∧
    (∀ v, v ≠ e → (T.IsAnc v b ↔ T.IsAnc v a)) ∧
      ((b ∈ T.children a ∧ e = b ∧ ¬T.IsAnc e a ∧ T.IsAnc e b) ∨
        (b = T.parent a ∧ e = a ∧ T.IsAnc e a ∧ ¬T.IsAnc e b)) := by
  rcases T.mem_nbrs.1 h with ⟨h1, rfl⟩ | h1
  · refine ⟨a, h1, fun v hv ↦ ?_, Or.inr ⟨rfl, rfl, T.isAnc_refl a, fun h2 ↦ ?_⟩⟩
    · rw [T.isAnc_iff_eq_or_parent (u := v) h1]
      exact (or_iff_right hv).symm
    · have h3 := h2.level_le
      have h4 := T.level_parent_add_one h1
      omega
  · refine ⟨b, T.ne_root_of_mem_children h1, fun v hv ↦ ?_,
      Or.inl ⟨h1, rfl, fun h2 ↦ ?_, T.isAnc_refl b⟩⟩
    · rw [T.isAnc_iff_eq_or_parent (u := v) (T.ne_root_of_mem_children h1),
        T.parent_of_mem_children h1]
      exact or_iff_right hv
    · have h3 := h2.level_le
      have h4 := T.level_of_mem_children h1
      omega

theorem level_le_of_path {x : ℕ → V} (h0 : x 0 = T.root) {n : ℕ}
    (hx : ∀ k < n, x (k + 1) ∈ T.nbrs (x k)) : ∀ k ≤ n, T.level (x k) ≤ k := by
  intro k hk
  induction k with
  | zero => rw [h0, T.level_root]
  | succ k ih =>
    have h1 := ih (by omega)
    rcases T.mem_nbrs.1 (hx k hk) with ⟨_, h2⟩ | h2
    · rw [h2, T.level_parent]
      omega
    · rw [T.level_of_mem_children h2]
      omega

open scoped Classical in
/-- A sum over the edges with a term for each edge at `x`. -/
theorem sum_erase_root_eq {x : V} {W : Finset V} (hx : x ∈ W) (hW : T.children x ⊆ W) (f : V → ℝ) :
    ∑ v ∈ W.erase T.root, ((if T.parent v = x then f v else 0) +
      if v = x then f (T.parent v) else 0) = ∑ w ∈ T.nbrs x, f w := by
  have h1 : ∑ v ∈ W.erase T.root, (if T.parent v = x then f v else 0) = ∑ w ∈ T.children x, f w := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, T.mem_children]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · exact fun h ↦ ⟨⟨h.1, hW (T.mem_children.2 h)⟩, h.2⟩
  rw [Finset.sum_add_distrib, h1, Finset.sum_ite_eq']
  by_cases hr : x = T.root
  · rw [if_neg fun h ↦ (Finset.mem_erase.1 h).1 hr, add_zero, hr, T.nbrs_root]
  · rw [if_pos (Finset.mem_erase.2 ⟨hr, hx⟩), T.sum_nbrs_of_ne_root hr, add_comm]

/-- Changing one factor of a product. -/
theorem prod_eq_prod_mul_of_eq_off {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {e : ι} {c : ℝ}
    (he : e ∈ s) (h : ∀ v ∈ s, v ≠ e → g v = f v) (hc : g e = f e * c) :
    ∏ v ∈ s, g v = (∏ v ∈ s, f v) * c := by
  classical
  rw [← Finset.mul_prod_erase s g he, ← Finset.mul_prod_erase s f he, hc]
  have h1 : ∏ v ∈ s.erase e, g v = ∏ v ∈ s.erase e, f v :=
    Finset.prod_congr rfl fun v hv ↦ h v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  rw [h1]
  ring

/-! ### The Markov jump processes -/

open scoped Classical in
/-- The rate of the jump from `v` to its neighbour `u` in Lemma 7.2: it is `ℓ_u Λ_u / (2 ℓ_v)` for a child
`u` of `v`, and `ℓ_u / (2 ℓ_v Λ_v)` for the parent `u = v⁻¹`. -/
noncomputable def mixRate (T : RootedTree V) (ℓ lam : V → ℝ) (v u : V) : ℝ :=
  if u ∈ T.children v then ℓ u * lam u / (2 * ℓ v) else ℓ u / (2 * ℓ v * lam v)

theorem mixRate_child {lam : V → ℝ} {v u : V} (h : u ∈ T.children v) :
    mixRate T ℓ lam v u = ℓ u * lam u / (2 * ℓ v) := if_pos h

theorem mixRate_parent (lam : V → ℝ) (v : V) :
    mixRate T ℓ lam v (T.parent v) = ℓ (T.parent v) / (2 * ℓ v * lam v) :=
  if_neg (T.parent_notMem_children v)

theorem mixRate_pos (hℓ : ∀ v, 0 < ℓ v) {lam : V → ℝ} (hlam : ∀ v, 0 < lam v) (v u : V) :
    0 < mixRate T ℓ lam v u := by
  have h1 := hℓ u
  have h2 := hℓ v
  have h3 := hlam u
  have h4 := hlam v
  rw [mixRate]
  split_ifs <;> positivity

/-- The rates of the Markov jump process as functions of the past. -/
noncomputable def mixRates (T : RootedTree V) (ℓ : V → ℝ) (lam : V → ℝ) (x : ℕ → V) (_ : ℕ → ℝ)
    (n : ℕ) (u : V) : ℝ := mixRate T ℓ lam (x n) u

open scoped Classical in
/-- The time spent at `v` before the `n`-th jump. -/
noncomputable def localTime (x : ℕ → V) (r : ℕ → ℝ) (n : ℕ) (v : V) : ℝ :=
  ∑ k ∈ range n, if x k = v then r k else 0

theorem localTime_nonneg (x : ℕ → V) {r : ℕ → ℝ} {n : ℕ} (hr : ∀ k < n, 0 ≤ r k) (v : V) :
    0 ≤ localTime x r n v := by
  classical
  refine Finset.sum_nonneg fun k hk ↦ ?_
  split_ifs
  exacts [hr k (Finset.mem_range.1 hk), le_rfl]

open scoped Classical in
theorem localTime_succ (x : ℕ → V) (r : ℕ → ℝ) (n : ℕ) (v : V) :
    localTime x r (n + 1) v = localTime x r n v + if x n = v then r n else 0 :=
  Finset.sum_range_succ _ _

open scoped Classical in
/-- The factor of the edge `{v⁻¹, v}` in the density of the holding times, for the value `y` of `Λ_v`. -/
noncomputable def edgeFactor (T : RootedTree V) (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) (r : ℕ → ℝ) (v : V)
    (y : ℝ) : ℝ :=
  (if T.IsAnc v (x n) then ℓ v * y / ℓ (T.parent v) else 1) *
    Real.exp (-(localTime x r n (T.parent v) * (ℓ v * y / (2 * ℓ (T.parent v))) +
      localTime x r n v * (ℓ (T.parent v) / (2 * ℓ v * y))))

open scoped Classical in
theorem measurable_edgeFactor (x : ℕ → V) (n : ℕ) (r : ℕ → ℝ) (v : V) :
    Measurable fun y ↦ edgeFactor T ℓ x n r v y := by
  simp only [edgeFactor]
  split_ifs <;> fun_prop

open scoped Classical in
/-- **The density of the holding times of the Markov jump process**, as a product over the edges. -/
theorem mixDensity_eq (hℓ : ∀ v, 0 < ℓ v) {lam : V → ℝ} (hlam : ∀ v, 0 < lam v) {x : ℕ → V}
    (h0 : x 0 = T.root) {n : ℕ} (hx : ∀ k < n, x (k + 1) ∈ T.nbrs (x k)) {r : ℕ → ℝ}
    (hr : ∀ k < n, 0 < r k) {W : Finset V} (hW : ∀ v, T.level v ≤ n → v ∈ W) :
    pathDensity T (mixRates T ℓ) lam x n r =
      ENNReal.ofReal ((1 / 2) ^ n * ∏ v ∈ W.erase T.root, edgeFactor T ℓ x n r v (lam v)) := by
  induction n with
  | zero =>
    have h1 : ∀ v ∈ W.erase T.root, edgeFactor T ℓ x 0 r v (lam v) = 1 := fun v hv ↦ by
      have h2 : ¬T.IsAnc v (x 0) := by
        rw [h0, T.isAnc_root_iff]
        exact Finset.ne_of_mem_erase hv
      simp [edgeFactor, if_neg h2, localTime]
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one, pathDensity, Finset.prod_range_zero, pow_zero,
      mul_one, ENNReal.ofReal_one]
  | succ n ih =>
    have hx' : ∀ k < n, x (k + 1) ∈ T.nbrs (x k) := fun k hk ↦ hx k (hk.trans (Nat.lt_succ_self n))
    have hxn := hx n (Nat.lt_succ_self n)
    have hlev := level_le_of_path h0 hx
    rw [pathDensity_succ, ih hx' (fun k hk ↦ hr k (hk.trans (Nat.lt_succ_self n)))
      fun v hv ↦ hW v (hv.trans (Nat.le_succ n)), jumpDensity,
      Set.indicator_of_mem (Set.mem_Ioi.2 (hr n (Nat.lt_succ_self n))), if_pos hxn,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ ↦ ?_))]
    swap
    · have h1 := hℓ v
      have h2 := hℓ (T.parent v)
      have h3 := hlam v
      rw [edgeFactor]
      split_ifs <;> positivity
    congr 1
    -- the factors of the edges, without the exponentials
    set g : ℕ → V → ℝ := fun m v ↦
      if T.IsAnc v (x m) then ℓ v * lam v / ℓ (T.parent v) else 1 with hg
    set E : ℕ → V → ℝ := fun m v ↦ localTime x r m (T.parent v) *
      (ℓ v * lam v / (2 * ℓ (T.parent v))) +
        localTime x r m v * (ℓ (T.parent v) / (2 * ℓ v * lam v)) with hE
    have h1 : ∀ m, ∏ v ∈ W.erase T.root, edgeFactor T ℓ x m r v (lam v) =
        (∏ v ∈ W.erase T.root, g m v) * Real.exp (-∑ v ∈ W.erase T.root, E m v) := fun m ↦ by
      rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      rfl
    -- the step changes one of the factors
    have h2 : ∏ v ∈ W.erase T.root, g (n + 1) v =
        (∏ v ∈ W.erase T.root, g n v) * (2 * mixRate T ℓ lam (x n) (x (n + 1))) := by
      obtain ⟨e, he, he1, he2⟩ := exists_edge_of_step hxn
      have heW : e ∈ W.erase T.root := by
        refine Finset.mem_erase.2 ⟨he, ?_⟩
        rcases he2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact hW _ (hlev _ le_rfl)
        · exact hW _ ((hlev n (Nat.le_succ n)).trans (Nat.le_succ n))
      refine prod_eq_prod_mul_of_eq_off heW (fun v _ hv ↦ ?_) ?_
      · simp only [hg, he1 v hv]
      · rcases he2 with ⟨h3, rfl, h4, h5⟩ | ⟨h3, rfl, h4, h5⟩
        · simp only [hg]
          rw [if_neg h4, if_pos h5, mixRate_child h3, T.parent_of_mem_children h3]
          have := (hℓ (x n)).ne'
          field_simp
        · simp only [hg]
          rw [if_pos h4, if_neg h5, h3, mixRate_parent]
          have h6 := (hℓ (x n)).ne'
          have h7 := (hℓ (T.parent (x n))).ne'
          have h8 := (hlam (x n)).ne'
          field_simp
    -- the exponents
    have h3 : ∑ v ∈ W.erase T.root, E (n + 1) v = ∑ v ∈ W.erase T.root, E n v +
        (∑ w ∈ T.nbrs (x n), mixRate T ℓ lam (x n) w) * r n := by
      have h4 := sum_erase_root_eq (T := T) (x := x n) (W := W)
        (hW _ ((hlev n (Nat.le_succ n)).trans (Nat.le_succ n))) (fun u hu ↦ hW u (by
          rw [T.level_of_mem_children hu]
          exact Nat.succ_le_succ (hlev n (Nat.le_succ n)))) (mixRate T ℓ lam (x n))
      rw [← h4, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' := Finset.ne_of_mem_erase hv
      simp only [hE, localTime_succ]
      by_cases h5 : T.parent v = x n
      · have h6 : v ≠ x n := fun h ↦ by
          have h7 := T.level_parent_add_one hv'
          rw [h5, ← h] at h7
          omega
        have h7 : v ∈ T.children (x n) := h5 ▸ T.mem_children_parent hv'
        rw [if_pos h5.symm, if_neg (Ne.symm h6), if_pos h5, if_neg h6, mixRate_child h7, h5]
        ring
      · rw [if_neg (Ne.symm h5), if_neg h5]
        by_cases h6 : v = x n
        · subst h6
          rw [if_pos rfl, if_pos rfl, mixRate_parent]
          ring
        · rw [if_neg (Ne.symm h6), if_neg h6]
          ring
    rw [h1, h1, h2, h3, neg_add, Real.exp_add]
    simp only [mixRates]
    ring

/-! ### The time-changed vertex-reinforced jump process -/

open scoped Classical in
/-- The factor of the edge `{v⁻¹, v}` in the density of the new holding times. -/
noncomputable def newEdgeFactor (T : RootedTree V) (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) (r : ℕ → ℝ)
    (v : V) : ℝ :=
  ℓ v / (if T.IsAnc v (x n) then newWeight ℓ x r n (T.parent v) else newWeight ℓ x r n v) *
    Real.exp (-(newWeight ℓ x r n v * newWeight ℓ x r n (T.parent v) - ℓ v * ℓ (T.parent v)))

/-- The density vanishes if one of the holding times is not positive. -/
theorem newDensity_eq_zero (x : ℕ → V) {n : ℕ} {r : ℕ → ℝ} (h : ¬∀ k < n, 0 < r k) :
    newDensity T ℓ x n r = 0 := by
  push Not at h
  obtain ⟨k, hk, hs⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_range.2 hk)
    (Set.indicator_of_notMem (fun h' ↦ absurd (Set.mem_Ioi.1 h') (not_lt.2 hs)) _)

/-- The density vanishes if the path is not a nearest-neighbour path. -/
theorem newDensity_eq_zero_of_notMem {x : ℕ → V} {n : ℕ} (r : ℕ → ℝ)
    (h : ¬∀ k < n, x (k + 1) ∈ T.nbrs (x k)) : newDensity T ℓ x n r = 0 := by
  classical
  push Not at h
  obtain ⟨k, hk, hs⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_range.2 hk) ?_
  rw [newJumpDensity, Set.indicator_apply_eq_zero]
  intro _
  rw [if_neg hs, zero_mul, mul_zero, ENNReal.ofReal_zero]

theorem newEdgeFactor_nonneg (hℓ : ∀ v, 0 < ℓ v) (x : ℕ → V) {n : ℕ} {r : ℕ → ℝ}
    (hr : ∀ k < n, 0 ≤ r k) (v : V) : 0 ≤ newEdgeFactor T ℓ x n r v := by
  have h1 := hℓ v
  have h2 := newWeight_pos hℓ x hr v
  have h3 := newWeight_pos hℓ x hr (T.parent v)
  rw [newEdgeFactor]
  split_ifs <;> positivity

open scoped Classical in
/-- **The density of the holding times of the time-changed process**, as a product over the edges. -/
theorem newDensity_eq (hℓ : ∀ v, 0 < ℓ v) {x : ℕ → V} (h0 : x 0 = T.root) {n : ℕ}
    (hx : ∀ k < n, x (k + 1) ∈ T.nbrs (x k)) {r : ℕ → ℝ} (hr : ∀ k < n, 0 < r k) {W : Finset V}
    (hW : ∀ v, T.level v ≤ n → v ∈ W) :
    newDensity T ℓ x n r =
      ENNReal.ofReal ((1 / 2) ^ n * ∏ v ∈ W.erase T.root, newEdgeFactor T ℓ x n r v) := by
  induction n with
  | zero =>
    have h1 : ∀ v ∈ W.erase T.root, newEdgeFactor T ℓ x 0 r v = 1 := fun v hv ↦ by
      have h2 : ¬T.IsAnc v (x 0) := by
        rw [h0, T.isAnc_root_iff]
        exact Finset.ne_of_mem_erase hv
      rw [newEdgeFactor, if_neg h2, newWeight_zero hℓ, newWeight_zero hℓ, sub_self, neg_zero,
        Real.exp_zero, mul_one, div_self (hℓ v).ne']
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one, newDensity, Finset.prod_range_zero, pow_zero,
      mul_one, ENNReal.ofReal_one]
  | succ n ih =>
    have hx' : ∀ k < n, x (k + 1) ∈ T.nbrs (x k) := fun k hk ↦ hx k (hk.trans (Nat.lt_succ_self n))
    have hr' : ∀ k < n, 0 < r k := fun k hk ↦ hr k (hk.trans (Nat.lt_succ_self n))
    have hxn := hx n (Nat.lt_succ_self n)
    have hlev := level_le_of_path h0 hx
    have hlevn : T.level (x n) ≤ n := hlev n (Nat.le_succ n)
    rw [newDensity_succ, ih hx' hr' fun v hv ↦ hW v (hv.trans (Nat.le_succ n)), newJumpDensity,
      Set.indicator_of_mem (Set.mem_Ioi.2 (hr n (Nat.lt_succ_self n))), if_pos hxn,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ ↦
        newEdgeFactor_nonneg hℓ x (fun k hk ↦ (hr' k hk).le) v)),
      ← newWeight_succ_self x fun k hk ↦ (hr' k hk).le]
    congr 1
    set M : ℕ → V → ℝ := fun m ↦ newWeight ℓ x r m with hM
    have hM0 : ∀ v, 0 < M n v := newWeight_pos hℓ x fun k hk ↦ (hr' k hk).le
    have hM1 : ∀ v, 0 < M (n + 1) v := newWeight_pos hℓ x fun k hk ↦ (hr k hk).le
    have hMne : ∀ v, v ≠ x n → M (n + 1) v = M n v := fun v hv ↦ newWeight_succ_of_ne x r n hv
    -- the factors of the edges, without the exponentials
    set g : ℕ → V → ℝ := fun m v ↦
      ℓ v / (if T.IsAnc v (x m) then M m (T.parent v) else M m v) with hg
    set E : ℕ → V → ℝ := fun m v ↦ M m v * M m (T.parent v) - ℓ v * ℓ (T.parent v) with hE
    have h1 : ∀ m, ∏ v ∈ W.erase T.root, newEdgeFactor T ℓ x m r v =
        (∏ v ∈ W.erase T.root, g m v) * Real.exp (-∑ v ∈ W.erase T.root, E m v) := fun m ↦ by
      rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      rfl
    -- the step changes one of the factors
    have h2 : ∏ v ∈ W.erase T.root, g (n + 1) v =
        (∏ v ∈ W.erase T.root, g n v) * (M n (x (n + 1)) / M (n + 1) (x n)) := by
      obtain ⟨e, he, he1, he2⟩ := exists_edge_of_step hxn
      have heW : e ∈ W.erase T.root := by
        refine Finset.mem_erase.2 ⟨he, ?_⟩
        rcases he2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact hW _ (hlev _ le_rfl)
        · exact hW _ (hlevn.trans (Nat.le_succ n))
      refine prod_eq_prod_mul_of_eq_off heW (fun v hvW hv ↦ ?_) ?_
      · simp only [hg, he1 v hv]
        split_ifs with h3
        · rw [hMne]
          intro h4
          have h5 := T.level_parent_add_one (Finset.ne_of_mem_erase hvW)
          have h6 := h3.level_le
          rw [h4] at h5
          omega
        · rw [hMne]
          rintro rfl
          exact h3 (T.isAnc_refl _)
      · have h6 := (hM0 (x (n + 1))).ne'
        have h7 := (hM1 (x n)).ne'
        rcases he2 with ⟨h3, rfl, h4, h5⟩ | ⟨h3, rfl, h4, h5⟩
        · simp only [hg]
          rw [if_neg h4, if_pos h5, T.parent_of_mem_children h3]
          field_simp
        · simp only [hg]
          rw [if_pos h4, if_neg h5, ← h3]
          field_simp
    -- the exponents
    have h3 : ∑ v ∈ W.erase T.root, E (n + 1) v = ∑ v ∈ W.erase T.root, E n v +
        (∑ w ∈ T.nbrs (x n), M n w) * (M (n + 1) (x n) - M n (x n)) := by
      have h4 := sum_erase_root_eq (T := T) (x := x n) (W := W) (hW _ (hlevn.trans (Nat.le_succ n)))
        (fun u hu ↦ hW u (by
          rw [T.level_of_mem_children hu]
          exact Nat.succ_le_succ hlevn)) (M n)
      rw [← h4, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' := Finset.ne_of_mem_erase hv
      have hpv : T.parent v ≠ v := fun h ↦ by
        have h7 := T.level_parent_add_one hv'
        rw [h] at h7
        omega
      simp only [hE]
      by_cases h5 : T.parent v = x n
      · have h6 : v ≠ x n := fun h ↦ hpv (h5.trans h.symm)
        rw [if_pos h5, if_neg h6, hMne v h6, h5]
        ring
      · rw [if_neg h5]
        by_cases h6 : v = x n
        · rw [if_pos h6, hMne _ h5, ← h6]
          ring
        · rw [if_neg h6, hMne _ h5, hMne _ h6]
          ring
    rw [h1, h1, h2, h3, neg_add, Real.exp_add]
    have h7 := (hM1 (x n)).ne'
    simp only [hM] at h7 ⊢
    field_simp
    ring

/-! ### The expectation over the inverse Gaussian random variables -/

/-- The expectation of the factor of one edge. -/
theorem lintegral_edgeFactor (hℓ : ∀ v, 0 < ℓ v) (x : ℕ → V) {n : ℕ} {r : ℕ → ℝ}
    (hr : ∀ k < n, 0 ≤ r k) (v : V) :
    ∫⁻ y, ENNReal.ofReal (edgeFactor T ℓ x n r v y) ∂invGaussian 1 (ℓ v * ℓ (T.parent v)) =
      ENNReal.ofReal (newEdgeFactor T ℓ x n r v) := by
  classical
  set A := ℓ v with hA
  set B := ℓ (T.parent v) with hB
  have hA0 : 0 < A := hℓ v
  have hB0 : 0 < B := hℓ (T.parent v)
  set Mv := newWeight ℓ x r n v with hMv
  set Mp := newWeight ℓ x r n (T.parent v) with hMp
  have hMv0 : 0 < Mv := newWeight_pos hℓ x hr v
  have hMp0 : 0 < Mp := newWeight_pos hℓ x hr _
  have hMv2 : Mv ^ 2 = A ^ 2 + localTime x r n v := newWeight_sq x hr v
  have hMp2 : Mp ^ 2 = B ^ 2 + localTime x r n (T.parent v) := newWeight_sq x hr _
  set α := A * Mp ^ 2 / (2 * B) with hα
  set β := B * Mv ^ 2 / (2 * A) with hβ
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  have hαβ : 2 * √(α * β) = Mp * Mv := by
    have h1 : α * β = (Mp * Mv / 2) ^ 2 := by
      rw [hα, hβ]
      field_simp
    rw [h1, Real.sqrt_sq (by positivity)]
    ring
  -- the integrand
  have hpdf : ∀ y : ℝ, 0 < y → edgeFactor T ℓ x n r v y * invGaussianPDF 1 (A * B) y =
      √(A * B / (2 * Real.pi)) * Real.exp (A * B) *
        ((if T.IsAnc v (x n) then A / B * y else 1) * y ^ (-(3 / 2) : ℝ) *
          Real.exp (-(α * y) - β / y)) := by
    intro y hy
    have h1 : √(A * B / (2 * Real.pi * y ^ 3)) = √(A * B / (2 * Real.pi)) * y ^ (-(3 / 2) : ℝ) := by
      rw [← div_div, Real.sqrt_div (by positivity), Real.rpow_neg hy.le, div_eq_mul_inv]
      congr 2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    have h2 : Real.exp (-(localTime x r n (T.parent v) * (A * y / (2 * B)) +
        localTime x r n v * (B / (2 * A * y)))) *
          Real.exp (-(A * B * (y - 1) ^ 2 / (2 * 1 ^ 2 * y))) =
            Real.exp (A * B) * Real.exp (-(α * y) - β / y) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hα, hβ, hMp2, hMv2]
      field_simp
      ring
    rw [edgeFactor, invGaussianPDF, if_pos hy, h1, ← hA, ← hB]
    have h3 : (if T.IsAnc v (x n) then A * y / B else 1) =
        if T.IsAnc v (x n) then A / B * y else 1 := by
      split_ifs
      · ring
      · rfl
    rw [h3]
    calc _ = √(A * B / (2 * Real.pi)) * (if T.IsAnc v (x n) then A / B * y else 1) *
          y ^ (-(3 / 2) : ℝ) * (Real.exp (-(localTime x r n (T.parent v) * (A * y / (2 * B)) +
            localTime x r n v * (B / (2 * A * y)))) *
              Real.exp (-(A * B * (y - 1) ^ 2 / (2 * 1 ^ 2 * y)))) := by ring
      _ = _ := by
        rw [h2]
        ring
  have hef : Measurable fun y ↦ edgeFactor T ℓ x n r v y := measurable_edgeFactor x n r v
  have hC : 0 ≤ √(A * B / (2 * Real.pi)) * Real.exp (A * B) := by positivity
  have h1 : ∫⁻ y, ENNReal.ofReal (edgeFactor T ℓ x n r v y) ∂invGaussian 1 (A * B) =
      ENNReal.ofReal (√(A * B / (2 * Real.pi)) * Real.exp (A * B)) *
        ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal
          ((if T.IsAnc v (x n) then A / B * y else 1) * y ^ (-(3 / 2) : ℝ) *
            Real.exp (-(α * y) - β / y)) := by
    rw [invGaussian, lintegral_withDensity_eq_lintegral_mul _
      (measurable_invGaussianPDF 1 _).ennreal_ofReal hef.ennreal_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    rw [Pi.mul_apply]
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hy), ← ENNReal.ofReal_mul hC, ← hpdf y hy,
        ← ENNReal.ofReal_mul (invGaussianPDF_nonneg _ _ _), mul_comm]
    · rw [Set.indicator_of_notMem (by simpa using hy), invGaussianPDF, if_neg hy, ENNReal.ofReal_zero,
        zero_mul]
  have hexp : ∀ c : ℝ, c * Real.exp (-(Mv * Mp - A * B)) =
      Real.exp (A * B) * (c * Real.exp (-(Mp * Mv))) := fun c ↦ by
    rw [show -(Mv * Mp - A * B) = A * B + -(Mp * Mv) by ring, Real.exp_add]
    ring
  rw [h1, newEdgeFactor, ← hA, ← hB, ← hMv, ← hMp]
  by_cases hanc : T.IsAnc v (x n)
  · simp only [if_pos hanc]
    have h2 : ∀ y ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (A / B * y * y ^ (-(3 / 2) : ℝ) *
        Real.exp (-(α * y) - β / y)) = ENNReal.ofReal (A / B) *
          ENNReal.ofReal (y ^ (-(1 / 2) : ℝ) * Real.exp (-(α * y) - β / y)) := fun y (hy : 0 < y) ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h3 : y ^ (-(1 / 2) : ℝ) = y * y ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_one_add' hy.le (by norm_num)]
        norm_num
      rw [h3]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rpow_neg_half hα0 hβ0, hαβ, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC]
    congr 1
    have h4 : √(A * B / (2 * Real.pi)) * √(Real.pi / α) = B / Mp := by
      rw [← Real.sqrt_mul (by positivity)]
      have h5 : A * B / (2 * Real.pi) * (Real.pi / α) = (B / Mp) ^ 2 := by
        rw [hα]
        field_simp
      rw [h5, Real.sqrt_sq (by positivity)]
    rw [hexp]
    calc _ = Real.exp (A * B) * (√(A * B / (2 * Real.pi)) * √(Real.pi / α) * (A / B) *
          Real.exp (-(Mp * Mv))) := by ring
      _ = _ := by
        rw [h4]
        field_simp
  · simp only [if_neg hanc, one_mul]
    rw [lintegral_rpow_neg_three_halves hα0 hβ0, hαβ, ← ENNReal.ofReal_mul hC]
    congr 1
    have h4 : √(A * B / (2 * Real.pi)) * √(Real.pi / β) = A / Mv := by
      rw [← Real.sqrt_mul (by positivity)]
      have h5 : A * B / (2 * Real.pi) * (Real.pi / β) = (A / Mv) ^ 2 := by
        rw [hβ]
        field_simp
      rw [h5, Real.sqrt_sq (by positivity)]
    rw [hexp]
    calc _ = Real.exp (A * B) * (√(A * B / (2 * Real.pi)) * √(Real.pi / β) *
          Real.exp (-(Mp * Mv))) := by ring
      _ = _ := by rw [h4]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem isRate_mixRates (T : RootedTree V) (ℓ : V → ℝ) : IsRate (mixRates T ℓ) where
  measurable n u := by
    classical
    have := T.countable
    have h1 : Measurable fun p : (V → ℝ) × V ↦ mixRate T ℓ p.1 p.2 u := by
      refine measurable_from_prod_countable_left fun v ↦ ?_
      simp only [mixRate]
      split_ifs
      · exact ((measurable_pi_apply u).const_mul _).div_const _
      · exact measurable_const.div ((measurable_pi_apply v).const_mul _)
    have h2 : Measurable fun h : (V → ℝ) × (ℕ → V) × (ℕ → ℝ) ↦ (h.1, h.2.1 n) :=
      measurable_fst.prodMk ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
    exact h1.comp h2
  congr lam x x' s s' n hx hs := by
    funext u
    rw [mixRates, mixRates, hx n le_rfl]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : Ω → V → ℝ}

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- **The expectation of the density of the Markov jump process** over independent random variables
`Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})` is the density of the time-changed vertex-reinforced jump process. -/
theorem lintegral_mixDensity (hℓ : ∀ v, 0 < ℓ v) (hΛm : Measurable Λ)
    (hΛ : iIndepFun (fun v ω ↦ Λ ω v) P)
    (hlaw : ∀ v, v ≠ T.root → P.map (fun ω ↦ Λ ω v) = invGaussian 1 (ℓ v * ℓ (T.parent v)))
    (hpos : ∀ᵐ ω ∂P, ∀ v, 0 < Λ ω v) {x : ℕ → V} (h0 : x 0 = T.root) (n : ℕ) (r : ℕ → ℝ) :
    ∫⁻ ω, pathDensity T (mixRates T ℓ) (Λ ω) x n r ∂P = newDensity T ℓ x n r := by
  classical
  have := hΛ.isProbabilityMeasure
  by_cases hr : ∀ k < n, 0 < r k
  swap
  · simp only [pathDensity_eq_zero _ x hr, lintegral_zero, newDensity_eq_zero x hr]
  by_cases hx : ∀ k < n, x (k + 1) ∈ T.nbrs (x k)
  swap
  · simp only [pathDensity_eq_zero_of_notMem _ r hx, lintegral_zero, newDensity_eq_zero_of_notMem r hx]
  set W : Finset V := (T.finite_level_le n).toFinset with hW
  have hWn : ∀ v, T.level v ≤ n → v ∈ W := fun v hv ↦ (T.finite_level_le n).mem_toFinset.2 hv
  have hr0 : ∀ k < n, 0 ≤ r k := fun k hk ↦ (hr k hk).le
  have hΛv : ∀ v, Measurable fun ω ↦ Λ ω v := fun v ↦ (measurable_pi_apply v).comp hΛm
  have hef : ∀ v, Measurable fun y ↦ ENNReal.ofReal (edgeFactor T ℓ x n r v y) := fun v ↦
    (measurable_edgeFactor x n r v).ennreal_ofReal
  have hnn : ∀ (lam : V → ℝ), (∀ v, 0 < lam v) → ∀ v, 0 ≤ edgeFactor T ℓ x n r v (lam v) :=
    fun lam hlam v ↦ by
      have h1 := hℓ v
      have h2 := hℓ (T.parent v)
      have h3 := hlam v
      rw [edgeFactor]
      split_ifs <;> positivity
  -- the density is a product over the edges
  have h1 : ∫⁻ ω, pathDensity T (mixRates T ℓ) (Λ ω) x n r ∂P =
      ∫⁻ ω, ENNReal.ofReal ((1 / 2) ^ n) *
        ∏ v ∈ W.erase T.root, ENNReal.ofReal (edgeFactor T ℓ x n r v (Λ ω v)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with ω hω
    rw [mixDensity_eq hℓ hω h0 hx hr hWn, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg fun v _ ↦ hnn _ hω v]
  have hind : iIndepFun (fun v ω ↦ ENNReal.ofReal (edgeFactor T ℓ x n r v (Λ ω v))) P :=
    hΛ.comp (fun v y ↦ ENNReal.ofReal (edgeFactor T ℓ x n r v y)) hef
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_prod_eq_prod_lintegral_of_indepFun (W.erase T.root)
      (fun v ω ↦ ENNReal.ofReal (edgeFactor T ℓ x n r v (Λ ω v))) hind fun v ↦ (hef v).comp (hΛv v),
    newDensity_eq hℓ h0 hx hr hWn, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_prod_of_nonneg fun v _ ↦ newEdgeFactor_nonneg hℓ x hr0 v]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have h2 : ∫⁻ ω, ENNReal.ofReal (edgeFactor T ℓ x n r v (Λ ω v)) ∂P =
      ∫⁻ y, ENNReal.ofReal (edgeFactor T ℓ x n r v y) ∂P.map fun ω ↦ Λ ω v :=
    (lintegral_map (hef v) (hΛv v)).symm
  rw [h2, hlaw v (Finset.ne_of_mem_erase hv)]
  exact lintegral_edgeFactor hℓ x hr0 v

end RWRETrees
