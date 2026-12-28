module

public import RWRETrees.Walk.Environment

/-! # Recurrence and transience of the walk in a fixed environment

* `Env.IsRecurrent`: from each starting point, almost surely every vertex is visited infinitely
  often.
* `Env.IsTransient`: from each starting point, almost surely every vertex is visited finitely often.
* `Env.isRecurrent_iff`, `Env.isTransient_iff`: the walk in a positive environment is recurrent if
  and only if `h_ω = 1`, and transient if and only if `h_ω(v) < 1` for some `v`. In particular each
  positive environment is either recurrent or transient.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees.Env

variable {V : Type*} {T : RootedTree V}

/-- If `g ≤ M` near `v`, `g(v) = M` and `g` is harmonic at `v`, then `g = M` at the neighbours
of `v`. -/
theorem eq_of_harmonic_of_le {ω : Env T} (hω : ω.Pos) {g : V → ℝ} {v : V} {M : ℝ}
    (hg : g v = ∑ u ∈ T.nbrs v, ω.prob v u * g u) (hM : ∀ u ∈ T.nbrs v, g u ≤ M) (hv : g v = M)
    {u : V} (hu : u ∈ T.nbrs v) : g u = M := by
  by_contra hne
  have h1 : ∑ w ∈ T.nbrs v, ω.prob v w * g w < ∑ w ∈ T.nbrs v, ω.prob v w * M :=
    Finset.sum_lt_sum (fun w hw ↦ mul_le_mul_of_nonneg_left (hM w hw) (ω.nonneg v w))
      ⟨u, hu, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hM u hu) hne) (hω v u hu)⟩
  rw [← Finset.sum_mul, ω.sum_eq_one, one_mul, ← hg, hv] at h1
  exact lt_irrefl _ h1

theorem eq_of_harmonic_of_ge {ω : Env T} (hω : ω.Pos) {g : V → ℝ} {v : V} {M : ℝ}
    (hg : g v = ∑ u ∈ T.nbrs v, ω.prob v u * g u) (hM : ∀ u ∈ T.nbrs v, M ≤ g u) (hv : g v = M)
    {u : V} (hu : u ∈ T.nbrs v) : g u = M := by
  have h := eq_of_harmonic_of_le hω (g := fun w ↦ -g w) (M := -M) (v := v)
    (by simp only [mul_neg, Finset.sum_neg_distrib, ← hg]) (fun w hw ↦ neg_le_neg (hM w hw))
    (by simp only [hv]) hu
  exact neg_inj.1 h

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] (ω : Env T)

/-- The walk is recurrent: almost surely every vertex is visited infinitely often. -/
def IsRecurrent : Prop := ∀ v, ∀ᵐ x ∂ω.law v, ∀ u, ∃ᶠ n in atTop, x n = u

/-- The walk is transient: almost surely every vertex is visited finitely often. -/
def IsTransient : Prop := ∀ v, ∀ᵐ x ∂ω.law v, ∀ u, ∀ᶠ n in atTop, x n ≠ u

theorem IsTransient.not_isRecurrent {ω : Env T} (h : ω.IsTransient) : ¬ω.IsRecurrent := by
  intro h'
  obtain ⟨x, hx, hx'⟩ := ((h T.root).and (h' T.root)).exists
  exact hx' T.root (hx T.root)

/-! ### Transience -/

theorem measurableSet_setOf_eq (n : ℕ) (u : V) : MeasurableSet {x : ℕ → V | x n = u} := by
  have hm : Measurable fun x : ℕ → V ↦ x n := measurable_pi_apply n
  exact hm (.of_discrete (s := {w | w = u}))

theorem law_real_succ (v u : V) (n : ℕ) : (ω.law v).real {x | x (n + 1) = u} =
    ∑ w ∈ T.nbrs v, ω.prob v w * (ω.law w).real {x | x n = u} :=
  ω.law_real_eq_sum v (measurableSet_setOf_eq _ _)

theorem law_real_zero (v u : V) [Decidable (v = u)] :
    (ω.law v).real {x | x 0 = u} = if v = u then 1 else 0 := by
  split_ifs with h
  · rw [Measure.real, (prob_compl_eq_zero_iff (measurableSet_setOf_eq 0 u)).1,
      ENNReal.toReal_one]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ω.law_ae_zero v] with x hx
    simpa [hx] using h
  · rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [ω.law_ae_zero v] with x hx hx'
    exact h (hx.symm.trans hx')

/-- Moving from `u` to its neighbour `w` in one more step. -/
theorem law_real_mul_le (v u w : V) (n : ℕ) :
    (ω.law v).real {x | x n = u} * ω.prob u w ≤ (ω.law v).real {x | x (n + 1) = w} := by
  classical
  induction n generalizing v with
  | zero =>
    rw [law_real_zero]
    split_ifs with h
    · subst h
      rw [law_real_succ, one_mul]
      by_cases hw : w ∈ T.nbrs v
      · refine le_trans ?_ (Finset.single_le_sum
          (f := fun z ↦ ω.prob v z * (ω.law z).real {x | x 0 = w})
          (fun z _ ↦ mul_nonneg (ω.nonneg v z) measureReal_nonneg) hw)
        simp [law_real_zero]
      · rw [ω.eq_zero v w hw]
        exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ω.nonneg v z) measureReal_nonneg
    · rw [zero_mul]
      exact measureReal_nonneg
  | succ n ih =>
    rw [law_real_succ, law_real_succ ω v w, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih z) (ω.nonneg v z)

/-- If `h_ω < 1` somewhere, the walk returns to the root with probability less than one. -/
theorem sum_mul_hitRoot_lt_one (hω : ω.Pos) {v : V} (hv : ω.hitRoot v < 1) :
    ∑ u ∈ T.nbrs T.root, ω.prob T.root u * ω.hitRoot u < 1 := by
  by_contra! h
  have h1 : ∑ u ∈ T.nbrs T.root, ω.prob T.root u * ω.hitRoot u = 1 :=
    le_antisymm ((Finset.sum_le_sum fun u _ ↦
      mul_le_of_le_one_right (ω.nonneg _ u) (ω.hitRoot_le_one u)).trans_eq (ω.sum_eq_one _)) h
  refine hv.ne ?_
  clear h hv
  -- `h_ω` is harmonic everywhere and attains its maximum `1` at the root
  have hharm : ∀ v, ω.hitRoot v = ∑ u ∈ T.nbrs v, ω.prob v u * ω.hitRoot u := by
    intro v
    by_cases hv : v = T.root
    · rw [hv, h1, ω.hitRoot_root]
    · exact ω.hitRoot_eq_sum hv
  induction v using T.induction with
  | root => exact ω.hitRoot_root
  | step v hv ih =>
    exact eq_of_harmonic_of_le hω (hharm _) (fun u _ ↦ ω.hitRoot_le_one u) ih
      (T.mem_nbrs_comm.1 (T.parent_mem_nbrs hv))

/-- The expected number of visits to the root is finite if `h_ω < 1` somewhere. -/
theorem summable_visits_root (hω : ω.Pos) {v₀ : V} (h : ω.hitRoot v₀ < 1) (v : V) :
    Summable fun n ↦ (ω.law v).real {x | x n = T.root} := by
  classical
  set r := ∑ u ∈ T.nbrs T.root, ω.prob T.root u * ω.hitRoot u with hr
  have hr1 : 0 < 1 - r := by linarith [ω.sum_mul_hitRoot_lt_one hω h]
  refine summable_of_sum_range_le (c := ω.hitRoot v / (1 - r)) (fun n ↦ measureReal_nonneg)
    fun N ↦ ?_
  rw [le_div_iff₀ hr1]
  induction N generalizing v with
  | zero => simpa using ω.hitRoot_nonneg v
  | succ N ih =>
    rw [Finset.sum_range_succ', law_real_zero]
    simp only [law_real_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h1 : (∑ w ∈ T.nbrs v, ω.prob v w * ∑ n ∈ Finset.range N, (ω.law w).real
        {x | x n = T.root}) * (1 - r) ≤ ∑ w ∈ T.nbrs v, ω.prob v w * ω.hitRoot w := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih w) (ω.nonneg v w)
    split_ifs with hv
    · subst hv
      rw [add_mul, one_mul, ω.hitRoot_root]
      linarith
    · rw [add_zero, ω.hitRoot_eq_sum hv]
      exact h1

theorem summable_visits (hω : ω.Pos) {v₀ : V} (h : ω.hitRoot v₀ < 1) (v u : V) :
    Summable fun n ↦ (ω.law v).real {x | x n = u} := by
  induction u using T.induction with
  | root => exact ω.summable_visits_root hω h v
  | step u hu ih =>
    have hp := hω u _ (T.parent_mem_nbrs hu)
    have h1 := ((summable_nat_add_iff 1).2 ih).div_const (ω.prob u (T.parent u))
    refine Summable.of_nonneg_of_le (fun n ↦ measureReal_nonneg) (fun n ↦ ?_) h1
    rw [le_div_iff₀ hp]
    exact ω.law_real_mul_le v u _ n

theorem isTransient_of_hitRoot_lt_one (hω : ω.Pos) {v₀ : V} (h : ω.hitRoot v₀ < 1) :
    ω.IsTransient := by
  have := T.countable
  intro v
  rw [ae_all_iff]
  intro u
  have h1 := ω.summable_visits hω h v u
  have h2 : ∑' n, ω.law v {x | x n = u} ≠ ∞ := by
    have h3 : ∀ n, ω.law v {x | x n = u} = ENNReal.ofReal ((ω.law v).real {x | x n = u}) :=
      fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp only [h3]
    exact h1.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h2] with x hx
  exact hx

/-! ### Recurrence -/

/-- If from each starting point the walk hits `u` almost surely, then it visits `u` infinitely
often. -/
theorem ae_frequently_of_hit_eq_one {u : V} (h : ∀ v, ω.hit {u} ∅ v = 1) (v : V) :
    ∀ᵐ x ∂ω.law v, ∃ᶠ n in atTop, x n = u := by
  have h1 : ∀ N : ℕ, ∀ v, ∀ᵐ x ∂ω.law v, ∃ n, x (n + N) = u := by
    intro N
    have hE : ∀ N : ℕ, MeasurableSet {x : ℕ → V | ¬∃ n, x (n + N) = u} := by
      intro N
      have : {x : ℕ → V | ¬∃ n, x (n + N) = u} = (⋃ n, {x : ℕ → V | x (n + N) = u})ᶜ := by
        ext x
        simp
      rw [this]
      exact (MeasurableSet.iUnion fun n ↦ measurableSet_setOf_eq _ _).compl
    induction N with
    | zero =>
      intro v
      have h2 := h v
      rw [hit, Measure.real, ENNReal.toReal_eq_one_iff,
        ← prob_compl_eq_zero_iff (measurableSet_hitSet _ _), measure_eq_zero_iff_ae_notMem] at h2
      filter_upwards [h2] with x hx
      rw [Set.mem_compl_iff, not_not] at hx
      obtain ⟨i, hi, -⟩ := hx
      exact ⟨i, hi⟩
    | succ N ih =>
      intro v
      rw [ae_iff, ω.law_apply v (hE _)]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have h2 := ih w
      rw [ae_iff] at h2
      rw [show consPath v ⁻¹' {x : ℕ → V | ¬∃ n, x (n + (N + 1)) = u} =
        {x | ¬∃ n, x (n + N) = u} from rfl, h2, mul_zero]
  filter_upwards [ae_all_iff.2 fun N ↦ h1 N v] with x hx
  rw [frequently_atTop]
  exact fun N ↦ (hx N).elim fun n hn ↦ ⟨n + N, by omega, hn⟩

/-- If the walk hits `u` from `v` before `B`, it hits `w` from `v` with at least the product of the
probabilities. This is one half of the strong Markov property. -/
theorem hit_mul_hit_le {W B : Set V} (u v : V) :
    ω.hit {u} B v * ω.hit W B u ≤ ω.hit W B v := by
  refine le_of_tendsto ((ω.tendsto_hitLe v).mul_const _) (Eventually.of_forall fun n ↦ ?_)
  induction n generalizing v with
  | zero =>
    by_cases hB : v ∈ B
    · rw [ω.hitLe_eq_zero hB, zero_mul]
      exact ω.hit_nonneg v
    · by_cases hu : v = u
      · subst hu
        rw [ω.hitLe_eq_one (Set.mem_singleton v) hB, one_mul]
      · rw [ω.hitLe_zero (by simpa using hu), zero_mul]
        exact ω.hit_nonneg v
  | succ n ih =>
    by_cases hB : v ∈ B
    · rw [ω.hitLe_eq_zero hB, zero_mul]
      exact ω.hit_nonneg v
    · by_cases hu : v = u
      · subst hu
        rw [ω.hitLe_eq_one (Set.mem_singleton v) hB, one_mul]
      · by_cases hW : v ∈ W
        · rw [ω.hit_eq_one hW hB]
          exact mul_le_one₀ ((ω.hitLe_le_hit _ _).trans (ω.hit_le_one _)) (ω.hit_nonneg _)
            (ω.hit_le_one _)
        · rw [ω.hitLe_succ (by simpa using hu) hB, ω.hit_eq_sum hW hB, Finset.sum_mul]
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih w) (ω.nonneg v w)

/-- If the walk hits the root almost surely from each starting point, then it hits each vertex
almost surely from each starting point. -/
theorem hit_eq_one_of_hitRoot_eq_one (hω : ω.Pos) (h : ∀ v, ω.hitRoot v = 1) (u v : V) :
    ω.hit {u} ∅ v = 1 := by
  set g := ω.hit {u} ∅ with hg
  -- `g` attains its minimum at the root
  have hmin : ∀ v, g T.root ≤ g v := by
    intro v
    have := ω.hit_mul_hit_le (W := {u}) (B := ∅) T.root v
    rwa [show ω.hit {T.root} ∅ v = 1 from h v, one_mul] at this
  -- hence it is constant along the path from the root to `u`
  have hpath : ∀ k, k ≤ T.level u → g (T.anc u k) = g T.root := by
    intro k
    induction k with
    | zero => intro _; rw [T.anc_zero]
    | succ k ih =>
      intro hk
      have hne : T.anc u k ≠ u := fun h' ↦ by
        have := congrArg T.level h'
        rw [T.level_anc (by omega)] at this
        omega
      refine eq_of_harmonic_of_ge hω (ω.hit_eq_sum (by simpa using hne) (Set.notMem_empty _))
        (fun w _ ↦ hmin w) (ih (by omega)) ?_
      rw [← T.parent_anc (v := u) (k := k) (by omega)]
      exact T.mem_nbrs_comm.1 (T.parent_mem_nbrs (T.anc_ne_root (by omega) hk))
  have h1 : g T.root = 1 := by
    rw [← hpath _ le_rfl, T.anc_level]
    exact ω.hit_eq_one rfl (Set.notMem_empty _)
  exact le_antisymm (ω.hit_le_one v) (h1 ▸ hmin v)

theorem isRecurrent_of_hitRoot_eq_one (hω : ω.Pos) (h : ∀ v, ω.hitRoot v = 1) :
    ω.IsRecurrent := by
  have := T.countable
  intro v
  rw [ae_all_iff]
  exact fun u ↦ ω.ae_frequently_of_hit_eq_one (ω.hit_eq_one_of_hitRoot_eq_one hω h u) v

theorem IsRecurrent.hit_eq_one {ω : Env T} (h : ω.IsRecurrent) (u v : V) :
    ω.hit {u} ∅ v = 1 := by
  rw [hit, Measure.real, ENNReal.toReal_eq_one_iff,
    ← prob_compl_eq_zero_iff (measurableSet_hitSet _ _), measure_eq_zero_iff_ae_notMem]
  filter_upwards [h v] with x hx
  rw [Set.mem_compl_iff, not_not]
  obtain ⟨n, hn⟩ := (hx u).exists
  exact ⟨n, hn, fun _ _ ↦ Set.notMem_empty _⟩

/-- The walk is recurrent if and only if it hits the root almost surely from each vertex. -/
theorem isRecurrent_iff (hω : ω.Pos) : ω.IsRecurrent ↔ ∀ v, ω.hitRoot v = 1 :=
  ⟨fun h v ↦ h.hit_eq_one _ v, ω.isRecurrent_of_hitRoot_eq_one hω⟩

/-- The walk is transient if and only if `h_ω(v) < 1` for some vertex `v`. -/
theorem isTransient_iff (hω : ω.Pos) : ω.IsTransient ↔ ∃ v, ω.hitRoot v < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ω.isTransient_of_hitRoot_lt_one hω hv⟩
  by_contra! h'
  exact h.not_isRecurrent (ω.isRecurrent_of_hitRoot_eq_one hω fun v ↦
    le_antisymm (ω.hitRoot_le_one v) (h' v))

theorem isTransient_iff_exists_child (hω : ω.Pos) :
    ω.IsTransient ↔ ∃ v ∈ T.children T.root, ω.hitRoot v < 1 := by
  rw [ω.isTransient_iff hω]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨v, _, hv⟩ ↦ ⟨v, hv⟩⟩
  by_contra! h
  refine (ω.sum_mul_hitRoot_lt_one hω hv).not_ge ?_
  rw [← ω.sum_eq_one T.root]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  rw [T.nbrs_root] at hu
  exact le_mul_of_one_le_right (ω.nonneg _ u) (h u hu)

theorem not_isTransient_iff (hω : ω.Pos) : ¬ω.IsTransient ↔ ω.IsRecurrent := by
  rw [ω.isTransient_iff hω, ω.isRecurrent_iff hω]
  push Not
  exact forall_congr' fun v ↦ ⟨fun h ↦ le_antisymm (ω.hitRoot_le_one v) h, fun h ↦ h.ge⟩

theorem isTransient_or_isRecurrent (hω : ω.Pos) : ω.IsTransient ∨ ω.IsRecurrent :=
  (em ω.IsTransient).imp_right (ω.not_isTransient_iff hω).1

end RWRETrees.Env
