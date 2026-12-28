module

public import RWRETrees.Walk.Lyapunov

/-! # Return times, positive and null recurrence

* `returnTime a`: the time `τ_a⁺ = inf {n ≥ 1 : X_n = a}`.
* `Env.meanReturn ω a`: the expected return time `E_{ω,a}[τ_a⁺]`.
* `Env.IsPositiveRecurrent`, `Env.IsNullRecurrent`: positive and null recurrence.
* `Env.HasConductance.tsum_mass_mul_hit`: `∑_v π(v) P_{ω,v}(τ_a < ∞) = π(a) E_{ω,a}[τ_a⁺]` for the
  reversing measure `π`.
* `Env.HasConductance.isPositiveRecurrent_iff`: the walk is positive recurrent if and only if the
  sum of the conductances is finite, Proposition 9-131 in Kemeny, Snell and Knapp.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*}

/-- The return time `τ_a⁺ = inf {n ≥ 1 : x_n = a}`. -/
noncomputable def returnTime (a : V) (x : ℕ → V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ x n = a), (n : ℕ∞)

theorem lt_returnTime_iff {a : V} {x : ℕ → V} {n : ℕ} :
    (n : ℕ∞) < returnTime a x ↔ ∀ i, 1 ≤ i → i ≤ n → x i ≠ a := by
  rw [← not_iff_not]
  push Not
  rw [returnTime]
  constructor
  · intro h
    by_contra! h'
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (n : ℕ) (_ : 1 ≤ n ∧ x n = a), (n : ℕ∞) := by
      refine le_iInf₂ fun i hi ↦ ?_
      have : ¬i ≤ n := fun hin ↦ h' i hi.1 hin hi.2
      exact_mod_cast (by omega : n + 1 ≤ i)
    have h2 := h1.trans h
    have h3 : n + 1 ≤ n := by exact_mod_cast h2
    omega
  · rintro ⟨i, hi1, hi, hia⟩
    exact (iInf₂_le i ⟨hi1, hia⟩).trans (by exact_mod_cast hi)

theorem returnTime_lt_top_iff {a : V} {x : ℕ → V} :
    returnTime a x < ⊤ ↔ ∃ n, 1 ≤ n ∧ x n = a := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h.ne
    by_contra! h'
    have h1 : (n : ℕ∞) < returnTime a x := lt_returnTime_iff.2 fun i hi _ ↦ h' i hi
    exact absurd hn h1.ne
  · rintro ⟨n, hn⟩
    exact (iInf₂_le n hn).trans_lt (WithTop.coe_lt_top _)

theorem toENNReal_eq_tsum (m : ℕ∞) :
    (m : ℝ≥0∞) = ∑' n : ℕ, {k : ℕ | (k : ℕ∞) < m}.indicator (fun _ ↦ (1 : ℝ≥0∞)) n := by
  induction m using ENat.recTopCoe with
  | top =>
    have : {k : ℕ | (k : ℕ∞) < ⊤} = Set.univ := by
      ext k
      simp
    rw [this, ENat.toENNReal_top]
    simp only [Set.indicator_univ]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range m)]
    · rw [Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem
        (show k ∈ {k : ℕ | (k : ℕ∞) < (m : ℕ∞)} by simpa using hk) _]
      simp
    · intro k hk
      exact Set.indicator_of_notMem (by simpa using hk) _

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem measurableSet_lt_returnTime (a : V) (n : ℕ) :
    MeasurableSet {x : ℕ → V | (n : ℕ∞) < returnTime a x} := by
  have : {x : ℕ → V | (n : ℕ∞) < returnTime a x} =
      ⋂ i ∈ Finset.Icc 1 n, {x : ℕ → V | x i = a}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, lt_returnTime_iff, Finset.mem_Icc, Set.mem_iInter,
      Set.mem_compl_iff, and_imp, ne_eq]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ ↦ (Env.measurableSet_setOf_eq i a).compl

/-- The expectation of `τ_a⁺` as the sum of its tails. -/
theorem lintegral_returnTime (μ : Measure (ℕ → V)) (a : V) :
    ∫⁻ x, (returnTime a x : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {x | (n : ℕ∞) < returnTime a x} := by
  have h1 : ∀ x, (returnTime a x : ℝ≥0∞) =
      ∑' n : ℕ, {x : ℕ → V | (n : ℕ∞) < returnTime a x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
    fun x ↦ toENNReal_eq_tsum _
  simp only [h1]
  rw [lintegral_tsum fun n ↦
    (measurable_const.indicator (measurableSet_lt_returnTime a n)).aemeasurable]
  exact tsum_congr fun n ↦ lintegral_indicator_one (measurableSet_lt_returnTime a n)

namespace Env

variable {T : RootedTree V} (ω : Env T)

/-- The expected return time `E_{ω,a}[τ_a⁺]`. -/
noncomputable def meanReturn (a : V) : ℝ≥0∞ := ∫⁻ x, (returnTime a x : ℝ≥0∞) ∂ω.law a

/-- The walk is positive recurrent: it is recurrent and the expected return times are finite. -/
def IsPositiveRecurrent : Prop := ω.IsRecurrent ∧ ∀ a, ω.meanReturn a < ∞

/-- The walk is null recurrent: it is recurrent and the expected return times are infinite. -/
def IsNullRecurrent : Prop := ω.IsRecurrent ∧ ∀ a, ω.meanReturn a = ∞

/-- Conditioning on the first step: `P_{ω,v}(τ_a⁺ > n + 1) = 1 - ∑_w ω_{v,w} P_{ω,w}(τ_a ≤ n)`. -/
theorem law_lt_returnTime_succ (a v : V) (n : ℕ) :
    ω.law v {x | ((n + 1 : ℕ) : ℕ∞) < returnTime a x} +
      ∑ w ∈ T.nbrs v, ENNReal.ofReal (ω.prob v w) * ENNReal.ofReal (ω.hitLe {a} ∅ n w) = 1 := by
  have h1 : ∀ w, ω.law w (consPath v ⁻¹' {x | ((n + 1 : ℕ) : ℕ∞) < returnTime a x}) +
      ENNReal.ofReal (ω.hitLe {a} ∅ n w) = 1 := by
    intro w
    have h2 : consPath v ⁻¹' {x | ((n + 1 : ℕ) : ℕ∞) < returnTime a x} = (hitSetLe {a} ∅ n)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, lt_returnTime_iff, hitSetLe,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, not_false_eq_true, implies_true, and_true,
        Set.mem_compl_iff, not_exists, not_and]
      exact ⟨fun h i hi ↦ h (i + 1) (by omega) (by omega), fun h i hi hin ↦ by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact h j (by omega)⟩
    rw [h2, hitLe, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), add_comm]
    exact prob_add_prob_compl (measurableSet_hitSetLe _ _ _)
  rw [ω.law_apply v (measurableSet_lt_returnTime a _), ← Finset.sum_add_distrib]
  simp only [← mul_add, h1, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ ω.nonneg v w, ω.sum_eq_one, ENNReal.ofReal_one]

variable {ω} {c : V → ℝ}

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The measure `π(v) = ∑_{w ∼ v} c(v, w)` is invariant. -/
theorem HasConductance.tsum_mass_mul (h : ω.HasConductance c) (hc : ∀ v, v ≠ T.root → 0 < c v)
    (g : V → ℝ≥0∞) :
    ∑' v, ENNReal.ofReal (T.mass c v) * ∑ w ∈ T.nbrs v, ENNReal.ofReal (ω.prob v w) * g w =
      ∑' v, ENNReal.ofReal (T.mass c v) * g v := by
  have h1 : ∀ v, ∑ w ∈ T.nbrs v, ENNReal.ofReal (ω.prob v w) * g w =
      ∑' w, ENNReal.ofReal (ω.prob v w) * g w := fun v ↦
    (tsum_eq_sum fun w hw ↦ by rw [ω.eq_zero v w hw, ENNReal.ofReal_zero, zero_mul]).symm
  have h2 : ∀ v w, ENNReal.ofReal (T.mass c v) * (ENNReal.ofReal (ω.prob v w) * g w) =
      ENNReal.ofReal (T.mass c w) * g w * ENNReal.ofReal (ω.prob w v) := by
    intro v w
    have hm : ∀ v, 0 ≤ T.mass c v := fun v ↦ (T.mass_pos hc (ω.nbrs_nonempty v)).le
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hm v), h.detailed_balance hc v w,
      ENNReal.ofReal_mul (hm w)]
    ring
  simp only [h1, ← ENNReal.tsum_mul_left, h2]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w ↦ ?_
  rw [ENNReal.tsum_mul_left]
  have h3 : ∑' v, ENNReal.ofReal (ω.prob w v) = 1 := by
    rw [tsum_eq_sum (s := T.nbrs w) fun v hv ↦ by rw [ω.eq_zero w v hv, ENNReal.ofReal_zero],
      ← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ ω.nonneg w v, ω.sum_eq_one, ENNReal.ofReal_one]
  rw [h3, mul_one]

theorem HasConductance.tsum_mass_mul_hitLe (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) (a : V) (N : ℕ) :
    ∑' v, ENNReal.ofReal (T.mass c v) * ENNReal.ofReal (ω.hitLe {a} ∅ N v) =
      ENNReal.ofReal (T.mass c a) *
        ∑ n ∈ Finset.range (N + 1), ω.law a {x | (n : ℕ∞) < returnTime a x} := by
  induction N with
  | zero =>
    have h1 : ω.law a {x | ((0 : ℕ) : ℕ∞) < returnTime a x} = 1 := by
      have : {x : ℕ → V | ((0 : ℕ) : ℕ∞) < returnTime a x} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, lt_returnTime_iff, Set.mem_univ, iff_true]
        intro i hi hi'
        omega
      rw [this, measure_univ]
    rw [zero_add, Finset.sum_range_one, h1, mul_one, tsum_eq_single a]
    · rw [ω.hitLe_eq_one (Set.mem_singleton a) (Set.notMem_empty _), ENNReal.ofReal_one, mul_one]
    · intro v hv
      rw [ω.hitLe_zero (by simpa using hv), ENNReal.ofReal_zero, mul_zero]
  | succ N ih =>
    have h1 : ∀ v, ENNReal.ofReal (ω.hitLe {a} ∅ (N + 1) v) =
        ∑ w ∈ T.nbrs v, ENNReal.ofReal (ω.prob v w) * ENNReal.ofReal (ω.hitLe {a} ∅ N w) +
          ({a} : Set V).indicator
            (fun v ↦ ω.law v {x | ((N + 1 : ℕ) : ℕ∞) < returnTime a x}) v := by
      intro v
      by_cases hv : v = a
      · subst hv
        rw [Set.indicator_of_mem (Set.mem_singleton v),
          ω.hitLe_eq_one (Set.mem_singleton v) (Set.notMem_empty _), ENNReal.ofReal_one,
          ← ω.law_lt_returnTime_succ v v N]
        exact add_comm _ _
      · rw [Set.indicator_of_notMem (by simpa using hv), add_zero,
          ω.hitLe_succ (by simpa using hv) (Set.notMem_empty _),
          ENNReal.ofReal_sum_of_nonneg fun w _ ↦
            mul_nonneg (ω.nonneg v w) (ω.hitLe_nonneg _ _)]
        exact Finset.sum_congr rfl fun w _ ↦ ENNReal.ofReal_mul (ω.nonneg v w)
    simp only [h1, mul_add]
    rw [ENNReal.tsum_add, h.tsum_mass_mul hc, ih, Finset.sum_range_succ _ (N + 1), mul_add]
    congr 1
    rw [tsum_eq_single a]
    · rw [Set.indicator_of_mem (Set.mem_singleton a)]
    · intro v hv
      rw [Set.indicator_of_notMem (by simpa using hv), mul_zero]

/-- The identity `∑_v π(v) P_{ω,v}(τ_a < ∞) = π(a) E_{ω,a}[τ_a⁺]`. -/
theorem HasConductance.tsum_mass_mul_hit (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) (a : V) :
    ∑' v, ENNReal.ofReal (T.mass c v) * ENNReal.ofReal (ω.hit {a} ∅ v) =
      ENNReal.ofReal (T.mass c a) * ω.meanReturn a := by
  have h1 : Tendsto (fun N ↦ ∑' v, ENNReal.ofReal (T.mass c v) *
      ENNReal.ofReal (ω.hitLe {a} ∅ N v)) atTop
      (𝓝 (∑' v, ENNReal.ofReal (T.mass c v) * ENNReal.ofReal (ω.hit {a} ∅ v))) := by
    simp only [← lintegral_count]
    refine lintegral_tendsto_of_tendsto_of_monotone (fun N ↦ (Measurable.of_discrete).aemeasurable)
      (Eventually.of_forall fun v N N' hN ↦ ?_) (Eventually.of_forall fun v ↦ ?_)
    · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (ω.hitLe_mono v hN)) _
    · exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (ω.tendsto_hitLe v))
        (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_nhds_unique h1 ?_
  simp only [h.tsum_mass_mul_hitLe hc, meanReturn, lintegral_returnTime]
  exact ENNReal.Tendsto.const_mul
    ((ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)) (Or.inr ENNReal.ofReal_ne_top)

end Env

/-! ### Sums over the edges -/

namespace RootedTree

variable (T : RootedTree V)

/-- The edges of the tree, identified with their lower endpoints. -/
abbrev Edge : Type _ := {v : V // v ≠ T.root}

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem tsum_edge (f : V → ℝ≥0∞) :
    ∑' e : T.Edge, f e = ∑' v, {v | v ≠ T.root}.indicator f v := tsum_subtype _ f

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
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

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The total mass of `π` is twice the sum of the conductances. -/
theorem tsum_mass {c : V → ℝ} (hc : ∀ v, v ≠ T.root → 0 < c v) :
    ∑' v, ENNReal.ofReal (T.mass c v) = 2 * ∑' e : T.Edge, ENNReal.ofReal (c e) := by
  have h1 : ∀ v, ENNReal.ofReal (T.mass c v) =
      {v | v ≠ T.root}.indicator (fun v ↦ ENNReal.ofReal (c v)) v +
        ∑ w ∈ T.children v, ENNReal.ofReal (c w) := by
    intro v
    have h2 : ∀ w ∈ T.children v, 0 ≤ c w := fun w hw ↦ (hc w (T.ne_root_of_mem_children hw)).le
    by_cases hv : v = T.root
    · rw [Set.indicator_of_notMem (by simpa using hv), zero_add, hv, T.mass_root,
        ENNReal.ofReal_sum_of_nonneg (by rwa [← hv])]
    · rw [Set.indicator_of_mem hv, T.mass_of_ne_root c hv,
        ENNReal.ofReal_add (hc v hv).le (Finset.sum_nonneg h2), ENNReal.ofReal_sum_of_nonneg h2]
  simp only [h1]
  rw [ENNReal.tsum_add, T.tsum_sum_children, ← tsum_edge, two_mul]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem summable_edge_iff {f : V → ℝ} (hf : ∀ v, v ≠ T.root → 0 ≤ f v) :
    Summable (fun e : T.Edge ↦ f e) ↔ ∑' e : T.Edge, ENNReal.ofReal (f e) ≠ ∞ := by
  refine ⟨fun h ↦ h.tsum_ofReal_ne_top, fun h ↦ ?_⟩
  refine (ENNReal.summable_toReal h).congr fun e ↦ ?_
  exact ENNReal.toReal_ofReal (hf e e.2)

end RootedTree

namespace Env

variable {T : RootedTree V} {ω : Env T} {c : V → ℝ}

theorem IsRecurrent.mass_mul_meanReturn (hR : ω.IsRecurrent) (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) (a : V) :
    ENNReal.ofReal (T.mass c a) * ω.meanReturn a = 2 * ∑' e : T.Edge, ENNReal.ofReal (c e) := by
  rw [← h.tsum_mass_mul_hit hc a, ← T.tsum_mass hc]
  exact tsum_congr fun v ↦ by rw [hR.hit_eq_one, ENNReal.ofReal_one, mul_one]

/-- If the expected return time to the root is finite, then the walk is recurrent. -/
theorem isRecurrent_of_meanReturn_lt_top (hω : ω.Pos) (h : ω.meanReturn T.root < ∞) :
    ω.IsRecurrent := by
  by_contra hR
  have hT : ω.IsTransient := by
    by_contra hT
    exact hR ((ω.not_isTransient_iff hω).1 hT)
  obtain ⟨v, hv⟩ := (ω.isTransient_iff hω).1 hT
  have hlt := ω.sum_mul_hitRoot_lt_one hω hv
  set r := ∑ u ∈ T.nbrs T.root, ω.prob T.root u * ω.hitRoot u
  -- each tail of `τ⁺` is at least `1 - r`
  have h1 : ∀ n : ℕ, ENNReal.ofReal (1 - r) ≤ ω.law T.root {x | (n : ℕ∞) < returnTime T.root x} := by
    intro n
    have h2 : {x : ℕ → V | ((n + 1 : ℕ) : ℕ∞) < returnTime T.root x} ⊆
        {x | (n : ℕ∞) < returnTime T.root x} := fun x hx ↦
      lt_of_le_of_lt (show (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) by exact_mod_cast n.le_succ) hx
    refine le_trans ?_ (measure_mono h2)
    have h3 := ω.law_lt_returnTime_succ T.root T.root n
    have h4 : ∑ w ∈ T.nbrs T.root, ENNReal.ofReal (ω.prob T.root w) *
        ENNReal.ofReal (ω.hitLe {T.root} ∅ n w) ≤ ENNReal.ofReal r := by
      rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg (ω.nonneg _ w) (ω.hitRoot_nonneg w)]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [ENNReal.ofReal_mul (ω.nonneg _ w)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (ω.hitLe_le_hit n w)) _
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun w _ ↦
      mul_nonneg (ω.nonneg _ w) (ω.hitRoot_nonneg w)
    rw [ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one, tsub_le_iff_right, ← h3]
    exact add_le_add_right h4 _
  rw [meanReturn, lintegral_returnTime] at h
  refine h.ne (top_le_iff.1 ?_)
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := ENNReal.ofReal (1 - r))
    (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith)]
  exact ENNReal.tsum_le_tsum h1

/-- The random walk with conductances `c` is positive recurrent if and only if `∑_e c(e) < ∞`.
This is Proposition 9-131 in Kemeny, Snell and Knapp. -/
theorem HasConductance.isPositiveRecurrent_iff (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) :
    ω.IsPositiveRecurrent ↔ Summable fun e : T.Edge ↦ c e := by
  have hm : ∀ a, ENNReal.ofReal (T.mass c a) ≠ 0 := fun a ↦ by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact T.mass_pos hc (ω.nbrs_nonempty a)
  rw [T.summable_edge_iff fun v hv ↦ (hc v hv).le]
  constructor
  · rintro ⟨hR, hfin⟩ htop
    have h1 := hR.mass_mul_meanReturn h hc T.root
    rw [htop, ENNReal.mul_top two_ne_zero] at h1
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin T.root)).ne h1
  · intro hS
    have hfin : ∀ a, ω.meanReturn a < ∞ := by
      intro a
      have h1 : ENNReal.ofReal (T.mass c a) * ω.meanReturn a < ∞ := by
        rw [← h.tsum_mass_mul_hit hc a]
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun v ↦ mul_le_of_le_one_right zero_le
          (ENNReal.ofReal_le_one.2 (ω.hit_le_one v))) ?_
        rw [T.tsum_mass hc]
        exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (lt_top_iff_ne_top.2 hS)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (hm a)] at h1
      exact lt_irrefl _ h1
    exact ⟨isRecurrent_of_meanReturn_lt_top (h.pos hc) (hfin T.root), hfin⟩

/-- A recurrent walk with `∑_e c(e) = ∞` is null recurrent. -/
theorem HasConductance.isNullRecurrent_iff (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) :
    ω.IsNullRecurrent ↔ ω.IsRecurrent ∧ ¬Summable fun e : T.Edge ↦ c e := by
  rw [T.summable_edge_iff fun v hv ↦ (hc v hv).le, not_not]
  refine and_congr_right fun hR ↦ ⟨fun hnull ↦ ?_, fun htop a ↦ ?_⟩
  · have h1 := hR.mass_mul_meanReturn h hc T.root
    rw [hnull T.root, ENNReal.mul_top (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact T.mass_pos hc (ω.nbrs_nonempty _))] at h1
    by_contra hne
    exact (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (lt_top_iff_ne_top.2 hne)).ne h1.symm
  · have h1 := hR.mass_mul_meanReturn h hc a
    rw [htop, ENNReal.mul_top two_ne_zero] at h1
    by_contra hne
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hne)).ne h1

end Env

end RWRETrees
