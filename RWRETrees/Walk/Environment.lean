module

public import RWRETrees.Tree.Flow
public import RWRETrees.Markov.PathLaw

/-! # Environments on a tree and the random walk in a fixed environment

* `Env T`: the environments `ω = (ω_{v,u})` on the tree `T`.
* `Env.law ω v`: the quenched law `P_{ω,v}` of the random walk in the environment `ω`.
* `Env.law_real_eq_sum`: conditioning on the first step.
* `hitTime W`: the hitting time `τ_W = inf {n ≥ 0 : X_n ∈ W}`.
* `Env.hit ω W B v`: the probability that the walk started from `v` reaches `W` before `B`.
  For `W = {ρ}` and `B = ∅` this is the function `h_ω` of the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*}

/-- An environment on the tree `T`: for each vertex `v` a probability vector on the set of
neighbours of `v`. -/
structure Env (T : RootedTree V) where
  /-- The transition probability `ω_{v,u}` from `v` to `u`. -/
  prob : V → V → ℝ
  nonneg : ∀ v u, 0 ≤ prob v u
  eq_zero : ∀ v u, u ∉ T.nbrs v → prob v u = 0
  sum_eq_one : ∀ v, ∑ u ∈ T.nbrs v, prob v u = 1

namespace Env

variable {T : RootedTree V}

/-- All transition probabilities between neighbours are positive. -/
def Pos (ω : Env T) : Prop := ∀ v, ∀ u ∈ T.nbrs v, 0 < ω.prob v u

@[ext] theorem ext {ω ω' : Env T} (h : ∀ v u, ω.prob v u = ω'.prob v u) : ω = ω' := by
  cases ω
  cases ω'
  congr
  funext v u
  exact h v u

theorem prob_le_one (ω : Env T) (v u : V) : ω.prob v u ≤ 1 := by
  by_cases h : u ∈ T.nbrs v
  · exact (Finset.single_le_sum (fun w _ ↦ ω.nonneg v w) h).trans_eq (ω.sum_eq_one v)
  · rw [ω.eq_zero v u h]
    exact zero_le_one

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The transition kernel of the walk. -/
noncomputable def stepKernel (ω : Env T) : Kernel V V where
  toFun v := ∑ u ∈ T.nbrs v, ENNReal.ofReal (ω.prob v u) • Measure.dirac u
  measurable' := Measurable.of_discrete

theorem stepKernel_apply (ω : Env T) (v : V) :
    ω.stepKernel v = ∑ u ∈ T.nbrs v, ENNReal.ofReal (ω.prob v u) • Measure.dirac u := rfl

theorem lintegral_stepKernel (ω : Env T) (v : V) (f : V → ℝ≥0∞) :
    ∫⁻ u, f u ∂ω.stepKernel v = ∑ u ∈ T.nbrs v, ENNReal.ofReal (ω.prob v u) * f u := by
  rw [stepKernel_apply, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem stepKernel_singleton (ω : Env T) (v u : V) :
    ω.stepKernel v {u} = ENNReal.ofReal (ω.prob v u) := by
  classical
  rw [← lintegral_indicator_one (measurableSet_singleton u), lintegral_stepKernel]
  by_cases h : u ∈ T.nbrs v
  · rw [Finset.sum_eq_single_of_mem u h]
    · simp
    · intro w _ hw
      simp [hw]
  · rw [ω.eq_zero v u h, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have : w ≠ u := fun h' ↦ h (h' ▸ hw)
    simp [this]

instance (ω : Env T) : IsMarkovKernel ω.stepKernel := by
  refine ⟨fun v ↦ ⟨?_⟩⟩
  rw [← lintegral_one, lintegral_stepKernel]
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ ω.nonneg v u, ω.sum_eq_one, ENNReal.ofReal_one]

/-- The quenched law `P_{ω,v}`: the law of the random walk in the environment `ω` started from
`v`. -/
noncomputable def law (ω : Env T) (v : V) : Measure (ℕ → V) := chainLaw ω.stepKernel v

instance (ω : Env T) (v : V) : IsProbabilityMeasure (ω.law v) := by
  unfold law
  infer_instance

theorem law_ae_zero (ω : Env T) (v : V) : ∀ᵐ x ∂ω.law v, x 0 = v := chainLaw_ae_zero _ v

/-- The transition law of the walk. -/
theorem law_cyl_succ (ω : Env T) (v : V) (a : ℕ → V) (n : ℕ) :
    ω.law v (cyl a (n + 1)) =
      ω.law v (cyl a n) * ENNReal.ofReal (ω.prob (a n) (a (n + 1))) := by
  rw [law, chainLaw_cyl_succ, stepKernel_singleton]

theorem law_apply (ω : Env T) (v : V) {E : Set (ℕ → V)} (hE : MeasurableSet E) :
    ω.law v E = ∑ u ∈ T.nbrs v, ENNReal.ofReal (ω.prob v u) * ω.law u (consPath v ⁻¹' E) := by
  have := T.countable
  rw [law, chainLaw_apply _ _ hE, lintegral_stepKernel]
  rfl

/-- Conditioning on the first step, for the expectations of functions of the path. -/
theorem lintegral_law (ω : Env T) (v : V) {f : (ℕ → V) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂ω.law v =
      ∑ u ∈ T.nbrs v, ENNReal.ofReal (ω.prob v u) * ∫⁻ x, f (consPath v x) ∂ω.law u := by
  have h1 : ω.law v = ∑ u ∈ T.nbrs v, ENNReal.ofReal (ω.prob v u) • (ω.law u).map (consPath v) := by
    refine Measure.ext fun E hE ↦ ?_
    rw [ω.law_apply v hE, Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Measure.smul_apply, Measure.map_apply (measurable_consPath v) hE, smul_eq_mul]
  rw [h1, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_map hf (measurable_consPath v), smul_eq_mul]

/-- Conditioning on the first step. -/
theorem law_real_eq_sum (ω : Env T) (v : V) {E : Set (ℕ → V)} (hE : MeasurableSet E) :
    (ω.law v).real E = ∑ u ∈ T.nbrs v, ω.prob v u * (ω.law u).real (consPath v ⁻¹' E) := by
  rw [Measure.real, ω.law_apply v hE, ENNReal.toReal_sum fun u _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ω.nonneg v u), Measure.real]

/-- The walk is a nearest-neighbour walk. -/
theorem law_ae_mem_nbrs (ω : Env T) (v : V) : ∀ᵐ x ∂ω.law v, ∀ n, x (n + 1) ∈ T.nbrs (x n) := by
  rw [ae_all_iff]
  intro n
  induction n generalizing v with
  | zero =>
    have hm : Measurable fun x : ℕ → V ↦ x 1 := measurable_pi_apply 1
    have hE : MeasurableSet {x : ℕ → V | x 1 ∉ T.nbrs v} :=
      hm (.of_discrete (s := {w | w ∉ T.nbrs v}))
    have h1 : ∀ᵐ x ∂ω.law v, x 1 ∈ T.nbrs v := by
      rw [ae_iff, ω.law_apply v hE]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [measure_eq_zero_iff_ae_notMem.2, mul_zero]
      filter_upwards [ω.law_ae_zero u] with x hx hx'
      exact hx' (by simpa [hx] using hu)
    filter_upwards [ω.law_ae_zero v, h1] with x hx hx'
    rwa [hx]
  | succ n ih =>
    have hE : MeasurableSet {x : ℕ → V | x (n + 1 + 1) ∉ T.nbrs (x (n + 1))} := by
      have := T.countable
      have hm : Measurable fun x : ℕ → V ↦ (x (n + 1), x (n + 1 + 1)) := by fun_prop
      exact hm (.of_discrete (s := {q : V × V | q.2 ∉ T.nbrs q.1}))
    rw [ae_iff, ω.law_apply v hE]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have := ih u
    rw [ae_iff] at this
    rw [show consPath v ⁻¹' {x : ℕ → V | x (n + 1 + 1) ∉ T.nbrs (x (n + 1))} =
      {x | x (n + 1) ∉ T.nbrs (x n)} from rfl, this, mul_zero]

/-! ### Hitting probabilities -/

end Env

/-- The set of paths which reach `W` before `B`. -/
def hitSet (W B : Set V) : Set (ℕ → V) := {x | ∃ i, x i ∈ W ∧ ∀ j ≤ i, x j ∉ B}

/-- The set of paths which reach `W` before `B` and up to time `n`. -/
def hitSetLe (W B : Set V) (n : ℕ) : Set (ℕ → V) := {x | ∃ i ≤ n, x i ∈ W ∧ ∀ j ≤ i, x j ∉ B}

theorem hitSet_eq_iUnion (W B : Set V) : hitSet W B = ⋃ n, hitSetLe W B n := by
  ext x
  simp only [hitSet, hitSetLe, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, i, le_rfl, hi⟩, fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩⟩

theorem monotone_hitSetLe (W B : Set V) : Monotone (hitSetLe W B) :=
  fun _ _ hmn _ ⟨i, hi, h⟩ ↦ ⟨i, hi.trans hmn, h⟩

theorem hitSetLe_subset (W B : Set V) (n : ℕ) : hitSetLe W B n ⊆ hitSet W B :=
  fun _ ⟨i, _, h⟩ ↦ ⟨i, h⟩

theorem consPath_preimage_hitSetLe {W B : Set V} {v : V} (hW : v ∉ W) (hB : v ∉ B) (n : ℕ) :
    consPath v ⁻¹' hitSetLe W B (n + 1) = hitSetLe W B n := by
  ext x
  constructor
  · rintro ⟨i, hi, hiW, hiB⟩
    cases i with
    | zero => exact absurd hiW hW
    | succ i => exact ⟨i, by omega, hiW, fun j hj ↦ hiB (j + 1) (by omega)⟩
  · rintro ⟨i, hi, hiW, hiB⟩
    refine ⟨i + 1, by omega, hiW, fun j hj ↦ ?_⟩
    cases j with
    | zero => exact hB
    | succ j => exact hiB j (by omega)

theorem measurableSet_hitSetLe [MeasurableSpace V] [DiscreteMeasurableSpace V] (W B : Set V)
    (n : ℕ) : MeasurableSet (hitSetLe W B n) := by
  have : hitSetLe W B n = ⋃ i ∈ Finset.range (n + 1), ((fun x : ℕ → V ↦ x i) ⁻¹' W) ∩
      ⋂ j ∈ Finset.range (i + 1), (fun x : ℕ → V ↦ x j) ⁻¹' Bᶜ := by
    ext x
    simp only [hitSetLe, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff, Nat.lt_succ_iff, exists_prop]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun i _ ↦
    ((measurable_pi_apply i) (.of_discrete (s := W))).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (measurable_pi_apply j) (.of_discrete (s := Bᶜ)))

theorem measurableSet_hitSet [MeasurableSpace V] [DiscreteMeasurableSpace V] (W B : Set V) :
    MeasurableSet (hitSet W B) := by
  rw [hitSet_eq_iUnion]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_hitSetLe W B n

/-- The hitting time `τ_W = inf {n ≥ 0 : x_n ∈ W}`. -/
noncomputable def hitTime (W : Set V) (x : ℕ → V) : ℕ∞ := ⨅ (n : ℕ) (_ : x n ∈ W), (n : ℕ∞)

theorem hitTime_le_iff {W : Set V} {x : ℕ → V} {n : ℕ} :
    hitTime W x ≤ n ↔ ∃ i ≤ n, x i ∈ W := by
  rw [hitTime]
  constructor
  · intro h
    by_contra! h'
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (n : ℕ) (_ : x n ∈ W), (n : ℕ∞) := by
      refine le_iInf₂ fun i hi ↦ ?_
      have : ¬i ≤ n := fun hin ↦ h' i hin hi
      exact_mod_cast (by omega : n + 1 ≤ i)
    have h2 := h1.trans h
    have h3 : n + 1 ≤ n := by exact_mod_cast h2
    omega
  · rintro ⟨i, hi, hiW⟩
    exact (iInf₂_le i hiW).trans (by exact_mod_cast hi)

theorem hitTime_eq_coe_iff {W : Set V} {x : ℕ → V} {n : ℕ} :
    hitTime W x = n ↔ x n ∈ W ∧ ∀ i < n, x i ∉ W := by
  constructor
  · intro h
    have h1 : ∀ i < n, x i ∉ W := fun i hi hiW ↦ by
      have h2 := hitTime_le_iff.2 ⟨i, le_rfl, hiW⟩
      rw [h] at h2
      exact absurd (by exact_mod_cast h2 : n ≤ i) (not_le.2 hi)
    obtain ⟨i, hi, hiW⟩ := hitTime_le_iff.1 h.le
    have h2 : i = n := by
      by_contra hne
      exact h1 i (by omega) hiW
    exact ⟨h2 ▸ hiW, h1⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm (hitTime_le_iff.2 ⟨n, le_rfl, h1⟩) (le_iInf₂ fun i hi ↦ ?_)
    exact_mod_cast not_lt.1 fun h3 ↦ h2 i h3 hi

theorem hitTime_lt_top_iff {W : Set V} {x : ℕ → V} : hitTime W x < ⊤ ↔ ∃ n, x n ∈ W := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h.ne
    obtain ⟨i, -, hi⟩ := hitTime_le_iff.1 (show hitTime W x ≤ (n : ℕ∞) from hn.symm.le)
    exact ⟨i, hi⟩
  · rintro ⟨n, hn⟩
    exact (iInf₂_le n hn).trans_lt (WithTop.coe_lt_top _)

theorem setOf_hitTime_lt_top (W : Set V) : {x : ℕ → V | hitTime W x < ⊤} = hitSet W ∅ := by
  ext x
  rw [Set.mem_ofPred_eq, hitTime_lt_top_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn, fun _ _ ↦ Set.notMem_empty _⟩, fun ⟨n, hn, _⟩ ↦ ⟨n, hn⟩⟩

namespace Env

variable {T : RootedTree V} [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The probability that the walk started from `v` reaches `W` before `B`. -/
noncomputable def hit (ω : Env T) (W B : Set V) (v : V) : ℝ := (ω.law v).real (hitSet W B)

/-- The probability that the walk started from `v` reaches `W` before `B` and up to time `n`. -/
noncomputable def hitLe (ω : Env T) (W B : Set V) (n : ℕ) (v : V) : ℝ :=
  (ω.law v).real (hitSetLe W B n)

variable (ω : Env T) {W B : Set V}

theorem hit_nonneg (v : V) : 0 ≤ ω.hit W B v := measureReal_nonneg

theorem hit_le_one (v : V) : ω.hit W B v ≤ 1 := measureReal_le_one

theorem hitLe_nonneg (n : ℕ) (v : V) : 0 ≤ ω.hitLe W B n v := measureReal_nonneg

theorem hitLe_le_hit (n : ℕ) (v : V) : ω.hitLe W B n v ≤ ω.hit W B v :=
  measureReal_mono (hitSetLe_subset W B n)

theorem hitLe_mono (v : V) : Monotone fun n ↦ ω.hitLe W B n v :=
  fun _ _ h ↦ measureReal_mono (monotone_hitSetLe W B h)

theorem tendsto_hitLe (v : V) : Tendsto (fun n ↦ ω.hitLe W B n v) atTop (𝓝 (ω.hit W B v)) := by
  rw [hit, hitSet_eq_iUnion]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (monotone_hitSetLe W B))

theorem hitLe_eq_zero {v : V} (h : v ∈ B) (n : ℕ) : ω.hitLe W B n v = 0 := by
  rw [hitLe, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ω.law_ae_zero v] with x hx
  rintro ⟨i, _, _, hiB⟩
  exact hiB 0 (Nat.zero_le i) (hx ▸ h)

theorem hit_eq_zero {v : V} (h : v ∈ B) : ω.hit W B v = 0 :=
  tendsto_nhds_unique (ω.tendsto_hitLe v) (by simp [hitLe_eq_zero ω h])

theorem hitLe_eq_one {v : V} (hW : v ∈ W) (hB : v ∉ B) (n : ℕ) : ω.hitLe W B n v = 1 := by
  have : ω.law v (hitSetLe W B n) = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_hitSetLe W B n), measure_eq_zero_iff_ae_notMem]
    filter_upwards [ω.law_ae_zero v] with x hx
    rw [Set.mem_compl_iff, not_not]
    refine ⟨0, Nat.zero_le n, by rwa [hx], fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rwa [hx]
  rw [hitLe, Measure.real, this, ENNReal.toReal_one]

theorem hit_eq_one {v : V} (hW : v ∈ W) (hB : v ∉ B) : ω.hit W B v = 1 :=
  tendsto_nhds_unique (ω.tendsto_hitLe v) (by simp [hitLe_eq_one ω hW hB])

theorem hitLe_zero {v : V} (hW : v ∉ W) : ω.hitLe W B 0 v = 0 := by
  rw [hitLe, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  filter_upwards [ω.law_ae_zero v] with x hx
  rintro ⟨i, hi, hiW, _⟩
  obtain rfl : i = 0 := by omega
  exact hW (hx ▸ hiW)

theorem hitLe_succ {v : V} (hW : v ∉ W) (hB : v ∉ B) (n : ℕ) :
    ω.hitLe W B (n + 1) v = ∑ u ∈ T.nbrs v, ω.prob v u * ω.hitLe W B n u := by
  rw [hitLe, ω.law_real_eq_sum v (measurableSet_hitSetLe W B _),
    consPath_preimage_hitSetLe hW hB]
  rfl

/-- The hitting probability is harmonic outside `W` and `B`. -/
theorem hit_eq_sum {v : V} (hW : v ∉ W) (hB : v ∉ B) :
    ω.hit W B v = ∑ u ∈ T.nbrs v, ω.prob v u * ω.hit W B u := by
  refine tendsto_nhds_unique ((ω.tendsto_hitLe v).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def, hitLe_succ ω hW hB]
  exact tendsto_finsetSum _ fun u _ ↦ (ω.tendsto_hitLe u).const_mul _

/-- The probability that the walk started from `v` hits the root, `h_ω(v)` in the paper. -/
noncomputable def hitRoot (v : V) : ℝ := ω.hit {T.root} ∅ v

theorem hitRoot_root : ω.hitRoot T.root = 1 := ω.hit_eq_one rfl (Set.notMem_empty _)

theorem hitRoot_eq_sum {v : V} (hv : v ≠ T.root) :
    ω.hitRoot v = ∑ u ∈ T.nbrs v, ω.prob v u * ω.hitRoot u :=
  ω.hit_eq_sum hv (Set.notMem_empty _)

theorem hitRoot_le_one (v : V) : ω.hitRoot v ≤ 1 := ω.hit_le_one v

theorem hitRoot_nonneg (v : V) : 0 ≤ ω.hitRoot v := ω.hit_nonneg v

theorem hitRoot_pos (hω : ω.Pos) (v : V) : 0 < ω.hitRoot v := by
  induction v using T.induction with
  | root =>
    rw [hitRoot_root]
    exact zero_lt_one
  | step v hv ih =>
    rw [hitRoot_eq_sum ω hv]
    exact (mul_pos (hω v _ (T.parent_mem_nbrs hv)) ih).trans_le (Finset.single_le_sum
      (f := fun w ↦ ω.prob v w * ω.hitRoot w)
      (fun w _ ↦ mul_nonneg (ω.nonneg v w) (ω.hitRoot_nonneg w)) (T.parent_mem_nbrs hv))

end Env

end RWRETrees
