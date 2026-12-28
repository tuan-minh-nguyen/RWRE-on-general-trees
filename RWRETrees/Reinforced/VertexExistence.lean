module

public import RWRETrees.Markov.JumpExistence
public import RWRETrees.Reinforced.Clock
public import RWRETrees.Reinforced.MixtureLaw

/-! # Existence and the law of the time-changed process

* `exists_isVRJP`: for positive initial values there is a vertex-reinforced jump process.
* `exists_isIGFamily`: independent random variables `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})` exist.
* `exists_isMixedJumpProcess`: there is a mixture of Markov jump processes as in Lemma 7.2.
* `IsVRJP.finiteDim_eq`: Lemma 7.2 in terms of the processes in continuous time: the time-changed process
  `Z_{D^{-1}(t)}` and the mixture of Markov jump processes have the same finite-dimensional distributions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {ℓ : V → ℝ}

/-- Independent random variables `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})`, `v ≠ ρ`, exist. -/
theorem exists_isIGFamily (T : RootedTree V) (hℓ : ∀ v, 0 < ℓ v) :
    ∃ P : Measure (T.Edge → ℝ), IsProbabilityMeasure P ∧ IsIGFamily T ℓ P fun e ω ↦ ω e := by
  have hP : ∀ e : T.Edge, IsProbabilityMeasure (invGaussian 1 (ℓ e * ℓ (T.parent e))) := fun e ↦
    isProbabilityMeasure_invGaussian one_pos (mul_pos (hℓ _) (hℓ _))
  refine ⟨Measure.infinitePi fun e : T.Edge ↦ invGaussian 1 (ℓ e * ℓ (T.parent e)), inferInstance,
    fun e ↦ measurable_pi_apply e, ?_, fun e ↦ Measure.infinitePi_map_eval _ e⟩
  exact iIndepFun_infinitePi (X := fun (_ : T.Edge) (y : ℝ) ↦ y) fun _ ↦ measurable_id

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- For positive initial values there is a vertex-reinforced jump process on `T`. -/
theorem exists_isVRJP [Infinite V] (T : RootedTree V) (hℓ : ∀ v, 0 < ℓ v) :
    ∃ (μ : Measure (ℕ → Unit × ℝ × V)) (Z : ℝ → (ℕ → Unit × ℝ × V) → V)
      (X : ℕ → (ℕ → Unit × ℝ × V) → V) (S : ℕ → (ℕ → Unit × ℝ × V) → ℝ),
        IsProbabilityMeasure μ ∧ IsVRJP T ℓ μ Z X S := by
  obtain ⟨μ, hμ, _, h⟩ := exists_isJumpProcess T T.nbrs_nonempty (Measure.dirac ())
    (isRate_vrjpWeight ℓ) (Eventually.of_forall fun _ x s n hs u ↦
      (hℓ u).trans_le (le_vrjpWeight x (fun k hk ↦ (hs k hk).le) u))
  refine ⟨μ, fun t y ↦ (jumpPath (fun k ↦ JumpExistence.pos k y)
    (fun k ↦ JumpExistence.time k y) t).getD T.root, JumpExistence.pos, JumpExistence.time, hμ,
    h.measurable_pos, h.measurable_time, h.start, h.time_pos, fun n u t ht ↦ ?_, ?_⟩
  · have h1 := h.step n u t ht
    have h2 : MeasurableSpace.comap (JumpExistence.param : (ℕ → Unit × ℝ × V) → Unit) inferInstance =
        ⊥ := by
      have h3 : (JumpExistence.param : (ℕ → Unit × ℝ × V) → Unit) = fun _ ↦ () := rfl
      rw [h3, MeasurableSpace.comap_const]
    rwa [h2, bot_sup_eq] at h1
  · filter_upwards [h.time_pos] with y hy
    exact (isJumpPath_getD _ hy _).eq

/-- For positive initial values there is a mixture of Markov jump processes as in Lemma 7.2. -/
theorem exists_isMixedJumpProcess [Infinite V] (T : RootedTree V) (hℓ : ∀ v, 0 < ℓ v) :
    ∃ (P : Measure (ℕ → (T.Edge → ℝ) × ℝ × V)) (Λ : T.Edge → (ℕ → (T.Edge → ℝ) × ℝ × V) → ℝ)
      (X : ℕ → (ℕ → (T.Edge → ℝ) × ℝ × V) → V) (S : ℕ → (ℕ → (T.Edge → ℝ) × ℝ × V) → ℝ),
        IsProbabilityMeasure P ∧ IsMixedJumpProcess T ℓ P Λ X S := by
  obtain ⟨Q, hQ, hΛ⟩ := exists_isIGFamily T hℓ
  obtain ⟨P, hP, hlaw, h⟩ := exists_isJumpProcess T T.nbrs_nonempty Q (isRate_extend T ℓ) (by
    filter_upwards [hΛ.ae_pos] with lam hlam x s n _ u
    exact mixRate_pos hℓ hlam _ u)
  refine ⟨P, fun e y ↦ JumpExistence.param y e, JumpExistence.pos, JumpExistence.time, hP, ⟨?_, ?_, ?_⟩, h⟩
  · exact fun e ↦ (measurable_pi_apply e).comp h.measurable_param
  · -- independence depends only on the law of the family
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hΛ.indep) S hB
    have h2 : ∀ {A : Set (T.Edge → ℝ)}, MeasurableSet A → Q A = P (JumpExistence.param ⁻¹' A) :=
      fun hA ↦ by rw [← hlaw, Measure.map_apply h.measurable_param hA]
    rw [h2 (Finset.measurableSet_biInter _ fun e he ↦ measurable_pi_apply e (hB e he))] at h1
    refine Eq.trans ?_ (h1.trans (Finset.prod_congr rfl fun e he ↦ h2 (measurable_pi_apply e (hB e he))))
    congr 1
    ext y
    simp
  · intro e
    rw [← hΛ.law e, ← hlaw, Measure.map_map (measurable_pi_apply e) h.measurable_param]
    rfl

/-! ### The processes in continuous time -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω']
  {μ : Measure Ω'} {Z : ℝ → Ω' → V} {X : ℕ → Ω' → V} {S : ℕ → Ω' → ℝ}

theorem measurableSet_jumpPath [Countable V] (t : ℝ) (v : Option V) :
    MeasurableSet {p : (ℕ → V) × (ℕ → ℝ) | jumpPath p.1 p.2 t = v} := by
  classical
  have hτ : ∀ n, Measurable fun p : (ℕ → V) × (ℕ → ℝ) ↦ jumpTime p.2 n := fun n ↦
    Finset.measurable_fun_sum _ fun k _ ↦ (measurable_pi_apply k).comp measurable_snd
  have hE : ∀ n, MeasurableSet {p : (ℕ → V) × (ℕ → ℝ) | jumpTime p.2 n ≤ t ∧ t < jumpTime p.2 (n + 1)} :=
    fun n ↦ (measurableSet_le (hτ n) measurable_const).inter
      (measurableSet_lt measurable_const (hτ (n + 1)))
  cases v with
  | none =>
    have h1 : {p : (ℕ → V) × (ℕ → ℝ) | jumpPath p.1 p.2 t = none} =
        ⋂ n, {p : (ℕ → V) × (ℕ → ℝ) | jumpTime p.2 n ≤ t ∧ t < jumpTime p.2 (n + 1)}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      rw [jumpPath]
      split_ifs with h
      · exact ⟨fun h' ↦ absurd h' (by simp), fun h' ↦ absurd h (fun ⟨n, hn⟩ ↦ h' n hn)⟩
      · exact ⟨fun _ n hn ↦ h ⟨n, hn⟩, fun _ ↦ rfl⟩
    rw [h1]
    exact MeasurableSet.iInter fun n ↦ (hE n).compl
  | some v =>
    have h1 : {p : (ℕ → V) × (ℕ → ℝ) | jumpPath p.1 p.2 t = some v} =
        ⋃ n, ({p : (ℕ → V) × (ℕ → ℝ) | jumpTime p.2 n ≤ t ∧ t < jumpTime p.2 (n + 1)} ∩
          (⋂ m ∈ Finset.range n, {p : (ℕ → V) × (ℕ → ℝ) |
            jumpTime p.2 m ≤ t ∧ t < jumpTime p.2 (m + 1)}ᶜ)) ∩ {p | p.1 n = v} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_range]
      rw [jumpPath]
      constructor
      · intro h'
        split_ifs at h' with h
        · exact ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩, Option.some.inj h'⟩
      · rintro ⟨n, ⟨h2, h3⟩, h4⟩
        have h : ∃ n, jumpTime p.2 n ≤ t ∧ t < jumpTime p.2 (n + 1) := ⟨n, h2⟩
        rw [dif_pos h, (Nat.find_eq_iff h).2 ⟨h2, h3⟩, h4]
    rw [h1]
    refine MeasurableSet.iUnion fun n ↦ ((hE n).inter
      (Finset.measurableSet_biInter _ fun m _ ↦ (hE m).compl)).inter ?_
    have h2 : Measurable fun p : (ℕ → V) × (ℕ → ℝ) ↦ p.1 n := (measurable_pi_apply n).comp measurable_fst
    exact h2 (measurableSet_singleton v)

/-- **Lemma 7.2 for the processes in continuous time.** The time-changed vertex-reinforced jump process,
i.e. the process with the positions `X_n` and the holding times `D(τ_{n+1}) - D(τ_n)`, and the mixture of
Markov jump processes have the same finite-dimensional distributions. By `IsJumpPath.jumpPath_clock` the
first process is `Z_{D^{-1}(t)}`. The value `none` means that `t` is not smaller than the explosion time. -/
theorem IsVRJP.finiteDim_eq [Infinite V] [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (h : IsVRJP T ℓ μ Z X S) {Λ : T.Edge → Ω → ℝ} {X' : ℕ → Ω → V} {S' : ℕ → Ω → ℝ}
    (h' : IsMixedJumpProcess T ℓ P Λ X' S') (hℓ : ∀ v, 0 < ℓ v) {ι : Type*} [Finite ι] (t : ι → ℝ)
    (v : ι → Option V) :
    μ {y | ∀ i, jumpPath (fun k ↦ X k y) (timeChange ℓ (fun k ↦ X k y) fun k ↦ S k y) (t i) = v i} =
      P {y | ∀ i, jumpPath (fun k ↦ X' k y) (fun k ↦ S' k y) (t i) = v i} := by
  have := T.countable
  have hB : MeasurableSet {p : (ℕ → V) × (ℕ → ℝ) | ∀ i, jumpPath p.1 p.2 (t i) = v i} := by
    have h1 : {p : (ℕ → V) × (ℕ → ℝ) | ∀ i, jumpPath p.1 p.2 (t i) = v i} =
        ⋂ i, {p : (ℕ → V) × (ℕ → ℝ) | jumpPath p.1 p.2 (t i) = v i} := by
      ext p
      simp
    rw [h1]
    exact MeasurableSet.iInter fun i ↦ measurableSet_jumpPath (t i) (v i)
  have h1 := congrArg (fun ν : Measure ((ℕ → V) × (ℕ → ℝ)) ↦
    ν {p | ∀ i, jumpPath p.1 p.2 (t i) = v i}) (h.map_timeChange_eq h' hℓ T.nbrs_nonempty)
  beta_reduce at h1
  rw [Measure.map_apply (h.measurable_timeChange) hB, Measure.map_apply
    ((measurable_pi_iff.2 h'.process.measurable_pos).prodMk
      (measurable_pi_iff.2 h'.process.measurable_time)) hB] at h1
  exact h1

end RWRETrees
