module

public import RWRETrees.Reinforced.Clock
public import RWRETrees.Reinforced.NonExplosion

/-! # The transition law of the vertex-reinforced jump process in small time intervals

In Section 1.1 the vertex-reinforced jump process `Z` is described by its transition law
`P(Z_{t+h} = v ∣ ℋ_t) = L(v, t) h + o(h)` on the event `Z_t ∼ v`, where `ℋ_t = σ(Z_s : s ∈ [0, t])`. In this
library the process is defined by the conditional laws of its positions and holding times
(`IsVRJP`). In this file we prove that the process defined in this way has the transition law in the
manuscript.

* `pastOf Z t`: the `σ`-field `ℋ_t`.
* `IsVRJP.exists_measurable_occupation`: the random variable `L(v, t)` is `ℋ_t`-measurable, up to a null set.
* `IsVRJP.exists_hist_eq`: between the `n`-th and the `(n + 1)`-th jump, an event in `ℋ_t` is determined by the
  positions `X_0, …, X_n` and the holding times `S_0, …, S_{n-1}`.
* `IsVRJP.tendsto_condProb_div`: the transition law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

/-! ### The `σ`-field `ℋ_t` -/

/-- The `σ`-field `ℋ_t = σ(Z_s : s ∈ [0, t])`. -/
abbrev pastOf {V Ω : Type*} [MeasurableSpace V] (Z : ℝ → Ω → V) (t : ℝ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Icc (0 : ℝ) t, MeasurableSpace.comap (Z s) inferInstance

theorem measurable_pastOf {V Ω : Type*} [MeasurableSpace V] (Z : ℝ → Ω → V) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) : Measurable[pastOf Z t] (Z s) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (0 : ℝ) t) ↦
    MeasurableSpace.comap (Z s) inferInstance) s hs)

theorem pastOf_le {V Ω : Type*} [MeasurableSpace V] [mΩ : MeasurableSpace Ω] {Z : ℝ → Ω → V}
    (hZ : ∀ s, Measurable (Z s)) (t : ℝ) : pastOf Z t ≤ mΩ :=
  iSup₂_le fun s _ ↦ (hZ s).comap_le

/-- The `σ`-field of the sets `A` that agree on the event `E`, up to a null set, with a set of the form
`{H ∈ B}`. -/
@[reducible] def eventField {Ω 𝓗 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓗] (μ : Measure Ω) (E : Set Ω)
    (H : Ω → 𝓗) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet B ∧ ∀ᵐ y ∂μ, y ∈ E → (y ∈ A ↔ H y ∈ B)
  measurableSet_empty := ⟨∅, MeasurableSet.empty, Eventually.of_forall fun y _ ↦ by simp⟩
  measurableSet_compl := fun _ ⟨B, hB, hAB⟩ ↦ ⟨Bᶜ, hB.compl, hAB.mono fun _ hy h1 ↦
    not_congr (hy h1)⟩
  measurableSet_iUnion := fun A hA ↦ by
    choose B hB hAB using hA
    refine ⟨⋃ i, B i, MeasurableSet.iUnion hB, ?_⟩
    filter_upwards [ae_all_iff.2 hAB] with y hy h1
    simp only [Set.mem_iUnion]
    exact exists_congr fun i ↦ hy i h1

/-- The integral of a random step function depends measurably on the values of the function. -/
theorem measurable_integral_floor {Ω : Type*} {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (k t : ℝ) :
    Measurable fun y ↦ ∫ s in (0 : ℝ)..t, f ⌊s * k⌋₊ y := by
  have h1 : Measurable fun p : ℕ × Ω ↦ f p.1 p.2 := measurable_from_prod_countable_right hf
  have h2 : Measurable fun p : Ω × ℝ ↦ f ⌊p.2 * k⌋₊ p.1 :=
    h1.comp ((Nat.measurable_floor.comp (measurable_snd.mul_const k)).prodMk measurable_fst)
  simp only [intervalIntegral]
  exact (h2.stronglyMeasurable.integral_prod_right'.sub
    h2.stronglyMeasurable.integral_prod_right').measurable

section Path

variable {V : Type*} {z : ℝ → V} {x : ℕ → V} {s : ℕ → ℝ}

/-- For a time before the `n`-th jump there is a last jump before this time. -/
theorem IsJumpPath.exists_jump (_h : IsJumpPath z x s) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (hn : t < jumpTime s n) : ∃ k < n, jumpTime s k ≤ t ∧ t < jumpTime s (k + 1) := by
  induction n with
  | zero =>
    rw [jumpTime_zero] at hn
    exact absurd ht hn.not_ge
  | succ n ih =>
    rcases lt_or_ge t (jumpTime s n) with h1 | h1
    · obtain ⟨k, hk, h2⟩ := ih h1
      exact ⟨k, hk.trans (Nat.lt_succ_self n), h2⟩
    · exact ⟨n, Nat.lt_succ_self n, h1, hn⟩

open scoped Classical in
/-- The time spent at `v` is the limit of the times spent at `v` by the discretised paths. -/
theorem IsJumpPath.tendsto_integral_floor (h : IsJumpPath z x s) (v : V) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (hn : t < jumpTime s n) : Tendsto (fun k : ℕ ↦ ∫ r in (0 : ℝ)..t,
      if (⌊r * k⌋₊ : ℝ) / k ≤ t ∧ z ((⌊r * k⌋₊ : ℝ) / k) = v then (1 : ℝ) else 0) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, if z r = v then 1 else 0)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun k ↦ Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun i : ℕ ↦ if (i : ℝ) / k ≤ t ∧ z ((i : ℝ) / k) = v then (1 : ℝ) else 0 :=
      Measurable.of_discrete
    exact h1.comp (Nat.measurable_floor.comp (measurable_id.mul_const (k : ℝ)))
  · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun r _ ↦ ?_
    split_ifs <;> simp
  · -- all times except the jump times are considered
    have h1 : ∀ᵐ r : ℝ, ∀ k, r ≠ jumpTime s k := ae_all_iff.2 fun k ↦ by simp [ae_iff]
    filter_upwards [h1] with r hr hr'
    rw [Set.uIoc_of_le ht] at hr'
    obtain ⟨j, _, h2, h3⟩ := h.exists_jump hr'.1.le (hr'.2.trans_lt hn)
    have h4 : jumpTime s j < r := lt_of_le_of_ne h2 (hr j).symm
    have h5 : Tendsto (fun k : ℕ ↦ (⌊r * k⌋₊ : ℝ) / k) atTop (𝓝 r) :=
      (tendsto_nat_floor_mul_div_atTop hr'.1.le).comp tendsto_natCast_atTop_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h5.eventually_const_lt h4, h5.eventually_lt_const h3, eventually_gt_atTop 0]
      with k hk1 hk2 hk0
    have h6 : (⌊r * k⌋₊ : ℝ) / k ≤ r := by
      rw [div_le_iff₀ (by exact_mod_cast hk0)]
      exact Nat.floor_le (mul_nonneg hr'.1.le (Nat.cast_nonneg k))
    rw [h.eq j r h2 h3, h.eq j _ hk1.le hk2]
    simp only [h6.trans hr'.2, true_and]

end Path

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] {Ω : Type*} [MeasurableSpace Ω]
  {T : RootedTree V} {ℓ : V → ℝ} {μ : Measure Ω} {Z : ℝ → Ω → V} {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}

omit [DiscreteMeasurableSpace V] in
theorem IsVRJP.ae_isJumpPath (h : IsVRJP T ℓ μ Z X S) :
    ∀ᵐ y ∂μ, IsJumpPath (fun s ↦ Z s y) (fun k ↦ X k y) fun k ↦ S k y := by
  filter_upwards [h.time_pos, h.path] with y h1 h2
  exact ⟨h1, h2⟩

/-- The random variable `L(v, t)` is equal almost surely to an `ℋ_t`-measurable random variable. -/
theorem IsVRJP.exists_measurable_occupation (h : IsVRJP T ℓ μ Z X S)
    (hne : ∀ᵐ y ∂μ, Tendsto (fun n ↦ jumpTime (fun k ↦ S k y) n) atTop atTop) (v : V) {t : ℝ}
    (ht : 0 ≤ t) : ∃ L : Ω → ℝ, Measurable[pastOf Z t] L ∧
      ∀ᵐ y ∂μ, L y = occupation ℓ (fun s ↦ Z s y) v t := by
  classical
  set L : ℕ → Ω → ℝ := fun k y ↦ ∫ r in (0 : ℝ)..t,
    if (⌊r * k⌋₊ : ℝ) / k ≤ t ∧ Z ((⌊r * k⌋₊ : ℝ) / k) y = v then (1 : ℝ) else 0 with hL
  have hLm : ∀ k, Measurable[pastOf Z t] (L k) := fun k ↦ by
    refine measurable_integral_floor (m := pastOf Z t)
      (f := fun i y ↦ if (i : ℝ) / k ≤ t ∧ Z ((i : ℝ) / k) y = v then (1 : ℝ) else 0) (fun i ↦ ?_) k t
    by_cases hi : (i : ℝ) / k ≤ t
    · simp only [hi, true_and]
      have h1 := measurable_pastOf Z (s := (i : ℝ) / k) (t := t) ⟨by positivity, hi⟩
      exact Measurable.ite (h1 (measurableSet_singleton v)) measurable_const measurable_const
    · simp only [hi, false_and, if_false]
      exact measurable_const
  refine ⟨fun y ↦ ℓ v + limsup (fun k ↦ L k y) atTop, ?_, ?_⟩
  · exact Measurable.const_add (@Measurable.limsup _ _ _ _ _ (pastOf Z t) _ _ _ _ hLm) _
  · filter_upwards [h.ae_isJumpPath, hne] with y hy hy'
    obtain ⟨n, hn⟩ := (hy'.eventually_gt_atTop t).exists
    rw [(hy.tendsto_integral_floor v ht hn).limsup_eq, occupation]

/-- Between the `n`-th and the `(n + 1)`-th jump, an event in `ℋ_t` is determined by the history up to the
`n`-th jump. -/
theorem IsVRJP.exists_hist_eq (h : IsVRJP T ℓ μ Z X S) (n : ℕ) {t : ℝ} {A : Set Ω}
    (hA : MeasurableSet[pastOf Z t] A) : ∃ B : Set (Unit × (ℕ → V) × (ℕ → ℝ)), MeasurableSet B ∧
      ∀ᵐ y ∂μ, jumpTime (fun k ↦ S k y) n ≤ t → t < jumpTime (fun k ↦ S k y) (n + 1) →
        (y ∈ A ↔ histMap (fun _ ↦ ()) X S n y ∈ B) := by
  classical
  -- the events with this property form a `σ`-field
  set E : Set Ω := {y | jumpTime (fun k ↦ S k y) n ≤ t ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} with hE
  suffices hle : pastOf Z t ≤ eventField μ E (histMap (fun _ ↦ ()) X S n) by
    obtain ⟨B, hB, hAB⟩ := hle A hA
    exact ⟨B, hB, hAB.mono fun y hy h1 h2 ↦ hy ⟨h1, h2⟩⟩
  refine iSup₂_le fun s hs ↦ ?_
  rintro _ ⟨W, -, rfl⟩
  -- the position at the time `s` as a function of the history
  have hx : ∀ k, Measurable fun p : Unit × (ℕ → V) × (ℕ → ℝ) ↦ p.2.1 k := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hτ : ∀ k, Measurable fun p : Unit × (ℕ → V) × (ℕ → ℝ) ↦ jumpTime p.2.2 k := fun k ↦
    Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hW : ∀ k, MeasurableSet {p : Unit × (ℕ → V) × (ℕ → ℝ) | p.2.1 k ∈ W} := fun k ↦
    hx k (.of_discrete (s := W))
  refine ⟨(⋃ k ∈ Finset.range n, ({p | jumpTime p.2.2 k ≤ s} ∩ {p | s < jumpTime p.2.2 (k + 1)}) ∩
    {p | p.2.1 k ∈ W}) ∪ ({p | jumpTime p.2.2 n ≤ s} ∩ {p | p.2.1 n ∈ W}), ?_, ?_⟩
  · refine MeasurableSet.union (Finset.measurableSet_biUnion _ fun k _ ↦ ?_) ?_
    · exact ((measurableSet_le (hτ k) measurable_const).inter
        (measurableSet_lt measurable_const (hτ (k + 1)))).inter (hW k)
    · exact (measurableSet_le (hτ n) measurable_const).inter (hW n)
  · filter_upwards [h.ae_isJumpPath] with y hy h2'
    have h2 := h2'.2
    have h3 : ∀ k ≤ n, jumpTime (histMap (fun _ ↦ ()) X S n y).2.2 k = jumpTime (fun k ↦ S k y) k :=
      fun k hk ↦ Finset.sum_congr rfl fun j hj ↦ if_pos ((Finset.mem_range.1 hj).trans_le hk)
    have h4 : ∀ k ≤ n, (histMap (fun _ ↦ ()) X S n y).2.1 k = X k y := fun k hk ↦ by
      simp only [histMap, min_eq_left hk]
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
      Set.mem_ofPred_eq, exists_prop, h3 n le_rfl, h4 n le_rfl]
    constructor
    · intro h5
      obtain ⟨k, hk, h6, h7⟩ := hy.exists_jump hs.1 (hs.2.trans_lt h2)
      rw [hy.eq k s h6 h7] at h5
      rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk'
      · exact Or.inr ⟨h6, h5⟩
      · exact Or.inl ⟨k, hk', by rw [h3 k hk'.le, h3 (k + 1) hk', h4 k hk'.le]; exact ⟨⟨h6, h7⟩, h5⟩⟩
    · rintro (⟨k, hk, h5⟩ | ⟨h5, h6⟩)
      · rw [h3 k hk.le, h3 (k + 1) hk, h4 k hk.le] at h5
        rw [hy.eq k s h5.1.1 h5.1.2]
        exact h5.2
      · rw [hy.eq n s h5 (hs.2.trans_lt h2)]
        exact h6

/-! ### Exponential densities in small intervals -/

theorem lintegral_exp_mul_indicator_Ioi {R : ℝ} (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ s, (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (R * Real.exp (-(R * s)))) s *
      (Set.Ioi a).indicator 1 s = ENNReal.ofReal (Real.exp (-(R * a))) := by
  have h1 := lintegral_exp_tail hR.le hR ha
  rw [div_self hR.ne', one_mul] at h1
  rw [← h1]
  refine lintegral_congr fun s ↦ ?_
  by_cases h2 : s ∈ Set.Ioi a
  · by_cases h3 : s ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h3, Set.indicator_of_mem
        (show s ∈ Set.Ioi (0 : ℝ) ∩ Set.Ioi a from ⟨h3, h2⟩), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem
        (show s ∉ Set.Ioi (0 : ℝ) ∩ Set.Ioi a from fun h ↦ h3 h.1), zero_mul]
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem
      (show s ∉ Set.Ioi (0 : ℝ) ∩ Set.Ioi a from fun h ↦ h2 h.2), mul_zero]

theorem lintegral_exp_mul_indicator_Ioc {c R a h : ℝ} (ha : 0 ≤ a) :
    ∫⁻ s, (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (c * Real.exp (-(R * s)))) s *
      (Set.Ioc a (a + h)).indicator 1 s =
        ∫⁻ s in Set.Ioc a (a + h), ENNReal.ofReal (c * Real.exp (-(R * s))) := by
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  by_cases h2 : s ∈ Set.Ioc a (a + h)
  · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2, Set.indicator_of_mem
      (show s ∈ Set.Ioi (0 : ℝ) from ha.trans_lt h2.1), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, mul_zero]

/-- The density `c e^{-R s}` in the interval `(a, a + h]`: upper bound. -/
theorem setLIntegral_exp_le {c R a h : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) :
    ∫⁻ s in Set.Ioc a (a + h), ENNReal.ofReal (c * Real.exp (-(R * s))) ≤
      ENNReal.ofReal h * ENNReal.ofReal (c * Real.exp (-(R * a))) := by
  calc ∫⁻ s in Set.Ioc a (a + h), ENNReal.ofReal (c * Real.exp (-(R * s)))
      ≤ ∫⁻ _ in Set.Ioc a (a + h), ENNReal.ofReal (c * Real.exp (-(R * a))) := by
        refine setLIntegral_mono measurable_const fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact hs.1.le
    _ = ENNReal.ofReal h * ENNReal.ofReal (c * Real.exp (-(R * a))) := by
        rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, mul_comm]

/-- The density `c e^{-R s}` in the interval `(a, a + h]`: lower bound. -/
theorem le_setLIntegral_exp {c R K a h : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hK : R ≤ K) (hh : 0 ≤ h) :
    ENNReal.ofReal (h * Real.exp (-(K * h))) * ENNReal.ofReal (c * Real.exp (-(R * a))) ≤
      ∫⁻ s in Set.Ioc a (a + h), ENNReal.ofReal (c * Real.exp (-(R * s))) := by
  calc ENNReal.ofReal (h * Real.exp (-(K * h))) * ENNReal.ofReal (c * Real.exp (-(R * a)))
      = ∫⁻ _ in Set.Ioc a (a + h), ENNReal.ofReal
          (Real.exp (-(K * h)) * (c * Real.exp (-(R * a)))) := by
        rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.exp (-(K * h)) * (c * Real.exp (-(R * a))) =
            c * Real.exp (-(K * h) + -(R * a)) := by
          rw [Real.exp_add]
          ring
        rw [h1]
        gcongr
        have h2 := mul_le_mul_of_nonneg_left hs.2 hR
        have h3 := mul_le_mul_of_nonneg_right hK hh
        nlinarith

/-! ### The jumps in the interval `(t, t + h]` -/

/-- An upper bound for the total rate of the jumps from `x` before the time `t + 1`. -/
noncomputable def rateBound (T : RootedTree V) (ℓ : V → ℝ) (t : ℝ) (x : V) : ℝ :=
  ∑ w ∈ T.nbrs x, (ℓ w + (t + 1))

/-- The constant in the error term of the transition law. -/
noncomputable def errorBound (T : RootedTree V) (ℓ : V → ℝ) (t : ℝ) (x : V) : ℝ :=
  rateBound T ℓ t x * (rateBound T ℓ t x + ∑ u ∈ T.nbrs x, rateBound T ℓ t u)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem rateBound_nonneg (hℓ : ∀ v, 0 < ℓ v) {t : ℝ} (ht : 0 ≤ t) (x : V) : 0 ≤ rateBound T ℓ t x :=
  Finset.sum_nonneg fun w _ ↦ by linarith [hℓ w]

omit [DiscreteMeasurableSpace V] in
theorem IsVRJP.ae_sum_le_rateBound (h : IsVRJP T ℓ μ Z X S) {t : ℝ} : ∀ᵐ y ∂μ, ∀ n u,
    jumpTime (fun k ↦ S k y) n ≤ t + 1 →
      ∑ w ∈ T.nbrs u, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w ≤ rateBound T ℓ t u := by
  filter_upwards [h.time_pos] with y hy n u hn
  refine Finset.sum_le_sum fun w _ ↦ (vrjpWeight_le _ (fun k _ ↦ (hy k).le) w).trans ?_
  linarith

section Estimates

variable [IsProbabilityMeasure μ] (hV : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v)
  (hT : ∀ v, (T.nbrs v).Nonempty) (n : ℕ) {t : ℝ} {x : V}
  {B : Set (Unit × (ℕ → V) × (ℕ → ℝ))} (hB : MeasurableSet B)
  (hBx : ∀ y, histMap (fun _ ↦ ()) X S n y ∈ B → X n y = x ∧ jumpTime (fun k ↦ S k y) n ≤ t)

omit [DiscreteMeasurableSpace V] in
theorem measurable_jumpTime_hist (n : ℕ) :
    Measurable fun p : Unit × (ℕ → V) × (ℕ → ℝ) ↦ jumpTime p.2.2 n :=
  Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

omit [DiscreteMeasurableSpace V] [MeasurableSpace Ω] [MeasurableSpace V] in
theorem vrjpWeight_histMap (y : Ω) (u : V) :
    vrjpWeight ℓ (histMap (fun _ ↦ ()) X S n y).2.1 (histMap (fun _ ↦ ()) X S n y).2.2 n u =
      vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u := by
  refine congrFun (vrjpWeight_congr (fun k hk ↦ ?_) fun k hk ↦ ?_) u
  · simp only [histMap, min_eq_left hk]
  · simp only [histMap, if_pos hk]

include hV hℓ hT hB hBx

/-- The probability that the process stays at `x` up to time `t`, given the history up to the `n`-th
jump. -/
theorem lintegral_stay_eq {φ : Unit × (ℕ → V) × (ℕ → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)},
      φ (histMap (fun _ ↦ ()) X S n y) ∂μ =
    ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B}, φ (histMap (fun _ ↦ ()) X S n y) *
      ENNReal.ofReal (Real.exp (-((∑ w ∈ T.nbrs x, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w) *
        (t - jumpTime (fun k ↦ S k y) n)))) ∂μ := by
  classical
  have hJ := hV.isJumpProcess
  have hpos := hV.ae_pos hℓ
  have hH := measurable_histMap (Λ := fun _ : Ω ↦ ()) measurable_const hV.measurable_pos
    hV.measurable_time n
  set D : Set ((Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ) := {p | p.1 ∈ B ∧ t < jumpTime p.1.2.2 n + p.2} with hD
  have hDm : MeasurableSet D := (measurable_fst hB).inter (measurableSet_lt measurable_const
    (((measurable_jumpTime_hist n).comp measurable_fst).add measurable_snd))
  have hmem : ∀ y s, (histMap (fun _ ↦ ()) X S n y, s) ∈ D ↔
      histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) n + s := fun y s ↦ by
    rw [hD, Set.mem_ofPred_eq, jumpTime_histMap]
  have h1 := hJ.lintegral_step_time (isRate_vrjpWeight ℓ) hT hpos n
    (Φ := fun η s ↦ D.indicator (fun p ↦ φ p.1) (η, s)) ((hφ.comp measurable_fst).indicator hDm)
  have hset : MeasurableSet {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧
      t < jumpTime (fun k ↦ S k y) (n + 1)} :=
    (hH hB).inter (measurableSet_lt measurable_const (measurable_jumpTime hV.measurable_time _))
  have hset' : MeasurableSet {y | histMap (fun _ ↦ ()) X S n y ∈ B} := hH hB
  rw [← lintegral_indicator hset, ← lintegral_indicator hset']
  refine Eq.trans (lintegral_congr fun y ↦ ?_) (h1.trans (lintegral_congr_ae ?_))
  · by_cases hy : (histMap (fun _ ↦ ()) X S n y, S n y) ∈ D
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem]
      rw [hmem, ← jumpTime_succ] at hy
      exact hy
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
      rw [hmem, ← jumpTime_succ] at hy
      exact hy
  · filter_upwards [hpos] with y hy
    by_cases hyB : histMap (fun _ ↦ ()) X S n y ∈ B
    · obtain ⟨hyx, hyt⟩ := hBx y hyB
      have hR : 0 < ∑ w ∈ T.nbrs x, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w :=
        Finset.sum_pos (fun w _ ↦ hy n w) (hT x)
      rw [Set.indicator_of_mem (show y ∈ {y | histMap (fun _ ↦ ()) X S n y ∈ B} from hyB),
        ← lintegral_exp_mul_indicator_Ioi hR (sub_nonneg.2 hyt), ← lintegral_const_mul]
      · refine lintegral_congr fun s ↦ ?_
        rw [hyx]
        by_cases hs : s ∈ Set.Ioi (t - jumpTime (fun k ↦ S k y) n)
        · have hs' : (histMap (fun _ ↦ ()) X S n y, s) ∈ D :=
            (hmem y s).2 ⟨hyB, by linarith [Set.mem_Ioi.1 hs]⟩
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs', Pi.one_apply, mul_one, mul_comm]
        · have hs' : (histMap (fun _ ↦ ()) X S n y, s) ∉ D := fun h2 ↦
            hs (Set.mem_Ioi.2 (by linarith [((hmem y s).1 h2).2]))
          rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs', mul_zero, mul_zero]
      · refine Measurable.mul (Measurable.indicator ?_ measurableSet_Ioi)
          (measurable_one.indicator measurableSet_Ioi)
        fun_prop
    · rw [Set.indicator_of_notMem (show y ∉ {y | histMap (fun _ ↦ ()) X S n y ∈ B} from hyB)]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s ↦ ?_)
      have hs' : (histMap (fun _ ↦ ()) X S n y, s) ∉ D := fun h2 ↦ hyB ((hmem y s).1 h2).1
      simp only [Set.indicator_of_notMem hs', mul_zero, Pi.zero_apply]

/-- The probability that the `(n + 1)`-th jump leads to `u` and takes place in the interval `(t, t + δ]`. -/
theorem measure_jump_eq {u : V} (hu : u ∈ T.nbrs x) (δ : ℝ) :
    μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
      t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ} =
    ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B},
      (∫⁻ s in Set.Ioc (t - jumpTime (fun k ↦ S k y) n) (t - jumpTime (fun k ↦ S k y) n + δ),
        ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u * Real.exp
          (-((∑ w ∈ T.nbrs x, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w) * s)))) ∂μ := by
  classical
  have hJ := hV.isJumpProcess
  have hpos := hV.ae_pos hℓ
  have hH := measurable_histMap (Λ := fun _ : Ω ↦ ()) measurable_const hV.measurable_pos
    hV.measurable_time n
  set D : Set ((Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ) :=
    {p | p.1 ∈ B ∧ t < jumpTime p.1.2.2 n + p.2 ∧ jumpTime p.1.2.2 n + p.2 ≤ t + δ} with hD
  have hsum : Measurable fun p : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ ↦ jumpTime p.1.2.2 n + p.2 :=
    ((measurable_jumpTime_hist n).comp measurable_fst).add measurable_snd
  have hDm : MeasurableSet D := (measurable_fst hB).inter
    ((measurableSet_lt measurable_const hsum).inter (measurableSet_le hsum measurable_const))
  have hmem : ∀ y s, (histMap (fun _ ↦ ()) X S n y, s) ∈ D ↔ histMap (fun _ ↦ ()) X S n y ∈ B ∧
      t < jumpTime (fun k ↦ S k y) n + s ∧ jumpTime (fun k ↦ S k y) n + s ≤ t + δ := fun y s ↦ by
    rw [hD, Set.mem_ofPred_eq, jumpTime_histMap]
  have h1 := hJ.lintegral_step (isRate_vrjpWeight ℓ) hT hpos n u
    (Φ := fun η s ↦ D.indicator 1 (η, s)) (measurable_one.indicator hDm)
  have hset' : MeasurableSet {y | histMap (fun _ ↦ ()) X S n y ∈ B} := hH hB
  have hu' : MeasurableSet {y | X (n + 1) y = u} := hV.measurable_pos (n + 1) (measurableSet_singleton u)
  have hDS : MeasurableSet {y | (histMap (fun _ ↦ ()) X S n y, S n y) ∈ D} :=
    (hH.prodMk (hV.measurable_time n)) hDm
  have h2 : ∫⁻ y in {y | X (n + 1) y = u}, D.indicator 1 (histMap (fun _ ↦ ()) X S n y, S n y) ∂μ =
      μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
        t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ} := by
    have h3 : ∀ y, D.indicator (1 : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ → ℝ≥0∞) (histMap (fun _ ↦ ()) X S n y, S n y) =
        {y | (histMap (fun _ ↦ ()) X S n y, S n y) ∈ D}.indicator 1 y := fun y ↦ rfl
    simp only [h3]
    rw [lintegral_indicator_one hDS, Measure.restrict_apply hDS]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hmem, jumpTime_succ]
    tauto
  rw [← h2, h1, ← lintegral_indicator hset']
  refine lintegral_congr fun y ↦ ?_
  by_cases hyB : histMap (fun _ ↦ ()) X S n y ∈ B
  · obtain ⟨hyx, hyt⟩ := hBx y hyB
    rw [Set.indicator_of_mem (show y ∈ {y | histMap (fun _ ↦ ()) X S n y ∈ B} from hyB),
      ← lintegral_exp_mul_indicator_Ioc (sub_nonneg.2 hyt)]
    refine lintegral_congr fun s ↦ ?_
    rw [jumpDensity, hyx, if_pos hu]
    congr 1
    by_cases hs : s ∈ Set.Ioc (t - jumpTime (fun k ↦ S k y) n) (t - jumpTime (fun k ↦ S k y) n + δ)
    · have hs' : (histMap (fun _ ↦ ()) X S n y, s) ∈ D :=
        (hmem y s).2 ⟨hyB, by linarith [hs.1], by linarith [hs.2]⟩
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs', Pi.one_apply, Pi.one_apply]
    · have hs' : (histMap (fun _ ↦ ()) X S n y, s) ∉ D := fun h2 ↦
        hs ⟨by linarith [((hmem y s).1 h2).2.1], by linarith [((hmem y s).1 h2).2.2]⟩
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  · rw [Set.indicator_of_notMem (show y ∉ {y | histMap (fun _ ↦ ()) X S n y ∈ B} from hyB)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s ↦ ?_)
    have hs' : (histMap (fun _ ↦ ()) X S n y, s) ∉ D := fun h2 ↦ hyB ((hmem y s).1 h2).1
    simp only [Set.indicator_of_notMem hs', mul_zero, Pi.zero_apply]

/-- The integral of the rate `L(u, t)` over the event that the process stays at `x` up to time `t`. -/
theorem lintegral_rate_eq (u : V) :
    ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)},
      ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u) ∂μ =
    ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B},
      ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u * Real.exp
        (-((∑ w ∈ T.nbrs x, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w) *
          (t - jumpTime (fun k ↦ S k y) n)))) ∂μ := by
  have h1 := lintegral_stay_eq hV hℓ hT n hB hBx
    (φ := fun p ↦ ENNReal.ofReal (vrjpWeight ℓ p.2.1 p.2.2 n u))
    ((isRate_vrjpWeight ℓ).measurable n u).ennreal_ofReal
  simp only [vrjpWeight_histMap] at h1
  rw [h1]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hV.ae_pos hℓ] with y hy
  rw [ENNReal.ofReal_mul (hy n u).le]

theorem measure_jump_le {u : V} (hu : u ∈ T.nbrs x) (δ : ℝ) :
    μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
      t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ} ≤
    ENNReal.ofReal δ *
      ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)},
        ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u) ∂μ := by
  rw [measure_jump_eq hV hℓ hT n hB hBx hu, lintegral_rate_eq hV hℓ hT n hB hBx,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hV.ae_pos hℓ] with y hy
  exact setLIntegral_exp_le (hy n u).le (Finset.sum_nonneg fun w _ ↦ (hy n w).le)

theorem le_measure_jump {u : V} (hu : u ∈ T.nbrs x) {δ K : ℝ} (hδ : 0 ≤ δ)
    (hK : ∀ᵐ y ∂μ, histMap (fun _ ↦ ()) X S n y ∈ B →
      ∑ w ∈ T.nbrs x, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w ≤ K) :
    ENNReal.ofReal (δ * Real.exp (-(K * δ))) *
      ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)},
        ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u) ∂μ ≤
    μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
      t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ} := by
  have hH := measurable_histMap (Λ := fun _ : Ω ↦ ()) measurable_const hV.measurable_pos
    hV.measurable_time n
  have hset' : MeasurableSet {y | histMap (fun _ ↦ ()) X S n y ∈ B} := hH hB
  rw [measure_jump_eq hV hℓ hT n hB hBx hu, lintegral_rate_eq hV hℓ hT n hB hBx,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_iff' hset').2 ?_)
  filter_upwards [hV.ae_pos hℓ, hK] with y hy hyK hyB
  exact le_setLIntegral_exp (hy n u).le (Finset.sum_nonneg fun w _ ↦ (hy n w).le) (hyK hyB) hδ

omit hBx in
/-- The probability of two jumps in the interval `(t, t + δ]`. -/
theorem measure_two_jumps_le (u : V) {δ K : ℝ}
    (hK : ∀ᵐ y ∂μ, jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ →
      ∑ w ∈ T.nbrs u, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) (n + 1) w ≤ K) :
    μ {y | (histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
      t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ) ∧
        jumpTime (fun k ↦ S k y) (n + 2) ≤ t + δ} ≤
    ENNReal.ofReal δ * (ENNReal.ofReal K *
      μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
        t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ}) := by
  classical
  have hJ := hV.isJumpProcess
  have hpos := hV.ae_pos hℓ
  have hH := measurable_histMap (Λ := fun _ : Ω ↦ ()) measurable_const hV.measurable_pos
    hV.measurable_time (n + 1)
  -- the history up to the `n`-th jump as a function of the history up to the `(n + 1)`-th jump
  set tr : Unit × (ℕ → V) × (ℕ → ℝ) → Unit × (ℕ → V) × (ℕ → ℝ) :=
    histMap Prod.fst (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k) n with htr
  have hx : ∀ k, Measurable fun p : Unit × (ℕ → V) × (ℕ → ℝ) ↦ p.2.1 k := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have htrm : Measurable tr := measurable_histMap measurable_fst hx (fun k ↦
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)) n
  have htr' : ∀ y, tr (histMap (fun _ ↦ ()) X S (n + 1) y) = histMap (fun _ ↦ ()) X S n y := by
    intro y
    refine Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))
    · simp only [htr, histMap, min_eq_left ((min_le_right k n).trans (Nat.le_succ n))]
    · simp only [htr, histMap]
      by_cases hk : k < n
      · rw [if_pos hk, if_pos hk, if_pos (hk.trans (Nat.lt_succ_self n))]
      · rw [if_neg hk, if_neg hk]
  set D' : Set (Unit × (ℕ → V) × (ℕ → ℝ)) :=
    {p | tr p ∈ B ∧ p.2.1 (n + 1) = u ∧ t < jumpTime p.2.2 (n + 1) ∧ jumpTime p.2.2 (n + 1) ≤ t + δ}
      with hD'
  have hτ := measurable_jumpTime_hist (V := V) (n + 1)
  have hD'm : MeasurableSet D' := (htrm hB).inter ((hx (n + 1) (measurableSet_singleton u)).inter
    ((measurableSet_lt measurable_const hτ).inter (measurableSet_le hτ measurable_const)))
  have hmem' : ∀ y, histMap (fun _ ↦ ()) X S (n + 1) y ∈ D' ↔ histMap (fun _ ↦ ()) X S n y ∈ B ∧
      X (n + 1) y = u ∧ t < jumpTime (fun k ↦ S k y) (n + 1) ∧
        jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ := fun y ↦ by
    have h1 : (histMap (fun _ ↦ ()) X S (n + 1) y).2.1 (n + 1) = X (n + 1) y := by
      simp only [histMap, min_self]
    rw [hD', Set.mem_ofPred_eq, jumpTime_histMap, htr', h1]
  set D : Set ((Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ) :=
    {p | p.1 ∈ D' ∧ jumpTime p.1.2.2 (n + 1) + p.2 ≤ t + δ} with hD
  have hDm : MeasurableSet D := (measurable_fst hD'm).inter
    (measurableSet_le ((hτ.comp measurable_fst).add measurable_snd) measurable_const)
  have hmem : ∀ y s, (histMap (fun _ ↦ ()) X S (n + 1) y, s) ∈ D ↔
      histMap (fun _ ↦ ()) X S (n + 1) y ∈ D' ∧ jumpTime (fun k ↦ S k y) (n + 1) + s ≤ t + δ :=
    fun y s ↦ by rw [hD, Set.mem_ofPred_eq, jumpTime_histMap]
  have h1 := hJ.lintegral_step_time (isRate_vrjpWeight ℓ) hT hpos (n + 1)
    (Φ := fun η s ↦ D.indicator 1 (η, s)) (measurable_one.indicator hDm)
  have hset : MeasurableSet {y | histMap (fun _ ↦ ()) X S (n + 1) y ∈ D'} := hH hD'm
  have hDS : MeasurableSet {y | (histMap (fun _ ↦ ()) X S (n + 1) y, S (n + 1) y) ∈ D} :=
    (hH.prodMk (hV.measurable_time (n + 1))) hDm
  have h2 : ∫⁻ y, D.indicator 1 (histMap (fun _ ↦ ()) X S (n + 1) y, S (n + 1) y) ∂μ =
      μ {y | (histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
        t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ) ∧
          jumpTime (fun k ↦ S k y) (n + 2) ≤ t + δ} := by
    have h3 : ∀ y, D.indicator (1 : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ → ℝ≥0∞)
        (histMap (fun _ ↦ ()) X S (n + 1) y, S (n + 1) y) =
          {y | (histMap (fun _ ↦ ()) X S (n + 1) y, S (n + 1) y) ∈ D}.indicator 1 y := fun y ↦ rfl
    simp only [h3]
    rw [lintegral_indicator_one hDS]
    congr 1
    ext y
    refine (hmem y (S (n + 1) y)).trans ?_
    rw [hmem', ← jumpTime_succ]
    rfl
  have h4 : {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
      t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ} =
        {y | histMap (fun _ ↦ ()) X S (n + 1) y ∈ D'} := by
    ext y
    exact (hmem' y).symm
  rw [← h2, h1, h4, ← mul_assoc, ← setLIntegral_const, ← lintegral_indicator hset]
  refine lintegral_mono_ae ?_
  filter_upwards [hpos, hK] with y hy hyK
  by_cases hyD : histMap (fun _ ↦ ()) X S (n + 1) y ∈ D'
  · obtain ⟨_, hyu, hyt, hyt'⟩ := (hmem' y).1 hyD
    set R := ∑ w ∈ T.nbrs u, vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) (n + 1) w with hR
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun w _ ↦ (hy _ w).le
    rw [Set.indicator_of_mem (show y ∈ {y | histMap (fun _ ↦ ()) X S (n + 1) y ∈ D'} from hyD), hyu]
    calc ∫⁻ s, (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (R * Real.exp (-(R * s)))) s *
          D.indicator 1 (histMap (fun _ ↦ ()) X S (n + 1) y, s)
        ≤ ∫⁻ s, (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (R * Real.exp (-(R * s)))) s *
          (Set.Ioc 0 (0 + δ)).indicator 1 s := by
          refine lintegral_mono fun s ↦ ?_
          by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
          · refine mul_le_mul_right ?_ _
            by_cases hs : (histMap (fun _ ↦ ()) X S (n + 1) y, s) ∈ D
            · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show s ∈ Set.Ioc 0 (0 + δ) from
                ⟨hs0, by linarith [((hmem y s).1 hs).2]⟩), Pi.one_apply, Pi.one_apply]
            · rw [Set.indicator_of_notMem hs]
              exact zero_le
          · rw [Set.indicator_of_notMem hs0, zero_mul, zero_mul]
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (R * Real.exp (-(R * 0))) := by
          rw [lintegral_exp_mul_indicator_Ioc le_rfl]
          exact setLIntegral_exp_le hR0 hR0
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal K := by
          rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
          gcongr
          exact hyK hyt'
  · rw [Set.indicator_of_notMem (show y ∉ {y | histMap (fun _ ↦ ()) X S (n + 1) y ∈ D'} from hyD)]
    refine (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s ↦ ?_)).le
    have hs' : (histMap (fun _ ↦ ()) X S (n + 1) y, s) ∉ D := fun h2 ↦ hyD ((hmem y s).1 h2).1
    simp only [Set.indicator_of_notMem hs', mul_zero, Pi.zero_apply]

omit [DiscreteMeasurableSpace V] [IsProbabilityMeasure μ] hT in
theorem lintegral_rate_le {u : V} (hu : u ∈ T.nbrs x) :
    ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)},
      ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n u) ∂μ ≤
    ENNReal.ofReal (rateBound T ℓ t x) *
      μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} := by
  have hH := measurable_histMap (Λ := fun _ : Ω ↦ ()) measurable_const hV.measurable_pos
    hV.measurable_time n
  have hset : MeasurableSet {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧
      t < jumpTime (fun k ↦ S k y) (n + 1)} :=
    (hH hB).inter (measurableSet_lt measurable_const (measurable_jumpTime hV.measurable_time _))
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_iff' hset).2 ?_)
  filter_upwards [hV.ae_pos hℓ, hV.ae_sum_le_rateBound (t := t)] with y hy hy1 hyB
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hy1 n x (by linarith [(hBx y hyB.1).2])))
  exact Finset.single_le_sum (fun w _ ↦ (hy n w).le) hu

theorem measure_two_jumps_le' {u : V} (hu : u ∈ T.nbrs x) {δ : ℝ} (hδ1 : δ ≤ 1) :
    μ {y | (histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
      t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ) ∧
        jumpTime (fun k ↦ S k y) (n + 2) ≤ t + δ} ≤
    ENNReal.ofReal δ * (ENNReal.ofReal (rateBound T ℓ t u) * (ENNReal.ofReal δ *
      (ENNReal.ofReal (rateBound T ℓ t x) *
        μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)}))) := by
  refine (measure_two_jumps_le hV hℓ hT n hB u (K := rateBound T ℓ t u) ?_).trans ?_
  · filter_upwards [hV.ae_sum_le_rateBound (t := t)] with y hy1 hy2
    exact hy1 (n + 1) u (by linarith)
  · gcongr
    refine (measure_jump_le hV hℓ hT n hB hBx hu δ).trans ?_
    gcongr
    exact lintegral_rate_le hV hℓ n hB hBx hu

/-- The probability that the process is at a neighbour `v` of its present position after a short time:
upper bound. -/
theorem measure_stay_inter_le (ht : 0 ≤ t) {v : V} (hv : v ∈ T.nbrs x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    μ ({y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} ∩
      {y | Z (t + δ) y = v}) ≤
    ENNReal.ofReal δ *
      ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)},
        ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n v) ∂μ +
    ENNReal.ofReal (errorBound T ℓ t x * δ ^ 2) *
      μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} := by
  classical
  set E := {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} with hE
  have hM := rateBound_nonneg (T := T) hℓ ht
  have h1 : (E ∩ {y | Z (t + δ) y = v} : Set Ω) ≤ᵐ[μ]
      ({y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = v ∧
        t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ} ∪
      ⋃ u ∈ T.nbrs x, {y | (histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = u ∧
        t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ) ∧
          jumpTime (fun k ↦ S k y) (n + 2) ≤ t + δ} : Set Ω) := by
    filter_upwards [hV.isJumpProcess.ae_mem_nbrs (isRate_vrjpWeight ℓ) hT (hV.ae_pos hℓ),
      hV.ae_isJumpPath] with y hy1 hy2 hy
    obtain ⟨⟨hyB, hyt⟩, hyZ⟩ := hy
    obtain ⟨hyx, hyt'⟩ := hBx y hyB
    rcases lt_or_ge (t + δ) (jumpTime (fun k ↦ S k y) (n + 1)) with h2 | h2
    · refine absurd ?_ (T.ne_of_mem_nbrs hv)
      rw [← hyx, ← hy2.eq n (t + δ) (by linarith) h2]
      exact hyZ.symm
    · rcases lt_or_ge (t + δ) (jumpTime (fun k ↦ S k y) (n + 2)) with h3 | h3
      · refine Or.inl ⟨hyB, ?_, hyt, h2⟩
        rw [← hy2.eq (n + 1) (t + δ) h2 h3]
        exact hyZ
      · refine Or.inr (Set.mem_biUnion (x := X (n + 1) y) ?_ ⟨⟨hyB, rfl, hyt, h2⟩, h3⟩)
        rw [← hyx]
        exact hy1 n
  refine (measure_mono_ae h1).trans ((measure_union_le _ _).trans (add_le_add
    (measure_jump_le hV hℓ hT n hB hBx hv δ) ((measure_biUnion_finset_le _ _).trans ?_)))
  have h2 : ∀ u, ENNReal.ofReal δ * (ENNReal.ofReal (rateBound T ℓ t u) * (ENNReal.ofReal δ *
      (ENNReal.ofReal (rateBound T ℓ t x) * μ E))) =
        ENNReal.ofReal (rateBound T ℓ t x * δ ^ 2 * rateBound T ℓ t u) * μ E := fun u ↦ by
    rw [ENNReal.ofReal_mul (mul_nonneg (hM x) (sq_nonneg δ)), ENNReal.ofReal_mul (hM x), sq,
      ENNReal.ofReal_mul hδ]
    ring
  refine (Finset.sum_le_sum fun u hu ↦
    (measure_two_jumps_le' hV hℓ hT n hB hBx hu hδ1).trans_eq (h2 u)).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦
    mul_nonneg (mul_nonneg (hM x) (sq_nonneg δ)) (hM u), ← Finset.mul_sum]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [errorBound]
  have h3 := mul_nonneg (mul_nonneg (hM x) (hM x)) (sq_nonneg δ)
  nlinarith

/-- The probability that the process is at a neighbour `v` of its present position after a short time:
lower bound. -/
theorem le_measure_stay_inter (ht : 0 ≤ t) {v : V} (hv : v ∈ T.nbrs x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    ENNReal.ofReal δ *
      ∫⁻ y in {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)},
        ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n v) ∂μ ≤
    μ ({y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} ∩
      {y | Z (t + δ) y = v}) +
    ENNReal.ofReal (errorBound T ℓ t x * δ ^ 2) *
      μ {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} := by
  classical
  set E := {y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} with hE
  have hM := rateBound_nonneg (T := T) hℓ ht
  have h1 : ({y | histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = v ∧
      t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ} : Set Ω) ≤ᵐ[μ]
      ((E ∩ {y | Z (t + δ) y = v}) ∪ {y | (histMap (fun _ ↦ ()) X S n y ∈ B ∧ X (n + 1) y = v ∧
        t < jumpTime (fun k ↦ S k y) (n + 1) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t + δ) ∧
          jumpTime (fun k ↦ S k y) (n + 2) ≤ t + δ} : Set Ω) := by
    filter_upwards [hV.ae_isJumpPath] with y hy2 hy
    obtain ⟨hyB, hyv, hyt, hyt'⟩ := hy
    rcases lt_or_ge (t + δ) (jumpTime (fun k ↦ S k y) (n + 2)) with h3 | h3
    · exact Or.inl ⟨⟨hyB, hyt⟩, (hy2.eq (n + 1) (t + δ) hyt' h3).trans hyv⟩
    · exact Or.inr ⟨⟨hyB, hyv, hyt, hyt'⟩, h3⟩
  have h2 := le_measure_jump hV hℓ hT n hB hBx hv hδ (K := rateBound T ℓ t x) (by
    filter_upwards [hV.ae_sum_le_rateBound (t := t)] with y hy1 hyB
    exact hy1 n x (by linarith [(hBx y hyB).2]))
  have h3 := (measure_mono_ae h1).trans (measure_union_le _ _)
  have h4 := measure_two_jumps_le' hV hℓ hT n hB hBx hv hδ1
  have h5 := lintegral_rate_le hV hℓ n hB hBx hv
  rw [← hE] at h2 h4 h5
  have h6 : ENNReal.ofReal δ ≤ ENNReal.ofReal (δ * Real.exp (-(rateBound T ℓ t x * δ))) +
      ENNReal.ofReal (rateBound T ℓ t x * δ ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (hM x) (sq_nonneg δ))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 := Real.add_one_le_exp (-(rateBound T ℓ t x * δ))
    have h8 := mul_le_mul_of_nonneg_left h7 hδ
    nlinarith
  set W := ∫⁻ y in E, ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n v) ∂μ with hW
  have h9 : rateBound T ℓ t v ≤ ∑ u ∈ T.nbrs x, rateBound T ℓ t u :=
    Finset.single_le_sum (f := fun u ↦ rateBound T ℓ t u) (fun u _ ↦ hM u) hv
  calc ENNReal.ofReal δ * W
      ≤ ENNReal.ofReal (δ * Real.exp (-(rateBound T ℓ t x * δ))) * W +
        ENNReal.ofReal (rateBound T ℓ t x * δ ^ 2) * W := by
        rw [← add_mul]
        gcongr
    _ ≤ (μ (E ∩ {y | Z (t + δ) y = v}) + ENNReal.ofReal δ * (ENNReal.ofReal (rateBound T ℓ t v) *
          (ENNReal.ofReal δ * (ENNReal.ofReal (rateBound T ℓ t x) * μ E)))) +
        ENNReal.ofReal (rateBound T ℓ t x * δ ^ 2) * (ENNReal.ofReal (rateBound T ℓ t x) * μ E) := by
        gcongr
        exact h2.trans (h3.trans (by gcongr))
    _ = μ (E ∩ {y | Z (t + δ) y = v}) + ENNReal.ofReal (rateBound T ℓ t x * δ ^ 2 *
          (rateBound T ℓ t x + rateBound T ℓ t v)) * μ E := by
        rw [ENNReal.ofReal_mul (mul_nonneg (hM x) (sq_nonneg δ)), ENNReal.ofReal_mul (hM x), sq,
          ENNReal.ofReal_mul hδ, ENNReal.ofReal_add (hM x) (hM v)]
        ring
    _ ≤ μ (E ∩ {y | Z (t + δ) y = v}) + ENNReal.ofReal (errorBound T ℓ t x * δ ^ 2) * μ E := by
        refine add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        rw [errorBound]
        have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg (hM x) (sq_nonneg δ))
        nlinarith

end Estimates

/-! ### The transition law -/

/-- Decomposition of an integral along an almost sure partition. -/
theorem lintegral_eq_tsum_of_ae_existsUnique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Set Ω} (hF : ∀ n, MeasurableSet (F n)) (h : ∀ᵐ y ∂μ, ∃! n, y ∈ F n) {g : Ω → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ y, g y ∂μ = ∑' n, ∫⁻ y in F n, g y ∂μ := by
  have h1 : ∀ n, ∫⁻ y in F n, g y ∂μ = ∫⁻ y, (F n).indicator g y ∂μ := fun n ↦
    (lintegral_indicator (hF n) g).symm
  simp only [h1]
  rw [← lintegral_tsum fun n ↦ (hg.indicator (hF n)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y ⟨n, hn, hn'⟩
  rw [tsum_eq_single n fun m hm ↦ Set.indicator_of_notMem (fun h ↦ hm (hn' m h)) _,
    Set.indicator_of_mem hn]

/-- An inequality between two random variables which are measurable with respect to `m`, on an event
`K ∈ m`. -/
theorem ae_le_on_of_forall_setIntegral_le {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) (hfi : Integrable f μ) (hgi : Integrable g μ) {K : Set Ω}
    (hK : MeasurableSet[m] K)
    (h : ∀ A, MeasurableSet[m] A → A ⊆ K → ∫ y in A, f y ∂μ ≤ ∫ y in A, g y ∂μ) :
    ∀ᵐ y ∂μ, y ∈ K → f y ≤ g y := by
  have hf' := hf.indicator hK
  have hg' := hg.indicator hK
  have h1 : K.indicator f ≤ᵐ[μ] K.indicator g := by
    refine ae_le_of_ae_le_trim (hm := hm) ?_
    refine ae_le_of_forall_setIntegral_le ((hfi.indicator (hm K hK)).trim hm hf')
      ((hgi.indicator (hm K hK)).trim hm hg') fun A hA _ ↦ ?_
    rw [← setIntegral_trim hm hf' hA, ← setIntegral_trim hm hg' hA,
      setIntegral_indicator (hm K hK), setIntegral_indicator (hm K hK)]
    exact h _ (hA.inter hK) Set.inter_subset_right
  filter_upwards [h1] with y hy hyK
  rwa [Set.indicator_of_mem hyK, Set.indicator_of_mem hyK] at hy

section Transition

variable [IsProbabilityMeasure μ] (hV : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v)
  (hT : ∀ v, (T.nbrs v).Nonempty) (hZ : ∀ s, Measurable (Z s))
  (hne : ∀ᵐ y ∂μ, Tendsto (fun n ↦ jumpTime (fun k ↦ S k y) n) atTop atTop)

include hV hℓ hT hZ hne

/-- The transition law in the integrated form. -/
theorem IsVRJP.measure_transition_bounds {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {x v : V}
    (hv : v ∈ T.nbrs x) {L : Ω → ℝ} (hLm : Measurable L)
    (hL : ∀ᵐ y ∂μ, L y = occupation ℓ (fun s ↦ Z s y) v t) {A : Set Ω}
    (hA : MeasurableSet[pastOf Z t] A) (hAx : ∀ y ∈ A, Z t y = x) :
    μ (A ∩ {y | Z (t + δ) y = v}) ≤ ENNReal.ofReal δ * ∫⁻ y in A, ENNReal.ofReal (L y) ∂μ +
        ENNReal.ofReal (errorBound T ℓ t x * δ ^ 2) * μ A ∧
      ENNReal.ofReal δ * ∫⁻ y in A, ENNReal.ofReal (L y) ∂μ ≤ μ (A ∩ {y | Z (t + δ) y = v}) +
        ENNReal.ofReal (errorBound T ℓ t x * δ ^ 2) * μ A := by
  classical
  have hG : MeasurableSet {y | Z (t + δ) y = v} := hZ _ (measurableSet_singleton v)
  have hτ : ∀ n, Measurable fun y ↦ jumpTime (fun k ↦ S k y) n := measurable_jumpTime hV.measurable_time
  -- the number of jumps up to time `t`
  set F : ℕ → Set Ω := fun n ↦
    {y | jumpTime (fun k ↦ S k y) n ≤ t ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n ↦
    (measurableSet_le (hτ n) measurable_const).inter (measurableSet_lt measurable_const (hτ (n + 1)))
  have hF1 : ∀ᵐ y ∂μ, ∃! n, y ∈ F n := by
    filter_upwards [hV.ae_isJumpPath, hne] with y hy hy'
    obtain ⟨n, hn⟩ := (hy'.eventually_gt_atTop t).exists
    obtain ⟨k, _, hk⟩ := hy.exists_jump ht hn
    exact ⟨k, hk, fun m hm ↦ eq_of_jumpTime hy.pos hm.1 hm.2 hk.1 hk.2⟩
  -- the event `A` in terms of the history up to the last jump
  choose B hB hAB using fun n ↦ hV.exists_hist_eq n hA
  set B' : ℕ → Set (Unit × (ℕ → V) × (ℕ → ℝ)) := fun n ↦
    B n ∩ ({p | p.2.1 n = x} ∩ {p | jumpTime p.2.2 n ≤ t}) with hB'
  have hxm : ∀ k, Measurable fun p : Unit × (ℕ → V) × (ℕ → ℝ) ↦ p.2.1 k := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hB'm : ∀ n, MeasurableSet (B' n) := fun n ↦ (hB n).inter
    ((hxm n (measurableSet_singleton x)).inter
      (measurableSet_le (measurable_jumpTime_hist n) measurable_const))
  have hXn : ∀ n y, (histMap (fun _ ↦ ()) X S n y).2.1 n = X n y := fun n y ↦ by
    simp only [histMap, min_self]
  have hB'x : ∀ n y, histMap (fun _ ↦ ()) X S n y ∈ B' n →
      X n y = x ∧ jumpTime (fun k ↦ S k y) n ≤ t := fun n y hy ↦ by
    obtain ⟨_, h1, h2⟩ := hy
    rw [Set.mem_ofPred_eq, hXn] at h1
    rw [Set.mem_ofPred_eq, jumpTime_histMap] at h2
    exact ⟨h1, h2⟩
  set E : ℕ → Set Ω := fun n ↦
    {y | histMap (fun _ ↦ ()) X S n y ∈ B' n ∧ t < jumpTime (fun k ↦ S k y) (n + 1)} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦
    ((measurable_histMap (Λ := fun _ : Ω ↦ ()) measurable_const hV.measurable_pos
      hV.measurable_time n) (hB'm n)).inter (measurableSet_lt measurable_const (hτ (n + 1)))
  have hEF : ∀ n, (F n ∩ A : Set Ω) =ᵐ[μ] E n := fun n ↦ by
    filter_upwards [hAB n, hV.ae_isJumpPath] with y hy hy'
    refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨(hy h1 h2).1 h3, ?_, ?_⟩, h2⟩
      · rw [Set.mem_ofPred_eq, hXn, ← hy'.eq n t h1 h2]
        exact hAx y h3
      · rw [Set.mem_ofPred_eq, jumpTime_histMap]
        exact h1
    · obtain ⟨h1, h2⟩ := h
      have h3 := (hB'x n y h1).2
      exact ⟨⟨h3, h2⟩, (hy h3 h2).2 h1.1⟩
  have key : ∀ {g : Ω → ℝ≥0∞}, Measurable g → ∫⁻ y in A, g y ∂μ = ∑' n, ∫⁻ y in E n, g y ∂μ := by
    intro g hg
    rw [lintegral_eq_tsum_of_ae_existsUnique hFm (ae_restrict_of_ae hF1) hg]
    refine tsum_congr fun n ↦ ?_
    rw [Measure.restrict_restrict (hFm n)]
    exact setLIntegral_congr (hEF n)
  have h1 : μ A = ∑' n, μ (E n) := by
    have h := key (g := fun _ ↦ 1) measurable_const
    simpa only [setLIntegral_one] using h
  have h2 : μ (A ∩ {y | Z (t + δ) y = v}) = ∑' n, μ (E n ∩ {y | Z (t + δ) y = v}) := by
    have h := key (measurable_one.indicator hG)
    simp only [lintegral_indicator_one hG, Measure.restrict_apply hG] at h
    simpa only [Set.inter_comm] using h
  have h3 : ∫⁻ y in A, ENNReal.ofReal (L y) ∂μ =
      ∑' n, ∫⁻ y in E n, ENNReal.ofReal (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n v) ∂μ := by
    rw [key hLm.ennreal_ofReal]
    refine tsum_congr fun n ↦ lintegral_congr_ae ((ae_restrict_iff' (hEm n)).2 ?_)
    filter_upwards [hL, hV.ae_isJumpPath] with y hy1 hy2 hyE
    obtain ⟨h4, h5⟩ := hB'x n y hyE.1
    rw [hy1, hy2.occupation_of_ne n h5 hyE.2.le (by rw [h4]; exact T.ne_of_mem_nbrs hv)]
  rw [h1, h2, h3, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add,
    ← ENNReal.tsum_add]
  exact ⟨ENNReal.tsum_le_tsum fun n ↦
      measure_stay_inter_le hV hℓ hT n (hB'm n) (hB'x n) ht hv hδ hδ1,
    ENNReal.tsum_le_tsum fun n ↦ le_measure_stay_inter hV hℓ hT n (hB'm n) (hB'x n) ht hv hδ hδ1⟩

/-- **The transition law of the vertex-reinforced jump process**: almost surely on the event `Z_t ∼ v`,
the difference between `P(Z_{t+h} = v ∣ ℋ_t)` and `L(v, t) h` is at most `C h^2` for `0 ≤ h ≤ 1`, where the
constant `C` depends only on `t` and on the position `Z_t`. -/
theorem IsVRJP.abs_condProb_sub_le {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (v : V) :
    ∀ᵐ y ∂μ, v ∈ T.nbrs (Z t y) →
      |(μ⟦{y | Z (t + δ) y = v} | pastOf Z t⟧) y - occupation ℓ (fun s ↦ Z s y) v t * δ| ≤
        errorBound T ℓ t (Z t y) * δ ^ 2 := by
  classical
  have := T.countable
  obtain ⟨L, hLm, hL⟩ := hV.exists_measurable_occupation hne v ht
  have hm := pastOf_le hZ t
  have hG : MeasurableSet {y | Z (t + δ) y = v} := hZ _ (measurableSet_singleton v)
  -- `0 ≤ L(v, t) ≤ ℓ_v + t`
  have hLb : ∀ᵐ y ∂μ, 0 ≤ L y ∧ L y ≤ ℓ v + t := by
    filter_upwards [hL] with y hy
    have h1 : (0 : ℝ) ≤ ∫ s in (0 : ℝ)..t, if Z s y = v then 1 else 0 :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ by split_ifs <;> norm_num
    have h2 : ‖∫ s in (0 : ℝ)..t, if Z s y = v then (1 : ℝ) else 0‖ ≤ 1 * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by split_ifs <;> norm_num
    rw [one_mul, sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at h2
    rw [hy, occupation]
    exact ⟨by linarith [hℓ v], by linarith [le_abs_self (∫ s in (0 : ℝ)..t,
      if Z s y = v then (1 : ℝ) else 0)]⟩
  have hLi : Integrable L μ := by
    refine Integrable.of_bound (hLm.mono hm le_rfl).aestronglyMeasurable (ℓ v + t) ?_
    filter_upwards [hLb] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  suffices key : ∀ x, v ∈ T.nbrs x → ∀ᵐ y ∂μ, Z t y = x →
      |(μ⟦{y | Z (t + δ) y = v} | pastOf Z t⟧) y - L y * δ| ≤ errorBound T ℓ t x * δ ^ 2 by
    have h1 : ∀ᵐ y ∂μ, ∀ x, v ∈ T.nbrs x → Z t y = x →
        |(μ⟦{y | Z (t + δ) y = v} | pastOf Z t⟧) y - L y * δ| ≤ errorBound T ℓ t x * δ ^ 2 := by
      refine ae_all_iff.2 fun x ↦ ?_
      by_cases hx : v ∈ T.nbrs x
      · filter_upwards [key x hx] with y hy _
        exact hy
      · exact Eventually.of_forall fun y h ↦ absurd h hx
    filter_upwards [h1, hL] with y hy1 hy2 hy3
    rw [← hy2]
    exact hy1 _ hy3 rfl
  intro x hx
  set C := errorBound T ℓ t x * δ ^ 2 with hC
  have hC0 : 0 ≤ C := by
    have hM := rateBound_nonneg (T := T) hℓ ht
    exact mul_nonneg (mul_nonneg (hM x) (add_nonneg (hM x) (Finset.sum_nonneg fun u _ ↦ hM u)))
      (sq_nonneg δ)
  have hK : MeasurableSet[pastOf Z t] {y | Z t y = x} :=
    measurable_pastOf Z ⟨ht, le_rfl⟩ (measurableSet_singleton x)
  have hp := stronglyMeasurable_condExp (μ := μ) (m := pastOf Z t)
    (f := {y | Z (t + δ) y = v}.indicator fun _ ↦ (1 : ℝ))
  have hpi : Integrable (μ⟦{y | Z (t + δ) y = v} | pastOf Z t⟧) μ := integrable_condExp
  have hLδ : StronglyMeasurable[pastOf Z t] fun y ↦ L y * δ := (hLm.mul_const δ).stronglyMeasurable
  have hCc : StronglyMeasurable[pastOf Z t] fun _ : Ω ↦ C := stronglyMeasurable_const
  -- the integrals over the events in `ℋ_t`
  have hint : ∀ A, MeasurableSet[pastOf Z t] A → A ⊆ {y | Z t y = x} →
      ∫ y in A, (μ⟦{y | Z (t + δ) y = v} | pastOf Z t⟧) y ∂μ ≤ ∫ y in A, (L y * δ + C) ∂μ ∧
        ∫ y in A, L y * δ ∂μ ≤
          ∫ y in A, ((μ⟦{y | Z (t + δ) y = v} | pastOf Z t⟧) y + C) ∂μ := by
    intro A hA hAx
    obtain ⟨h1, h2⟩ := hV.measure_transition_bounds hℓ hT hZ hne ht hδ hδ1 hx (hLm.mono hm le_rfl) hL hA
      fun y hy ↦ hAx hy
    have h3 : ∫ y in A, (μ⟦{y | Z (t + δ) y = v} | pastOf Z t⟧) y ∂μ =
        (μ (A ∩ {y | Z (t + δ) y = v})).toReal := by
      rw [setIntegral_condExp hm ((integrable_const _).indicator hG) hA, setIntegral_indicator hG,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have h4 : ∫ y in A, L y ∂μ = (∫⁻ y in A, ENNReal.ofReal (L y) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hLb.mono fun y hy ↦ hy.1))
        (hLm.mono hm le_rfl).aestronglyMeasurable
    have h5 : ∫⁻ y in A, ENNReal.ofReal (L y) ∂μ ≠ ∞ := by
      refine ne_of_lt ((setLIntegral_le_lintegral _ _).trans_lt ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal hLi (hLb.mono fun y hy ↦ hy.1)]
      exact ENNReal.ofReal_lt_top
    have h6 : ∫ y in A, L y * δ ∂μ = (∫⁻ y in A, ENNReal.ofReal (L y) ∂μ).toReal * δ := by
      rw [integral_mul_const, h4]
    have h7 : ∫ _ in A, C ∂μ = C * (μ A).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [integral_add (hLi.mul_const δ).integrableOn (integrable_const C).integrableOn,
      integral_add hpi.integrableOn (integrable_const C).integrableOn, h3, h6, h7]
    constructor
    · have h8 := ENNReal.toReal_mono (by finiteness) h1
      rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hC0, mul_comm δ] at h8
    · have h8 := ENNReal.toReal_mono (by finiteness) h2
      rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hC0, mul_comm δ] at h8
  have h1 := ae_le_on_of_forall_setIntegral_le hm hp (hLδ.add hCc) hpi
    ((hLi.mul_const δ).add (integrable_const C)) hK fun A hA hAx ↦ (hint A hA hAx).1
  have h2 := ae_le_on_of_forall_setIntegral_le hm hLδ (hp.add hCc) (hLi.mul_const δ)
    (hpi.add (integrable_const C)) hK fun A hA hAx ↦ (hint A hA hAx).2
  filter_upwards [h1, h2] with y hy1 hy2 hy
  have h3 := hy1 hy
  have h4 := hy2 hy
  rw [Pi.add_apply] at h3 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The transition law of the vertex-reinforced jump process** in the form of the manuscript:
`P(Z_{t+h} = v ∣ ℋ_t) = L(v, t) h + o(h)` almost surely on the event `Z_t ∼ v`, along any sequence of positive
numbers `h` with the limit `0`. -/
theorem IsVRJP.tendsto_condProb_div {t : ℝ} (ht : 0 ≤ t) (v : V) {h : ℕ → ℝ} (hh : ∀ k, 0 < h k)
    (hh0 : Tendsto h atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, v ∈ T.nbrs (Z t y) →
      Tendsto (fun k ↦ (μ⟦{y | Z (t + h k) y = v} | pastOf Z t⟧) y / h k) atTop
        (𝓝 (occupation ℓ (fun s ↦ Z s y) v t)) := by
  have h1 : ∀ᵐ y ∂μ, ∀ k, h k ≤ 1 → v ∈ T.nbrs (Z t y) →
      |(μ⟦{y | Z (t + h k) y = v} | pastOf Z t⟧) y - occupation ℓ (fun s ↦ Z s y) v t * h k| ≤
        errorBound T ℓ t (Z t y) * h k ^ 2 := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : h k ≤ 1
    · filter_upwards [hV.abs_condProb_sub_le hℓ hT hZ hne ht (hh k).le hk v] with y hy _
      exact hy
    · exact Eventually.of_forall fun y h ↦ absurd h hk
  filter_upwards [h1] with y hy hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun k ↦ errorBound T ℓ t (Z t y) * h k) atTop (𝓝 0) := by
    simpa using hh0.const_mul (errorBound T ℓ t (Z t y))
  refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_ h2
  filter_upwards [hh0.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with k hk
  have h3 := hy k hk hv
  have h4 := hh k
  rw [Real.norm_eq_abs, div_sub' h4.ne', abs_div, abs_of_pos h4, div_le_iff₀ h4, mul_comm (h k)]
  exact h3.trans_eq (by ring)

end Transition

end RWRETrees
