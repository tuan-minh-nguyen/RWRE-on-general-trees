module

public import RWRETrees.Reinforced.VertexReinforced

/-! # The vertex-reinforced jump process is non-explosive

* `visitSet X S v t`: the event `{T_v ≤ t}` that the process visits `v` up to time `t` and before the
  explosion time.
* `beforeVisitSet T X S v s`: the event `{s < T_v ∧ ζ, Z_s = v⁻¹}`, where `ζ` is the explosion time.
* `IsVRJP.measure_visitSet_eq`, `IsVRJP.measure_visitSet_le`:
  `P(T_v ≤ t) = ℓ_v ∫_0^t P(s < T_v ∧ ζ, Z_s = v⁻¹) ds ≤ ℓ_v ∫_0^t P(T_{v⁻¹} ≤ s) ds`.
* `IsVRJP.measure_visitSet_le_prod`: the bound `P(T_v ≤ t) ≤ (t^n / n!) ∏_{σ ≤ v} ℓ_σ` for `|v| = n`.
* `IsVRJP.nonexplosive`: Lemma 7.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology Nat

namespace RWRETrees

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] {Ω : Type*} [MeasurableSpace Ω]
  {T : RootedTree V} {ℓ : V → ℝ} {μ : Measure Ω} {Z : ℝ → Ω → V} {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
/-- The event `{T_v ≤ t}`: the process visits `v` up to time `t` and before the explosion time. -/
def visitSet (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) (v : V) (t : ℝ) : Set Ω :=
  {y | ∃ n, X n y = v ∧ jumpTime (fun k ↦ S k y) n ≤ t}

theorem measurable_jumpTime (hS : ∀ n, Measurable (S n)) (n : ℕ) :
    Measurable fun y ↦ jumpTime (fun k ↦ S k y) n :=
  Finset.measurable_fun_sum _ fun k _ ↦ hS k

/-- For an exponentially distributed random variable `S` with parameter `R`,
`E[min(S, c)] = ∫_0^c e^{-R s} ds`. -/
theorem lintegral_exp_mul_min {R : ℝ} (hR : 0 < R) (c : ℝ) :
    ∫⁻ s, (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (R * Real.exp (-(R * s)))) s *
      ENNReal.ofReal (min s c) = ∫⁻ s in Set.Ioc 0 c, ENNReal.ofReal (Real.exp (-(R * s))) := by
  have h1 : ∀ s : ℝ, ENNReal.ofReal (min s c) =
      ∫⁻ r, (Set.Ioc 0 c).indicator (fun r ↦ (Set.Ioi r).indicator 1 s) r := by
    intro s
    have h2 : ∀ r, (Set.Ioc 0 c).indicator (fun r ↦ (Set.Ioi r).indicator (1 : ℝ → ℝ≥0∞) s) r =
        (Set.Ioc 0 c ∩ Set.Iio s).indicator 1 r := fun r ↦ by
      rw [← Set.indicator_indicator]
      rfl
    simp only [h2]
    rw [lintegral_indicator_one (measurableSet_Ioc.inter measurableSet_Iio)]
    have h3 : (Set.Ioc 0 c ∩ Set.Iio s : Set ℝ) =ᵐ[volume] Set.Ioc 0 (min s c) := by
      have h4 : (Set.Iio s : Set ℝ) =ᵐ[volume] Set.Iic s := Iio_ae_eq_Iic
      refine (Filter.EventuallyEq.rfl.inter h4).trans (Eventually.of_forall fun r ↦ propext ?_)
      change (0 < r ∧ r ≤ c) ∧ r ≤ s ↔ 0 < r ∧ r ≤ min s c
      rw [le_min_iff]
      tauto
    rw [measure_congr h3, Real.volume_Ioc, sub_zero]
  have hm : Measurable fun p : ℝ × ℝ ↦
      (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (R * Real.exp (-(R * s)))) p.1 *
        (Set.Ioc 0 c).indicator (fun r ↦ (Set.Ioi r).indicator (1 : ℝ → ℝ≥0∞) p.1) p.2 := by
    refine Measurable.mul ?_ ?_
    · have h2 : Measurable fun s : ℝ ↦
          (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (R * Real.exp (-(R * s)))) s :=
        Measurable.indicator (by fun_prop) measurableSet_Ioi
      exact h2.comp measurable_fst
    · have h2 : (fun p : ℝ × ℝ ↦ (Set.Ioc 0 c).indicator
          (fun r ↦ (Set.Ioi r).indicator (1 : ℝ → ℝ≥0∞) p.1) p.2) =
            {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 c ∧ p.2 < p.1}.indicator 1 := by
        funext p
        by_cases h3 : p.2 ∈ Set.Ioc 0 c
        · by_cases h4 : p.2 < p.1
          · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (show p.1 ∈ Set.Ioi p.2 from h4),
              Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 c ∧ p.2 < p.1} from ⟨h3, h4⟩)]
            rfl
          · rw [Set.indicator_of_mem h3, Set.indicator_of_notMem (show p.1 ∉ Set.Ioi p.2 from h4),
              Set.indicator_of_notMem fun h' ↦ h4 h'.2]
        · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h' ↦ h3 h'.1]
      rw [h2]
      exact measurable_one.indicator ((measurable_snd measurableSet_Ioc).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hm1 : ∀ s, Measurable fun r ↦
      (Set.Ioc 0 c).indicator (fun r ↦ (Set.Ioi r).indicator (1 : ℝ → ℝ≥0∞) s) r := by
    intro s
    have h2 : (fun r ↦ (Set.Ioc 0 c).indicator (fun r ↦ (Set.Ioi r).indicator (1 : ℝ → ℝ≥0∞) s) r) =
        (Set.Ioc 0 c ∩ Set.Iio s).indicator 1 := by
      funext r
      rw [← Set.indicator_indicator]
      rfl
    rw [h2]
    exact measurable_one.indicator (measurableSet_Ioc.inter measurableSet_Iio)
  simp only [h1]
  simp_rw [← lintegral_const_mul _ (hm1 _)]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ Set.Ioc 0 c
  · have h2 := lintegral_exp_tail hR.le hR hr.1.le
    rw [div_self hR.ne', one_mul] at h2
    rw [Set.indicator_of_mem hr, ← h2]
    refine lintegral_congr fun s ↦ ?_
    simp only [Set.indicator_of_mem hr]
    by_cases hs : s ∈ Set.Ioi r
    · by_cases hs0 : s ∈ Set.Ioi 0
      · rw [Set.indicator_of_mem hs, Pi.one_apply, mul_one, Set.indicator_of_mem hs0,
          Set.indicator_of_mem (show s ∈ Set.Ioi 0 ∩ Set.Ioi r from ⟨hs0, hs⟩)]
      · rw [Set.indicator_of_notMem hs0, zero_mul,
          Set.indicator_of_notMem (show s ∉ Set.Ioi 0 ∩ Set.Ioi r from fun h ↦ hs0 h.1)]
    · rw [Set.indicator_of_notMem hs, mul_zero,
        Set.indicator_of_notMem (show s ∉ Set.Ioi 0 ∩ Set.Ioi r from fun h ↦ hs h.2)]
  · simp only [Set.indicator_of_notMem hr, mul_zero, lintegral_zero]

/-! ### The first visit to a vertex -/

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
theorem jumpTime_histMap (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) (n : ℕ) (y : Ω) :
    jumpTime (histMap (fun _ ↦ ()) X S n y).2.2 n = jumpTime (fun k ↦ S k y) n :=
  Finset.sum_congr rfl fun _ hk ↦ if_pos (Finset.mem_range.1 hk)

/-- The probability that the process visits `v ≠ ρ` for the first time at the `(n + 1)`-th jump and up to
time `t`. Before this jump the process is at `v⁻¹`, and the rate of the jump to `v` is `ℓ_v`. -/
theorem IsVRJP.measure_first_visit [IsProbabilityMeasure μ] (h : IsVRJP T ℓ μ Z X S)
    (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) {v : V} (hv : v ≠ T.root) (t : ℝ) (n : ℕ) :
    μ {y | X (n + 1) y = v ∧ (∀ k ≤ n, X k y ≠ v) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t} =
      ENNReal.ofReal (ℓ v) * ∫⁻ y, {y | X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v}.indicator
        (fun y ↦ ENNReal.ofReal (min (S n y) (t - jumpTime (fun k ↦ S k y) n))) y ∂μ := by
  classical
  have hJ := h.isJumpProcess
  have hq := isRate_vrjpWeight (V := V) ℓ
  have hpos := h.ae_pos hℓ
  have hcoord : ∀ k, Measurable fun h : Unit × (ℕ → V) × (ℕ → ℝ) ↦ h.2.1 k := fun k ↦
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have htime : Measurable fun h : Unit × (ℕ → V) × (ℕ → ℝ) ↦ jumpTime h.2.2 n :=
    Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  -- condition on the history up to the `n`-th jump
  set B : Set ((Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ) :=
    {p | (∀ k ≤ n, p.1.2.1 k ≠ v) ∧ jumpTime p.1.2.2 n + p.2 ≤ t} with hBdef
  have hB : MeasurableSet B := by
    have h1 : B = (⋂ k ∈ Finset.Iic n, (fun p : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ ↦ p.1.2.1 k) ⁻¹' {v}ᶜ) ∩
        {p | jumpTime p.1.2.2 n + p.2 ≤ t} := by
      ext p
      simp [hBdef]
    rw [h1]
    refine (Finset.measurableSet_biInter _ fun k _ ↦ ?_).inter
      (measurableSet_le ((htime.comp measurable_fst).add measurable_snd) measurable_const)
    exact ((hcoord k).comp measurable_fst) (measurableSet_singleton v).compl
  have hstep := hJ.lintegral_step hq hT hpos n v (Φ := fun h s ↦ B.indicator 1 (h, s))
    (measurable_one.indicator hB)
  have hmem : ∀ y s, (histMap (fun _ ↦ ()) X S n y, s) ∈ B ↔
      (∀ k ≤ n, X k y ≠ v) ∧ jumpTime (fun k ↦ S k y) n + s ≤ t := fun y s ↦ by
    change (∀ k ≤ n, X (min k n) y ≠ v) ∧ jumpTime (histMap (fun _ ↦ ()) X S n y).2.2 n + s ≤ t ↔ _
    rw [jumpTime_histMap]
    refine and_congr (forall₂_congr fun k hk ↦ ?_) Iff.rfl
    rw [min_eq_left hk]
  have hhist := measurable_histMap hJ.measurable_param h.measurable_pos h.measurable_time n
  have hE : MeasurableSet {y | X (n + 1) y = v} :=
    h.measurable_pos (n + 1) (measurableSet_singleton v)
  have hBn : MeasurableSet {y | (histMap (fun _ ↦ ()) X S n y, S n y) ∈ B} :=
    (hhist.prodMk (h.measurable_time n)) hB
  have hLHS : μ {y | X (n + 1) y = v ∧ (∀ k ≤ n, X k y ≠ v) ∧ jumpTime (fun k ↦ S k y) (n + 1) ≤ t} =
      ∫⁻ y in {y | X (n + 1) y = v}, B.indicator 1 (histMap (fun _ ↦ ()) X S n y, S n y) ∂μ := by
    have h1 : ∀ y, B.indicator (1 : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ → ℝ≥0∞)
        (histMap (fun _ ↦ ()) X S n y, S n y) =
          {y | (histMap (fun _ ↦ ()) X S n y, S n y) ∈ B}.indicator 1 y := fun y ↦ rfl
    simp only [h1]
    rw [lintegral_indicator_one hBn, Measure.restrict_apply hBn]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hmem, jumpTime_succ]
    tauto
  -- the holding time given the history
  set A : Set (Unit × (ℕ → V) × (ℕ → ℝ)) := {h | h.2.1 n = T.parent v ∧ ∀ k ≤ n, h.2.1 k ≠ v} with hAdef
  have hA : MeasurableSet A := by
    have h1 : A = (fun h ↦ h.2.1 n) ⁻¹' {T.parent v} ∩
        ⋂ k ∈ Finset.Iic n, (fun h : Unit × (ℕ → V) × (ℕ → ℝ) ↦ h.2.1 k) ⁻¹' {v}ᶜ := by
      ext p
      simp [hAdef]
    rw [h1]
    exact ((hcoord n) (measurableSet_singleton _)).inter
      (Finset.measurableSet_biInter _ fun k _ ↦ (hcoord k) (measurableSet_singleton v).compl)
  have hstep' := hJ.lintegral_step_time hq hT hpos n (Φ := fun h s ↦
    A.indicator (fun h ↦ ENNReal.ofReal (min s (t - jumpTime h.2.2 n))) h) (by
        have h1 : (Function.uncurry fun (h : Unit × (ℕ → V) × (ℕ → ℝ)) (s : ℝ) ↦
            A.indicator (fun h ↦ ENNReal.ofReal (min s (t - jumpTime h.2.2 n))) h) =
            (Prod.fst ⁻¹' A).indicator fun p : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ ↦
              ENNReal.ofReal (min p.2 (t - jumpTime p.1.2.2 n)) := by
          funext p
          rfl
        rw [h1]
        exact Measurable.indicator (measurable_snd.min
          (measurable_const.sub (htime.comp measurable_fst))).ennreal_ofReal (measurable_fst hA))
  have hmem' : ∀ y, histMap (fun _ ↦ ()) X S n y ∈ A ↔ X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v :=
    fun y ↦ by
      change X (min n n) y = T.parent v ∧ (∀ k ≤ n, X (min k n) y ≠ v) ↔ _
      rw [min_self]
      refine and_congr Iff.rfl (forall₂_congr fun k hk ↦ ?_)
      rw [min_eq_left hk]
  have hRHS : ∫⁻ y, {y | X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v}.indicator (fun y ↦ ENNReal.ofReal
      (min (S n y) (t - jumpTime (fun k ↦ S k y) n))) y ∂μ =
        ∫⁻ y, A.indicator (fun h ↦ ENNReal.ofReal (min (S n y) (t - jumpTime h.2.2 n)))
          (histMap (fun _ ↦ ()) X S n y) ∂μ := by
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v
    · rw [Set.indicator_of_mem ((hmem' y).2 hy), jumpTime_histMap,
        Set.indicator_of_mem (s := {y | X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v}) hy]
    · rw [Set.indicator_of_notMem fun h' ↦ hy ((hmem' y).1 h'),
        Set.indicator_of_notMem (s := {y | X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v}) hy]
  rw [hLHS, hstep, hRHS, hstep', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- compare the integrands
  refine lintegral_congr_ae ?_
  filter_upwards [hpos, h.start, hJ.ae_mem_nbrs hq hT hpos] with y hy hy0 hnn
  set R := ∑ w ∈ T.nbrs (X n y), vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w with hR
  have hRpos : 0 < R := Finset.sum_pos (fun w _ ↦ hy n w) (hT _)
  by_cases hyp : X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v
  · have h1 : ∀ s, A.indicator (fun h ↦ ENNReal.ofReal (min s (t - jumpTime h.2.2 n)))
        (histMap (fun _ ↦ ()) X S n y) =
          ENNReal.ofReal (min s (t - jumpTime (fun k ↦ S k y) n)) := fun s ↦ by
      rw [Set.indicator_of_mem ((hmem' y).2 hyp), jumpTime_histMap]
    simp only [h1]
    rw [lintegral_exp_mul_min hRpos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioc]
    have hvn : v ∈ T.nbrs (X n y) := by
      rw [hyp.1]
      exact T.mem_nbrs_of_mem_children (T.mem_children_parent hv)
    refine lintegral_congr fun s ↦ ?_
    rw [jumpDensity, if_pos hvn, vrjpWeight_of_notMem _ _ fun k hk ↦ hyp.2 k hk.le]
    by_cases hs0 : s ∈ Set.Ioi 0
    · by_cases hs : jumpTime (fun k ↦ S k y) n + s ≤ t
      · have h4 : s ∈ Set.Ioc 0 (t - jumpTime (fun k ↦ S k y) n) := ⟨hs0, by linarith⟩
        rw [Set.indicator_of_mem ((hmem y s).2 ⟨hyp.2, hs⟩), Pi.one_apply, mul_one,
          Set.indicator_of_mem hs0, Set.indicator_of_mem h4, ← ENNReal.ofReal_mul (hℓ v).le]
      · have h4 : s ∉ Set.Ioc 0 (t - jumpTime (fun k ↦ S k y) n) := fun h' ↦ hs (by linarith [h'.2])
        rw [Set.indicator_of_notMem fun h' ↦ hs ((hmem y s).1 h').2, mul_zero,
          Set.indicator_of_notMem h4]
    · rw [Set.indicator_of_notMem hs0, zero_mul, Set.indicator_of_notMem fun h' ↦ hs0 h'.1]
  · -- the first visit to `v` is impossible
    have h1 : ∀ s, A.indicator (fun h ↦ ENNReal.ofReal (min s (t - jumpTime h.2.2 n)))
        (histMap (fun _ ↦ ()) X S n y) = 0 := fun s ↦
      Set.indicator_of_notMem (fun h' ↦ hyp ((hmem' y).1 h')) _
    simp only [h1, mul_zero, lintegral_zero]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : (histMap (fun _ ↦ ()) X S n y, s) ∈ B
    · have h2 : v ∉ T.nbrs (X n y) := fun h3 ↦ hyp
        ⟨eq_parent_of_first_visit (x := fun k ↦ X k y) hy0 (fun k _ ↦ hnn k) h3 ((hmem y s).1 hs).1,
          ((hmem y s).1 hs).1⟩
      have h3 : jumpDensity T (X n y) (vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n) v s = 0 := by
        rw [jumpDensity, Set.indicator_apply_eq_zero]
        intro _
        rw [if_neg h2, zero_mul, ENNReal.ofReal_zero]
      simp only [h3, zero_mul, Pi.zero_apply]
    · have h3 := Set.indicator_of_notMem (f := (1 : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ → ℝ≥0∞)) hs
      simp only [h3, mul_zero, Pi.zero_apply]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
theorem visitSet_mono (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) (v : V) {t t' : ℝ} (h : t ≤ t') :
    visitSet X S v t ⊆ visitSet X S v t' := fun _ ⟨n, hn, hn'⟩ ↦ ⟨n, hn, hn'.trans h⟩

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
/-- The event `{r < T_v ∧ ζ, Z_r = v⁻¹}`: at time `r`, before the explosion time, the process is at `v⁻¹`,
and it has not visited `v` before. -/
def beforeVisitSet (T : RootedTree V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) (v : V) (r : ℝ) : Set Ω :=
  {y | ∃ n, (X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v) ∧
    jumpTime (fun k ↦ S k y) n ≤ r ∧ r < jumpTime (fun k ↦ S k y) (n + 1)}

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
theorem beforeVisitSet_subset (T : RootedTree V) (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) (v : V) (r : ℝ) :
    beforeVisitSet T X S v r ⊆ visitSet X S (T.parent v) r := fun _ ⟨n, hn, hn', _⟩ ↦ ⟨n, hn.1, hn'⟩

theorem measurableSet_forall_ne (hX : ∀ n, Measurable (X n)) (v : V) (n : ℕ) :
    MeasurableSet {y | ∀ k ≤ n, X k y ≠ v} := by
  have h1 : {y | ∀ k ≤ n, X k y ≠ v} = ⋂ k ∈ Finset.Iic n, X k ⁻¹' {v}ᶜ := by
    ext y
    simp
  rw [h1]
  exact Finset.measurableSet_biInter _ fun k _ ↦ hX k (measurableSet_singleton v).compl

/-- The set of the pairs `(y, r)` with `r < T_v(y) ∧ ζ(y)`, `Z_r(y) = v⁻¹` and `0 < r ≤ t`. -/
theorem measurableSet_beforeVisit (hX : ∀ n, Measurable (X n)) (hS : ∀ n, Measurable (S n)) (v : V)
    (t : ℝ) : MeasurableSet {p : Ω × ℝ | p.2 ∈ Set.Ioc 0 t ∧ p.1 ∈ beforeVisitSet T X S v p.2} := by
  have h1 : {p : Ω × ℝ | p.2 ∈ Set.Ioc 0 t ∧ p.1 ∈ beforeVisitSet T X S v p.2} =
      (Prod.snd ⁻¹' Set.Ioc 0 t) ∩ ⋃ n, (Prod.fst ⁻¹' (X n ⁻¹' {T.parent v} ∩ {y | ∀ k ≤ n, X k y ≠ v})) ∩
        ({p : Ω × ℝ | jumpTime (fun k ↦ S k p.1) n ≤ p.2} ∩
          {p : Ω × ℝ | p.2 < jumpTime (fun k ↦ S k p.1) (n + 1)}) := by
    ext p
    simp only [beforeVisitSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
      Set.mem_singleton_iff]
  rw [h1]
  refine (measurable_snd measurableSet_Ioc).inter (MeasurableSet.iUnion fun n ↦ ?_)
  exact (measurable_fst ((hX n (measurableSet_singleton _)).inter (measurableSet_forall_ne hX v n))).inter
    ((measurableSet_le ((measurable_jumpTime hS n).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_jumpTime hS (n + 1)).comp measurable_fst)))

/-- **The equality** `P(T_v ≤ t) = ℓ_v ∫_0^t P(r < T_v ∧ ζ, Z_r = v⁻¹) dr` for `v ≠ ρ`. -/
theorem IsVRJP.measure_visitSet_eq [IsProbabilityMeasure μ] (h : IsVRJP T ℓ μ Z X S)
    (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) {v : V} (hv : v ≠ T.root) (t : ℝ) :
    μ (visitSet X S v t) =
      ENNReal.ofReal (ℓ v) * ∫⁻ r in Set.Ioc 0 t, μ (beforeVisitSet T X S v r) := by
  classical
  have hτ : ∀ n, Measurable fun y ↦ jumpTime (fun k ↦ S k y) n := measurable_jumpTime h.measurable_time
  -- decompose according to the index of the jump at the time `T_v`
  set F : ℕ → Set Ω := fun n ↦ {y | X (n + 1) y = v ∧ (∀ k ≤ n, X k y ≠ v) ∧
    jumpTime (fun k ↦ S k y) (n + 1) ≤ t} with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n ↦
    (h.measurable_pos (n + 1) (measurableSet_singleton v)).inter
      ((measurableSet_forall_ne h.measurable_pos v n).inter (measurableSet_le (hτ (n + 1)) measurable_const))
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    have h1 : ∀ n m, n < m → Disjoint (F n) (F m) := fun n m hnm ↦
      Set.disjoint_left.2 fun y hy hy' ↦ hy'.2.1 (n + 1) (by omega) hy.1
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h2 | h2
    exacts [h1 n m h2, (h1 m n h2).symm]
  have h1 : μ (visitSet X S v t) = ∑' n, μ (F n) := by
    rw [← measure_iUnion hFd hFm]
    refine le_antisymm (measure_mono_ae ?_) (measure_mono (Set.iUnion_subset fun n y hy ↦
      ⟨n + 1, hy.1, hy.2.2⟩))
    filter_upwards [h.start, h.time_pos] with y hy0 hy
    rintro ⟨n, hn, hn'⟩
    have hex : ∃ n, X n y = v := ⟨n, hn⟩
    have h2 : Nat.find hex ≠ 0 := fun h3 ↦ by
      have h4 := Nat.find_spec hex
      rw [h3, hy0] at h4
      exact hv h4.symm
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h2
    refine Set.mem_iUnion.2 ⟨m, ?_, fun k hk hk' ↦ ?_, ?_⟩
    · have h4 := Nat.find_spec hex
      rwa [hm] at h4
    · have h4 := Nat.find_min' hex hk'
      omega
    · refine le_trans (jumpTime_mono (fun k ↦ (hy k).le) ?_) hn'
      have h4 := Nat.find_min' hex hn
      omega
  rw [h1, tsum_congr fun n ↦ h.measure_first_visit hℓ hT hv t n, ENNReal.tsum_mul_left]
  congr 1
  -- the times spent at the parent before the first visit to `v`
  set E : ℕ → Set Ω := fun n ↦ {y | X n y = T.parent v ∧ ∀ k ≤ n, X k y ≠ v} with hE
  have hm : ∀ n, Measurable fun y ↦ (E n).indicator (fun y ↦ ENNReal.ofReal
      (min (S n y) (t - jumpTime (fun k ↦ S k y) n))) y := fun n ↦
    Measurable.indicator ((h.measurable_time n).min (measurable_const.sub (hτ n))).ennreal_ofReal
      ((h.measurable_pos n (measurableSet_singleton _)).inter (measurableSet_forall_ne h.measurable_pos v n))
  rw [← lintegral_tsum fun n ↦ (hm n).aemeasurable]
  have hD := measurableSet_beforeVisit (T := T) h.measurable_pos h.measurable_time v t
  have h2 : ∫⁻ r in Set.Ioc 0 t, μ (beforeVisitSet T X S v r) =
      ∫⁻ y, volume {r | r ∈ Set.Ioc 0 t ∧ y ∈ beforeVisitSet T X S v r} ∂μ := by
    have h3 := Measure.prod_apply (μ := μ) (ν := (volume : Measure ℝ)) hD
    rw [Measure.prod_apply_symm hD] at h3
    rw [← lintegral_indicator measurableSet_Ioc]
    refine Eq.trans (lintegral_congr fun r ↦ ?_) h3
    by_cases hr : r ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hr]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hr, true_and]
    · rw [Set.indicator_of_notMem hr]
      refine (measure_mono_null (fun y hy ↦ ?_) (measure_empty (μ := μ))).symm
      exact hr hy.1
  rw [h2]
  refine lintegral_congr_ae ?_
  filter_upwards [h.time_pos] with y hy
  have hmono := jumpTime_strictMono (s := fun k ↦ S k y) hy
  -- the time intervals between the jumps
  set I : ℕ → Set ℝ := fun n ↦ if y ∈ E n then Set.Ico (jumpTime (fun k ↦ S k y) n)
    (jumpTime (fun k ↦ S k y) (n + 1)) ∩ Set.Ioc 0 t else ∅ with hI
  have h3 : ∀ n, (E n).indicator (fun y ↦ ENNReal.ofReal
      (min (S n y) (t - jumpTime (fun k ↦ S k y) n))) y = volume (I n) := fun n ↦ by
    by_cases hn : y ∈ E n
    · have h4 := jumpTime_nonneg (s := fun k ↦ S k y) (fun k ↦ (hy k).le) n
      have h5 : min (S n y) (t - jumpTime (fun k ↦ S k y) n) =
          min (jumpTime (fun k ↦ S k y) (n + 1)) t - jumpTime (fun k ↦ S k y) n := by
        rw [jumpTime_succ, ← min_sub_sub_right, add_sub_cancel_left]
      simp only [hI, if_pos hn]
      rw [Set.indicator_of_mem hn, h5]
      refine le_antisymm ?_ ?_
      · rw [← Real.volume_Ioo]
        exact measure_mono fun r hr ↦ ⟨⟨hr.1.le, hr.2.trans_le (min_le_left _ _)⟩, h4.trans_lt hr.1,
          (hr.2.trans_le (min_le_right _ _)).le⟩
      · rw [← Real.volume_Icc]
        exact measure_mono fun r hr ↦ ⟨hr.1.1, le_min hr.1.2.le hr.2.2⟩
    · simp only [hI, if_neg hn]
      rw [Set.indicator_of_notMem hn, measure_empty]
  have h4 : {r | r ∈ Set.Ioc 0 t ∧ y ∈ beforeVisitSet T X S v r} = ⋃ n, I n := by
    ext r
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨hr, n, hn, hn'⟩
      refine ⟨n, ?_⟩
      simp only [hI, if_pos (show y ∈ E n from hn)]
      exact ⟨hn', hr⟩
    · rintro ⟨n, hn⟩
      by_cases h5 : y ∈ E n
      · simp only [hI, if_pos h5] at hn
        exact ⟨hn.2, n, h5, hn.1⟩
      · simp only [hI, if_neg h5] at hn
        exact absurd hn (Set.notMem_empty _)
  have h5 : ∀ n, I n ⊆ Set.Ico (jumpTime (fun k ↦ S k y) n) (jumpTime (fun k ↦ S k y) (n + 1)) := by
    intro n
    simp only [hI]
    split_ifs
    exacts [Set.inter_subset_left, Set.empty_subset _]
  simp only [h3]
  rw [h4, measure_iUnion]
  · intro n m hnm
    refine Set.disjoint_left.2 fun r hr hr' ↦ hnm ?_
    have h6 : ∀ a b : ℕ, jumpTime (fun k ↦ S k y) a ≤ r → r < jumpTime (fun k ↦ S k y) (b + 1) →
        a ≤ b := fun a b ha hb ↦ Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 (ha.trans_lt hb))
    exact le_antisymm (h6 n m (h5 n hr).1 (h5 m hr').2) (h6 m n (h5 m hr').1 (h5 n hr).2)
  · intro n
    simp only [hI]
    split_ifs
    exacts [measurableSet_Ico.inter measurableSet_Ioc, MeasurableSet.empty]

/-- **The inequality** `P(T_v ≤ t) ≤ ℓ_v ∫_0^t P(T_{v⁻¹} ≤ r) dr` for `v ≠ ρ`. -/
theorem IsVRJP.measure_visitSet_le [IsProbabilityMeasure μ] (h : IsVRJP T ℓ μ Z X S)
    (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) {v : V} (hv : v ≠ T.root) (t : ℝ) :
    μ (visitSet X S v t) ≤
      ENNReal.ofReal (ℓ v) * ∫⁻ r in Set.Ioc 0 t, μ (visitSet X S (T.parent v) r) := by
  rw [h.measure_visitSet_eq hℓ hT hv t]
  gcongr with r
  exact beforeVisitSet_subset T X S v r

/-- **The iterated inequality**: `P(T_v ≤ t) ≤ (t^n / n!) ∏_{σ ≤ v} ℓ_σ` for `|v| = n`. -/
theorem IsVRJP.measure_visitSet_le_prod [IsProbabilityMeasure μ] (h : IsVRJP T ℓ μ Z X S)
    (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    μ (visitSet X S v t) ≤
      ENNReal.ofReal (t ^ T.level v / (T.level v) ! * ∏ σ ∈ T.path v, ℓ σ) := by
  induction v using T.induction generalizing t with
  | root =>
    rw [T.level_root, T.path_root, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Finset.prod_empty, mul_one, ENNReal.ofReal_one]
    exact prob_le_one
  | step v hv ih =>
    have hprod : 0 ≤ ∏ σ ∈ T.path (T.parent v), ℓ σ := Finset.prod_nonneg fun σ _ ↦ (hℓ σ).le
    set m := T.level (T.parent v) with hm
    have hl : T.level v = m + 1 := (T.level_parent_add_one hv).symm
    refine (h.measure_visitSet_le hℓ hT hv t).trans ?_
    have h1 : ∫⁻ r in Set.Ioc 0 t, μ (visitSet X S (T.parent v) r) ≤
        ∫⁻ r in Set.Ioc 0 t, ENNReal.ofReal (r ^ m / m ! * ∏ σ ∈ T.path (T.parent v), ℓ σ) :=
      setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ih hr.1.le
    have h2 : ∫⁻ r in Set.Ioc 0 t, ENNReal.ofReal (r ^ m / m ! * ∏ σ ∈ T.path (T.parent v), ℓ σ) =
        ENNReal.ofReal (t ^ (m + 1) / (m + 1) ! * ∏ σ ∈ T.path (T.parent v), ℓ σ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
          Nat.factorial_succ]
        push_cast
        field_simp
      · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr ↦ ?_)
        have := hr.1.le
        positivity
    refine (mul_le_mul_right (h1.trans_eq h2) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (hℓ v).le, T.prod_path_of_ne_root hv, hl]
    congr 1
    ring

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem prod_path_div_level (v : V) (t : ℝ) :
    ∏ σ ∈ T.path v, t / T.level σ = t ^ T.level v / (T.level v) ! := by
  induction v using T.induction with
  | root => simp [T.path_root]
  | step v hv ih =>
    have hl := T.level_parent_add_one hv
    rw [T.prod_path_of_ne_root hv, ih, ← hl, Nat.factorial_succ]
    push_cast
    have h1 : ((T.level (T.parent v)) ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- If `max_{|v| = n} ℓ_v = o(n)`, then `(t^n / n!) ∏_{σ ≤ v} ℓ_σ ≤ C a^{-|v|}` for all `v`. -/
theorem exists_bound_visit (hℓ : ∀ v, 0 < ℓ v)
    (hlim : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n → ℓ v ≤ ε * n) {a t : ℝ} (ha : 0 < a)
    (ht : 0 ≤ t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, t ^ T.level v / (T.level v) ! * ∏ σ ∈ T.path v, ℓ σ ≤
      C * (a ^ T.level v)⁻¹ := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim (a * (t + 1))⁻¹ (by positivity))
  set f : V → ℝ := fun σ ↦ a * (t / T.level σ * ℓ σ) with hf
  have hf0 : ∀ σ, 0 ≤ f σ := fun σ ↦ by
    have := (hℓ σ).le
    positivity
  set B : ℝ := 1 + ∑ σ ∈ (T.finite_level_lt N).toFinset, f σ with hB
  have hB1 : 1 ≤ B := by
    rw [hB, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun σ _ ↦ hf0 σ
  have hfB : ∀ σ, σ ≠ T.root → f σ ≤ if T.level σ < N then B else 1 := by
    intro σ hσ
    split_ifs with h
    · have h1 : f σ ≤ ∑ σ ∈ (T.finite_level_lt N).toFinset, f σ :=
        Finset.single_le_sum (fun σ _ ↦ hf0 σ) ((T.finite_level_lt N).mem_toFinset.2 h)
      linarith
    · have h1 := hN (T.level σ) (not_lt.1 h) σ rfl
      have h2 : (0 : ℝ) < T.level σ := by exact_mod_cast T.level_pos_iff.2 hσ
      calc f σ ≤ a * (t / T.level σ * ((a * (t + 1))⁻¹ * T.level σ)) := by
            simp only [hf]
            gcongr
        _ = t / (t + 1) := by
            field_simp
        _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  refine ⟨B ^ N, by positivity, fun v ↦ ?_⟩
  have h1 : a ^ T.level v * (t ^ T.level v / (T.level v) ! * ∏ σ ∈ T.path v, ℓ σ) =
      ∏ σ ∈ T.path v, f σ := by
    rw [← prod_path_div_level v t, ← Finset.prod_mul_distrib, Finset.prod_mul_distrib (f := fun _ ↦ a),
      Finset.prod_const, T.card_path]
  have h2 : ∏ σ ∈ T.path v, f σ ≤ B ^ N := by
    calc ∏ σ ∈ T.path v, f σ ≤ ∏ σ ∈ T.path v, if T.level σ < N then B else 1 :=
          Finset.prod_le_prod (fun σ _ ↦ hf0 σ) fun σ hσ ↦ hfB σ (T.mem_path.1 hσ).1
      _ = ∏ k ∈ Finset.Icc 1 (T.level v), if k < N then B else 1 := by
          rw [T.prod_path_eq_prod_Icc]
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [T.level_anc (Finset.mem_Icc.1 hk).2]
      _ ≤ ∏ k ∈ Finset.range N ∪ Finset.Icc 1 (T.level v), if k < N then B else 1 := by
          have h3 : ∀ k : ℕ, 1 ≤ if k < N then B else 1 := fun k ↦ by
            split_ifs
            exacts [hB1, le_rfl]
          rw [← Finset.prod_sdiff (Finset.subset_union_right (s₁ := Finset.range N)
            (s₂ := Finset.Icc 1 (T.level v)))]
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (h3 k))
            (Finset.one_le_prod fun k _ ↦ h3 k)
      _ = ∏ k ∈ Finset.range N, if k < N then B else 1 := by
          refine (Finset.prod_subset Finset.subset_union_left fun k _ hk ↦ ?_).symm
          rw [if_neg fun h ↦ hk (Finset.mem_range.2 h)]
      _ = B ^ N := by
          rw [Finset.prod_congr rfl fun k hk ↦ if_pos (Finset.mem_range.1 hk), Finset.prod_const,
            Finset.card_range]
  have ha' : 0 < a ^ T.level v := pow_pos ha _
  rw [← div_eq_mul_inv, le_div_iff₀ ha', mul_comm, h1]
  exact h2

/-- The process does not stay forever in a finite set of vertices, if its jump times are bounded. -/
theorem IsVRJP.measure_stay_eq_zero [IsProbabilityMeasure μ] (h : IsVRJP T ℓ μ Z X S)
    (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) {F : Set V} (hF : F.Finite) {t : ℝ}
    (ht : 0 ≤ t) : μ {y | ∀ n, X n y ∈ F ∧ jumpTime (fun k ↦ S k y) n ≤ t} = 0 := by
  classical
  have hJ := h.isJumpProcess
  have hq := isRate_vrjpWeight (V := V) ℓ
  have hpos := h.ae_pos hℓ
  set A : ℕ → Set Ω := fun n ↦ {y | (∀ k ≤ n, X k y ∈ F) ∧ jumpTime (fun k ↦ S k y) n ≤ t} with hA
  -- the total jump rate is bounded
  set M : ℝ := ∑ x ∈ hF.toFinset, ∑ w ∈ T.nbrs x, (ℓ w + t) with hM
  have hterm : ∀ x, 0 ≤ ∑ w ∈ T.nbrs x, (ℓ w + t) := fun x ↦
    Finset.sum_nonneg fun w _ ↦ add_nonneg (hℓ w).le ht
  set c : ℝ≥0∞ := 1 - ENNReal.ofReal (Real.exp (-(M * t))) with hc
  have hc1 : c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hstep : ∀ n, μ (A (n + 1)) ≤ c * μ (A n) := by
    intro n
    have hcoord : ∀ k, Measurable fun h : Unit × (ℕ → V) × (ℕ → ℝ) ↦ h.2.1 k := fun k ↦
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    have htime : Measurable fun h : Unit × (ℕ → V) × (ℕ → ℝ) ↦ jumpTime h.2.2 n :=
      Finset.measurable_fun_sum _ fun k _ ↦
        (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    set B : Set (Unit × (ℕ → V) × (ℕ → ℝ)) :=
      {h | (∀ k ≤ n, h.2.1 k ∈ F) ∧ jumpTime h.2.2 n ≤ t} with hBdef
    have hB : MeasurableSet B := by
      have h1 : B = (⋂ k ∈ Finset.Iic n, (fun h : Unit × (ℕ → V) × (ℕ → ℝ) ↦ h.2.1 k) ⁻¹' F) ∩
          {h | jumpTime h.2.2 n ≤ t} := by
        ext p
        simp [hBdef]
      rw [h1]
      exact (Finset.measurableSet_biInter _ fun k _ ↦ hcoord k .of_discrete).inter
        (measurableSet_le htime measurable_const)
    have hmem : ∀ y, histMap (fun _ ↦ ()) X S n y ∈ B ↔ y ∈ A n := fun y ↦ by
      change (∀ k ≤ n, X (min k n) y ∈ F) ∧ jumpTime (histMap (fun _ ↦ ()) X S n y).2.2 n ≤ t ↔ _
      rw [jumpTime_histMap]
      refine and_congr (forall₂_congr fun k hk ↦ ?_) Iff.rfl
      rw [min_eq_left hk]
    have hhist := measurable_histMap hJ.measurable_param h.measurable_pos h.measurable_time n
    have hAn : MeasurableSet (A n) := by
      have h1 : A n = histMap (fun _ ↦ ()) X S n ⁻¹' B := Set.ext fun y ↦ (hmem y).symm
      rw [h1]
      exact hhist hB
    have h1 := hJ.lintegral_step_time hq hT hpos n
      (Φ := fun h s ↦ (B ×ˢ Set.Iic t).indicator 1 (h, s))
      (measurable_one.indicator (hB.prod measurableSet_Iic))
    have h2 : μ (A (n + 1)) ≤
        ∫⁻ y, (B ×ˢ Set.Iic t).indicator 1 (histMap (fun _ ↦ ()) X S n y, S n y) ∂μ := by
      have h3 : ∀ y, (B ×ˢ Set.Iic t).indicator (1 : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ → ℝ≥0∞)
          (histMap (fun _ ↦ ()) X S n y, S n y) = {y | y ∈ A n ∧ S n y ≤ t}.indicator 1 y := fun y ↦ by
        have h4 : (histMap (fun _ ↦ ()) X S n y, S n y) ∈ B ×ˢ Set.Iic t ↔ y ∈ A n ∧ S n y ≤ t :=
          and_congr (hmem y) Iff.rfl
        by_cases hy : y ∈ A n ∧ S n y ≤ t
        · rw [Set.indicator_of_mem (h4.2 hy), Set.indicator_of_mem (s := {y | y ∈ A n ∧ S n y ≤ t}) hy]
          rfl
        · rw [Set.indicator_of_notMem fun h' ↦ hy (h4.1 h'),
            Set.indicator_of_notMem (s := {y | y ∈ A n ∧ S n y ≤ t}) hy]
      have h4 : MeasurableSet {y | y ∈ A n ∧ S n y ≤ t} :=
        hAn.inter (measurableSet_le (h.measurable_time n) measurable_const)
      simp only [h3]
      rw [lintegral_indicator_one h4]
      refine measure_mono_ae ?_
      filter_upwards [h.time_pos] with y hy hyA
      have h5 := jumpTime_nonneg (s := fun k ↦ S k y) (fun k ↦ (hy k).le) n
      have h6 := hyA.2
      rw [jumpTime_succ] at h6
      exact ⟨⟨fun k hk ↦ hyA.1 k (hk.trans (Nat.le_succ n)), by linarith [hy n]⟩, by linarith⟩
    refine h2.trans (h1.le.trans ?_)
    rw [← lintegral_indicator_one hAn, ← lintegral_const_mul _ (measurable_one.indicator hAn)]
    refine lintegral_mono_ae ?_
    filter_upwards [hpos, h.time_pos] with y hy hy'
    set R := ∑ w ∈ T.nbrs (X n y), vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n w with hR
    have hRpos : 0 < R := Finset.sum_pos (fun w _ ↦ hy n w) (hT _)
    by_cases hyA : y ∈ A n
    · have h3 : ∀ s, (B ×ˢ Set.Iic t).indicator (1 : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ → ℝ≥0∞)
          (histMap (fun _ ↦ ()) X S n y, s) = (Set.Iic t).indicator 1 s := fun s ↦ by
        by_cases hs : s ∈ Set.Iic t
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
            (show (histMap (fun _ ↦ ()) X S n y, s) ∈ B ×ˢ Set.Iic t from ⟨(hmem y).2 hyA, hs⟩)]
          rfl
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem fun h' ↦ hs h'.2]
      simp only [h3]
      rw [Set.indicator_of_mem hyA, Pi.one_apply, mul_one]
      -- the distribution function of the exponential law
      set g : ℝ → ℝ≥0∞ := fun s ↦
        (Set.Ioi 0).indicator (fun s ↦ ENNReal.ofReal (R * Real.exp (-(R * s)))) s with hg
      have hgm : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ioi
      have h4 : ∫⁻ s, g s = 1 := by
        have h5 := lintegral_exp_tail hRpos.le hRpos le_rfl
        rw [Set.inter_self, mul_zero, neg_zero, Real.exp_zero, mul_one, div_self hRpos.ne',
          ENNReal.ofReal_one] at h5
        exact h5
      have h5 : ∫⁻ s in Set.Ioi t, g s = ENNReal.ofReal (Real.exp (-(R * t))) := by
        have h6 := lintegral_exp_tail hRpos.le hRpos ht
        rw [div_self hRpos.ne', one_mul, Set.inter_comm] at h6
        rw [← h6, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s ↦ ?_
        rw [← Set.indicator_indicator]
      have h6 : ∫⁻ s, g s * (Set.Iic t).indicator 1 s = ∫⁻ s in Set.Iic t, g s := by
        rw [← lintegral_indicator measurableSet_Iic]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : s ∈ Set.Iic t
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
      have h7 : ∫⁻ s in Set.Iic t, g s = 1 - ENNReal.ofReal (Real.exp (-(R * t))) := by
        refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
        rw [← h5, ← h4, ← Set.compl_Iic]
        exact lintegral_add_compl g measurableSet_Iic
      rw [h6, h7, hc]
      refine tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))) 1
      refine mul_le_mul_of_nonneg_right ?_ ht
      calc R ≤ ∑ w ∈ T.nbrs (X n y), (ℓ w + t) := Finset.sum_le_sum fun w _ ↦
            (vrjpWeight_le _ (fun k _ ↦ (hy' k).le) w).trans (by linarith [hyA.2])
        _ ≤ M := Finset.single_le_sum (f := fun x ↦ ∑ w ∈ T.nbrs x, (ℓ w + t)) (fun x _ ↦ hterm x)
            (hF.mem_toFinset.2 (hyA.1 n le_rfl))
    · have h3 : ∀ s, (B ×ˢ Set.Iic t).indicator (1 : (Unit × (ℕ → V) × (ℕ → ℝ)) × ℝ → ℝ≥0∞)
          (histMap (fun _ ↦ ()) X S n y, s) = 0 := fun s ↦
        Set.indicator_of_notMem (fun h' ↦ hyA ((hmem y).1 h'.1)) _
      simp only [h3, mul_zero, lintegral_zero]
      exact zero_le
  have hpow : ∀ n, μ (A n) ≤ c ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact prob_le_one
    | succ n ih =>
      rw [pow_succ']
      exact (hstep n).trans (by gcongr)
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc1) fun n ↦ ?_)
    zero_le
  exact (measure_mono (t := A n) fun y hy ↦ ⟨fun k _ ↦ (hy k).1, (hy n).2⟩).trans (hpow n)

/-- **Lemma 7.1.** If `br(𝒯) < ∞` and `max_{|v| = n} ℓ_v = o(n)`, then the vertex-reinforced jump
process is almost surely non-explosive: the jump times tend to infinity. -/
theorem IsVRJP.nonexplosive [Infinite V] [IsProbabilityMeasure μ] (h : IsVRJP T ℓ μ Z X S)
    (hℓ : ∀ v, 0 < ℓ v) (hbr : T.br < ∞)
    (hlim : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n → ℓ v ≤ ε * n) :
    ∀ᵐ y ∂μ, Tendsto (fun n ↦ jumpTime (fun k ↦ S k y) n) atTop atTop := by
  classical
  have hT := T.nbrs_nonempty
  have hJ := h.isJumpProcess
  have hq := isRate_vrjpWeight (V := V) ℓ
  have hpos := h.ae_pos hℓ
  -- choose `a > max(1, br(𝒯))`
  set a : ℝ := max 1 (T.br.toReal + 1) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have hbra : T.br < ENNReal.ofReal a := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hbr.ne]
    exact (lt_add_one _).trans_le (le_max_right _ _)
  have hcut := T.minCut_expWeight_eq_zero ha1 hbra
  -- the jump times are not bounded by `t`
  have key : ∀ t : ℝ, 0 ≤ t → μ {y | ∀ n, jumpTime (fun k ↦ S k y) n ≤ t} = 0 := by
    intro t ht
    obtain ⟨C, hC0, hC⟩ := exists_bound_visit (T := T) hℓ hlim (by linarith : 0 < a) ht
    refine le_antisymm ?_ zero_le
    have h1 : μ {y | ∀ n, jumpTime (fun k ↦ S k y) n ≤ t} ≤
        T.minCut fun e ↦ ENNReal.ofReal C * T.expWeight a e := by
      refine le_iInf₂ fun π hπ ↦ ?_
      -- the connected component of the root is finite
      have hF : {v | ∀ u ∈ T.path v, u ∉ π}.Finite := by
        obtain ⟨N, hN⟩ := hπ.separates.exists_level
        refine (T.finite_level_lt N).subset fun v hv ↦ ?_
        by_contra h2
        obtain ⟨u, hu, hu'⟩ := hN v (not_lt.1 h2)
        exact hv u hu hu'
      have hcount : Countable π := hπ.finite.countable.to_subtype
      calc μ {y | ∀ n, jumpTime (fun k ↦ S k y) n ≤ t} ≤ μ (⋃ u : π, visitSet X S (u : V) t) := by
            refine measure_mono_ae ?_
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.measure_stay_eq_zero hℓ hT hF ht),
              h.start, hJ.ae_mem_nbrs hq hT hpos, h.time_pos] with y hy hy0 hnn hy' hyt
            have h2 : ∃ n, ∃ u ∈ T.path (X n y), u ∈ π := by
              by_contra! h3
              exact hy fun n ↦ ⟨h3 n, hyt n⟩
            obtain ⟨n, u, hu, huπ⟩ := h2
            obtain ⟨k, _, hk⟩ := exists_eq_of_isAnc (x := fun k ↦ X k y) hy0 (fun k _ ↦ hnn k)
              (T.mem_path.1 hu).2
            exact Set.mem_iUnion.2 ⟨⟨u, huπ⟩, k, hk, hyt k⟩
        _ ≤ ∑' u : π, μ (visitSet X S (u : V) t) := measure_iUnion_le _
        _ ≤ ∑' u : π, ENNReal.ofReal C * T.expWeight a u := by
            refine ENNReal.tsum_le_tsum fun u ↦ (h.measure_visitSet_le_prod hℓ hT u ht).trans ?_
            rw [RootedTree.expWeight, ← ENNReal.ofReal_mul hC0]
            exact ENNReal.ofReal_le_ofReal (hC u)
    rw [T.minCut_const_mul _ ENNReal.ofReal_ne_top, hcut, mul_zero] at h1
    exact h1
  have h2 : ∀ᵐ y ∂μ, ∀ N : ℕ, ¬∀ n, jumpTime (fun k ↦ S k y) n ≤ N := by
    rw [ae_all_iff]
    exact fun N ↦ measure_eq_zero_iff_ae_notMem.1 (key N N.cast_nonneg)
  filter_upwards [h2, h.time_pos] with y hy hy'
  refine tendsto_atTop_atTop_of_monotone (jumpTime_mono fun k ↦ (hy' k).le) fun b ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge b
  have h3 := hy N
  push Not at h3
  obtain ⟨n, hn⟩ := h3
  exact ⟨n, hN.trans hn.le⟩

end RWRETrees
