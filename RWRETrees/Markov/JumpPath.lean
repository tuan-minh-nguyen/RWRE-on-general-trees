module

public import RWRETrees.Markov.JumpProcess

/-! # The joint density of the holding times of a jump process along a path

* `IsJumpProcess.lintegral_step`: conditioning on the history up to the `n`-th jump.
* `pathDensity T q lam x n s`: the joint density of the holding times `S_0, …, S_{n-1}` at
  `(s_0, …, s_{n-1})` on the event that the positions are `x_0, …, x_n`, for the parameter `lam`. It is
  the product of `q_k(x_{k+1}) e^{-R_k s_k}` over `k < n`, where `q_k(u)` is the rate of the jump to `u`
  after the `k`-th jump and `R_k` is the total rate.
* `IsJumpProcess.lintegral_path`: this is the joint density.
* `map_eq_of_lintegral_path_eq`: the law of the positions and the holding times is determined by the
  joint laws of the holding times along all paths.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} [MeasurableSpace V] {𝓛 : Type*} [MeasurableSpace 𝓛] {T : RootedTree V}

open scoped Classical in
/-- The density of the holding time `t` on the event that the next jump leads from `v` to `u`, if the
process jumps to the neighbours `w` of `v` with the rates `r_w`. -/
noncomputable def jumpDensity (T : RootedTree V) (v : V) (r : V → ℝ) (u : V) (t : ℝ) : ℝ≥0∞ :=
  (Set.Ioi 0).indicator (fun t ↦ ENNReal.ofReal
    ((if u ∈ T.nbrs v then r u else 0) * Real.exp (-((∑ w ∈ T.nbrs v, r w) * t)))) t

/-- The joint density of the holding times along the path `x`. -/
noncomputable def pathDensity (T : RootedTree V) (q : 𝓛 → (ℕ → V) → (ℕ → ℝ) → ℕ → V → ℝ) (lam : 𝓛)
    (x : ℕ → V) (n : ℕ) (s : ℕ → ℝ) : ℝ≥0∞ :=
  ∏ k ∈ range n, jumpDensity T (x k) (q lam x s k) (x (k + 1)) (s k)

variable {q : 𝓛 → (ℕ → V) → (ℕ → ℝ) → ℕ → V → ℝ}

omit [MeasurableSpace V] [MeasurableSpace 𝓛] in
theorem pathDensity_succ (lam : 𝓛) (x : ℕ → V) (n : ℕ) (s : ℕ → ℝ) :
    pathDensity T q lam x (n + 1) s =
      pathDensity T q lam x n s * jumpDensity T (x n) (q lam x s n) (x (n + 1)) (s n) :=
  Finset.prod_range_succ _ _

theorem pathDensity_congr (hq : IsRate q) (lam : 𝓛) (x : ℕ → V) {n : ℕ} {s s' : ℕ → ℝ}
    (h : ∀ k < n, s k = s' k) : pathDensity T q lam x n s = pathDensity T q lam x n s' := by
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [h k hk', hq.congr lam x x s s' k (fun _ _ ↦ rfl) fun j hj ↦ h j (hj.trans hk')]

omit [MeasurableSpace V] [MeasurableSpace 𝓛] in
/-- The density vanishes if one of the holding times is not positive. -/
theorem pathDensity_eq_zero (lam : 𝓛) (x : ℕ → V) {n : ℕ} {s : ℕ → ℝ} (h : ¬∀ k < n, 0 < s k) :
    pathDensity T q lam x n s = 0 := by
  push Not at h
  obtain ⟨k, hk, hs⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_range.2 hk)
    (Set.indicator_of_notMem (fun h' ↦ absurd (Set.mem_Ioi.1 h') (not_lt.2 hs)) _)

omit [MeasurableSpace V] [MeasurableSpace 𝓛] in
/-- The density vanishes if the path is not a nearest-neighbour path. -/
theorem pathDensity_eq_zero_of_notMem (lam : 𝓛) {x : ℕ → V} {n : ℕ} (s : ℕ → ℝ)
    (h : ¬∀ k < n, x (k + 1) ∈ T.nbrs (x k)) : pathDensity T q lam x n s = 0 := by
  classical
  push Not at h
  obtain ⟨k, hk, hs⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_range.2 hk) ?_
  rw [jumpDensity, Set.indicator_apply_eq_zero]
  intro _
  rw [if_neg hs, zero_mul, ENNReal.ofReal_zero]

omit [MeasurableSpace V] in
theorem measurable_jumpDensity {X : Type*} [MeasurableSpace X] {r : X → V → ℝ}
    (hr : ∀ u, Measurable fun x ↦ r x u) (v u : V) {t : X → ℝ} (ht : Measurable t) :
    Measurable fun x ↦ jumpDensity T v (r x) u (t x) := by
  classical
  have h1 : Measurable fun x ↦ ENNReal.ofReal
      ((if u ∈ T.nbrs v then r x u else 0) * Real.exp (-((∑ w ∈ T.nbrs v, r x w) * t x))) := by
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
    · split_ifs
      exacts [hr u, measurable_const]
    · exact ((Finset.measurable_fun_sum _ fun w _ ↦ hr w).mul ht).neg.exp
  have h2 : (fun x ↦ jumpDensity T v (r x) u (t x)) = (t ⁻¹' Set.Ioi 0).indicator fun x ↦
      ENNReal.ofReal ((if u ∈ T.nbrs v then r x u else 0) *
        Real.exp (-((∑ w ∈ T.nbrs v, r x w) * t x))) := by
    funext x
    simp only [jumpDensity, Set.indicator, Set.mem_preimage]
  rw [h2]
  exact h1.indicator (ht measurableSet_Ioi)

theorem IsRate.measurable_comp (hq : IsRate q) (x : ℕ → V) (n : ℕ) (u : V) :
    Measurable fun p : 𝓛 × (ℕ → ℝ) ↦ q p.1 x p.2 n u :=
  (hq.measurable n u).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem measurable_pathDensity (hq : IsRate q) (x : ℕ → V) (n : ℕ) :
    Measurable fun p : 𝓛 × (ℕ → ℝ) ↦ pathDensity T q p.1 x n p.2 :=
  Finset.measurable_fun_prod _ fun k _ ↦ measurable_jumpDensity
    (fun u ↦ hq.measurable_comp x k u) _ _ ((measurable_pi_apply k).comp measurable_snd)

variable [DiscreteMeasurableSpace V] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Λ : Ω → 𝓛}
  {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}

/-- **Conditioning on the history up to the `n`-th jump.** -/
theorem IsJumpProcess.lintegral_step [IsProbabilityMeasure μ] (h : IsJumpProcess T μ Λ X S q)
    (hq : IsRate q) (hT : ∀ v, (T.nbrs v).Nonempty)
    (hpos : ∀ᵐ x ∂μ, ∀ n u, 0 < q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n u) (n : ℕ) (u : V)
    {Φ : 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ x in {x | X (n + 1) x = u}, Φ (histMap Λ X S n x) (S n x) ∂μ =
      ∫⁻ x, (∫⁻ t, jumpDensity T (X n x) (q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n) u t *
        Φ (histMap Λ X S n x) t) ∂μ := by
  classical
  have := T.countable
  have hhist := measurable_histMap h.measurable_param h.measurable_pos h.measurable_time n
  -- the rates as functions of the history
  have hcongr : ∀ x, q (histMap Λ X S n x).1 (histMap Λ X S n x).2.1 (histMap Λ X S n x).2.2 n =
      q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n := fun x ↦
    hq.congr _ _ _ _ _ _ (fun k hk ↦ by simp only [histMap, min_eq_left hk])
      fun k hk ↦ by simp only [histMap, if_pos hk]
  have hXn : ∀ x, (histMap Λ X S n x).2.1 n = X n x := fun x ↦ by simp only [histMap, min_self]
  have hmeas : ∀ G : V → 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ, (∀ v, Measurable (G v)) →
      Measurable fun h : 𝓛 × (ℕ → V) × (ℕ → ℝ) ↦ G (h.2.1 n) h := by
    intro G hG
    have h1 : Measurable fun p : (𝓛 × (ℕ → V) × (ℕ → ℝ)) × V ↦ G p.2 p.1 :=
      measurable_from_prod_countable_left fun v ↦ hG v
    exact h1.comp (measurable_id.prodMk
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
  set a : 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ := fun h ↦
    if u ∈ T.nbrs (h.2.1 n) then q h.1 h.2.1 h.2.2 n u else 0 with ha
  set R : 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ := fun h ↦
    ∑ w ∈ T.nbrs (h.2.1 n), q h.1 h.2.1 h.2.2 n w with hR
  have ham : Measurable a := hmeas (fun v h ↦ if u ∈ T.nbrs v then q h.1 h.2.1 h.2.2 n u else 0)
    fun v ↦ by
      split_ifs
      exacts [hq.measurable n u, measurable_const]
  have hRm : Measurable R := hmeas (fun v h ↦ ∑ w ∈ T.nbrs v, q h.1 h.2.1 h.2.2 n w)
    fun v ↦ Finset.measurable_fun_sum _ fun w _ ↦ hq.measurable n w
  have hE : MeasurableSet {x | X (n + 1) x = u} :=
    h.measurable_pos (n + 1) (measurableSet_singleton u)
  have h1 := lintegral_step_of_condProb hhist (h.measurable_time n)
    (h.time_pos.mono fun x hx ↦ hx n) hE ham hRm (hpos.mono fun x hx ↦ ?_) (fun t ht ↦ ?_) hΦ
  · rw [h1]
    refine lintegral_congr fun x ↦ lintegral_congr fun t ↦ ?_
    simp only [ha, hR, hcongr, hXn, jumpDensity]
  · simp only [ha, hR, hcongr, hXn]
    refine ⟨?_, Finset.sum_pos (fun w _ ↦ hx n w) (hT _)⟩
    split_ifs
    exacts [(hx n u).le, le_rfl]
  · rw [comap_histMap]
    refine (h.step n u t ht).trans (Eventually.of_forall fun x ↦ ?_)
    simp only [ha, hR, hcongr, hXn, jumpTail]
    split_ifs
    · rfl
    · rw [zero_div, zero_mul]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The sum of the densities over the next positions. -/
theorem tsum_jumpDensity {v : V} {r : V → ℝ} (hr : ∀ u ∈ T.nbrs v, 0 ≤ r u) (t : ℝ) :
    ∑' u, jumpDensity T v r u t = (Set.Ioi 0).indicator (fun t ↦ ENNReal.ofReal
      ((∑ w ∈ T.nbrs v, r w) * Real.exp (-((∑ w ∈ T.nbrs v, r w) * t)))) t := by
  classical
  by_cases ht : t ∈ Set.Ioi 0
  · simp only [jumpDensity, Set.indicator_of_mem ht]
    have hE : 0 ≤ Real.exp (-((∑ w ∈ T.nbrs v, r w) * t)) := (Real.exp_pos _).le
    generalize Real.exp (-((∑ w ∈ T.nbrs v, r w) * t)) = E at hE
    rw [tsum_eq_sum (s := T.nbrs v) fun u hu ↦ by rw [if_neg hu, zero_mul, ENNReal.ofReal_zero],
      Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun u hu ↦ mul_nonneg (hr u hu) hE]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [if_pos hu]
  · simp only [jumpDensity, Set.indicator_of_notMem ht, tsum_zero]

/-- **Conditioning on the history up to the `n`-th jump**, without the next position: the holding time
`S_n` is exponentially distributed with the sum of the rates as parameter. -/
theorem IsJumpProcess.lintegral_step_time [IsProbabilityMeasure μ] (h : IsJumpProcess T μ Λ X S q)
    (hq : IsRate q) (hT : ∀ v, (T.nbrs v).Nonempty)
    (hpos : ∀ᵐ x ∂μ, ∀ n u, 0 < q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n u) (n : ℕ)
    {Φ : 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ x, Φ (histMap Λ X S n x) (S n x) ∂μ =
      ∫⁻ x, (∫⁻ t, (Set.Ioi 0).indicator (fun t ↦ ENNReal.ofReal
        ((∑ w ∈ T.nbrs (X n x), q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n w) *
          Real.exp (-((∑ w ∈ T.nbrs (X n x), q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n w) * t)))) t *
            Φ (histMap Λ X S n x) t) ∂μ := by
  have := T.countable
  have hhist := measurable_histMap h.measurable_param h.measurable_pos h.measurable_time n
  have hE : ∀ u, MeasurableSet {x | X (n + 1) x = u} := fun u ↦
    h.measurable_pos (n + 1) (measurableSet_singleton u)
  have h1 : (⋃ u, {x | X (n + 1) x = u}) = Set.univ := by
    ext x
    simp
  have h2 : Pairwise (Function.onFun Disjoint fun u ↦ {x | X (n + 1) x = u}) := fun u v huv ↦
    Set.disjoint_left.2 fun x hx hx' ↦ huv (Eq.trans (Eq.symm hx) hx')
  have hr : ∀ u, Measurable fun p : Ω × ℝ ↦
      q (Λ p.1) (fun k ↦ X k p.1) (fun k ↦ S k p.1) n u := fun u ↦
    (hq.measurable n u).comp ((h.measurable_param.comp measurable_fst).prodMk
      ((measurable_pi_iff.2 fun k ↦ (h.measurable_pos k).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun k ↦ (h.measurable_time k).comp measurable_fst)))
  have hm : ∀ u, Measurable fun p : Ω × ℝ ↦
      jumpDensity T (X n p.1) (q (Λ p.1) (fun k ↦ X k p.1) (fun k ↦ S k p.1) n) u p.2 *
        Φ (histMap Λ X S n p.1) p.2 := by
    intro u
    refine Measurable.mul ?_ (hΦ.comp ((hhist.comp measurable_fst).prodMk measurable_snd))
    have h3 : Measurable fun p : (Ω × ℝ) × V ↦
        jumpDensity T p.2 (q (Λ p.1.1) (fun k ↦ X k p.1.1) (fun k ↦ S k p.1.1) n) u p.1.2 :=
      measurable_from_prod_countable_left fun v ↦ measurable_jumpDensity hr v u measurable_snd
    have h4 : Measurable fun p : Ω × ℝ ↦ (p, X n p.1) :=
      measurable_id.prodMk ((h.measurable_pos n).comp measurable_fst)
    have h5 := h3.comp h4
    simpa only [Function.comp_def] using h5
  calc ∫⁻ x, Φ (histMap Λ X S n x) (S n x) ∂μ
      = ∑' u, ∫⁻ x in {x | X (n + 1) x = u}, Φ (histMap Λ X S n x) (S n x) ∂μ := by
        rw [← lintegral_iUnion hE h2, h1, setLIntegral_univ]
    _ = ∑' u, ∫⁻ x, (∫⁻ t, jumpDensity T (X n x) (q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n) u t *
          Φ (histMap Λ X S n x) t) ∂μ :=
        tsum_congr fun u ↦ h.lintegral_step hq hT hpos n u hΦ
    _ = ∫⁻ x, (∫⁻ t, ∑' u, jumpDensity T (X n x) (q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n) u t *
          Φ (histMap Λ X S n x) t) ∂μ := by
        have hm1 : ∀ u, AEMeasurable (fun x ↦ ∫⁻ t, jumpDensity T (X n x)
            (q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n) u t * Φ (histMap Λ X S n x) t) μ := fun u ↦
          (hm u).lintegral_prod_right'.aemeasurable
        have hm2 : ∀ x u, AEMeasurable (fun t ↦ jumpDensity T (X n x)
            (q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n) u t * Φ (histMap Λ X S n x) t) volume :=
          fun x u ↦ ((hm u).comp measurable_prodMk_left).aemeasurable
        rw [← lintegral_tsum hm1]
        exact lintegral_congr fun x ↦ (lintegral_tsum (hm2 x)).symm
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hpos] with x hx
        refine lintegral_congr fun t ↦ ?_
        rw [ENNReal.tsum_mul_right, tsum_jumpDensity fun u _ ↦ (hx n u).le]

/-- The process moves between neighbours. -/
theorem IsJumpProcess.ae_mem_nbrs [IsProbabilityMeasure μ] (h : IsJumpProcess T μ Λ X S q)
    (hq : IsRate q) (hT : ∀ v, (T.nbrs v).Nonempty)
    (hpos : ∀ᵐ x ∂μ, ∀ n u, 0 < q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n u) :
    ∀ᵐ x ∂μ, ∀ n, X (n + 1) x ∈ T.nbrs (X n x) := by
  classical
  have := T.countable
  rw [ae_all_iff]
  intro n
  have h1 : ∀ u, ∀ᵐ x ∂μ, X (n + 1) x = u → u ∈ T.nbrs (X n x) := by
    intro u
    have hn : Measurable fun h : 𝓛 × (ℕ → V) × (ℕ → ℝ) ↦ h.2.1 n :=
      (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
    have hB : MeasurableSet {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | u ∉ T.nbrs (h.2.1 n)} :=
      hn (.of_discrete (s := {w | u ∉ T.nbrs w}))
    have h2 := h.lintegral_step hq hT hpos n u
      (Φ := fun h _ ↦ {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | u ∉ T.nbrs (h.2.1 n)}.indicator 1 h)
      ((measurable_one.indicator hB).comp measurable_fst)
    have h3 : ∀ x, histMap Λ X S n x ∈ {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | u ∉ T.nbrs (h.2.1 n)} ↔
        u ∉ T.nbrs (X n x) := fun x ↦ by simp only [histMap, Set.mem_ofPred_eq, min_self]
    have h4 : ∫⁻ x, (∫⁻ t, jumpDensity T (X n x) (q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n) u t *
        {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | u ∉ T.nbrs (h.2.1 n)}.indicator 1 (histMap Λ X S n x)) ∂μ = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
      by_cases hx : u ∈ T.nbrs (X n x)
      · have h5 := Set.indicator_of_notMem (f := (1 : 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ≥0∞))
          fun h' ↦ (h3 x).1 h' hx
        simp only [h5, mul_zero, Pi.zero_apply]
      · have h5 : jumpDensity T (X n x) (q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n) u t = 0 := by
          rw [jumpDensity, Set.indicator_apply_eq_zero]
          intro _
          rw [if_neg hx, zero_mul, ENNReal.ofReal_zero]
        simp only [h5, zero_mul, Pi.zero_apply]
    have hE : MeasurableSet {x | X (n + 1) x = u} :=
      h.measurable_pos (n + 1) (measurableSet_singleton u)
    have hC : MeasurableSet {x | u ∉ T.nbrs (X n x)} :=
      h.measurable_pos n (.of_discrete (s := {w | u ∉ T.nbrs w}))
    have h5 : ∀ x, {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | u ∉ T.nbrs (h.2.1 n)}.indicator
        (1 : 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ≥0∞) (histMap Λ X S n x) =
          {x | u ∉ T.nbrs (X n x)}.indicator 1 x := fun x ↦ by
      by_cases hx : u ∈ T.nbrs (X n x)
      · have hx' : x ∉ {x | u ∉ T.nbrs (X n x)} := fun h' ↦ absurd hx h'
        rw [Set.indicator_of_notMem fun h' ↦ (h3 x).1 h' hx, Set.indicator_of_notMem hx']
      · rw [Set.indicator_of_mem ((h3 x).2 hx),
          Set.indicator_of_mem (show x ∈ {x | u ∉ T.nbrs (X n x)} from hx)]
        rfl
    simp only [h5] at h2 h4
    rw [h4, lintegral_indicator_one hC, Measure.restrict_apply hC] at h2
    rw [measure_eq_zero_iff_ae_notMem] at h2
    filter_upwards [h2] with x hx hxu
    by_contra h6
    exact hx ⟨h6, hxu⟩
  filter_upwards [ae_all_iff.2 h1] with x hx
  exact hx _ rfl

/-- **The joint density of the holding times along a path.** On the event that the first positions are
`x_0, …, x_n`, the holding times `S_0, …, S_{n-1}` have the joint density `pathDensity`. -/
theorem IsJumpProcess.lintegral_path [IsProbabilityMeasure μ] (h : IsJumpProcess T μ Λ X S q)
    (hq : IsRate q) (hT : ∀ v, (T.nbrs v).Nonempty)
    (hpos : ∀ᵐ x ∂μ, ∀ n u, 0 < q (Λ x) (fun k ↦ X k x) (fun k ↦ S k x) n u) {x : ℕ → V}
    (hx : x 0 = T.root) (n : ℕ) {F : 𝓛 → (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ y in {y | ∀ k ≤ n, X k y = x k}, F (Λ y) (fun k ↦ if k < n then S k y else 0) ∂μ =
      ∫⁻ y, (∫⋯∫⁻_range n, fun s ↦ pathDensity T q (Λ y) x n s * F (Λ y) s) 0 ∂μ := by
  induction n generalizing F with
  | zero =>
    have h1 : ({y | ∀ k ≤ 0, X k y = x k} : Set Ω) =ᵐ[μ] Set.univ := by
      refine eventuallyEq_univ.2 ?_
      filter_upwards [h.start] with y hy k hk
      obtain rfl : k = 0 := by omega
      rw [hx, hy]
    rw [setLIntegral_congr h1, setLIntegral_univ]
    refine lintegral_congr fun y ↦ ?_
    simp only [Finset.range_zero, lmarginal_empty, pathDensity, Finset.prod_empty, one_mul,
      Nat.not_lt_zero, if_false]
    rfl
  | succ n ih =>
    -- condition on the history up to the `n`-th jump
    set Φ : 𝓛 × (ℕ → V) × (ℕ → ℝ) → ℝ → ℝ≥0∞ := fun h t ↦
      {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | ∀ k ≤ n, h.2.1 k = x k}.indicator
        (fun h ↦ F h.1 (Function.update h.2.2 n t)) h with hΦ
    have hset : MeasurableSet {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | ∀ k ≤ n, h.2.1 k = x k} := by
      have h1 : {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | ∀ k ≤ n, h.2.1 k = x k} =
          ⋂ k ∈ Finset.Iic n, (fun h : 𝓛 × (ℕ → V) × (ℕ → ℝ) ↦ h.2.1 k) ⁻¹' {x k} := by
        ext h
        simp
      rw [h1]
      exact Finset.measurableSet_biInter _ fun k _ ↦ ((measurable_pi_apply k).comp
        (measurable_fst.comp measurable_snd)) (measurableSet_singleton _)
    have hupd0 : Measurable fun p : (ℕ → ℝ) × ℝ ↦ Function.update p.1 n p.2 := measurable_update'
    have hupd : Measurable fun p : (𝓛 × (ℕ → V) × (ℕ → ℝ)) × ℝ ↦
        F p.1.1 (Function.update p.1.2.2 n p.2) :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk (hupd0.comp
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))
    have hΦm : Measurable (Function.uncurry Φ) := by
      have h1 : Function.uncurry Φ = (Prod.fst ⁻¹' {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) |
          ∀ k ≤ n, h.2.1 k = x k}).indicator fun p : (𝓛 × (ℕ → V) × (ℕ → ℝ)) × ℝ ↦
            F p.1.1 (Function.update p.1.2.2 n p.2) := by
        funext p
        rfl
      rw [h1]
      exact hupd.indicator (measurable_fst hset)
    have hstep := h.lintegral_step hq hT hpos n (x (n + 1)) hΦm
    -- the event in terms of the history
    have hmem : ∀ y, histMap Λ X S n y ∈ {h : 𝓛 × (ℕ → V) × (ℕ → ℝ) | ∀ k ≤ n, h.2.1 k = x k} ↔
        ∀ k ≤ n, X k y = x k := fun y ↦ by
      refine forall₂_congr fun k hk ↦ ?_
      simp only [histMap, min_eq_left hk]
    have hupd' : ∀ y, Function.update (histMap Λ X S n y).2.2 n (S n y) =
        fun k ↦ if k < n + 1 then S k y else 0 := fun y ↦ by
      funext k
      rcases lt_trichotomy k n with hk | rfl | hk
      · rw [Function.update_of_ne hk.ne]
        simp only [histMap, if_pos hk, if_pos (hk.trans (Nat.lt_succ_self n))]
      · rw [Function.update_self, if_pos (Nat.lt_succ_self k)]
      · rw [Function.update_of_ne hk.ne']
        simp only [histMap, if_neg hk.not_gt, if_neg (by omega : ¬k < n + 1)]
    have hA : ∀ m, MeasurableSet {y | ∀ k ≤ m, X k y = x k} := fun m ↦ by
      have h1 : {y | ∀ k ≤ m, X k y = x k} = ⋂ k ∈ Finset.Iic m, X k ⁻¹' {x k} := by
        ext y
        simp
      rw [h1]
      exact Finset.measurableSet_biInter _ fun k _ ↦
        h.measurable_pos k (measurableSet_singleton _)
    have hB : MeasurableSet {y | X (n + 1) y = x (n + 1)} :=
      h.measurable_pos (n + 1) (measurableSet_singleton _)
    have hLHS : ∫⁻ y in {y | ∀ k ≤ n + 1, X k y = x k},
        F (Λ y) (fun k ↦ if k < n + 1 then S k y else 0) ∂μ =
          ∫⁻ y in {y | X (n + 1) y = x (n + 1)}, Φ (histMap Λ X S n y) (S n y) ∂μ := by
      rw [← lintegral_indicator (hA _), ← lintegral_indicator hB]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy1 : X (n + 1) y = x (n + 1)
      · rw [Set.indicator_of_mem (s := {y | X (n + 1) y = x (n + 1)}) hy1]
        by_cases hy2 : ∀ k ≤ n, X k y = x k
        · have hy3 : y ∈ {y | ∀ k ≤ n + 1, X k y = x k} := fun k hk ↦ by
            rcases Nat.le_succ_iff.1 hk with hk | rfl
            exacts [hy2 k hk, hy1]
          rw [Set.indicator_of_mem hy3]
          simp only [hΦ]
          rw [Set.indicator_of_mem ((hmem y).2 hy2), hupd']
          rfl
        · have hy3 : y ∉ {y | ∀ k ≤ n + 1, X k y = x k} := fun h' ↦
            hy2 fun k hk ↦ h' k (hk.trans (Nat.le_succ n))
          rw [Set.indicator_of_notMem hy3]
          simp only [hΦ]
          rw [Set.indicator_of_notMem fun h' ↦ hy2 ((hmem y).1 h')]
      · have hy3 : y ∉ {y | ∀ k ≤ n + 1, X k y = x k} := fun h' ↦ hy1 (h' (n + 1) le_rfl)
        rw [Set.indicator_of_notMem hy3,
          Set.indicator_of_notMem (s := {y | X (n + 1) y = x (n + 1)}) hy1]
    -- the function to which the induction hypothesis is applied
    set F' : 𝓛 → (ℕ → ℝ) → ℝ≥0∞ := fun lam s ↦
      ∫⁻ t, jumpDensity T (x n) (q lam x s n) (x (n + 1)) t * F lam (Function.update s n t) with hF'
    have hF'm : Measurable (Function.uncurry F') := by
      have h1 : Measurable fun p : (𝓛 × (ℕ → ℝ)) × ℝ ↦
          jumpDensity T (x n) (q p.1.1 x p.1.2 n) (x (n + 1)) p.2 *
            F p.1.1 (Function.update p.1.2 n p.2) := by
        have h2 : Measurable fun p : (𝓛 × (ℕ → ℝ)) × ℝ ↦ F p.1.1 (Function.update p.1.2 n p.2) :=
          hF.comp ((measurable_fst.comp measurable_fst).prodMk (hupd0.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        exact (measurable_jumpDensity (r := fun p : (𝓛 × (ℕ → ℝ)) × ℝ ↦ q p.1.1 x p.1.2 n)
          (fun u ↦ (hq.measurable_comp x n u).comp measurable_fst) _ _ measurable_snd).mul h2
      exact h1.lintegral_prod_right'
    have hRHS : ∫⁻ y, (∫⁻ t, jumpDensity T (X n y) (q (Λ y) (fun k ↦ X k y) (fun k ↦ S k y) n)
        (x (n + 1)) t * Φ (histMap Λ X S n y) t) ∂μ =
          ∫⁻ y in {y | ∀ k ≤ n, X k y = x k}, F' (Λ y) (fun k ↦ if k < n then S k y else 0) ∂μ := by
      rw [← lintegral_indicator (hA _)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : ∀ k ≤ n, X k y = x k
      · rw [Set.indicator_of_mem (s := {y | ∀ k ≤ n, X k y = x k}) hy]
        simp only [hF']
        refine lintegral_congr fun t ↦ ?_
        have h1 : q (Λ y) (fun k ↦ X k y) (fun k ↦ S k y) n =
            q (Λ y) x (fun k ↦ if k < n then S k y else 0) n :=
          hq.congr _ _ _ _ _ _ (fun k hk ↦ hy k hk) fun k hk ↦ by rw [if_pos hk]
        rw [h1, hy n le_rfl]
        congr 1
        simp only [hΦ]
        rw [Set.indicator_of_mem ((hmem y).2 hy)]
        rfl
      · rw [Set.indicator_of_notMem (s := {y | ∀ k ≤ n, X k y = x k}) hy]
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t ↦ ?_)
        simp only [hΦ]
        rw [Set.indicator_of_notMem fun h' ↦ hy ((hmem y).1 h'), mul_zero]
        rfl
    rw [hLHS, hstep, hRHS, ih hF'm]
    refine lintegral_congr fun y ↦ ?_
    -- integrate over the last holding time
    have hm : Measurable fun s ↦ pathDensity T q (Λ y) x (n + 1) s * F (Λ y) s :=
      ((measurable_pathDensity hq x (n + 1)).comp (measurable_const.prodMk measurable_id)).mul
        (hF.comp (measurable_const.prodMk measurable_id))
    rw [Finset.range_add_one, lmarginal_insert' _ hm Finset.notMem_range_self]
    congr 1
    funext s
    simp only [hF']
    have hm' : Measurable fun t ↦ jumpDensity T (x n) (q (Λ y) x s n) (x (n + 1)) t *
        F (Λ y) (Function.update s n t) :=
      (measurable_jumpDensity (r := fun _ : ℝ ↦ q (Λ y) x s n) (fun u ↦ measurable_const) _ _
        measurable_id).mul (hF.comp (measurable_const.prodMk (measurable_update s)))
    rw [← lintegral_const_mul _ hm']
    refine lintegral_congr fun t ↦ ?_
    have h1 : ∀ k < n, s k = Function.update s n t k := fun k hk ↦
      (Function.update_of_ne hk.ne _ _).symm
    rw [pathDensity_succ, ← pathDensity_congr hq _ _ h1, Function.update_self,
      ← hq.congr (Λ y) x x s _ n (fun _ _ ↦ rfl) h1, mul_assoc]

/-! ### The law of the positions and the holding times -/

section Uniqueness

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {X' : ℕ → Ω' → V} {S' : ℕ → Ω' → ℝ}

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The restriction of a path of positions and holding times to the first `n` jumps. -/
def cutPath (V : Type*) (n : ℕ) (p : (ℕ → V) × (ℕ → ℝ)) : (Finset.Iic n → V) × (ℕ → ℝ) :=
  (fun k ↦ p.1 k, fun k ↦ if k < n then p.2 k else 0)

omit [DiscreteMeasurableSpace V] in
theorem measurable_cutPath (n : ℕ) : Measurable (cutPath V n) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k ↦ ?_) (measurable_pi_iff.2 fun k ↦ ?_)
  · exact (measurable_pi_apply _).comp measurable_fst
  · by_cases hk : k < n
    · simp only [hk, if_true]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [hk, if_false]
      exact measurable_const

omit [DiscreteMeasurableSpace V] in
/-- The product σ-field is generated by the coordinates. -/
theorem prod_pi_le {m : MeasurableSpace ((ℕ → V) × (ℕ → ℝ))}
    (h1 : ∀ k, Measurable[m] fun p : (ℕ → V) × (ℕ → ℝ) ↦ p.1 k)
    (h2 : ∀ k, Measurable[m] fun p : (ℕ → V) × (ℕ → ℝ) ↦ p.2 k) :
    Prod.instMeasurableSpace ≤ m := by
  refine sup_le ?_ ?_
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact (h1 k).comap_le
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact (h2 k).comap_le

/-- The law of the holding times along a path. -/
theorem map_cutPath_apply (hX : ∀ n, Measurable (X n)) (hS : ∀ n, Measurable (S n)) {n : ℕ}
    {a : Finset.Iic n → V} {x : ℕ → V} (hx : ∀ k (hk : k ∈ Finset.Iic n), x k = a ⟨k, hk⟩)
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    ((μ.map fun y ↦ (fun n ↦ X n y, fun n ↦ S n y)).map (cutPath V n)) ({a} ×ˢ B) =
      ∫⁻ y in {y | ∀ k ≤ n, X k y = x k}, B.indicator 1 (fun k ↦ if k < n then S k y else 0) ∂μ := by
  have hm : Measurable fun y ↦ ((fun n ↦ X n y, fun n ↦ S n y) : (ℕ → V) × (ℕ → ℝ)) :=
    (measurable_pi_iff.2 hX).prodMk (measurable_pi_iff.2 hS)
  have hS1 : Measurable fun y ↦ (fun k ↦ if k < n then S k y else 0 : ℕ → ℝ) :=
    measurable_snd.comp ((measurable_cutPath (V := V) n).comp hm)
  have hBS : MeasurableSet {y | (fun k ↦ if k < n then S k y else 0 : ℕ → ℝ) ∈ B} := hS1 hB
  have h5 : ∀ y, B.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (fun k ↦ if k < n then S k y else 0) =
      {y | (fun k ↦ if k < n then S k y else 0 : ℕ → ℝ) ∈ B}.indicator 1 y := fun y ↦ rfl
  have hsB : MeasurableSet (({a} : Set (Finset.Iic n → V)) ×ˢ B) := (measurableSet_singleton _).prod hB
  simp only [h5]
  rw [lintegral_indicator_one hBS, Measure.restrict_apply hBS,
    Measure.map_apply (measurable_cutPath n) hsB, Measure.map_apply hm (measurable_cutPath n hsB)]
  congr 1
  ext y
  simp only [cutPath, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  rw [and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h6 k hk
    rw [hx k (Finset.mem_Iic.2 hk)]
    exact congrFun h6 ⟨k, Finset.mem_Iic.2 hk⟩
  · intro h6
    funext k
    rw [← hx k k.2]
    exact h6 k (Finset.mem_Iic.1 k.2)

/-- The law of the positions and the holding times is determined by the joint laws of the holding times
along all paths. -/
theorem map_eq_of_lintegral_path_eq [Countable V] [Nonempty V] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hX : ∀ n, Measurable (X n)) (hS : ∀ n, Measurable (S n))
    (hX' : ∀ n, Measurable (X' n)) (hS' : ∀ n, Measurable (S' n))
    (h : ∀ (n : ℕ) (x : ℕ → V) (F : (ℕ → ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ y in {y | ∀ k ≤ n, X k y = x k}, F (fun k ↦ if k < n then S k y else 0) ∂μ =
        ∫⁻ y in {y | ∀ k ≤ n, X' k y = x k}, F (fun k ↦ if k < n then S' k y else 0) ∂μ') :
    μ.map (fun y ↦ (fun n ↦ X n y, fun n ↦ S n y)) =
      μ'.map fun y ↦ (fun n ↦ X' n y, fun n ↦ S' n y) := by
  classical
  have hm : Measurable fun y ↦ ((fun n ↦ X n y, fun n ↦ S n y) : (ℕ → V) × (ℕ → ℝ)) :=
    (measurable_pi_iff.2 hX).prodMk (measurable_pi_iff.2 hS)
  have hm' : Measurable fun y ↦ ((fun n ↦ X' n y, fun n ↦ S' n y) : (ℕ → V) × (ℕ → ℝ)) :=
    (measurable_pi_iff.2 hX').prodMk (measurable_pi_iff.2 hS')
  have := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := μ') hm'.aemeasurable
  -- the laws of the paths up to the `n`-th jump
  have hcut : ∀ n, (μ.map fun y ↦ (fun n ↦ X n y, fun n ↦ S n y)).map (cutPath V n) =
      (μ'.map fun y ↦ (fun n ↦ X' n y, fun n ↦ S' n y)).map (cutPath V n) := by
    intro n
    have := Measure.isProbabilityMeasure_map (μ := μ.map fun y ↦ (fun n ↦ X n y, fun n ↦ S n y))
      (measurable_cutPath (V := V) n).aemeasurable
    refine Measure.ext_prod fun {A B} _ hB ↦ ?_
    have h1 : A ×ˢ B = ⋃ a : A, {(a : Finset.Iic n → V)} ×ˢ B := by
      ext p
      simp only [Set.mem_prod, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists, exists_and_left,
        exists_prop]
      constructor
      · exact fun h ↦ ⟨p.1, rfl, h⟩
      · rintro ⟨a, rfl, h⟩
        exact h
    have h2 : Pairwise (Function.onFun Disjoint fun a : A ↦ {(a : Finset.Iic n → V)} ×ˢ B) :=
      fun a b hab ↦ Set.Disjoint.set_prod_left (by simpa using fun h ↦ hab (Subtype.ext h)) _ _
    rw [h1, measure_iUnion h2 fun a ↦ (measurableSet_singleton _).prod hB,
      measure_iUnion h2 fun a ↦ (measurableSet_singleton _).prod hB]
    refine tsum_congr fun a ↦ ?_
    -- a single path
    obtain ⟨v⟩ := ‹Nonempty V›
    set x : ℕ → V := fun k ↦ if hk : k ∈ Finset.Iic n then a.1 ⟨k, hk⟩ else v with hx
    have h3 := h n x (B.indicator 1) (measurable_one.indicator hB)
    have hxa : ∀ k (hk : k ∈ Finset.Iic n), x k = a.1 ⟨k, hk⟩ := fun k hk ↦ by
      simp only [hx, dif_pos hk]
    rw [map_cutPath_apply hX hS hxa hB, map_cutPath_apply hX' hS' hxa hB, h3]
  -- the paths up to the `n`-th jump determine the law
  set C : Set (Set ((ℕ → V) × (ℕ → ℝ))) :=
    {E | ∃ n, ∃ D, MeasurableSet D ∧ cutPath V n ⁻¹' D = E} with hC
  have hmono : ∀ {n m : ℕ}, n ≤ m → ∃ g : (Finset.Iic m → V) × (ℕ → ℝ) → (Finset.Iic n → V) × (ℕ → ℝ),
      Measurable g ∧ cutPath V n = g ∘ cutPath V m := by
    intro n m hnm
    refine ⟨fun p ↦ (fun k ↦ p.1 ⟨k, Finset.mem_Iic.2 ((Finset.mem_Iic.1 k.2).trans hnm)⟩,
      fun k ↦ if k < n then p.2 k else 0), ?_, ?_⟩
    · refine Measurable.prodMk (measurable_pi_iff.2 fun k ↦ ?_) (measurable_pi_iff.2 fun k ↦ ?_)
      · exact (measurable_pi_apply _).comp measurable_fst
      · by_cases hk : k < n
        · simp only [hk, if_true]
          exact (measurable_pi_apply _).comp measurable_snd
        · simp only [hk, if_false]
          exact measurable_const
    · funext p
      refine Prod.ext rfl (funext fun k ↦ ?_)
      by_cases hk : k < n
      · simp only [cutPath, Function.comp_apply, hk, if_true, hk.trans_le hnm]
      · simp only [cutPath, Function.comp_apply, hk, if_false]
  have hlift : ∀ {n m : ℕ}, n ≤ m → ∀ D, MeasurableSet D → ∃ D', MeasurableSet D' ∧
      cutPath V m ⁻¹' D' = cutPath V n ⁻¹' D := fun hnm D hD ↦ by
    obtain ⟨g, hg, hg'⟩ := hmono hnm
    exact ⟨g ⁻¹' D, hg hD, by rw [hg', Set.preimage_comp]⟩
  refine ext_of_generate_finite C ?_ ?_ ?_ (by rw [measure_univ, measure_univ])
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have h2 : ∀ n, Measurable[MeasurableSpace.generateFrom C] (cutPath V n) := fun n D hD ↦
        MeasurableSpace.measurableSet_generateFrom ⟨n, D, hD, rfl⟩
      refine prod_pi_le (fun k ↦ ?_) fun k ↦ ?_
      · have h3 : (fun p : (ℕ → V) × (ℕ → ℝ) ↦ p.1 k) =
            (fun p : (Finset.Iic k → V) × (ℕ → ℝ) ↦ p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩) ∘
              cutPath V k := rfl
        rw [h3]
        exact ((measurable_pi_apply _).comp measurable_fst).comp (h2 k)
      · have h3 : (fun p : (ℕ → V) × (ℕ → ℝ) ↦ p.2 k) =
            (fun p : (Finset.Iic (k + 1) → V) × (ℕ → ℝ) ↦ p.2 k) ∘ cutPath V (k + 1) := by
          funext p
          simp only [cutPath, Function.comp_apply, Nat.lt_succ_self, if_true]
        rw [h3]
        exact ((measurable_pi_apply _).comp measurable_snd).comp (h2 (k + 1))
    · rintro _ ⟨n, D, hD, rfl⟩
      exact measurable_cutPath n hD
  · rintro _ ⟨n, D, hD, rfl⟩ _ ⟨m, D', hD', rfl⟩ _
    obtain ⟨E, hE, hE'⟩ := hlift (le_max_left n m) D hD
    obtain ⟨E', hE1, hE1'⟩ := hlift (le_max_right n m) D' hD'
    exact ⟨max n m, E ∩ E', hE.inter hE1, by rw [Set.preimage_inter, hE', hE1']⟩
  · rintro _ ⟨n, D, hD, rfl⟩
    have h1 := congrArg (fun ν ↦ ν D) (hcut n)
    beta_reduce at h1
    rwa [Measure.map_apply (measurable_cutPath n) hD, Measure.map_apply (measurable_cutPath n) hD]
      at h1

end Uniqueness

end RWRETrees
