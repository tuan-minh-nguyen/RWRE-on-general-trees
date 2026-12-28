module

public import RWRETrees.Markov.JumpPath

/-! # Existence of jump processes with rates that depend on the past

* `exists_isJumpProcess`: for a random parameter with a given law and for positive rates which depend on
  the parameter and on the past, a jump process with these rates exists. The proof uses the
  Ionescu-Tulcea theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Preorder
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] {𝓛 : Type*} [MeasurableSpace 𝓛]
  {T : RootedTree V} {q : 𝓛 → (ℕ → V) → (ℕ → ℝ) → ℕ → V → ℝ}

namespace JumpExistence

/-! ### The coordinates

A path is a sequence `y` in `𝓛 × ℝ × V`: the first entry of `y_1` is the parameter, the last entry of
`y_{n+1}` is the position after the `n`-th jump, and the second entry of `y_{n+2}` is the holding time at
this position. -/

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace 𝓛] in
/-- The parameter. -/
def param (y : ℕ → 𝓛 × ℝ × V) : 𝓛 := (y 1).1

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace 𝓛] in
/-- The position after the `n`-th jump. -/
def pos (n : ℕ) (y : ℕ → 𝓛 × ℝ × V) : V := (y (n + 1)).2.2

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace 𝓛] in
/-- The holding time after the `n`-th jump. -/
def time (n : ℕ) (y : ℕ → 𝓛 × ℝ × V) : ℝ := (y (n + 2)).2.1

omit [DiscreteMeasurableSpace V] in
theorem measurable_param : Measurable (param : (ℕ → 𝓛 × ℝ × V) → 𝓛) :=
  measurable_fst.comp (measurable_pi_apply 1)

omit [DiscreteMeasurableSpace V] in
theorem measurable_pos (n : ℕ) : Measurable (pos n : (ℕ → 𝓛 × ℝ × V) → V) :=
  (measurable_snd.comp measurable_snd).comp (measurable_pi_apply (n + 1))

omit [DiscreteMeasurableSpace V] in
theorem measurable_time (n : ℕ) : Measurable (time n : (ℕ → 𝓛 × ℝ × V) → ℝ) :=
  (measurable_fst.comp measurable_snd).comp (measurable_pi_apply (n + 2))

/-- The rates at the state `y` after the `n`-th jump. -/
def rate (q : 𝓛 → (ℕ → V) → (ℕ → ℝ) → ℕ → V → ℝ) (n : ℕ) (y : ℕ → 𝓛 × ℝ × V) (u : V) : ℝ :=
  q (param y) (fun k ↦ pos k y) (fun k ↦ time k y) n u

omit [DiscreteMeasurableSpace V] in
theorem measurable_rate (hq : IsRate q) (n : ℕ) (u : V) : Measurable fun y ↦ rate q n y u :=
  (hq.measurable n u).comp (measurable_param.prodMk ((measurable_pi_iff.2 measurable_pos).prodMk
    (measurable_pi_iff.2 measurable_time)))

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace 𝓛] in
theorem rate_congr [MeasurableSpace V] [MeasurableSpace 𝓛] (hq : IsRate q) {n : ℕ}
    {y y' : ℕ → 𝓛 × ℝ × V} (h : ∀ k ≤ n + 1, y k = y' k) : rate q n y = rate q n y' := by
  funext u
  rw [rate, rate, param, param, h 1 (by omega)]
  refine congrFun (hq.congr _ _ _ _ _ n (fun k hk ↦ ?_) fun k hk ↦ ?_) u
  · rw [pos, pos, h (k + 1) (by omega)]
  · rw [time, time, h (k + 2) (by omega)]

/-- The extension of a finite path by a constant. -/
def extend (d : 𝓛 × ℝ × V) (n : ℕ) (h : (i : Finset.Iic n) → 𝓛 × ℝ × V) (k : ℕ) : 𝓛 × ℝ × V :=
  if hk : k ∈ Finset.Iic n then h ⟨k, hk⟩ else d

omit [DiscreteMeasurableSpace V] in
theorem measurable_extend (d : 𝓛 × ℝ × V) (n : ℕ) : Measurable (extend d n) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  simp only [extend]
  split_ifs
  exacts [measurable_pi_apply _, measurable_const]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace 𝓛] in
theorem extend_frestrictLe (d : 𝓛 × ℝ × V) (n : ℕ) (y : ℕ → 𝓛 × ℝ × V) {k : ℕ} (hk : k ≤ n) :
    extend d n (frestrictLe (π := fun _ ↦ 𝓛 × ℝ × V) n y) k = y k := by
  rw [extend, dif_pos (Finset.mem_Iic.2 hk), frestrictLe_apply]

/-! ### The kernels -/

/-- The reference measure for the density of the holding time and the next position. -/
noncomputable def baseMeasure (V : Type*) [MeasurableSpace V] (lam₀ : 𝓛) : Measure (𝓛 × ℝ × V) :=
  (Measure.dirac lam₀).prod (volume.prod Measure.count)

/-- The density of the holding time and the next position. -/
noncomputable def density (T : RootedTree V) (q : 𝓛 → (ℕ → V) → (ℕ → ℝ) → ℕ → V → ℝ) (n : ℕ)
    (y : ℕ → 𝓛 × ℝ × V) (e : 𝓛 × ℝ × V) : ℝ≥0∞ :=
  jumpDensity T (pos n y) (rate q n y) e.2.2 e.2.1

theorem measurable_density (T : RootedTree V) (hq : IsRate q) (n : ℕ) :
    Measurable fun p : (ℕ → 𝓛 × ℝ × V) × (𝓛 × ℝ × V) ↦ density T q n p.1 p.2 := by
  have := T.countable
  have h1 : Measurable fun p : (((ℕ → 𝓛 × ℝ × V) × ℝ) × V) × V ↦
      jumpDensity T p.2 (rate q n p.1.1.1) p.1.2 p.1.1.2 := by
    refine measurable_from_prod_countable_left fun v ↦ measurable_from_prod_countable_left fun u ↦ ?_
    exact measurable_jumpDensity (r := fun p : (ℕ → 𝓛 × ℝ × V) × ℝ ↦ rate q n p.1)
      (fun u ↦ (measurable_rate hq n u).comp measurable_fst) v u measurable_snd
  have h2 : Measurable fun p : (ℕ → 𝓛 × ℝ × V) × (𝓛 × ℝ × V) ↦
      (((p.1, p.2.2.1), p.2.2.2), pos n p.1) :=
    ((measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_pos n).comp measurable_fst)
  have h3 := h1.comp h2
  simpa only [Function.comp_def, density] using h3

theorem measurable_density_right (T : RootedTree V) (hq : IsRate q) (n : ℕ) (y : ℕ → 𝓛 × ℝ × V) :
    Measurable fun e ↦ density T q n y e := by
  have h1 := (measurable_density T hq n).comp (measurable_prodMk_left (x := y))
  simpa only [Function.comp_def] using h1

/-- The states at which the rates of all neighbours are positive. -/
def goodSet (T : RootedTree V) (q : 𝓛 → (ℕ → V) → (ℕ → ℝ) → ℕ → V → ℝ) (n : ℕ) :
    Set (ℕ → 𝓛 × ℝ × V) := {y | ∀ u ∈ T.nbrs (pos n y), 0 < rate q n y u}

theorem measurableSet_goodSet (T : RootedTree V) (hq : IsRate q) (n : ℕ) :
    MeasurableSet (goodSet T q n) := by
  have := T.countable
  have h1 : goodSet T q n = ⋃ v, (pos n ⁻¹' {v}) ∩ ⋂ u ∈ T.nbrs v, {y | 0 < rate q n y u} := by
    ext y
    simp [goodSet]
  rw [h1]
  exact MeasurableSet.iUnion fun v ↦ (measurable_pos n (measurableSet_singleton v)).inter
    (Finset.measurableSet_biInter _ fun u _ ↦ measurableSet_lt measurable_const (measurable_rate hq n u))

omit [DiscreteMeasurableSpace V] in
theorem sFinite_baseMeasure [Countable V] (lam₀ : 𝓛) : SFinite (baseMeasure V lam₀) := by
  unfold baseMeasure
  infer_instance

omit [DiscreteMeasurableSpace V] in
/-- Integrals with respect to the reference measure. -/
theorem lintegral_baseMeasure [Countable V] [MeasurableSingletonClass V] (lam₀ : 𝓛)
    {f : 𝓛 × ℝ × V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ e, f e ∂baseMeasure V lam₀ = ∫⁻ t, ∑' u, f (lam₀, t, u) := by
  have h1 : Measurable fun p : ℝ × V ↦ f (lam₀, p) := hf.comp measurable_prodMk_left
  rw [baseMeasure, lintegral_prod _ hf.aemeasurable, lintegral_dirac' _ hf.lintegral_prod_right',
    lintegral_prod _ h1.aemeasurable]
  exact lintegral_congr fun t ↦ lintegral_count _

variable (T) in
/-- The mass of the density is one if the rates are positive. -/
theorem lintegral_density (hq : IsRate q) (hT : ∀ v, (T.nbrs v).Nonempty) (lam₀ : 𝓛) {n : ℕ}
    {y : ℕ → 𝓛 × ℝ × V} (hy : y ∈ goodSet T q n) :
    ∫⁻ e, density T q n y e ∂baseMeasure V lam₀ = 1 := by
  have := T.countable
  rw [lintegral_baseMeasure lam₀ (measurable_density_right T hq n y)]
  simp only [density]
  have h1 : ∀ t, ∑' u, jumpDensity T (pos n y) (rate q n y) u t = _ := fun t ↦
    tsum_jumpDensity (fun u hu ↦ (hy u hu).le) t
  simp only [h1]
  have hR : 0 < ∑ w ∈ T.nbrs (pos n y), rate q n y w := Finset.sum_pos hy (hT _)
  have h2 := lintegral_exp_tail hR.le hR le_rfl
  rwa [Set.inter_self, mul_zero, neg_zero, Real.exp_zero, mul_one, div_self hR.ne',
    ENNReal.ofReal_one] at h2

/-- The mass of the event that the next position is `u` and the holding time is larger than `t`. -/
theorem setLIntegral_density (T : RootedTree V) (hq : IsRate q) (hT : ∀ v, (T.nbrs v).Nonempty)
    (lam₀ : 𝓛) {n : ℕ} {y : ℕ → 𝓛 × ℝ × V} (hy : y ∈ goodSet T q n) (u : V) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ e in {e : 𝓛 × ℝ × V | e.2.2 = u ∧ t < e.2.1}, density T q n y e ∂baseMeasure V lam₀ =
      ENNReal.ofReal (jumpTail T (pos n y) (rate q n y) u t) := by
  classical
  have := T.countable
  have hB : MeasurableSet {e : 𝓛 × ℝ × V | e.2.2 = u ∧ t < e.2.1} :=
    ((measurable_snd.comp measurable_snd) (measurableSet_singleton u)).inter
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  rw [← lintegral_indicator hB, lintegral_baseMeasure lam₀ ((measurable_density_right T hq n y).indicator hB)]
  have hR : 0 < ∑ w ∈ T.nbrs (pos n y), rate q n y w := Finset.sum_pos hy (hT _)
  have ha : 0 ≤ if u ∈ T.nbrs (pos n y) then rate q n y u else 0 := by
    split_ifs with hu
    exacts [(hy u hu).le, le_rfl]
  have h1 := lintegral_exp_tail ha hR ht
  have h2 : (if u ∈ T.nbrs (pos n y) then rate q n y u else 0) / (∑ w ∈ T.nbrs (pos n y), rate q n y w) *
      Real.exp (-((∑ w ∈ T.nbrs (pos n y), rate q n y w) * t)) =
        jumpTail T (pos n y) (rate q n y) u t := by
    rw [jumpTail]
    split_ifs
    · rfl
    · rw [zero_div, zero_mul]
  rw [← h2, ← h1]
  refine lintegral_congr fun s ↦ ?_
  rw [tsum_eq_single u]
  · by_cases hs : t < s
    · have h3 : ((lam₀, s, u) : 𝓛 × ℝ × V) ∈ {e : 𝓛 × ℝ × V | e.2.2 = u ∧ t < e.2.1} := ⟨rfl, hs⟩
      have h4 : s ∈ Set.Ioi 0 ∩ Set.Ioi t := ⟨ht.trans_lt hs, hs⟩
      rw [Set.indicator_of_mem h3, Set.indicator_of_mem h4, density, jumpDensity,
        Set.indicator_of_mem h4.1]
    · rw [Set.indicator_of_notMem fun h ↦ hs h.2, Set.indicator_of_notMem fun h ↦ hs h.2]
  · intro v hv
    exact Set.indicator_of_notMem (fun h ↦ hv h.1) _

/-- The kernel for the parameter and the starting point. -/
noncomputable def startKernel (T : RootedTree V) (Q : Measure 𝓛) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → 𝓛 × ℝ × V) (𝓛 × ℝ × V) :=
  Kernel.const _ (Q.map fun lam ↦ (lam, 1, T.root))

open scoped Classical in
/-- The kernel for the holding time after the `n`-th jump and the next position. -/
noncomputable def stepKernel (T : RootedTree V) (hq : IsRate q) (d : 𝓛 × ℝ × V) (n : ℕ) :
    Kernel ((i : Finset.Iic (n + 1)) → 𝓛 × ℝ × V) (𝓛 × ℝ × V) :=
  have := T.countable
  have := sFinite_baseMeasure (V := V) d.1
  Kernel.piecewise (measurable_extend d (n + 1) (measurableSet_goodSet T hq n))
    (Kernel.withDensity (Kernel.const _ (baseMeasure V d.1))
      fun h ↦ density T q n (extend d (n + 1) h))
    (Kernel.const _ (Measure.dirac (d.1, 1, T.root)))

theorem measurable_extend_density (T : RootedTree V) (hq : IsRate q) (d : 𝓛 × ℝ × V) (n : ℕ) :
    Measurable (Function.uncurry fun (h : (i : Finset.Iic (n + 1)) → 𝓛 × ℝ × V) ↦
      density T q n (extend d (n + 1) h)) := by
  have h1 : Measurable fun p : ((i : Finset.Iic (n + 1)) → 𝓛 × ℝ × V) × (𝓛 × ℝ × V) ↦
      (extend d (n + 1) p.1, p.2) := ((measurable_extend d (n + 1)).comp measurable_fst).prodMk
    measurable_snd
  have h2 := (measurable_density T hq n).comp h1
  simpa only [Function.comp_def, Function.uncurry_def] using h2

open scoped Classical in
theorem stepKernel_of_mem (hq : IsRate q) (d : 𝓛 × ℝ × V) (n : ℕ)
    {h : (i : Finset.Iic (n + 1)) → 𝓛 × ℝ × V} (hh : extend d (n + 1) h ∈ goodSet T q n)
    (B : Set (𝓛 × ℝ × V)) : stepKernel T hq d n h B =
      ∫⁻ e in B, density T q n (extend d (n + 1) h) e ∂baseMeasure V d.1 := by
  have := T.countable
  have := sFinite_baseMeasure (V := V) d.1
  rw [stepKernel, Kernel.piecewise_apply, if_pos (show h ∈ extend d (n + 1) ⁻¹' goodSet T q n from hh),
    Kernel.withDensity_apply' _ (measurable_extend_density T hq d n), Kernel.const_apply]

open scoped Classical in
theorem stepKernel_of_notMem (hq : IsRate q) (d : 𝓛 × ℝ × V) (n : ℕ)
    {h : (i : Finset.Iic (n + 1)) → 𝓛 × ℝ × V} (hh : extend d (n + 1) h ∉ goodSet T q n) :
    stepKernel T hq d n h = Measure.dirac (d.1, 1, T.root) := by
  rw [stepKernel, Kernel.piecewise_apply,
    if_neg (show h ∉ extend d (n + 1) ⁻¹' goodSet T q n from hh), Kernel.const_apply]

theorem isMarkovKernel_stepKernel (hq : IsRate q) (hT : ∀ v, (T.nbrs v).Nonempty) (d : 𝓛 × ℝ × V)
    (n : ℕ) : IsMarkovKernel (stepKernel T hq d n) := by
  refine ⟨fun h ↦ ⟨?_⟩⟩
  by_cases hh : extend d (n + 1) h ∈ goodSet T q n
  · rw [stepKernel_of_mem hq d n hh, Measure.restrict_univ]
    exact lintegral_density T hq hT d.1 hh
  · rw [stepKernel_of_notMem hq d n hh]
    exact measure_univ

/-- The kernels of the construction. -/
noncomputable def kernel (T : RootedTree V) (Q : Measure 𝓛) (hq : IsRate q) (d : 𝓛 × ℝ × V) :
    ∀ n : ℕ, Kernel ((i : Finset.Iic n) → 𝓛 × ℝ × V) (𝓛 × ℝ × V)
  | 0 => startKernel T Q 0
  | n + 1 => stepKernel T hq d n

theorem isMarkovKernel_kernel (Q : Measure 𝓛) [IsProbabilityMeasure Q] (hq : IsRate q)
    (hT : ∀ v, (T.nbrs v).Nonempty) (d : 𝓛 × ℝ × V) (n : ℕ) :
    IsMarkovKernel (kernel T Q hq d n) := by
  cases n with
  | zero =>
    have : IsProbabilityMeasure (Q.map fun lam ↦ ((lam, 1, T.root) : 𝓛 × ℝ × V)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    exact ⟨fun h ↦ this⟩
  | succ n => exact isMarkovKernel_stepKernel hq hT d n

end JumpExistence

open JumpExistence

/-- The conditional probabilities of a jump process are functions of the history. -/
theorem measurable_jumpTail_hist (T : RootedTree V) (hq : IsRate q) (n : ℕ) (u : V) (t : ℝ) :
    Measurable fun h : 𝓛 × (ℕ → V) × (ℕ → ℝ) ↦ jumpTail T (h.2.1 n) (q h.1 h.2.1 h.2.2 n) u t := by
  classical
  have := T.countable
  have h1 : Measurable fun p : (𝓛 × (ℕ → V) × (ℕ → ℝ)) × V ↦
      jumpTail T p.2 (q p.1.1 p.1.2.1 p.1.2.2 n) u t := by
    refine measurable_from_prod_countable_left fun v ↦ ?_
    simp only [jumpTail]
    split_ifs
    · have h2 : Measurable fun h : 𝓛 × (ℕ → V) × (ℕ → ℝ) ↦
          ∑ w ∈ T.nbrs v, q h.1 h.2.1 h.2.2 n w :=
        Finset.measurable_fun_sum _ fun w _ ↦ hq.measurable n w
      exact ((hq.measurable n u).div h2).mul (h2.mul_const t).neg.exp
    · exact measurable_const
  exact h1.comp (measurable_id.prodMk
    ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))

/-- **Existence of jump processes.** Let `Q` be the law of the random parameter, and let `q` be rates which
are positive for almost every value of the parameter and for all pasts with positive holding times. Then
there is a jump process with these rates. -/
theorem exists_isJumpProcess (T : RootedTree V) (hT : ∀ v, (T.nbrs v).Nonempty) (Q : Measure 𝓛)
    [IsProbabilityMeasure Q] (hq : IsRate q)
    (hpos : ∀ᵐ lam ∂Q, ∀ (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ), (∀ k < n, 0 < s k) → ∀ u, 0 < q lam x s n u) :
    ∃ μ : Measure (ℕ → 𝓛 × ℝ × V), IsProbabilityMeasure μ ∧ μ.map param = Q ∧
      IsJumpProcess T μ param pos time q := by
  classical
  have := T.countable
  obtain ⟨lam₀⟩ : Nonempty 𝓛 := nonempty_of_isProbabilityMeasure Q
  set d : 𝓛 × ℝ × V := (lam₀, 1, T.root) with hd
  set κ := kernel T Q hq d with hκ
  have hκm : ∀ n, IsMarkovKernel (κ n) := isMarkovKernel_kernel Q hq hT d
  set μ : Measure (ℕ → 𝓛 × ℝ × V) :=
    Kernel.traj (X := fun _ ↦ 𝓛 × ℝ × V) κ 0 (fun _ ↦ d) with hμ
  have hμp : IsProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  -- the law of the parameter and of the starting point
  have h1 : μ.map (fun y ↦ y 1) = Q.map fun lam ↦ (lam, 1, T.root) := by
    have h2 := Kernel.map_traj_succ_self (X := fun _ ↦ 𝓛 × ℝ × V) (κ := κ) (a := 0)
    have h3 := congrArg (fun η ↦ η (fun _ ↦ d)) h2
    beta_reduce at h3
    rw [Kernel.map_apply _ (by fun_prop)] at h3
    exact h3
  have hy1 : Measurable fun y : ℕ → 𝓛 × ℝ × V ↦ y 1 := measurable_pi_apply 1
  have hparam : μ.map param = Q := by
    have h2 : (param : (ℕ → 𝓛 × ℝ × V) → 𝓛) = Prod.fst ∘ fun y ↦ y 1 := rfl
    rw [h2, ← Measure.map_map measurable_fst hy1, h1, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  have hstart : ∀ᵐ y ∂μ, pos 0 y = T.root := by
    have h2 : ∀ᵐ e ∂μ.map (fun y ↦ y 1), e.2.2 = T.root := by
      rw [h1]
      refine (ae_map_iff (by fun_prop) ?_).2 (Eventually.of_forall fun lam ↦ rfl)
      exact (measurable_snd.comp measurable_snd) (measurableSet_singleton T.root)
    exact ae_of_ae_map hy1.aemeasurable h2
  -- the conditional law of the next entry
  have hcond : ∀ (n : ℕ) {B : Set (𝓛 × ℝ × V)}, MeasurableSet B →
      μ⟦(fun y ↦ y (n + 1)) ⁻¹' B | Filtration.piLE (X := fun _ ↦ 𝓛 × ℝ × V) n⟧ =ᵐ[μ]
        fun y ↦ (κ n (frestrictLe (π := fun _ ↦ 𝓛 × ℝ × V) n y)).real B := by
    intro n B hB
    have hyn : Measurable fun y : ℕ → 𝓛 × ℝ × V ↦ y (n + 1) := measurable_pi_apply (n + 1)
    have h2 := Kernel.condExp_traj (X := fun _ ↦ 𝓛 × ℝ × V) (κ := κ) (Nat.zero_le n)
      (x₀ := fun _ ↦ d) (f := ((fun y ↦ y (n + 1)) ⁻¹' B).indicator fun _ ↦ (1 : ℝ))
      ((integrable_const _).indicator (hyn hB))
    refine h2.trans (Eventually.of_forall fun y ↦ ?_)
    have h3 := congrArg (fun η ↦ η (frestrictLe (π := fun _ ↦ 𝓛 × ℝ × V) n y))
      (Kernel.map_traj_succ_self (X := fun _ ↦ 𝓛 × ℝ × V) (κ := κ) (a := n))
    beta_reduce at h3
    rw [Kernel.map_apply _ hyn] at h3
    beta_reduce
    rw [← h3, integral_indicator_const _ (hyn hB), smul_eq_mul, mul_one, Measure.real, Measure.real,
      Measure.map_apply hyn hB]
  -- the holding times are positive
  have htime : ∀ᵐ y ∂μ, ∀ n, 0 < time n y := by
    rw [ae_all_iff]
    intro n
    have hB : MeasurableSet {e : 𝓛 × ℝ × V | ¬0 < e.2.1} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).compl
    have hyn : Measurable fun y : ℕ → 𝓛 × ℝ × V ↦ y (n + 1 + 1) := measurable_pi_apply _
    have h2 : ∀ h, κ (n + 1) h {e : 𝓛 × ℝ × V | ¬0 < e.2.1} = 0 := by
      intro h
      change stepKernel T hq d n h _ = 0
      by_cases hh : extend d (n + 1) h ∈ goodSet T q n
      · rw [stepKernel_of_mem hq d n hh]
        refine setLIntegral_eq_zero hB fun e he ↦ ?_
        rw [density, jumpDensity, Set.indicator_of_notMem (show e.2.1 ∉ Set.Ioi 0 from he)]
        rfl
      · rw [stepKernel_of_notMem hq d n hh, Measure.dirac_apply' _ hB, Set.indicator_of_notMem]
        simp
    have h3 := hcond (n + 1) hB
    have h4 : ∫ y, ((fun y : ℕ → 𝓛 × ℝ × V ↦ y (n + 1 + 1)) ⁻¹' {e | ¬0 < e.2.1}).indicator
        (fun _ ↦ (1 : ℝ)) y ∂μ = 0 := by
      have h5 : (fun y ↦ (κ (n + 1) (frestrictLe (π := fun _ ↦ 𝓛 × ℝ × V) (n + 1) y)).real
          {e : 𝓛 × ℝ × V | ¬0 < e.2.1}) = fun _ ↦ 0 := funext fun y ↦ by
        rw [Measure.real, h2, ENNReal.toReal_zero]
      rw [← integral_condExp (Filtration.piLE (X := fun _ ↦ 𝓛 × ℝ × V) |>.le (n + 1)),
        integral_congr_ae h3, h5, integral_zero]
    rw [integral_indicator_const _ (hyn hB), smul_eq_mul, mul_one, measureReal_eq_zero_iff] at h4
    exact h4
  -- the rates are positive
  have hgood : ∀ᵐ y ∂μ, ∀ n, y ∈ goodSet T q n := by
    have h2 : ∀ᵐ y ∂μ, ∀ (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ), (∀ k < n, 0 < s k) →
        ∀ u, 0 < q (param y) x s n u := by
      rw [← hparam] at hpos
      exact ae_of_ae_map measurable_param.aemeasurable hpos
    filter_upwards [h2, htime] with y hy hy' n u _
    exact hy _ _ n (fun k _ ↦ hy' k) u
  refine ⟨μ, hμp, hparam, measurable_param, measurable_pos, measurable_time, hstart, htime,
    fun n u t ht ↦ ?_⟩
  set B : Set (𝓛 × ℝ × V) := {e | e.2.2 = u ∧ t < e.2.1} with hBdef
  have hB : MeasurableSet B := ((measurable_snd.comp measurable_snd) (measurableSet_singleton u)).inter
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  -- the conditional probability given all entries up to `n + 1`
  have h2 : μ⟦(fun y ↦ y (n + 1 + 1)) ⁻¹' B | Filtration.piLE (X := fun _ ↦ 𝓛 × ℝ × V) (n + 1)⟧ =ᵐ[μ]
      fun y ↦ jumpTail T (pos n y) (rate q n y) u t := by
    refine (hcond (n + 1) hB).trans ?_
    filter_upwards [hgood] with y hy
    have h3 : ∀ k ≤ n + 1, extend d (n + 1) (frestrictLe (π := fun _ ↦ 𝓛 × ℝ × V) (n + 1) y) k = y k :=
      fun k hk ↦ extend_frestrictLe d (n + 1) y hk
    have h4 : pos n (extend d (n + 1) (frestrictLe (π := fun _ ↦ 𝓛 × ℝ × V) (n + 1) y)) = pos n y := by
      rw [pos, pos, h3 (n + 1) le_rfl]
    have h5 := rate_congr hq h3
    have h6 : extend d (n + 1) (frestrictLe (π := fun _ ↦ 𝓛 × ℝ × V) (n + 1) y) ∈ goodSet T q n := by
      intro u hu
      rw [h4] at hu
      rw [h5]
      exact hy n u hu
    have h7 : 0 ≤ jumpTail T (pos n y) (rate q n y) u t := by
      rw [jumpTail]
      split_ifs with hu
      · exact mul_nonneg (div_nonneg (hy n u hu).le (Finset.sum_nonneg fun w hw ↦ (hy n w hw).le))
          (Real.exp_pos _).le
      · exact le_rfl
    change (stepKernel T hq d n _).real B = _
    rw [Measure.real, stepKernel_of_mem hq d n h6, setLIntegral_density T hq hT d.1 h6 u ht, h4, h5,
      ENNReal.toReal_ofReal h7]
  -- it is a function of the history
  have hcoord : ∀ k ≤ n + 1, Measurable[Filtration.piLE (X := fun _ ↦ 𝓛 × ℝ × V) (n + 1)]
      fun y : ℕ → 𝓛 × ℝ × V ↦ y k := fun k hk ↦ by
    have h3 : (fun y : ℕ → 𝓛 × ℝ × V ↦ y k) =
        (fun h : (i : Set.Iic (n + 1)) → 𝓛 × ℝ × V ↦ h ⟨k, hk⟩) ∘
          restrictLe (π := fun _ ↦ 𝓛 × ℝ × V) (n + 1) := rfl
    rw [h3]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have hle : MeasurableSpace.comap (param : (ℕ → 𝓛 × ℝ × V) → 𝓛) inferInstance ⊔
      jumpHistory (pos : ℕ → (ℕ → 𝓛 × ℝ × V) → V) time n ≤
        Filtration.piLE (X := fun _ ↦ 𝓛 × ℝ × V) (n + 1) := by
    refine sup_le ?_ (sup_le (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun k hk ↦ ?_))
    · exact (measurable_fst.comp (hcoord 1 (by omega))).comap_le
    · have hk' := Finset.mem_Iic.1 hk
      exact ((measurable_snd.comp measurable_snd).comp (hcoord (k + 1) (by omega))).comap_le
    · have hk' := Finset.mem_Iio.1 hk
      exact ((measurable_fst.comp measurable_snd).comp (hcoord (k + 2) (by omega))).comap_le
  have hJ : Measurable[MeasurableSpace.comap (param : (ℕ → 𝓛 × ℝ × V) → 𝓛) inferInstance ⊔
      jumpHistory (pos : ℕ → (ℕ → 𝓛 × ℝ × V) → V) time n]
        fun y ↦ jumpTail T (pos n y) (rate q n y) u t := by
    rw [← comap_histMap]
    have h3 : (fun y ↦ jumpTail T (pos n y) (rate q n y) u t) =
        (fun h : 𝓛 × (ℕ → V) × (ℕ → ℝ) ↦ jumpTail T (h.2.1 n) (q h.1 h.2.1 h.2.2 n) u t) ∘
          histMap param pos time n := by
      funext y
      have h4 : q (histMap param pos time n y).1 (histMap param pos time n y).2.1
          (histMap param pos time n y).2.2 n = rate q n y := by
        funext w
        exact congrFun (hq.congr _ _ _ _ _ _ (fun k hk ↦ by simp only [histMap, min_eq_left hk])
          fun k hk ↦ by simp only [histMap, if_pos hk]) w
      simp only [Function.comp_apply]
      rw [h4]
      simp only [histMap, min_self]
    rw [h3]
    exact (measurable_jumpTail_hist T hq n u t).comp (comap_measurable _)
  have hint : Integrable (fun y ↦ jumpTail T (pos n y) (rate q n y) u t) μ :=
    integrable_condExp.congr h2
  have hle' := hle.trans (Filtration.piLE (X := fun _ ↦ 𝓛 × ℝ × V) |>.le (n + 1))
  refine (condExp_condExp_of_le hle (Filtration.piLE (X := fun _ ↦ 𝓛 × ℝ × V) |>.le (n + 1))).symm.trans
    ((condExp_congr_ae h2).trans ?_)
  rw [condExp_of_stronglyMeasurable hle' hJ.stronglyMeasurable hint]
  rfl

end RWRETrees
