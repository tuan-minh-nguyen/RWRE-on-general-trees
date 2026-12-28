module

public import RWRETrees.RandomEnv.Independence
public import RWRETrees.Reinforced.Mixture
public import RWRETrees.Tree.Edge

/-! # Lemma 7.2 on the time-changed vertex-reinforced jump process

* `IsMixedJumpProcess T ℓ P Λ X S`: the random variables `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})`, `v ≠ ρ`, are
  independent and, given these random variables, the process with the positions `X` and the holding
  times `S` is a Markov jump process with the rates in Lemma 7.2.
* `IsVRJP.map_timeChange_eq`: Lemma 7.2. The time-changed vertex-reinforced jump process has the same law
  as this mixture of Markov jump processes.
* `IsVRJP.measure_cyl_eq`: the probabilities of the paths of the discrete-time process associated with the
  vertex-reinforced jump process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {ℓ : V → ℝ}

open scoped Classical in
/-- The values of the random variables `Λ_v`, `v ≠ ρ`, extended by the value `1` at the root. The value at
the root is not used. -/
noncomputable def extendEdge (T : RootedTree V) (lam : T.Edge → ℝ) (v : V) : ℝ :=
  if h : v ≠ T.root then lam ⟨v, h⟩ else 1

theorem extendEdge_of_ne (lam : T.Edge → ℝ) {v : V} (h : v ≠ T.root) :
    extendEdge T lam v = lam ⟨v, h⟩ := by
  classical
  exact dif_pos h

theorem extendEdge_root (lam : T.Edge → ℝ) : extendEdge T lam T.root = 1 := by
  classical
  exact dif_neg fun h ↦ h rfl

theorem measurable_extendEdge (T : RootedTree V) : Measurable (extendEdge T) := by
  refine measurable_pi_iff.2 fun v ↦ ?_
  by_cases h : v = T.root
  · subst h
    simp only [extendEdge_root]
    exact measurable_const
  · simp only [extendEdge_of_ne _ h]
    exact measurable_pi_apply _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The random variables `Λ_v`, `v ≠ ρ`, are independent, and `Λ_v` has the inverse Gaussian distribution
`IG(1, ℓ_v ℓ_{v⁻¹})`. -/
structure IsIGFamily (T : RootedTree V) (ℓ : V → ℝ) (P : Measure Ω) (Λ : T.Edge → Ω → ℝ) : Prop where
  measurable : ∀ e, Measurable (Λ e)
  indep : iIndepFun Λ P
  law : ∀ e : T.Edge, P.map (Λ e) = invGaussian 1 (ℓ e * ℓ (T.parent e))

namespace IsIGFamily

variable {Λ : T.Edge → Ω → ℝ}

theorem measurable_extend (h : IsIGFamily T ℓ P Λ) :
    Measurable fun ω ↦ extendEdge T fun e ↦ Λ e ω :=
  (measurable_extendEdge T).comp (measurable_pi_iff.2 h.measurable)

theorem indep_extend (h : IsIGFamily T ℓ P Λ) :
    iIndepFun (fun v ω ↦ extendEdge T (fun e ↦ Λ e ω) v) P := by
  classical
  have := h.indep.isProbabilityMeasure
  by_cases hE : Nonempty T.Edge
  · obtain ⟨e₀⟩ := hE
    refine iIndepFun_comp_injOn h.indep (J := {v | v ≠ T.root})
      (f := fun v ↦ if h : v ≠ T.root then ⟨v, h⟩ else e₀) (fun u hu v hv huv ↦ ?_)
      (φ := fun _ y ↦ y) (fun _ ↦ measurable_id) (fun v hv ↦ ?_) (c := fun _ ↦ 1) fun v hv ↦ ?_
    · simp only [dif_pos (show u ≠ T.root from hu), dif_pos (show v ≠ T.root from hv)] at huv
      exact congrArg Subtype.val huv
    · funext ω
      simp only [dif_pos (show v ≠ T.root from hv), extendEdge_of_ne _ (show v ≠ T.root from hv)]
    · funext ω
      have hv' : v = T.root := by simpa using hv
      rw [hv', extendEdge_root]
  · -- a tree without edges
    have h1 : ∀ v, v = T.root := fun v ↦ by
      by_contra hv
      exact hE ⟨⟨v, hv⟩⟩
    have h2 : (fun v ω ↦ extendEdge T (fun e ↦ Λ e ω) v) = fun (_ : V) (_ : Ω) ↦ (1 : ℝ) := by
      funext v ω
      rw [h1 v, extendEdge_root]
    rw [h2]
    have : Subsingleton V := ⟨fun u v ↦ (h1 u).trans (h1 v).symm⟩
    exact iIndepFun.of_subsingleton

theorem ae_pos (h : IsIGFamily T ℓ P Λ) : ∀ᵐ ω ∂P, ∀ v, 0 < extendEdge T (fun e ↦ Λ e ω) v := by
  have := T.countable
  rw [ae_all_iff]
  intro v
  by_cases hv : v = T.root
  · subst hv
    simp only [extendEdge_root]
    exact Eventually.of_forall fun _ ↦ one_pos
  · simp only [extendEdge_of_ne _ hv]
    have h1 := ae_pos_invGaussian 1 (ℓ v * ℓ (T.parent v))
    rw [← h.law ⟨v, hv⟩] at h1
    exact ae_of_ae_map (h.measurable _).aemeasurable h1

theorem law_extend (h : IsIGFamily T ℓ P Λ) (v : V) (hv : v ≠ T.root) :
    P.map (fun ω ↦ extendEdge T (fun e ↦ Λ e ω) v) = invGaussian 1 (ℓ v * ℓ (T.parent v)) := by
  simp only [extendEdge_of_ne _ hv]
  exact h.law ⟨v, hv⟩

/-- The expectation of the density of the Markov jump process. -/
theorem lintegral_density (h : IsIGFamily T ℓ P Λ) (hℓ : ∀ v, 0 < ℓ v) {x : ℕ → V}
    (h0 : x 0 = T.root) (n : ℕ) (r : ℕ → ℝ) :
    ∫⁻ ω, pathDensity T (mixRates T ℓ) (extendEdge T fun e ↦ Λ e ω) x n r ∂P =
      newDensity T ℓ x n r :=
  lintegral_mixDensity hℓ h.measurable_extend h.indep_extend h.law_extend h.ae_pos h0 n r

end IsIGFamily

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- `X` is the sequence of positions and `S` the sequence of holding times of a mixture of Markov jump
processes on `T` starting from the root: the random variables `Λ_v ∼ IG(1, ℓ_v ℓ_{v⁻¹})` are independent
and, given these random variables, the process jumps from `v` to `v⁻¹` with the rate
`ℓ_{v⁻¹} / (2 ℓ_v Λ_v)` and from `v⁻¹` to `v` with the rate `ℓ_v Λ_v / (2 ℓ_{v⁻¹})`. -/
structure IsMixedJumpProcess (T : RootedTree V) (ℓ : V → ℝ) (P : Measure Ω) (Λ : T.Edge → Ω → ℝ)
    (X : ℕ → Ω → V) (S : ℕ → Ω → ℝ) : Prop where
  family : IsIGFamily T ℓ P Λ
  process : IsJumpProcess T P (fun ω e ↦ Λ e ω) X S fun lam ↦ mixRates T ℓ (extendEdge T lam)

theorem isRate_extend (T : RootedTree V) (ℓ : V → ℝ) :
    IsRate fun lam : T.Edge → ℝ ↦ mixRates T ℓ (extendEdge T lam) where
  measurable n u :=
    ((isRate_mixRates T ℓ).measurable n u).comp
      (((measurable_extendEdge T).comp measurable_fst).prodMk measurable_snd)
  congr _ _ _ _ _ n hx hs := (isRate_mixRates T ℓ).congr _ _ _ _ _ n hx hs

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {Z : ℝ → Ω' → V} {X : ℕ → Ω' → V}
  {S : ℕ → Ω' → ℝ}

/-- The joint law of the new holding times of the vertex-reinforced jump process along a path. -/
theorem IsVRJP.lintegral_timeChange [IsProbabilityMeasure μ] (h : IsVRJP T ℓ μ Z X S)
    (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) {x : ℕ → V} (h0 : x 0 = T.root) (n : ℕ)
    {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in {y | ∀ k ≤ n, X k y = x k}, F (fun k ↦ if k < n then
      timeChange ℓ (fun j ↦ X j y) (fun j ↦ S j y) k else 0) ∂μ =
        (∫⋯∫⁻_range n, fun r ↦ newDensity T ℓ x n r * F r) 0 := by
  classical
  have hJ := h.isJumpProcess
  have h1 := hJ.lintegral_path (isRate_vrjpWeight ℓ) hT (h.ae_pos hℓ) h0 n
    (F := fun _ s ↦ F fun k ↦ if k < n then timeChange ℓ x s k else 0)
    ((hF.comp (measurable_cutTimeChange ℓ x n)).comp measurable_snd)
  rw [lintegral_const, measure_univ, mul_one, lmarginal_timeChange hℓ x n hF] at h1
  rw [← h1]
  have hA : MeasurableSet {y | ∀ k ≤ n, X k y = x k} := by
    have h2 : {y | ∀ k ≤ n, X k y = x k} = ⋂ k ∈ Finset.Iic n, X k ⁻¹' {x k} := by
      ext y
      simp
    rw [h2]
    exact Finset.measurableSet_biInter _ fun k _ ↦ h.measurable_pos k (measurableSet_singleton _)
  refine setLIntegral_congr_fun hA fun y hy ↦ ?_
  congr 1
  funext k
  split_ifs with hk
  · refine timeChange_congr (fun j hj ↦ hy j (hj.trans hk.le)) fun j hj ↦ ?_
    rw [if_pos (hj.trans_lt hk)]
  · rfl

/-- The joint density of the new holding times is the expectation of the joint density of the holding
times of the Markov jump process. -/
theorem IsIGFamily.lmarginal_newDensity [IsProbabilityMeasure P] {Λ : T.Edge → Ω → ℝ}
    (h : IsIGFamily T ℓ P Λ) (hℓ : ∀ v, 0 < ℓ v) {x : ℕ → V} (h0 : x 0 = T.root) (n : ℕ)
    {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∫⋯∫⁻_range n, fun r ↦
      pathDensity T (mixRates T ℓ) (extendEdge T fun e ↦ Λ e ω) x n r * F r) 0 ∂P =
        (∫⋯∫⁻_range n, fun r ↦ newDensity T ℓ x n r * F r) 0 := by
  have hm : Measurable fun p : Ω × (ℕ → ℝ) ↦
      pathDensity T (mixRates T ℓ) (extendEdge T fun e ↦ Λ e p.1) x n p.2 := by
    have h1 : Measurable fun p : Ω × (ℕ → ℝ) ↦ (extendEdge T fun e ↦ Λ e p.1, p.2) :=
      (h.measurable_extend.comp measurable_fst).prodMk measurable_snd
    have h2 := (measurable_pathDensity (T := T) (isRate_mixRates T ℓ) x n).comp h1
    simpa only [Function.comp_def] using h2
  simp only [lmarginal]
  have hupd : Measurable fun p : Ω × ((i : range n) → ℝ) ↦
      (p.1, Function.updateFinset (0 : ℕ → ℝ) (range n) p.2) :=
    measurable_fst.prodMk (measurable_updateFinset.comp measurable_snd)
  have hm' : Measurable fun p : Ω × ((i : range n) → ℝ) ↦
      pathDensity T (mixRates T ℓ) (extendEdge T fun e ↦ Λ e p.1) x n
        (Function.updateFinset (0 : ℕ → ℝ) (range n) p.2) := by
    have h2 := hm.comp hupd
    simpa only [Function.comp_def] using h2
  have hF' : Measurable fun p : Ω × ((i : range n) → ℝ) ↦
      F (Function.updateFinset (0 : ℕ → ℝ) (range n) p.2) :=
    hF.comp (measurable_updateFinset.comp measurable_snd)
  have hswap : AEMeasurable (Function.uncurry fun (ω : Ω) (y : (i : range n) → ℝ) ↦
      pathDensity T (mixRates T ℓ) (extendEdge T fun e ↦ Λ e ω) x n
        (Function.updateFinset (0 : ℕ → ℝ) (range n) y) *
          F (Function.updateFinset (0 : ℕ → ℝ) (range n) y))
      (P.prod (Measure.pi fun _ : range n ↦ volume)) := (hm'.mul hF').aemeasurable
  refine (lintegral_lintegral_swap hswap).trans (lintegral_congr fun y ↦ ?_)
  have hmy : Measurable fun ω ↦ pathDensity T (mixRates T ℓ) (extendEdge T fun e ↦ Λ e ω) x n
      (Function.updateFinset (0 : ℕ → ℝ) (range n) y) := by
    have h2 := hm'.comp (measurable_prodMk_right (y := y))
    simpa only [Function.comp_def] using h2
  rw [lintegral_mul_const _ hmy, h.lintegral_density hℓ h0]

/-- The joint law of the holding times of the mixture of Markov jump processes along a path. -/
theorem IsMixedJumpProcess.lintegral_path [IsProbabilityMeasure P] {Λ : T.Edge → Ω → ℝ}
    {X' : ℕ → Ω → V} {S' : ℕ → Ω → ℝ} (h : IsMixedJumpProcess T ℓ P Λ X' S') (hℓ : ∀ v, 0 < ℓ v)
    (hT : ∀ v, (T.nbrs v).Nonempty) {x : ℕ → V} (h0 : x 0 = T.root) (n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y in {y | ∀ k ≤ n, X' k y = x k}, F (fun k ↦ if k < n then S' k y else 0) ∂P =
      (∫⋯∫⁻_range n, fun r ↦ newDensity T ℓ x n r * F r) 0 := by
  have hpos : ∀ᵐ ω ∂P, ∀ n u, 0 < mixRates T ℓ (extendEdge T fun e ↦ Λ e ω) (fun k ↦ X' k ω)
      (fun k ↦ S' k ω) n u := by
    filter_upwards [h.family.ae_pos] with ω hω n u
    exact mixRate_pos hℓ hω _ u
  rw [h.process.lintegral_path (isRate_extend T ℓ) hT hpos h0 n (F := fun _ s ↦ F s)
    (hF.comp measurable_snd)]
  exact h.family.lmarginal_newDensity hℓ h0 n hF

/-- The new holding times are random variables. -/
theorem IsVRJP.measurable_timeChange (h : IsVRJP T ℓ μ Z X S) : Measurable fun y ↦
    ((fun n ↦ X n y, fun n ↦ timeChange ℓ (fun k ↦ X k y) (fun k ↦ S k y) n) : (ℕ → V) × (ℕ → ℝ)) := by
  have := T.countable
  have hw : ∀ n v, Measurable fun y ↦ vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n v := fun n v ↦
    ((isRate_vrjpWeight ℓ).measurable n v).comp ((measurable_const (a := ())).prodMk
      ((measurable_pi_iff.2 h.measurable_pos).prodMk (measurable_pi_iff.2 h.measurable_time)))
  have hw' : ∀ n, Measurable fun y ↦
      vrjpWeight ℓ (fun k ↦ X k y) (fun k ↦ S k y) n (X n y) := fun n ↦ by
    have h1 : Measurable fun p : Ω' × V ↦ vrjpWeight ℓ (fun k ↦ X k p.1) (fun k ↦ S k p.1) n p.2 :=
      measurable_from_prod_countable_left fun v ↦ hw n v
    exact h1.comp (measurable_id.prodMk (h.measurable_pos n))
  exact (measurable_pi_iff.2 h.measurable_pos).prodMk (measurable_pi_iff.2 fun n ↦
    (((hw' n).add (h.measurable_time n)).pow_const 2).sub ((hw' n).pow_const 2))

/-- **Lemma 7.2.** Let `D(t) = ∑_v (L(v, t)^2 - ℓ_v^2)`. The time-changed vertex-reinforced jump process
`Z_{D^{-1}(t)}`, with the positions `X_n` and the holding times `D(τ_{n+1}) - D(τ_n)`, has the same law as the
mixture of Markov jump processes with the positions `X'_n` and the holding times `S'_n`. -/
theorem IsVRJP.map_timeChange_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (h : IsVRJP T ℓ μ Z X S) {Λ : T.Edge → Ω → ℝ} {X' : ℕ → Ω → V} {S' : ℕ → Ω → ℝ}
    (h' : IsMixedJumpProcess T ℓ P Λ X' S') (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) :
    μ.map (fun y ↦ (fun n ↦ X n y, fun n ↦ timeChange ℓ (fun k ↦ X k y) (fun k ↦ S k y) n)) =
      P.map fun y ↦ (fun n ↦ X' n y, fun n ↦ S' n y) := by
  classical
  have := T.countable
  have hne : Nonempty V := ⟨T.root⟩
  have hS : ∀ n, Measurable fun y ↦ timeChange ℓ (fun k ↦ X k y) (fun k ↦ S k y) n := fun n ↦
    (measurable_pi_apply n).comp (measurable_snd.comp h.measurable_timeChange)
  refine map_eq_of_lintegral_path_eq h.measurable_pos hS h'.process.measurable_pos
    h'.process.measurable_time fun n x F hF ↦ ?_
  by_cases h0 : x 0 = T.root
  · rw [h.lintegral_timeChange hℓ hT h0 n hF, h'.lintegral_path hℓ hT h0 n hF]
  · -- paths which do not start at the root
    have h1 : ∀ {Ω₀ : Type _} [MeasurableSpace Ω₀] {ν : Measure Ω₀} {Y : ℕ → Ω₀ → V},
        (∀ᵐ y ∂ν, Y 0 y = T.root) → ν {y | ∀ k ≤ n, Y k y = x k} = 0 := fun hY ↦ by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hY] with y hy hy'
      exact h0 ((hy' 0 (Nat.zero_le n)).symm.trans hy)
    rw [setLIntegral_measure_zero _ _ (h1 h.start)]
    have h2 : P {y | ∀ k ≤ n, X' k y = x k} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h'.process.start] with y hy hy'
      exact h0 ((hy' 0 (Nat.zero_le n)).symm.trans hy)
    rw [setLIntegral_measure_zero _ _ h2]

end RWRETrees
