module

public import RWRETrees.RandomEnv.Exponents

/-! # Independence of the ratios `A_e`

* `iIndepFun_comp_injOn`: functions of distinct members of an independent family, together with
  constants, are independent.
* `iIndepFun_sumElim_prod`: two independent families on two probability spaces define an independent
  family on the product space.
* `iIndepSet_of_disjoint`: events that depend on disjoint sets of members of an independent family
  are independent.
* `IsRandomEnv.iIndepFun_ratio`: the ratios `A_e` are independent for edges with distinct upper
  endpoints, in particular for the edges on a path from the root.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Functions of distinct members of an independent family, together with constants, are
independent. -/
theorem iIndepFun_comp_injOn {ι κ β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → β} (h : iIndepFun X μ) {J : Set κ}
    {f : κ → ι} (hf : Set.InjOn f J) {φ : κ → β → γ} (hφ : ∀ j, Measurable (φ j)) {Z : κ → Ω → γ}
    (hZ : ∀ j ∈ J, Z j = fun ω ↦ φ j (X (f j) ω)) {c : κ → γ} (hZ' : ∀ j ∉ J, Z j = fun _ ↦ c j) :
    iIndepFun Z μ := by
  classical
  have h1 : iIndepFun (fun j : J ↦ Z j) μ := by
    have h2 := (h.precomp (g := fun j : J ↦ f j) fun i j hij ↦
      Subtype.ext (hf i.2 j.2 hij)).comp (fun j : J ↦ φ j) fun j ↦ hφ j
    convert! h2 using 1
    funext j
    exact hZ j j.2
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  by_cases hbad : ∃ j ∈ S, j ∉ J ∧ c j ∉ B j
  · -- one of the events is empty
    obtain ⟨j, hjS, hjJ, hjB⟩ := hbad
    have hempty : Z j ⁻¹' B j = ∅ := by
      rw [hZ' j hjJ]
      ext ω
      simp [hjB]
    rw [Finset.prod_eq_zero hjS (by rw [hempty, measure_empty])]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_empty (μ := μ))
    rw [← hempty]
    exact Set.mem_iInter₂.1 hω j hjS
  · push Not at hbad
    have hfull : ∀ j ∈ S, j ∉ J → Z j ⁻¹' B j = Set.univ := fun j hj hjJ ↦ by
      rw [hZ' j hjJ]
      ext ω
      simp [hbad j hj hjJ]
    set S' : Finset J := S.subtype (· ∈ J) with hS'
    have h3 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 h1) S' (sets := fun j ↦ B j)
      fun j hj ↦ hB j (by simpa [hS'] using hj)
    have h4 : (⋂ j ∈ S, Z j ⁻¹' B j) = ⋂ j ∈ S', Z j ⁻¹' B j := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro hω j hj
        exact hω j (by simpa [hS'] using hj)
      · intro hω j hj
        by_cases hjJ : j ∈ J
        · exact hω ⟨j, hjJ⟩ (by simpa [hS'] using hj)
        · rw [hfull j hj hjJ]
          trivial
    rw [h4, h3, hS', Finset.prod_subtype_eq_prod_filter (p := (· ∈ J)) (s := S)
      fun j ↦ μ (Z j ⁻¹' B j)]
    rw [← Finset.prod_subset (Finset.filter_subset (· ∈ J) S)]
    intro j hj hj'
    have hjJ : j ∉ J := fun h5 ↦ hj' (Finset.mem_filter.2 ⟨hj, h5⟩)
    rw [hfull j hj hjJ, measure_univ]

/-- Two independent families on two probability spaces define an independent family on the product
space. -/
theorem iIndepFun_sumElim_prod {ι κ β Ω' : Type*} [MeasurableSpace β] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ι → Ω → β} {Y : κ → Ω' → β} (hX : iIndepFun X μ) (hY : iIndepFun Y ν) :
    iIndepFun (fun (i : ι ⊕ κ) (x : Ω × Ω') ↦ Sum.elim (fun i ↦ X i x.1) (fun j ↦ Y j x.2) i)
      (μ.prod ν) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  have h1 : (⋂ i ∈ S, (fun x : Ω × Ω' ↦ Sum.elim (fun i ↦ X i x.1) (fun j ↦ Y j x.2) i) ⁻¹' B i) =
      (⋂ i ∈ S.toLeft, X i ⁻¹' B (Sum.inl i)) ×ˢ (⋂ j ∈ S.toRight, Y j ⁻¹' B (Sum.inr j)) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, Finset.mem_toLeft,
      Finset.mem_toRight]
    constructor
    · exact fun h ↦ ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩
    · rintro ⟨h2, h3⟩ (i | j) hi
      exacts [h2 i hi, h3 j hi]
  have h2 : ∀ i, (fun x : Ω × Ω' ↦ X i x.1) ⁻¹' B (Sum.inl i) =
      (X i ⁻¹' B (Sum.inl i)) ×ˢ Set.univ := fun i ↦ by
    ext x
    simp
  have h3 : ∀ j, (fun x : Ω × Ω' ↦ Y j x.2) ⁻¹' B (Sum.inr j) =
      Set.univ ×ˢ (Y j ⁻¹' B (Sum.inr j)) := fun j ↦ by
    ext x
    simp
  rw [h1, Measure.prod_prod, hX.measure_inter_preimage_eq_mul _ fun i hi ↦
    hB _ (Finset.mem_toLeft.1 hi), hY.measure_inter_preimage_eq_mul _ fun j hj ↦
    hB _ (Finset.mem_toRight.1 hj)]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.prod_disjSum]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Sum.elim_inl]
    rw [h2, Measure.prod_prod, measure_univ, mul_one]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inr]
    rw [h3, Measure.prod_prod, measure_univ, one_mul]

/-- Events that depend on disjoint sets of members of an independent family are independent. -/
theorem iIndepSet_of_disjoint {ι κ : Type*} {m : ι → MeasurableSpace Ω} {μ : Measure Ω}
    (hle : ∀ i, m i ≤ ‹MeasurableSpace Ω›) (h : iIndep m μ) {D : κ → Set ι}
    (hD : ∀ i j, i ≠ j → Disjoint (D i) (D j)) {E : κ → Set Ω}
    (hE : ∀ j, MeasurableSet[⨆ i ∈ D j, m i] (E j)) : iIndepSet E μ := by
  classical
  have := h.isProbabilityMeasure
  have hle' : ∀ S : Set ι, ⨆ i ∈ S, m i ≤ ‹MeasurableSpace Ω› := fun S ↦ iSup₂_le fun i _ ↦ hle i
  rw [iIndepSet_iff_meas_biInter fun j ↦ hle' _ _ (hE j)]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih]
    have h1 := indep_iSup_of_disjoint hle h (S := D a) (T := ⋃ j ∈ s, D j) (by
      rw [Set.disjoint_iUnion₂_right]
      exact fun j hj ↦ hD a j fun h2 ↦ ha (h2 ▸ hj))
    refine Indep_iff _ _ _ |>.1 h1 _ _ (hE a) ?_
    refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
    refine (iSup₂_le fun i hi ↦ ?_ : ⨆ i ∈ D j, m i ≤ ⨆ i ∈ ⋃ j ∈ s, D j, m i) _ (hE j)
    exact le_iSup₂ (f := fun i (_ : i ∈ ⋃ j ∈ s, D j) ↦ m i) i (Set.mem_biUnion hj hi)

variable {V : Type*} {T : RootedTree V}

open scoped Classical in
/-- The ratio `A_e` as a function of the vector `ω_v`, `v = e⁻¹`. -/
noncomputable def vecRatio (T : RootedTree V) (e : V) (y : V → ℝ) : ℝ :=
  if T.parent e = T.root then y e else y e / y (T.parent (T.parent e))

theorem ratio_eq_vecRatio (ω : Env T) (e : V) :
    ω.ratio e = vecRatio T e (ω.prob (T.parent e)) := by
  classical
  rw [Env.ratio, vecRatio]
  split_ifs with h
  · rw [h]
  · rfl

theorem measurable_vecRatio (e : V) : Measurable (vecRatio T e) := by
  classical
  unfold vecRatio
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).div (measurable_pi_apply _)

variable {P : Measure Ω} [IsProbabilityMeasure P] {env : Ω → Env T}

/-- The ratios `A_e` are independent for edges with distinct upper endpoints. -/
theorem IsRandomEnv.iIndepFun_ratio (h : IsRandomEnv P env) {κ : Type*} {J : Set κ} {e : κ → V}
    (he : Set.InjOn (fun j ↦ T.parent (e j)) J) {φ : κ → ℝ → ℝ} (hφ : ∀ j, Measurable (φ j))
    {Z : κ → Ω → ℝ} (hZ : ∀ j ∈ J, Z j = fun ω ↦ φ j ((env ω).ratio (e j))) {c : κ → ℝ}
    (hZ' : ∀ j ∉ J, Z j = fun _ ↦ c j) : iIndepFun Z P := by
  refine iIndepFun_comp_injOn h.indep he (φ := fun j y ↦ φ j (vecRatio T (e j) y))
    (fun j ↦ (hφ j).comp (measurable_vecRatio _)) (fun j hj ↦ ?_) hZ'
  rw [hZ j hj]
  funext ω
  rw [ratio_eq_vecRatio]

/-- The upper endpoints of the edges on a path are distinct. -/
theorem injOn_parent_anc (v : V) :
    Set.InjOn (fun j ↦ T.parent (T.anc v j)) {j | 1 ≤ j ∧ j ≤ T.level v} := by
  rintro i ⟨hi1, hi2⟩ j ⟨hj1, hj2⟩ hij
  have h1 := congrArg T.level hij
  simp only [T.level_parent, T.level_anc hi2, T.level_anc hj2] at h1
  omega

end RWRETrees
