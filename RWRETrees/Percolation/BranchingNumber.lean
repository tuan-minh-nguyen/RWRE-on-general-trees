module

public import RWRETrees.Percolation.QuasiIndependent

/-! # The branching number of an infinite cluster

This file contains the proofs of parts (a) and (b) of Proposition 3.2.

* `Percolation.ae_finite_cluster`: Proposition 3.2(a).
* `Percolation.measure_infinite_cluster_pos_of_lt`: the first part of Proposition 3.2(b).
* `Percolation.exists_event_subtree`, `Percolation.measure_exists_subtree_pos`: Proposition 3.2(b).
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees.Percolation

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  {O : Ω → Set V}

/-- The union bound `Q(ρ ↔ ∞) ≤ inf_π ∑_{e ∈ π} Q(ρ ↔ e)`. -/
theorem measure_infinite_cluster_le : Q {ω | (T.cluster (O ω)).Infinite} ≤
    T.minCut fun e ↦ Q (conn T O e) := by
  refine le_iInf₂ fun π hπ ↦ ?_
  have hsub : {ω | (T.cluster (O ω)).Infinite} ⊆ ⋃ e ∈ π, conn T O e := by
    intro ω hω
    obtain ⟨ξ, hξ⟩ := RootedTree.infinite_cluster_iff.1 hω
    obtain ⟨n, hn⟩ := hπ.separates ξ
    refine Set.mem_biUnion hn fun e he ↦ ?_
    obtain ⟨k, hk, rfl⟩ := ξ.mem_path_iff.1 he
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact hξ m
  exact (measure_mono hsub).trans (measure_biUnion_le Q hπ.finite.countable _)

variable [IsProbabilityMeasure Q]

/-- **Proposition 3.2(a).** If the edges far from the root are open with probability at most
`p + ε` and `p < 1 / br(𝒯)`, then the cluster of the root is finite almost surely. -/
theorem ae_finite_cluster [Infinite V] {p : ℝ} (hp : 0 < p)
    (hup : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e → openProb Q O e ≤ p + ε)
    (hind : HasIndependentOpenings T Q O) (hlt : ENNReal.ofReal p < T.br⁻¹) :
    ∀ᵐ ω ∂Q, (T.cluster (O ω)).Finite := by
  -- choose `ε` with `p + ε < 1 / br(𝒯)`
  obtain ⟨p₁, hp₁, hp₁'⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hpp₁ : p < p₁ := by
    have := hp₁'.1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp.le).1 this
  have hp₁0 : 0 < p₁ := hp.trans hpp₁
  have hp₁1 : p₁ ≤ 1 := by
    have h1 : T.br⁻¹ ≤ 1 := ENNReal.inv_le_one.2 RootedTree.one_le_br
    have h2 := hp₁'.2.le.trans h1
    exact ENNReal.ofReal_le_one.1 h2
  obtain ⟨n₀, hn₀⟩ := hup (p₁ - p) (by linarith)
  set γ := p₁⁻¹ with hγ
  have hγ1 : 1 ≤ γ := (one_le_inv₀ hp₁0).2 hp₁1
  have hγ0 : 0 < γ := by positivity
  have hbr : T.br < ENNReal.ofReal γ := by
    rw [hγ, ENNReal.ofReal_inv_of_pos hp₁0]
    exact ENNReal.lt_inv_iff_lt_inv.1 hp₁'.2
  have hzero := RootedTree.minCut_expWeight_eq_zero hγ1 hbr
  -- the bound `Q(ρ ↔ e) ≤ C (p + ε)^|e|`
  have hbound : ∀ v, connProb T Q O v ≤ γ ^ n₀ * (γ ^ T.level v)⁻¹ := by
    intro v
    induction v using T.induction with
    | root =>
      rw [connProb_root, T.level_root, pow_zero, inv_one, mul_one]
      exact one_le_pow₀ hγ1
    | step v hv ih =>
      by_cases hle : n₀ ≤ T.level v
      · have h1 : connProb T Q O v = connProb T Q O (T.parent v) * openProb Q O v := by
          rw [hind.connProb_eq, hind.connProb_eq, T.prod_path_of_ne_root hv]
        have h2 : openProb Q O v ≤ γ⁻¹ := by
          rw [hγ, inv_inv]
          have := hn₀ v hv hle
          linarith
        have h3 : T.level v = T.level (T.parent v) + 1 := (T.level_parent_add_one hv).symm
        rw [h1, h3, pow_succ, mul_inv, ← mul_assoc]
        exact mul_le_mul ih h2 (openProb_nonneg v) (by positivity)
      · have h1 : connProb T Q O v ≤ 1 := measureReal_le_one
        refine h1.trans ?_
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ hγ1 (by omega)
  have h1 : Q {ω | (T.cluster (O ω)).Infinite} ≤
      ENNReal.ofReal (γ ^ n₀) * T.minCut (T.expWeight γ) := by
    rw [← RootedTree.minCut_const_mul _ ENNReal.ofReal_ne_top]
    refine measure_infinite_cluster_le.trans (RootedTree.minCut_mono fun e _ ↦ ?_)
    rw [RootedTree.expWeight, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_toReal (measure_ne_top Q (conn T O e))]
    exact ENNReal.ofReal_le_ofReal (hbound e)
  rw [hzero, mul_zero, nonpos_iff_eq_zero, measure_eq_zero_iff_ae_notMem] at h1
  filter_upwards [h1] with ω hω
  exact Set.not_infinite.1 hω

/-- The first part of **Proposition 3.2(b)**: if `p > 1 / br(𝒯)` and each edge is open with positive
probability, then the cluster of the root is infinite with positive probability. -/
theorem measure_infinite_cluster_pos_of_lt [Infinite V] {p : ℝ}
    (hlow : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e → p - ε ≤ openProb Q O e)
    (hO : ∀ e, MeasurableSet {ω | e ∈ O ω})
    (hind : HasIndependentOpenings T Q O) (hpos : ∀ e, e ≠ T.root → 0 < openProb Q O e)
    (hlt : T.br⁻¹ < ENNReal.ofReal p) : 0 < Q {ω | (T.cluster (O ω)).Infinite} := by
  -- choose `1 / br(𝒯) < p₁ < p₂ < p`
  obtain ⟨p₁, hp₁, hp₁'⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hp₁0 : 0 < p₁ := by
    by_contra hle
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hle)] at hp₁'
    exact not_lt_zero hp₁'.1
  have hp₁p : p₁ < p := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp₁).1 hp₁'.2
  have hp0 : 0 < p := hp₁0.trans hp₁p
  obtain ⟨p₂, hp₁₂, hp₂⟩ := exists_between hp₁p
  have hp₂0 : 0 < p₂ := hp₁0.trans hp₁₂
  have hqi := isQuasiIndependent hp0 hlow hind
  obtain ⟨c, hc0, hc1, hc⟩ := exists_lower_bound hp0 hlow
  obtain ⟨n₀, hn₀⟩ := hlow (p - p₂) (by linarith)
  have hp1 : p₂ ≤ 1 := by
    obtain ⟨v, hv⟩ := T.levelSet_nonempty (n₀ + 1)
    rw [T.mem_levelSet] at hv
    have h1 := hn₀ v (T.level_pos_iff.1 (by omega)) (by omega)
    have h2 := openProb_le_one (Q := Q) (O := O) v
    linarith
  -- the bound `Q(ρ ↔ e) ≥ C (p - ε)^|e|`
  have hbound : ∀ v, c ^ min (T.level v) n₀ * p₂ ^ T.level v ≤ connProb T Q O v := by
    intro v
    induction v using T.induction with
    | root => simp [connProb_root]
    | step v hv ih =>
      have h1 : connProb T Q O v = connProb T Q O (T.parent v) * openProb Q O v := by
        rw [hind.connProb_eq, hind.connProb_eq, T.prod_path_of_ne_root hv]
      have h3 : T.level v = T.level (T.parent v) + 1 := (T.level_parent_add_one hv).symm
      have hPp := connProb_nonneg (T := T) (Q := Q) (O := O) (T.parent v)
      rw [h1]
      by_cases hle : n₀ ≤ T.level (T.parent v)
      · have h2 : p₂ ≤ openProb Q O v := by
          have := hn₀ v hv (by omega)
          linarith
        have h4 : min (T.level v) n₀ = min (T.level (T.parent v)) n₀ := by omega
        rw [h4, h3, pow_succ, ← mul_assoc]
        exact mul_le_mul ih h2 hp₂0.le hPp
      · have h2 : c * p₂ ≤ openProb Q O v :=
          (mul_le_of_le_one_right hc0.le hp1).trans (hc v hv (hpos v hv))
        have h4 : min (T.level v) n₀ = min (T.level (T.parent v)) n₀ + 1 := by omega
        rw [h4, h3, pow_succ, pow_succ]
        calc c ^ min (T.level (T.parent v)) n₀ * c * (p₂ ^ T.level (T.parent v) * p₂)
            = c ^ min (T.level (T.parent v)) n₀ * p₂ ^ T.level (T.parent v) * (c * p₂) := by ring
          _ ≤ _ := mul_le_mul ih h2 (by positivity) hPp
  have hPpos : ∀ v, 0 < connProb T Q O v := fun v ↦ lt_of_lt_of_le (by positivity) (hbound v)
  have hbound' : ∀ v, (connProb T Q O v)⁻¹ ≤ (c ^ n₀)⁻¹ * (p₂ ^ T.level v)⁻¹ := by
    intro v
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) (le_trans ?_ (hbound v))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_of_le_one hc0.le hc1 (min_le_right _ _)
  -- the flow given by the max-flow min-cut theorem
  have hbr : ENNReal.ofReal p₁⁻¹ < T.br := by
    rw [ENNReal.ofReal_inv_of_pos hp₁0]
    exact ENNReal.inv_lt_iff_inv_lt.1 hp₁'.1
  have hcut := RootedTree.minCut_expWeight_pos (inv_pos.2 hp₁0) hbr
  obtain ⟨θ, hθle, hθs⟩ := T.exists_flow_eq_minCut fun e _ ↦ RootedTree.expWeight_ne_top (T := T) p₁⁻¹ e
  have hs : 0 < θ.strength := by
    rw [← hθs] at hcut
    exact ENNReal.ofReal_pos.1 hcut
  have hθle' : ∀ e, e ≠ T.root → θ e ≤ p₁ ^ T.level e := fun e he ↦ by
    have h1 := hθle e he
    rw [RootedTree.expWeight, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    simpa using h1
  refine measure_infinite_cluster_pos_of_flow hO hqi (fun x _ ↦ hPpos x) (θ.isUnit_normalize hs)
    ⟨θ.strength⁻¹ * (c ^ n₀)⁻¹ * (1 - p₁ / p₂)⁻¹, ?_⟩
  rintro _ ⟨v, rfl⟩
  have hratio0 : 0 ≤ p₁ / p₂ := by positivity
  have hratio1 : p₁ / p₂ < 1 := (div_lt_one hp₂0).2 hp₁₂
  calc ∑ e ∈ T.path v, θ.normalize e *
        ((connProb T Q O e)⁻¹ - (connProb T Q O (T.parent e))⁻¹)
      ≤ ∑ e ∈ T.path v, θ.strength⁻¹ * (c ^ n₀)⁻¹ * (p₁ / p₂) ^ T.level e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have he0 := (T.mem_path.1 he).1
        have h1 : (connProb T Q O e)⁻¹ - (connProb T Q O (T.parent e))⁻¹ ≤
            (c ^ n₀)⁻¹ * (p₂ ^ T.level e)⁻¹ := by
          have := inv_nonneg.2 (hPpos (T.parent e)).le
          linarith [hbound' e]
        have h2 : θ.normalize e ≤ θ.strength⁻¹ * p₁ ^ T.level e := by
          rw [θ.normalize_apply]
          exact mul_le_mul_of_nonneg_left (hθle' e he0) (inv_nonneg.2 hs.le)
        calc _ ≤ θ.normalize e * ((c ^ n₀)⁻¹ * (p₂ ^ T.level e)⁻¹) :=
              mul_le_mul_of_nonneg_left h1 (θ.normalize.nonneg e)
          _ ≤ θ.strength⁻¹ * p₁ ^ T.level e * ((c ^ n₀)⁻¹ * (p₂ ^ T.level e)⁻¹) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by rw [div_pow]; ring
    _ = θ.strength⁻¹ * (c ^ n₀)⁻¹ * ∑ k ∈ Icc 1 (T.level v), (p₁ / p₂) ^ k := by
        rw [← Finset.mul_sum, T.sum_path_eq_sum_Icc]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [T.level_anc (Finset.mem_Icc.1 hk).2]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hratio0 hratio1]
        exact (summable_geometric_of_lt_one hratio0 hratio1).sum_le_tsum _
          fun k _ ↦ pow_nonneg hratio0 k

/-! ### The second percolation -/

/-- The law of a Bernoulli random variable with parameter `p`. -/
noncomputable def bernoulli (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem bernoulli_true (p : ℝ) : bernoulli p {true} = ENNReal.ofReal p := by
  simp [bernoulli]

theorem isProbabilityMeasure_bernoulli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulli p) := by
  refine ⟨?_⟩
  simp only [bernoulli, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

/-- The probability that all edges of a finite set are open in the i.i.d. percolation. -/
theorem infinitePi_bernoulli {p : ℝ} [IsProbabilityMeasure (bernoulli p)] (F : Finset V) :
    Measure.infinitePi (fun _ : V ↦ bernoulli p) {x | ∀ e ∈ F, x e = true} =
      ENNReal.ofReal p ^ #F := by
  have h1 : {x : V → Bool | ∀ e ∈ F, x e = true} = Set.pi F fun _ ↦ {true} := by
    ext x
    simp
  rw [h1, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
  simp [bernoulli_true]

/-- The i.i.d. percolation with parameter `p` on a subtree of `𝒯`. -/
theorem hasIndependentOpenings_bernoulli {p : ℝ} [IsProbabilityMeasure (bernoulli p)] {S : Set V}
    (hS : T.IsSubtree S) : HasIndependentOpenings (T.restrict S hS)
      (Measure.infinitePi fun _ : V ↦ bernoulli p) fun x ↦ {e : S | x e = true} := by
  classical
  intro u _ hu
  have huinj : Function.Injective fun n ↦ (u n : V) := fun i j h ↦ by
    by_contra hne
    exact hu i j hne (congrArg (T.restrict S hS).parent (Subtype.ext h))
  have hmeas : ∀ e : V, MeasurableSet {x : V → Bool | x e = true} := fun e ↦ by
    have hm : Measurable fun x : V → Bool ↦ x e := measurable_pi_apply e
    exact hm (measurableSet_singleton true)
  change ProbabilityTheory.iIndepSet (fun n ↦ {x : V → Bool | x (u n) = true}) _
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter fun n ↦ hmeas (u n)]
  intro s
  have h1 : (⋂ i ∈ s, {x : V → Bool | x (u i) = true}) =
      {x : V → Bool | ∀ e ∈ s.map ⟨_, huinj⟩, x e = true} := by
    ext x
    simp
  have h2 : ∀ e : V, Measure.infinitePi (fun _ : V ↦ bernoulli p) {x | x e = true} = ENNReal.ofReal p :=
    fun e ↦ by simpa using infinitePi_bernoulli (p := p) {e}
  rw [h1, infinitePi_bernoulli, Finset.card_map]
  exact (Finset.prod_eq_pow_card fun i _ ↦ h2 (u i)).symm

/-- **Proposition 3.2(b).** Assume that the edges far from the root are open with probability at
least `p - ε`, and that each edge is open with positive probability. If `p > 1 / br(𝒯)`, then for
each finite `b` with `1 < b < p br(𝒯)` there is an event with positive probability on which the
cluster `𝒦_ρ` is infinite and there is an infinite subtree `𝒯*` of `𝒦_ρ` with `br(𝒯*) > b`. -/
theorem exists_event_subtree [Infinite V] {p : ℝ} (hp0 : 0 < p)
    (hlow : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e → p - ε ≤ openProb Q O e)
    (hO : ∀ e, MeasurableSet {ω | e ∈ O ω})
    (hind : HasIndependentOpenings T Q O) (hpos : ∀ e, e ≠ T.root → 0 < openProb Q O e)
    {b : ℝ} (hb1 : 1 < b) (hb : ENNReal.ofReal b < ENNReal.ofReal p * T.br) :
    ∃ B, MeasurableSet B ∧ 0 < Q B ∧ ∀ ω ∈ B, (T.cluster (O ω)).Infinite ∧
      ∃ S ⊆ T.cluster (O ω), ∃ hS : T.IsSubtree S,
        S.Infinite ∧ ENNReal.ofReal b < (T.restrict S hS).br := by
  have := T.countable
  have hb0 : 0 < b := zero_lt_one.trans hb1
  -- choose `p' ∈ (0, 1)` with `p p' > 1 / br(𝒯)` and `p' b < 1`
  obtain ⟨b', hb', hb''⟩ := ENNReal.lt_iff_exists_real_btwn.1 hb
  have hbb' : b < b' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0.le).1 hb''.1
  have hb'0 : 0 < b' := hb0.trans hbb'
  have hb'1 : 1 ≤ b' := (hb1.trans hbb').le
  set p' := b'⁻¹ with hp'
  have hp'0 : 0 < p' := inv_pos.2 hb'0
  have hp'1 : p' ≤ 1 := inv_le_one_of_one_le₀ hb'1
  have hprob : IsProbabilityMeasure (bernoulli p') := isProbabilityMeasure_bernoulli hp'0.le hp'1
  set ν := Measure.infinitePi fun _ : V ↦ bernoulli p' with hν
  set O' : Ω × (V → Bool) → Set V := fun q ↦ O q.1 ∩ {e | q.2 e = true} with hO'
  have hmeasB : ∀ e : V, MeasurableSet {x : V → Bool | x e = true} := fun e ↦ by
    have hm : Measurable fun x : V → Bool ↦ x e := measurable_pi_apply e
    exact hm (measurableSet_singleton true)
  have hprodset : ∀ e, {q | e ∈ O' q} = {ω | e ∈ O ω} ×ˢ {x : V → Bool | x e = true} := fun e ↦ rfl
  have hO'meas : ∀ e, MeasurableSet {q | e ∈ O' q} := fun e ↦ by
    rw [hprodset]
    exact (hO e).prod (hmeasB e)
  have hνe : ∀ e : V, ν {x | x e = true} = ENNReal.ofReal p' := fun e ↦ by
    have := infinitePi_bernoulli (p := p') {e}
    simpa using this
  have hopen : ∀ e, openProb (Q.prod ν) O' e = openProb Q O e * p' := fun e ↦ by
    rw [openProb, Measure.real, hprodset, Measure.prod_prod, ENNReal.toReal_mul, hνe,
      ENNReal.toReal_ofReal hp'0.le]
    rfl
  -- the second percolation satisfies the assumptions with `p p'` in place of `p`
  have hlow' : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e →
      p * p' - ε ≤ openProb (Q.prod ν) O' e := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hlow ε hε
    refine ⟨n₀, fun e he hle ↦ ?_⟩
    rw [hopen]
    nlinarith [hn₀ e he hle]
  have hind' : HasIndependentOpenings T (Q.prod ν) O' := by
    intro u hu1 hu2
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter fun n ↦ hO'meas _]
    intro s
    have huinj : Function.Injective u := fun i j h ↦ by
      by_contra hne
      exact hu2 i j hne (congrArg T.parent h)
    have h1 : (⋂ i ∈ s, {q | u i ∈ O' q}) = (⋂ i ∈ s, {ω | u i ∈ O ω}) ×ˢ
        {x : V → Bool | ∀ e ∈ s.map ⟨u, huinj⟩, x e = true} := by
      ext q
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_prod, hO', Set.mem_inter_iff,
        Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact forall₂_and
    rw [h1, Measure.prod_prod, (hind u hu1 hu2).meas_biInter, infinitePi_bernoulli,
      Finset.card_map]
    simp only [hprodset, Measure.prod_prod, hνe]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hlt' : T.br⁻¹ < ENNReal.ofReal (p * p') := by
    have h1 : ENNReal.ofReal b' < ENNReal.ofReal p * T.br := hb''.2
    rw [hp', ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_inv_of_pos hb'0]
    have hp0' : ENNReal.ofReal p ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact hp0
    have hb0' : ENNReal.ofReal b' ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact hb'0
    rw [ENNReal.inv_lt_iff_inv_lt, ENNReal.mul_inv (Or.inl hp0') (Or.inl ENNReal.ofReal_ne_top),
      inv_inv, ← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (Or.inl hp0')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  have hinf := measure_infinite_cluster_pos_of_lt hlow' hO'meas hind'
    (fun e he ↦ by rw [hopen]; exact mul_pos (hpos e he) hp'0) hlt'
  -- the event that, given the first percolation, the second one has an infinite cluster with positive
  -- probability
  rw [Measure.prod_apply (measurableSet_infinite hO'meas), lintegral_pos_iff_support
    (measurable_measure_prodMk_left (measurableSet_infinite hO'meas))] at hinf
  refine ⟨_, measurableSet_support (measurable_measure_prodMk_left (measurableSet_infinite hO'meas)),
    hinf, fun ω hω0 ↦ ?_⟩
  -- otherwise the second percolation has only finite clusters, by part (a)
  by_contra hω
  refine hω0 ?_
  change ν {x | (T.cluster (O ω ∩ {e | x e = true})).Infinite} = 0
  have hsub : ∀ x : V → Bool, T.cluster (O ω ∩ {e | x e = true}) ⊆ T.cluster (O ω) :=
    fun x v hv e he ↦ (hv e he).1
  by_cases hfin : (T.cluster (O ω)).Finite
  · rw [show {x : V → Bool | (T.cluster (O ω ∩ {e | x e = true})).Infinite} = ∅ from ?_,
      measure_empty]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.not_infinite]
    exact hfin.subset (hsub x)
  · -- the branching number of the first cluster is at most `b`
    have hS := RootedTree.isSubtree_cluster (T := T) (O ω)
    have hbr : (T.restrict _ hS).br ≤ ENNReal.ofReal b := by
      by_contra hlt
      exact hω ⟨hfin, _, subset_rfl, hS, hfin, not_le.1 hlt⟩
    -- part (a) for the i.i.d. percolation with parameter `p'` on the first cluster
    have := Set.Infinite.to_subtype hfin
    have hbr' : ENNReal.ofReal p' < (T.restrict _ hS).br⁻¹ := by
      rw [hp', ENNReal.ofReal_inv_of_pos hb'0]
      exact ENNReal.inv_lt_inv.2 (hbr.trans_lt hb''.1)
    have hfinite := ae_finite_cluster (T := T.restrict _ hS) (Q := ν)
      (O := fun x ↦ {e : T.cluster (O ω) | x e = true}) hp'0
      (fun ε hε ↦ ⟨0, fun e _ _ ↦ by
        rw [openProb, Measure.real]
        change (ν {x : V → Bool | x e = true}).toReal ≤ p' + ε
        rw [hνe, ENNReal.toReal_ofReal hp'0.le]
        linarith⟩) (hasIndependentOpenings_bernoulli hS) hbr'
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hfinite)
    -- the cluster of the second percolation as a cluster in the first cluster
    obtain ⟨ξ, hξ⟩ := RootedTree.infinite_cluster_iff.1 hx
    have hξS : ∀ n, ξ n ∈ T.cluster (O ω) := fun n e he ↦ by
      obtain ⟨k, hk, rfl⟩ := ξ.mem_path_iff.1 he
      rw [Finset.mem_Icc] at hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact (hξ m).1
    exact (RootedTree.infinite_cluster_iff (O := {e : T.cluster (O ω) | x e = true})).2
      ⟨ξ.toRestrict hS hξS, fun n ↦ (hξ n).2⟩

/-- The probability that the cluster `𝒦_ρ` is infinite and has an infinite subtree `𝒯*` with
`br(𝒯*) > b` is positive. -/
theorem measure_exists_subtree_pos [Infinite V] {p : ℝ} (hp0 : 0 < p)
    (hlow : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e → p - ε ≤ openProb Q O e)
    (hO : ∀ e, MeasurableSet {ω | e ∈ O ω})
    (hind : HasIndependentOpenings T Q O) (hpos : ∀ e, e ≠ T.root → 0 < openProb Q O e)
    {b : ℝ} (hb1 : 1 < b) (hb : ENNReal.ofReal b < ENNReal.ofReal p * T.br) :
    0 < Q {ω | (T.cluster (O ω)).Infinite ∧ ∃ S ⊆ T.cluster (O ω), ∃ hS : T.IsSubtree S,
      S.Infinite ∧ ENNReal.ofReal b < (T.restrict S hS).br} := by
  obtain ⟨B, -, hB, hB'⟩ := exists_event_subtree hp0 hlow hO hind hpos hb1 hb
  exact hB.trans_le (measure_mono hB')

end RWRETrees.Percolation
