module

public import RWRETrees.RandomEnv.Annealed
public import RWRETrees.Reinforced.MixtureLaw

/-! # The discrete-time process associated with the vertex-reinforced jump process

* `vrjpCond T ℓ lam`: the conductances (61), `c(e) = ℓ_v ℓ_{v⁻¹} Λ_v ∏_{ρ < u < e} Λ_u^2` for `e = {v⁻¹, v}`.
* `rateEnv`: the environment with transition probabilities proportional to the jump rates in Lemma 7.2.
* `ratio_rateEnv`: the ratios `ω_{v⁻¹,v} / ω_{v⁻¹,v⁻²} = (ℓ_v / ℓ_{v⁻²}) Λ_v Λ_{v⁻¹}`.
* `exists_cond_rateEnv_eq`, `hasConductance_rateEnv`: this environment has the conductances (61).
* `condEnv T hT c hc`: the random environment defined by random conductances `c`.
* `IsMixedJumpProcess.map_pos_eq_annealedLaw`: the sequence of the positions of the mixture of Markov jump processes
  has the annealed law of the random walk with the random conductances (61).
* `IsVRJP.map_pos_eq_annealedLaw`: by Lemma 7.2 the same holds for the vertex-reinforced jump process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {ℓ : V → ℝ}

/-! ### Random conductances -/

/-- The environment of the random walk with the random conductances `c`. -/
noncomputable def condEnv {Ω : Type*} (T : RootedTree V) (hT : ∀ v, (T.nbrs v).Nonempty)
    (c : Ω → V → ℝ) (hc : ∀ ω v, v ≠ T.root → 0 < c ω v) (ω : Ω) : Env T :=
  Env.ofConductance T hT (c ω) (hc ω)

section CondEnv

variable {Ω : Type*} {hT : ∀ v, (T.nbrs v).Nonempty} {c : Ω → V → ℝ}
  {hc : ∀ ω v, v ≠ T.root → 0 < c ω v}

theorem condEnv_prob (ω : Ω) {v u : V} (hu : u ∈ T.nbrs v) :
    (condEnv T hT c hc ω).prob v u = T.edgeCond (c ω) v u / T.mass (c ω) v := by
  classical
  exact if_pos hu

theorem condEnv_hasConductance (ω : Ω) : (condEnv T hT c hc ω).HasConductance (c ω) :=
  Env.hasConductance_ofConductance hT (hc ω)

theorem condEnv_pos (ω : Ω) : (condEnv T hT c hc ω).Pos :=
  (condEnv_hasConductance ω).pos (hc ω)

theorem measurable_condEnv [MeasurableSpace Ω] (hcm : ∀ v, Measurable fun ω ↦ c ω v) (v u : V) :
    Measurable fun ω ↦ (condEnv T hT c hc ω).prob v u := by
  classical
  by_cases hu : u ∈ T.nbrs v
  · have h1 : ∀ w, Measurable fun ω ↦ T.edgeCond (c ω) v w := fun w ↦ by
      simp only [RootedTree.edgeCond]
      split_ifs
      exacts [hcm w, hcm v]
    simp only [condEnv_prob _ hu, RootedTree.mass]
    exact (h1 u).div (Finset.measurable_fun_sum _ fun w _ ↦ h1 w)
  · have h1 : (fun ω ↦ (condEnv T hT c hc ω).prob v u) = fun _ ↦ 0 :=
      funext fun ω ↦ (condEnv T hT c hc ω).eq_zero v u hu
    rw [h1]
    exact measurable_const

end CondEnv

/-! ### The conductances of the vertex-reinforced jump process -/

/-- The conductances (61): `c(e) = ℓ_v ℓ_{v⁻¹} Λ_v ∏_{ρ < u < e} Λ_u^2` for `e = {v⁻¹, v}`. -/
noncomputable def vrjpCond (T : RootedTree V) (ℓ lam : V → ℝ) (v : V) : ℝ :=
  ℓ v * ℓ (T.parent v) * lam v * ∏ u ∈ T.path (T.parent v), lam u ^ 2

theorem vrjpCond_pos (hℓ : ∀ v, 0 < ℓ v) {lam : V → ℝ} (hlam : ∀ v, 0 < lam v) (v : V) :
    0 < vrjpCond T ℓ lam v :=
  mul_pos (mul_pos (mul_pos (hℓ v) (hℓ _)) (hlam v)) (Finset.prod_pos fun u _ ↦ pow_pos (hlam u) 2)

theorem sum_mixRate_pos (hT : ∀ v, (T.nbrs v).Nonempty) (hℓ : ∀ v, 0 < ℓ v) {lam : V → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : V) : 0 < ∑ w ∈ T.nbrs v, mixRate T ℓ lam v w :=
  Finset.sum_pos (fun w _ ↦ mixRate_pos hℓ hlam v w) (hT v)

open scoped Classical in
/-- The environment of the discrete-time process associated with the Markov jump process in Lemma 7.2, for given
values of the random variables `Λ_v`: the transition probabilities are proportional to the jump rates. -/
noncomputable def rateEnv (hT : ∀ v, (T.nbrs v).Nonempty) (hℓ : ∀ v, 0 < ℓ v) {lam : V → ℝ}
    (hlam : ∀ v, 0 < lam v) : Env T where
  prob v u := if u ∈ T.nbrs v then mixRate T ℓ lam v u / ∑ w ∈ T.nbrs v, mixRate T ℓ lam v w else 0
  nonneg v u := by
    split_ifs
    exacts [div_nonneg (mixRate_pos hℓ hlam v u).le (sum_mixRate_pos hT hℓ hlam v).le, le_rfl]
  eq_zero v u hu := if_neg hu
  sum_eq_one v := by
    rw [Finset.sum_congr rfl fun u hu ↦ if_pos hu, ← Finset.sum_div,
      div_self (sum_mixRate_pos hT hℓ hlam v).ne']

section RateEnv

variable (hT : ∀ v, (T.nbrs v).Nonempty) (hℓ : ∀ v, 0 < ℓ v) {lam : V → ℝ} (hlam : ∀ v, 0 < lam v)

theorem rateEnv_prob {v u : V} (hu : u ∈ T.nbrs v) : (rateEnv hT hℓ hlam).prob v u =
    mixRate T ℓ lam v u / ∑ w ∈ T.nbrs v, mixRate T ℓ lam v w := by
  classical
  exact if_pos hu

theorem rateEnv_pos : (rateEnv hT hℓ hlam).Pos := fun v u hu ↦ by
  rw [rateEnv_prob hT hℓ hlam hu]
  exact div_pos (mixRate_pos hℓ hlam v u) (sum_mixRate_pos hT hℓ hlam v)

/-- **The ratios of the transition probabilities**: `ω_{v⁻¹,v} / ω_{v⁻¹,v⁻²} = (ℓ_v / ℓ_{v⁻²}) Λ_v Λ_{v⁻¹}` for
`|v| ≥ 2`. -/
theorem ratio_rateEnv {v : V} (hv : T.parent v ≠ T.root) : (rateEnv hT hℓ hlam).ratio v =
    ℓ v / ℓ (T.parent (T.parent v)) * lam v * lam (T.parent v) := by
  have hv0 : v ≠ T.root := fun h ↦ hv (by rw [h, T.parent_root])
  have hc := T.mem_children_parent hv0
  have h1 := (hℓ (T.parent v)).ne'
  have h2 := (hℓ (T.parent (T.parent v))).ne'
  have h3 := (hlam (T.parent v)).ne'
  rw [Env.ratio_of_mem_children _ hv hc, rateEnv_prob hT hℓ hlam (T.mem_nbrs_of_mem_children hc),
    rateEnv_prob hT hℓ hlam (T.parent_mem_nbrs hv),
    div_div_div_cancel_right₀ (sum_mixRate_pos hT hℓ hlam _).ne', mixRate_child hc, mixRate_parent]
  field_simp

/-- **The conductances (61).** By the formula for the ratios, (4), (9) and the jump rates at the root, the
conductances of this environment are `c(e) = ℓ_v ℓ_{v⁻¹} Λ_v ∏_{ρ < u < e} Λ_u^2` for `e = {v⁻¹, v}`, up to a common
factor. -/
theorem exists_cond_rateEnv_eq : ∃ C : ℝ, 0 < C ∧ ∀ v, v ≠ T.root →
    (rateEnv hT hℓ hlam).cond v = C * vrjpCond T ℓ lam v := by
  refine ⟨(2 * ℓ T.root ^ 2 * ∑ w ∈ T.nbrs T.root, mixRate T ℓ lam T.root w)⁻¹, inv_pos.2 (mul_pos
    (mul_pos two_pos (pow_pos (hℓ _) 2)) (sum_mixRate_pos hT hℓ hlam _)), fun v hv ↦ ?_⟩
  induction v using T.induction with
  | root => exact absurd rfl hv
  | step v hv0 ih =>
    have hc := T.mem_children_parent hv0
    rw [Env.cond_of_mem_children _ hc]
    by_cases hp : T.parent v = T.root
    · -- the edges at the root, where `A_e = ω_{ρ,v}`
      have hc' : v ∈ T.children T.root := hp ▸ hc
      have h1 := (sum_mixRate_pos hT hℓ hlam T.root).ne'
      have h2 := (hℓ T.root).ne'
      rw [hp, Env.cond_root, one_mul, Env.ratio_of_mem_children_root _ hc',
        rateEnv_prob hT hℓ hlam (T.mem_nbrs_of_mem_children hc'), mixRate_child hc', vrjpCond, hp,
        T.path_root, Finset.prod_empty]
      field_simp
    · -- the other edges, by the formula for the ratios
      have h2 := (hℓ (T.parent (T.parent v))).ne'
      rw [ih hp, ratio_rateEnv hT hℓ hlam hp, vrjpCond, vrjpCond, T.prod_path_of_ne_root hp]
      field_simp

/-- By Proposition 2.1, the walk in this environment is the random walk with the conductances (61). -/
theorem hasConductance_rateEnv : (rateEnv hT hℓ hlam).HasConductance (vrjpCond T ℓ lam) := by
  classical
  obtain ⟨C, hC, h1⟩ := exists_cond_rateEnv_eq hT hℓ hlam
  have h2 := (Env.hasConductance_cond (rateEnv_pos hT hℓ hlam)).const_mul (inv_pos.2 hC).ne'
  have h3 : ∀ v, v ≠ T.root → C⁻¹ * (rateEnv hT hℓ hlam).cond v = vrjpCond T ℓ lam v := fun v hv ↦ by
    rw [h1 v hv, inv_mul_cancel_left₀ hC.ne']
  have h4 : ∀ v, ∀ u ∈ T.nbrs v, T.edgeCond (fun v ↦ C⁻¹ * (rateEnv hT hℓ hlam).cond v) v u =
      T.edgeCond (vrjpCond T ℓ lam) v u := fun v u hu ↦ by
    rcases T.mem_nbrs.1 hu with ⟨hv, rfl⟩ | h
    · rw [T.edgeCond_parent, T.edgeCond_parent, h3 v hv]
    · rw [T.edgeCond_of_mem_children _ h, T.edgeCond_of_mem_children _ h,
        h3 u (T.ne_root_of_mem_children h)]
  intro v u hu
  rw [h2 v u hu, h4 v u hu, Finset.sum_congr rfl fun w hw ↦ h4 v w hw]

end RateEnv

/-- The transition probabilities of the random walk with the conductances (61). -/
theorem edgeCond_div_mass_vrjpCond (hT : ∀ v, (T.nbrs v).Nonempty) (hℓ : ∀ v, 0 < ℓ v) {lam : V → ℝ}
    (hlam : ∀ v, 0 < lam v) {v u : V} (hu : u ∈ T.nbrs v) :
    T.edgeCond (vrjpCond T ℓ lam) v u / T.mass (vrjpCond T ℓ lam) v =
      mixRate T ℓ lam v u / ∑ w ∈ T.nbrs v, mixRate T ℓ lam v w := by
  rw [← rateEnv_prob hT hℓ hlam hu]
  exact (hasConductance_rateEnv hT hℓ hlam v u hu).symm

/-- The values of the random variables `Λ_v`, with values which are not positive replaced by `1`. Almost
surely this does not change the values. -/
noncomputable def posValue (lam : V → ℝ) (v : V) : ℝ := if 0 < lam v then lam v else 1

theorem posValue_pos (lam : V → ℝ) (v : V) : 0 < posValue lam v := by
  rw [posValue]
  split_ifs with h
  exacts [h, one_pos]

theorem posValue_eq {lam : V → ℝ} (h : ∀ v, 0 < lam v) : posValue lam = lam :=
  funext fun v ↦ if_pos (h v)

theorem measurable_posValue : Measurable (posValue : (V → ℝ) → V → ℝ) :=
  measurable_pi_iff.2 fun v ↦ Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply v))
    (measurable_pi_apply v) measurable_const

theorem measurable_vrjpCond (T : RootedTree V) (ℓ : V → ℝ) (v : V) :
    Measurable fun lam ↦ vrjpCond T ℓ lam v := by
  simp only [vrjpCond]
  exact ((measurable_pi_apply v).const_mul _).mul
    (Finset.measurable_fun_prod _ fun u _ ↦ (measurable_pi_apply u).pow_const 2)

/-! ### The law of the positions -/

open scoped Classical in
/-- The integral of the density of the holding time. -/
theorem lintegral_jumpDensity {v : V} {r : V → ℝ} (hr : ∀ u, 0 < r u)
    (hT : (T.nbrs v).Nonempty) (u : V) : ∫⁻ t, jumpDensity T v r u t =
      ENNReal.ofReal (if u ∈ T.nbrs v then r u / ∑ w ∈ T.nbrs v, r w else 0) := by
  have hR : 0 < ∑ w ∈ T.nbrs v, r w := Finset.sum_pos (fun w _ ↦ hr w) hT
  have h1 : 0 ≤ if u ∈ T.nbrs v then r u else 0 := by
    split_ifs
    exacts [(hr u).le, le_rfl]
  have h2 := lintegral_exp_tail h1 hR le_rfl
  rw [Set.inter_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
  have h3 : (if u ∈ T.nbrs v then r u else 0) / ∑ w ∈ T.nbrs v, r w =
      if u ∈ T.nbrs v then r u / ∑ w ∈ T.nbrs v, r w else 0 := by
    split_ifs
    · rfl
    · exact zero_div _
  rw [h3] at h2
  exact h2

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

open scoped Classical in
/-- The probability of a path of the Markov jump process. -/
theorem lmarginal_mixDensity (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty) {lam : V → ℝ}
    (hlam : ∀ v, 0 < lam v) (x : ℕ → V) (n : ℕ) :
    (∫⋯∫⁻_range n, fun r ↦ pathDensity T (mixRates T ℓ) lam x n r * 1) 0 =
      ∏ k ∈ range n, ENNReal.ofReal (if x (k + 1) ∈ T.nbrs (x k) then
        mixRate T ℓ lam (x k) (x (k + 1)) / ∑ w ∈ T.nbrs (x k), mixRate T ℓ lam (x k) w else 0) := by
  simp only [mul_one]
  suffices h : ∀ s, (∫⋯∫⁻_range n, fun r ↦ pathDensity T (mixRates T ℓ) lam x n r) s =
      ∏ k ∈ range n, ENNReal.ofReal (if x (k + 1) ∈ T.nbrs (x k) then
        mixRate T ℓ lam (x k) (x (k + 1)) / ∑ w ∈ T.nbrs (x k), mixRate T ℓ lam (x k) w else 0) from h 0
  induction n with
  | zero =>
    intro s
    simp only [Finset.range_zero, lmarginal_empty, pathDensity, Finset.prod_empty]
  | succ n ih =>
    intro s
    have hq := isRate_mixRates T ℓ
    have hm : Measurable fun r ↦ pathDensity T (mixRates T ℓ) lam x (n + 1) r := by
      have h1 : Measurable fun r : ℕ → ℝ ↦ (lam, r) := measurable_const.prodMk measurable_id
      have h2 := (measurable_pathDensity (T := T) hq x (n + 1)).comp h1
      simpa only [Function.comp_def] using h2
    rw [Finset.range_add_one, lmarginal_insert' _ hm Finset.notMem_range_self,
      Finset.prod_insert Finset.notMem_range_self]
    have h1 : (fun r ↦ ∫⁻ t, pathDensity T (mixRates T ℓ) lam x (n + 1) (Function.update r n t)) =
        fun r ↦ ENNReal.ofReal (if x (n + 1) ∈ T.nbrs (x n) then mixRate T ℓ lam (x n) (x (n + 1)) /
          ∑ w ∈ T.nbrs (x n), mixRate T ℓ lam (x n) w else 0) *
            pathDensity T (mixRates T ℓ) lam x n r := by
      funext r
      have h2 : ∀ t, pathDensity T (mixRates T ℓ) lam x (n + 1) (Function.update r n t) =
          pathDensity T (mixRates T ℓ) lam x n r *
            jumpDensity T (x n) (mixRate T ℓ lam (x n)) (x (n + 1)) t := fun t ↦ by
        rw [pathDensity_succ, Function.update_self]
        congr 1
        exact pathDensity_congr hq lam x fun k hk ↦ Function.update_of_ne hk.ne _ _
      have h3 : Measurable fun t ↦ jumpDensity T (x n) (mixRate T ℓ lam (x n)) (x (n + 1)) t :=
        measurable_jumpDensity (r := fun _ : ℝ ↦ mixRate T ℓ lam (x n)) (fun u ↦ measurable_const) _ _
          measurable_id
      simp only [h2]
      rw [lintegral_const_mul _ h3, lintegral_jumpDensity (fun u ↦ mixRate_pos hℓ hlam _ u) (hT _),
        mul_comm]
    rw [h1, ← ih s, lmarginal, lmarginal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω']
  {μ : Measure Ω'} {Z : ℝ → Ω' → V} {X : ℕ → Ω' → V} {S : ℕ → Ω' → ℝ}

/-- The random conductances (61). -/
noncomputable def randomCond (T : RootedTree V) (ℓ : V → ℝ) (Λ : T.Edge → Ω → ℝ) (ω : Ω) (v : V) : ℝ :=
  vrjpCond T ℓ (posValue (extendEdge T fun e ↦ Λ e ω)) v

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
theorem randomCond_pos (hℓ : ∀ v, 0 < ℓ v) (Λ : T.Edge → Ω → ℝ) (ω : Ω) (v : V)
    (_ : v ≠ T.root) : 0 < randomCond T ℓ Λ ω v := vrjpCond_pos hℓ (posValue_pos _) v

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem measurable_randomCond {Λ : T.Edge → Ω → ℝ} (h : IsIGFamily T ℓ P Λ) (v : V) :
    Measurable fun ω ↦ randomCond T ℓ Λ ω v :=
  (measurable_vrjpCond T ℓ v).comp (measurable_posValue.comp h.measurable_extend)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
theorem randomCond_eq {Λ : T.Edge → Ω → ℝ} {ω : Ω} (h : ∀ v, 0 < extendEdge T (fun e ↦ Λ e ω) v) :
    randomCond T ℓ Λ ω = vrjpCond T ℓ (extendEdge T fun e ↦ Λ e ω) := by
  funext v
  rw [randomCond, posValue_eq h]

/-- **The discrete-time process associated with the mixture of Markov jump processes** in Lemma 7.2. Given the random
variables `Λ_v`, the process jumps from `v` to `u` with a probability proportional to the rate. Hence its positions have
the annealed law of the random walk with the random conductances (61). -/
theorem IsMixedJumpProcess.map_pos_eq_annealedLaw [IsProbabilityMeasure P] {Λ : T.Edge → Ω → ℝ}
    {X' : ℕ → Ω → V} {S' : ℕ → Ω → ℝ} (h : IsMixedJumpProcess T ℓ P Λ X' S') (hℓ : ∀ v, 0 < ℓ v)
    (hT : ∀ v, (T.nbrs v).Nonempty) : P.map (fun y n ↦ X' n y) =
      annealedLaw P (condEnv T hT (randomCond T ℓ Λ) (randomCond_pos hℓ Λ)) T.root := by
  classical
  have := T.countable
  have hΛ := h.family
  have hXm : Measurable fun y n ↦ X' n y := measurable_pi_iff.2 h.process.measurable_pos
  have := Measure.isProbabilityMeasure_map (μ := P) hXm.aemeasurable
  have henv : ∀ v u, Measurable fun ω ↦
      (condEnv T hT (randomCond T ℓ Λ) (randomCond_pos hℓ Λ) ω).prob v u :=
    measurable_condEnv (measurable_randomCond hΛ)
  refine ext_of_cyl fun b n ↦ ?_
  rw [Measure.map_apply hXm (measurableSet_cyl b n)]
  have h1 : (fun y n ↦ X' n y) ⁻¹' cyl b n = {y | ∀ k ≤ n, X' k y = b k} := rfl
  by_cases h0 : b 0 = T.root
  · have hpos : ∀ᵐ ω ∂P, ∀ n u, 0 < mixRates T ℓ (extendEdge T fun e ↦ Λ e ω) (fun k ↦ X' k ω)
        (fun k ↦ S' k ω) n u := by
      filter_upwards [hΛ.ae_pos] with ω hω n u
      exact mixRate_pos hℓ hω _ u
    have h2 := h.process.lintegral_path (isRate_extend T ℓ) hT hpos h0 n (F := fun _ _ ↦ 1)
      measurable_const
    rw [lintegral_one, Measure.restrict_apply_univ] at h2
    rw [h1, annealedLaw_cyl henv h0, h2]
    refine lintegral_congr_ae ?_
    filter_upwards [hΛ.ae_pos] with ω hω
    refine (lmarginal_mixDensity hℓ hT hω b n).trans (Finset.prod_congr rfl fun k _ ↦ ?_)
    congr 1
    split_ifs with hk
    · rw [condEnv_prob ω hk, randomCond_eq hω, edgeCond_div_mass_vrjpCond hT hℓ hω hk]
    · rw [Env.eq_zero _ _ _ hk]
  · -- paths which do not start at the root
    have h2 : P {y | ∀ k ≤ n, X' k y = b k} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h.process.start] with y hy hy'
      exact h0 ((hy' 0 (Nat.zero_le n)).symm.trans hy)
    have h3 : annealedLaw P (condEnv T hT (randomCond T ℓ Λ) (randomCond_pos hℓ Λ)) T.root
        (cyl b n) = 0 := by
      rw [annealedLaw_apply henv _ (measurableSet_cyl b n)]
      exact lintegral_eq_zero_of_ae_eq_zero
        (Eventually.of_forall fun ω ↦ Env.law_cyl_of_ne _ h0 n)
    rw [h1, h2, h3]

/-- **The discrete-time process** associated with the vertex-reinforced jump process has the annealed law of the random
walk with the random conductances (61). By Lemma 7.2, the positions of the time-changed process, which are those of the
vertex-reinforced jump process, have the same law as the positions of the mixture of Markov jump processes. -/
theorem IsVRJP.map_pos_eq_annealedLaw [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (h : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v) (hT : ∀ v, (T.nbrs v).Nonempty)
    {Λ : T.Edge → Ω → ℝ} {X' : ℕ → Ω → V} {S' : ℕ → Ω → ℝ} (h' : IsMixedJumpProcess T ℓ P Λ X' S') :
    μ.map (fun y n ↦ X n y) =
      annealedLaw P (condEnv T hT (randomCond T ℓ Λ) (randomCond_pos hℓ Λ)) T.root := by
  rw [← h'.map_pos_eq_annealedLaw hℓ hT]
  have h1 := congrArg (Measure.map Prod.fst) (h.map_timeChange_eq h' hℓ hT)
  rwa [Measure.map_map measurable_fst h.measurable_timeChange, Measure.map_map measurable_fst
    ((measurable_pi_iff.2 h'.process.measurable_pos).prodMk
      (measurable_pi_iff.2 h'.process.measurable_time))] at h1

end RWRETrees
