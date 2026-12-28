module

public import RWRETrees.Distributions.TruncatedMoments
public import RWRETrees.RandomEnv.Independence
public import RWRETrees.RandomEnv.Limits
public import RWRETrees.Reinforced.JumpChain

/-! # The comparison walks

Let `m(y) = min(y, 2)` or `m(y) = max(y, 1/2)`. The walk with the conductances
`c(e) = |e| ∏_{ρ < u ≤ e} m(Λ_u)^2` is a random walk in a random environment with independent transition
probabilities.

* `truncEnv T hT m hm lam`: the environment of this walk for given values `lam` of the random variables
  `Λ_v`.
* `isRandomEnv_truncEnv`: the random vectors of the transition probabilities at distinct vertices are
  independent.
* `ratio_truncEnv`: formula (64), `A_e = |e| / (|e| - 1) m(Λ_v)^2` for `e = {v⁻¹, v}` and `|e| ≥ 2`.
* `edgeMoment_truncEnv`: the moments of `A_e`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {m : ℝ → ℝ}

/-- The conductances `c(e) = |e| ∏_{ρ < u ≤ e} m(Λ_u)^2`. -/
noncomputable def truncCond (T : RootedTree V) (m : ℝ → ℝ) (lam : V → ℝ) (v : V) : ℝ :=
  T.level v * ∏ u ∈ T.path v, m (lam u) ^ 2

theorem truncCond_pos (hm : IsTruncation m) {lam : V → ℝ} (hlam : ∀ v, 0 < lam v) (v : V)
    (hv : v ≠ T.root) : 0 < truncCond T m lam v :=
  mul_pos (by exact_mod_cast T.level_pos_iff.2 hv)
    (Finset.prod_pos fun u _ ↦ pow_pos (hm.pos _ (hlam u)) 2)

theorem measurable_truncCond (T : RootedTree V) (hm : IsTruncation m) (v : V) :
    Measurable fun lam ↦ truncCond T m (posValue lam) v := by
  simp only [truncCond]
  exact (Finset.measurable_fun_prod _ fun u _ ↦ (hm.measurable.comp ((measurable_pi_apply u).comp
    measurable_posValue)).pow_const 2).const_mul _

/-- The environment of the walk with the conductances `|e| ∏_{ρ < u ≤ e} m(Λ_u)^2`. -/
noncomputable def truncEnv (T : RootedTree V) (hT : ∀ v, (T.nbrs v).Nonempty) (m : ℝ → ℝ)
    (hm : IsTruncation m) : (V → ℝ) → Env T :=
  condEnv T hT (fun lam ↦ truncCond T m (posValue lam)) fun lam ↦ truncCond_pos hm (posValue_pos lam)

variable {hT : ∀ v, (T.nbrs v).Nonempty} {hm : IsTruncation m}

theorem truncEnv_hasConductance (lam : V → ℝ) :
    (truncEnv T hT m hm lam).HasConductance (truncCond T m (posValue lam)) :=
  condEnv_hasConductance lam

theorem truncEnv_pos (lam : V → ℝ) : (truncEnv T hT m hm lam).Pos := condEnv_pos lam

theorem measurable_truncEnv (v u : V) : Measurable fun lam ↦ (truncEnv T hT m hm lam).prob v u :=
  measurable_condEnv (measurable_truncCond T hm) v u

open scoped Classical in
/-- The conductances of the edges at `v`, up to the common factor `∏_{ρ < u ≤ v} m(Λ_u)^2`. -/
noncomputable def truncWeight (T : RootedTree V) (m : ℝ → ℝ) (lam : V → ℝ) (v u : V) : ℝ :=
  if u ∈ T.children v then T.level u * m (lam u) ^ 2 else T.level v

theorem edgeCond_truncCond (lam : V → ℝ) {v u : V} (hu : u ∈ T.nbrs v) :
    T.edgeCond (truncCond T m lam) v u =
      (∏ w ∈ T.path v, m (lam w) ^ 2) * truncWeight T m lam v u := by
  classical
  rcases T.mem_nbrs.1 hu with ⟨hv, rfl⟩ | h
  · rw [T.edgeCond_parent, truncWeight, if_neg (T.parent_notMem_children v), truncCond, mul_comm]
  · rw [T.edgeCond_of_mem_children _ h, truncWeight, if_pos h, truncCond,
      T.prod_path_of_mem_children h]
    ring

/-- The transition probabilities at `v` depend only on the values `Λ_u` for the children `u` of `v`. -/
theorem truncEnv_prob (lam : V → ℝ) {v u : V} (hu : u ∈ T.nbrs v) :
    (truncEnv T hT m hm lam).prob v u = truncWeight T m (posValue lam) v u /
      ∑ w ∈ T.nbrs v, truncWeight T m (posValue lam) v w := by
  have h1 : ∏ w ∈ T.path v, m (posValue lam w) ^ 2 ≠ 0 :=
    (Finset.prod_pos fun u _ ↦ pow_pos (hm.pos _ (posValue_pos lam u)) 2).ne'
  rw [truncEnv, condEnv_prob _ hu, RootedTree.mass,
    Finset.sum_congr rfl fun w hw ↦ edgeCond_truncCond (posValue lam) hw,
    edgeCond_truncCond (posValue lam) hu, ← Finset.mul_sum, mul_div_mul_left _ _ h1]

theorem truncEnv_prob_congr {lam lam' : V → ℝ} {v : V} (h : ∀ u ∈ T.children v, lam u = lam' u) :
    (truncEnv T hT m hm lam).prob v = (truncEnv T hT m hm lam').prob v := by
  classical
  have h1 : ∀ u, truncWeight T m (posValue lam) v u = truncWeight T m (posValue lam') v u := fun u ↦ by
    rw [truncWeight, truncWeight]
    split_ifs with hu
    · rw [posValue, posValue, h u hu]
    · rfl
  funext u
  by_cases hu : u ∈ T.nbrs v
  · rw [truncEnv_prob lam hu, truncEnv_prob lam' hu]
    simp only [h1]
  · rw [Env.eq_zero _ _ _ hu, Env.eq_zero _ _ _ hu]

/-- **Formula (64)**: `A_e = |e| / (|e| - 1) m(Λ_v)^2` for the edge `e = {v⁻¹, v}` with `|e| ≥ 2`. -/
theorem ratio_truncEnv (lam : V → ℝ) {e : V} (he : T.parent e ≠ T.root) :
    (truncEnv T hT m hm lam).ratio e = T.level e / T.level (T.parent e) * m (posValue lam e) ^ 2 := by
  classical
  have he0 : e ≠ T.root := fun h ↦ he (by rw [h, T.parent_root])
  have h1 := T.mem_children_parent he0
  have h2 : 0 < ∑ w ∈ T.nbrs (T.parent e), truncWeight T m (posValue lam) (T.parent e) w := by
    refine Finset.sum_pos (fun w hw ↦ ?_) (hT _)
    rw [truncWeight]
    split_ifs with h
    · exact mul_pos (by exact_mod_cast T.level_pos_iff.2 (T.ne_root_of_mem_children h))
        (pow_pos (hm.pos _ (posValue_pos lam w)) 2)
    · exact_mod_cast T.level_pos_iff.2 he
  have h3 : (0 : ℝ) < T.level (T.parent e) := by exact_mod_cast T.level_pos_iff.2 he
  rw [Env.ratio_of_mem_children _ he h1, truncEnv_prob lam (T.mem_nbrs_of_mem_children h1),
    truncEnv_prob lam (T.parent_mem_nbrs he), div_div_div_cancel_right₀ h2.ne', truncWeight,
    truncWeight, if_pos h1, if_neg (T.parent_notMem_children _)]
  ring

/-! ### Independence -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : Ω → V → ℝ}

/-- The random vectors of the transition probabilities at distinct vertices are independent, because they
depend on disjoint sets of the random variables `Λ_v`. -/
theorem isRandomEnv_truncEnv (hΛm : Measurable Λ) (hΛ : iIndepFun (fun v ω ↦ Λ ω v) P) :
    IsRandomEnv P fun ω ↦ truncEnv T hT m hm (Λ ω) := by
  classical
  have := hΛ.isProbabilityMeasure
  have hΛv : ∀ v, Measurable fun ω ↦ Λ ω v := fun v ↦ (measurable_pi_apply v).comp hΛm
  refine ⟨fun v u ↦ (measurable_truncEnv v u).comp hΛm, ?_,
    Eventually.of_forall fun ω ↦ truncEnv_pos (Λ ω)⟩
  set σ : V → MeasurableSpace Ω := fun v ↦ MeasurableSpace.comap (fun ω ↦ Λ ω v) inferInstance with hσ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  -- the event at `v` depends on `Λ_u` for the children `u` of `v`
  have hmeas : ∀ v ∈ S, MeasurableSet[⨆ u ∈ (T.children v : Set V), σ u]
      ((fun ω ↦ (truncEnv T hT m hm (Λ ω)).prob v) ⁻¹' B v) := by
    intro v hv
    have h1 : (fun ω ↦ (truncEnv T hT m hm (Λ ω)).prob v) =
        (fun lam ↦ (truncEnv T hT m hm lam).prob v) ∘
          fun ω u ↦ if u ∈ T.children v then Λ ω u else 1 := by
      funext ω
      exact truncEnv_prob_congr fun u hu ↦ (if_pos hu).symm
    have h2 : Measurable[⨆ u ∈ (T.children v : Set V), σ u]
        fun ω u ↦ if u ∈ T.children v then Λ ω u else 1 := by
      refine (@measurable_pi_iff _ _ _ (⨆ u ∈ (T.children v : Set V), σ u) _ _).2 fun u ↦ ?_
      by_cases hu : u ∈ T.children v
      · simp only [if_pos hu]
        exact Measurable.mono (comap_measurable fun ω ↦ Λ ω u)
          (le_iSup₂ (f := fun u (_ : u ∈ (T.children v : Set V)) ↦ σ u) u hu) le_rfl
      · simp only [if_neg hu]
        exact measurable_const
    rw [h1, Set.preimage_comp]
    exact h2 ((measurable_pi_iff.2 fun u ↦ measurable_truncEnv v u) (hB v hv))
  have hind := iIndepSet_of_disjoint (μ := P) (m := σ) (fun v ↦ (hΛv v).comap_le) hΛ.iIndep
    (D := fun v : S ↦ (T.children (v : V) : Set V)) (fun u v huv ↦ by
      rw [Finset.disjoint_coe]
      exact T.children_disjoint fun h ↦ huv (Subtype.ext h))
    (E := fun v : S ↦ (fun ω ↦ (truncEnv T hT m hm (Λ ω)).prob v) ⁻¹' B v) fun v ↦ hmeas v v.2
  have h3 := (iIndepSet_iff_meas_biInter fun v : S ↦ by
    exact ((measurable_pi_iff.2 fun u ↦ measurable_truncEnv (v : V) u).comp hΛm) (hB v v.2)).1 hind
      Finset.univ
  have h4 : (⋂ v ∈ S, (fun ω ↦ (truncEnv T hT m hm (Λ ω)).prob v) ⁻¹' B v) =
      ⋂ v ∈ (Finset.univ : Finset S), (fun ω ↦ (truncEnv T hT m hm (Λ ω)).prob v) ⁻¹' B v := by
    ext ω
    simp
  rw [h4, h3, Finset.prod_coe_sort S fun v ↦
    P ((fun ω ↦ (truncEnv T hT m hm (Λ ω)).prob v) ⁻¹' B v)]

/-- **The moments of `A_e`** for the comparison walks. -/
theorem edgeMoment_truncEnv (hΛm : Measurable Λ) {lam₀ : ℝ} (h0 : 1 ≤ lam₀) {e : V}
    (he : T.parent e ≠ T.root) (hlaw : P.map (fun ω ↦ Λ ω e) = invGaussian 1 lam₀)
    (hpos : ∀ᵐ ω ∂P, ∀ v, 0 < Λ ω v) (x : ℝ) :
    edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e =
      ENNReal.ofReal ((T.level e / T.level (T.parent e) : ℝ) ^ x *
        ∫ y, m y ^ (2 * x) ∂invGaussian 1 lam₀) := by
  obtain ⟨C, _, hC⟩ := hm.exists_integral x
  have hint := (hC lam₀ h0).1
  have h1 : (0 : ℝ) ≤ T.level e / T.level (T.parent e) := by positivity
  have h2 : edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e =
      ∫⁻ ω, ENNReal.ofReal ((T.level e / T.level (T.parent e) : ℝ) ^ x) *
        ENNReal.ofReal (m (Λ ω e) ^ (2 * x)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with ω hω
    have h3 := hm.pos _ (hω e)
    rw [ratio_truncEnv _ he, posValue_eq hω, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1 x),
      Real.mul_rpow h1 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
    norm_num
  have h3 : ∫⁻ ω, ENNReal.ofReal (m (Λ ω e) ^ (2 * x)) ∂P =
      ∫⁻ y, ENNReal.ofReal (m y ^ (2 * x)) ∂invGaussian 1 lam₀ := by
    have h4 : Measurable fun ω ↦ Λ ω e := (measurable_pi_apply e).comp hΛm
    rw [← hlaw, lintegral_map (hm.measurable.pow_const _).ennreal_ofReal h4]
  rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h3,
    ← ofReal_integral_eq_lintegral_ofReal hint, ENNReal.ofReal_mul (Real.rpow_nonneg h1 x)]
  filter_upwards [ae_pos_invGaussian 1 lam₀] with y hy
  exact (Real.rpow_pos_of_pos (hm.pos y hy) _).le

end RWRETrees
