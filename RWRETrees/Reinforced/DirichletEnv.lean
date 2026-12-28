module

public import RWRETrees.Distributions.Dirichlet
public import RWRETrees.RandomEnv.Annealed
public import RWRETrees.RandomEnv.Exponents
public import RWRETrees.Reinforced.Crossings

/-! # Dirichlet random environments

* `IsDirichletEnv P env a`: the random vectors `ω_v = (ω_{v,u})_u` are independent, and `ω_v` has the
  Dirichlet distribution with parameters `(a_{v,u})_u`.
* `exists_isDirichletEnv`: such an environment exists.
* `IsDirichletEnv.lintegral_prod_mul`: the predictive rule of the Dirichlet distribution at a vertex.
* `IsDirichletEnv.edgeMoment_eq`: the moments `E[A_e^x]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω]

/-- `env` is a Dirichlet random environment with parameters `a`: the random vectors `ω_v` are
independent, and `ω_v = (ω_{v,u})_u` has the Dirichlet distribution with parameters `(a_{v,u})_u`,
where `u` runs over the neighbours of `v`. -/
structure IsDirichletEnv (P : Measure Ω) (env : Ω → Env T) (a : V → V → ℝ) : Prop extends
    IsRandomEnv P env where
  law : ∀ v, P.map (fun x (u : T.nbrs v) ↦ (env x).prob v u) = dirichlet fun u : T.nbrs v ↦ a v u

/-! ### Existence -/

open scoped Classical in
/-- The probability vector on the neighbours of `v` defined by a vector `y`, if `y` is a positive
probability vector, and the uniform probability vector otherwise. -/
noncomputable def vectorProb (T : RootedTree V) (v : V) (y : T.nbrs v → ℝ) (u : V) : ℝ :=
  if (∀ i, 0 < y i) ∧ ∑ i, y i = 1 then if h : u ∈ T.nbrs v then y ⟨u, h⟩ else 0
  else Env.uniformProb T v u

theorem measurable_vectorProb (v : V) : Measurable (vectorProb T v) := by
  classical
  refine measurable_pi_iff.2 fun u ↦ ?_
  have hset : MeasurableSet {y : T.nbrs v → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i = 1} := by
    have h1 : {y : T.nbrs v → ℝ | (∀ i, 0 < y i) ∧ ∑ i, y i = 1} =
        (⋂ i, {y | 0 < y i}) ∩ {y | ∑ i, y i = 1} := by
      ext y
      simp
    rw [h1]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurableSet_eq_fun
        (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)
  refine Measurable.ite hset ?_ measurable_const
  split_ifs with h
  exacts [measurable_pi_apply _, measurable_const]

/-- The environment on `T` defined by a family of vectors. -/
noncomputable def vectorEnv [Infinite V] (T : RootedTree V) (x : ∀ v, T.nbrs v → ℝ) : Env T where
  prob v := vectorProb T v (x v)
  nonneg v u := by
    classical
    rw [vectorProb]
    split_ifs with h1 h2
    · exact (h1.1 _).le
    · exact le_rfl
    · by_cases h : u ∈ T.nbrs v
      · exact (Env.uniformProb_pos h).le
      · rw [Env.uniformProb, if_neg h]
  eq_zero v u h := by
    classical
    rw [vectorProb]
    split_ifs with h1
    · rfl
    · rw [Env.uniformProb, if_neg h]
  sum_eq_one v := by
    classical
    by_cases h1 : (∀ i, 0 < x v i) ∧ ∑ i, x v i = 1
    · rw [← h1.2, ← Finset.sum_coe_sort (T.nbrs v)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vectorProb, if_pos h1, dif_pos i.2]
    · have h2 : ∀ u ∈ T.nbrs v, vectorProb T v (x v) u = (#(T.nbrs v) : ℝ)⁻¹ := fun u hu ↦ by
        rw [vectorProb, if_neg h1, Env.uniformProb, if_pos hu]
      have h3 : (#(T.nbrs v) : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 (T.nbrs_nonempty v)).ne'
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h3]

/-- For positive parameters there is a Dirichlet random environment. -/
theorem exists_isDirichletEnv [Infinite V] (T : RootedTree V) {a : V → V → ℝ}
    (ha : ∀ v, ∀ u ∈ T.nbrs v, 0 < a v u) :
    ∃ P : Measure (∀ v, T.nbrs v → ℝ), IsProbabilityMeasure P ∧ IsDirichletEnv P (vectorEnv T) a := by
  have hne : ∀ v, Nonempty (T.nbrs v) := fun v ↦ (T.nbrs_nonempty v).to_subtype
  have ha' : ∀ v (u : T.nbrs v), 0 < a v u := fun v u ↦ ha v u u.2
  have hP : ∀ v, IsProbabilityMeasure (dirichlet fun u : T.nbrs v ↦ a v u) := fun v ↦
    isProbabilityMeasure_dirichlet (ha' v)
  have := T.countable
  set P := Measure.infinitePi fun v ↦ dirichlet fun u : T.nbrs v ↦ a v u with hPdef
  have hgood : ∀ v, ∀ᵐ x ∂P, (∀ i, 0 < x v i) ∧ ∑ i, x v i = 1 := fun v ↦
    (measurePreserving_eval_infinitePi (fun v ↦ dirichlet fun u : T.nbrs v ↦ a v u)
      v).quasiMeasurePreserving.ae (ae_dirichlet (ha' v))
  refine ⟨P, inferInstance, ⟨⟨fun v u ↦ ?_, ?_, ?_⟩, fun v ↦ ?_⟩⟩
  · exact (measurable_pi_apply u).comp ((measurable_vectorProb v).comp (measurable_pi_apply v))
  · exact iIndepFun_infinitePi (X := fun v ↦ vectorProb T v) fun v ↦ measurable_vectorProb v
  · filter_upwards [ae_all_iff.2 hgood] with x hx v u hu
    change 0 < vectorProb T v (x v) u
    rw [vectorProb, if_pos (hx v), dif_pos hu]
    exact (hx v).1 _
  · have h1 : (fun x (u : T.nbrs v) ↦ (vectorEnv T x).prob v u) =ᵐ[P] fun x ↦ x v := by
      filter_upwards [hgood v] with x hx
      funext u
      change vectorProb T v (x v) u = x v u
      rw [vectorProb, if_pos hx, dif_pos u.2]
    rw [Measure.map_congr h1]
    exact Measure.infinitePi_map_eval _ v

/-! ### The annealed law -/

variable {P : Measure Ω} {env : Ω → Env T} {a : V → V → ℝ}

namespace IsDirichletEnv

theorem lintegral_comp (h : IsDirichletEnv P env a) (v : V) {f : (T.nbrs v → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f (fun u ↦ (env x).prob v u) ∂P =
      ∫⁻ y, f y ∂dirichlet fun u : T.nbrs v ↦ a v u := by
  rw [← h.law v, lintegral_map hf (measurable_pi_iff.2 fun u ↦ h.measurable v u)]

/-- The predictive rule at a vertex. -/
theorem lintegral_prod_mul (h : IsDirichletEnv P env a) (ha : ∀ v, ∀ u ∈ T.nbrs v, 0 < a v u)
    (v : V) (k : V → ℕ) {z : V} (hz : z ∈ T.nbrs v) :
    ∫⁻ x, (∏ u ∈ T.nbrs v, ENNReal.ofReal ((env x).prob v u) ^ k u) *
        ENNReal.ofReal ((env x).prob v z) ∂P =
      ENNReal.ofReal ((a v z + k z) / ∑ u ∈ T.nbrs v, (a v u + k u)) *
        ∫⁻ x, ∏ u ∈ T.nbrs v, ENNReal.ofReal ((env x).prob v u) ^ k u ∂P := by
  have : Nonempty (T.nbrs v) := ⟨⟨z, hz⟩⟩
  have h1 := lintegral_dirichlet_mul (a := fun u : T.nbrs v ↦ a v u) (fun u ↦ ha v u u.2)
    (fun u ↦ k u) ⟨z, hz⟩
  have hm : Measurable fun y : T.nbrs v → ℝ ↦ ∏ u, ENNReal.ofReal (y u) ^ k u :=
    Finset.measurable_fun_prod _ fun u _ ↦ (measurable_pi_apply u).ennreal_ofReal.pow_const _
  have hm' : Measurable fun y : T.nbrs v → ℝ ↦
      (∏ u, ENNReal.ofReal (y u) ^ k u) * ENNReal.ofReal (y ⟨z, hz⟩) :=
    hm.mul (measurable_pi_apply _).ennreal_ofReal
  rw [← h.lintegral_comp v hm', ← h.lintegral_comp v hm, Finset.sum_coe_sort (T.nbrs v) fun u ↦ a v u + (k u : ℝ)] at h1
  have h2 : ∀ x, ∏ u : T.nbrs v, ENNReal.ofReal ((env x).prob v u) ^ k u =
      ∏ u ∈ T.nbrs v, ENNReal.ofReal ((env x).prob v u) ^ k u := fun x ↦
    Finset.prod_coe_sort (T.nbrs v) fun u ↦ ENNReal.ofReal ((env x).prob v u) ^ k u
  simp only [h2] at h1
  exact h1

/-- **The moments of `A_e`** in a Dirichlet random environment, for `|e| ≥ 2`. -/
theorem edgeMoment_eq (h : IsDirichletEnv P env a) (ha : ∀ v, ∀ u ∈ T.nbrs v, 0 < a v u) {e : V}
    (he : T.parent e ≠ T.root) {x : ℝ} (hx1 : -a (T.parent e) e < x)
    (hx2 : x < a (T.parent e) (T.parent (T.parent e))) :
    edgeMoment P env x e = ENNReal.ofReal
      (Real.Gamma (a (T.parent e) e + x) / Real.Gamma (a (T.parent e) e) *
        (Real.Gamma (a (T.parent e) (T.parent (T.parent e)) - x) /
          Real.Gamma (a (T.parent e) (T.parent (T.parent e))))) := by
  classical
  have he0 : e ≠ T.root := fun h0 ↦ he (by rw [h0, T.parent_root])
  have h1 : e ∈ T.children (T.parent e) := T.mem_children_parent he0
  have h2 : e ∈ T.nbrs (T.parent e) := T.mem_nbrs_of_mem_children h1
  have h3 : T.parent (T.parent e) ∈ T.nbrs (T.parent e) := T.parent_mem_nbrs he
  have h4 : e ≠ T.parent (T.parent e) := fun h0 ↦ T.parent_notMem_children (T.parent e) (h0 ▸ h1)
  have : Nonempty (T.nbrs (T.parent e)) := ⟨⟨e, h2⟩⟩
  have h5 := lintegral_dirichlet_div_rpow (a := fun u : T.nbrs (T.parent e) ↦ a (T.parent e) u)
    (fun u ↦ ha _ u u.2) (i := ⟨e, h2⟩) (j := ⟨_, h3⟩) (fun h0 ↦ h4 (congrArg Subtype.val h0)) hx1 hx2
  rw [← h5, ← h.lintegral_comp (T.parent e) (by fun_prop), edgeMoment]
  refine lintegral_congr fun y ↦ ?_
  rw [Env.ratio, if_neg he]

end IsDirichletEnv

end RWRETrees
