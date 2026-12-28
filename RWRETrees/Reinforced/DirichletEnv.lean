module

public import RWRETrees.Distributions.Dirichlet
public import RWRETrees.RandomEnv.Annealed
public import RWRETrees.RandomEnv.Exponents
public import RWRETrees.Reinforced.Crossings

/-! # Dirichlet random environments

* `IsDirichletEnv P env a`: the random vectors `ω_v = (ω_{v,u})_u` are independent, and `ω_v` has the
  Dirichlet distribution with parameters `(a_{v,u})_u`.
* `exists_isDirichletEnv`: such an environment exists.
* `IsDirichletEnv.annealedLaw_cyl_succ`: the transition law under the annealed law. After a path with
  the current position `x`, the walk moves to `u` with the probability to draw the colour `u` from a
  Pólya urn with the initial weights `a_{x,u}`, after each colour `w` has been drawn as many times as
  the path has moved from `x` to `w`.
* `IsDirichletEnv.edgeMoment_eq`: the moments `E[A_e^x]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω]

/-- In an infinite tree each vertex has a neighbour. -/
theorem RootedTree.nbrs_nonempty (T : RootedTree V) [Infinite V] (v : V) : (T.nbrs v).Nonempty := by
  by_cases hv : v = T.root
  · subst hv
    rw [T.nbrs_root, ← T.levelSet_one]
    exact T.levelSet_nonempty 1
  · exact ⟨_, T.parent_mem_nbrs hv⟩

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

/-- The product of the transition probabilities along a path, ordered by the vertices from which the
path moves. -/
theorem prod_step_eq (f : V → V → ℝ≥0∞) {b : ℕ → V} {n : ℕ}
    (hb : ∀ k < n, b (k + 1) ∈ T.nbrs (b k)) {W : Finset V} (hW : ∀ k < n, b k ∈ W) :
    ∏ k ∈ range n, f (b k) (b (k + 1)) =
      ∏ v ∈ W, ∏ u ∈ T.nbrs v, f v u ^ stepCount b n v u := by
  classical
  induction n with
  | zero => simp [stepCount_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun k hk ↦ hb k (hk.trans (Nat.lt_succ_self n)))
      fun k hk ↦ hW k (hk.trans (Nat.lt_succ_self n))]
    have h1 : f (b n) (b (n + 1)) =
        ∏ v ∈ W, ∏ u ∈ T.nbrs v, f v u ^ (if b n = v ∧ b (n + 1) = u then 1 else 0) := by
      rw [Finset.prod_eq_single_of_mem (b n) (hW n (Nat.lt_succ_self n)),
        Finset.prod_eq_single_of_mem (b (n + 1)) (hb n (Nat.lt_succ_self n))]
      · rw [if_pos ⟨rfl, rfl⟩, pow_one]
      · intro u _ hu
        rw [if_neg fun h ↦ hu h.2.symm, pow_zero]
      · intro v _ hv
        refine Finset.prod_eq_one fun u _ ↦ ?_
        rw [if_neg fun h ↦ hv h.1.symm, pow_zero]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [stepCount_succ, pow_add]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **The transition law under the annealed law.** After a path with the current position `x`, the
walk moves to `u` with the probability to draw the colour `u` from a Pólya urn with the initial weights
`a_{x,u}`, after each colour `w` has been drawn as many times as the path has moved from `x`
to `w`. -/
theorem IsDirichletEnv.annealedLaw_cyl_succ (h : IsDirichletEnv P env a)
    (ha : ∀ v, ∀ u ∈ T.nbrs v, 0 < a v u) {b : ℕ → V} {n : ℕ}
    (hb : ∀ k < n + 1, b (k + 1) ∈ T.nbrs (b k)) :
    annealedLaw P env (b 0) (cyl b (n + 1)) = annealedLaw P env (b 0) (cyl b n) *
      ENNReal.ofReal ((a (b n) (b (n + 1)) + stepCount b n (b n) (b (n + 1))) /
        ∑ u ∈ T.nbrs (b n), (a (b n) u + stepCount b n (b n) u)) := by
  classical
  rw [annealedLaw_cyl h.measurable rfl, annealedLaw_cyl h.measurable rfl]
  set W : Finset V := (range (n + 1)).image b with hW
  have hbW : ∀ k < n, b k ∈ W := fun k hk ↦
    Finset.mem_image_of_mem b (Finset.mem_range.2 (hk.trans (Nat.lt_succ_self n)))
  have hnW : b n ∈ W := Finset.mem_image_of_mem b (Finset.mem_range.2 (Nat.lt_succ_self n))
  have hb' : ∀ k < n, b (k + 1) ∈ T.nbrs (b k) := fun k hk ↦ hb k (hk.trans (Nat.lt_succ_self n))
  -- the factors which depend on `ω_v`
  set G : V → (V → ℝ) → ℝ≥0∞ := fun v y ↦
    ∏ u ∈ T.nbrs v, ENNReal.ofReal (y u) ^ stepCount b n v u with hG
  set G' : V → (V → ℝ) → ℝ≥0∞ := fun v y ↦
    G v y * if v = b n then ENNReal.ofReal (y (b (n + 1))) else 1 with hG'
  have hGm : ∀ v, Measurable (G v) := fun v ↦
    Finset.measurable_fun_prod _ fun u _ ↦ (measurable_pi_apply u).ennreal_ofReal.pow_const _
  have hG'm : ∀ v, Measurable (G' v) := fun v ↦ by
    refine (hGm v).mul ?_
    split_ifs
    exacts [(measurable_pi_apply _).ennreal_ofReal, measurable_const]
  have hvec : ∀ v, Measurable fun x ↦ (env x).prob v := fun v ↦ h.toIsRandomEnv.measurable_vector v
  have h1 : ∀ x, ∏ k ∈ range n, ENNReal.ofReal ((env x).prob (b k) (b (k + 1))) =
      ∏ v ∈ W, G v ((env x).prob v) := fun x ↦
    prod_step_eq (fun v u ↦ ENNReal.ofReal ((env x).prob v u)) hb' hbW
  have h2 : ∀ x, ∏ k ∈ range (n + 1), ENNReal.ofReal ((env x).prob (b k) (b (k + 1))) =
      ∏ v ∈ W, G' v ((env x).prob v) := fun x ↦ by
    rw [Finset.prod_range_succ, h1, hG', Finset.prod_mul_distrib, Finset.prod_ite_eq' W (b n),
      if_pos hnW]
  simp only [h1, h2]
  -- the factors are independent
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun W (fun v x ↦ G v ((env x).prob v))
      (h.indep.comp G hGm) fun v ↦ (hGm v).comp (hvec v),
    lintegral_prod_eq_prod_lintegral_of_indepFun W (fun v x ↦ G' v ((env x).prob v))
      (h.indep.comp G' hG'm) fun v ↦ (hG'm v).comp (hvec v),
    ← Finset.mul_prod_erase W _ hnW, ← Finset.mul_prod_erase W _ hnW]
  have h3 : ∏ v ∈ W.erase (b n), ∫⁻ x, G' v ((env x).prob v) ∂P =
      ∏ v ∈ W.erase (b n), ∫⁻ x, G v ((env x).prob v) ∂P :=
    Finset.prod_congr rfl fun v hv ↦ by
      simp only [hG', if_neg (Finset.ne_of_mem_erase hv), mul_one]
  have h4 : ∫⁻ x, G' (b n) ((env x).prob (b n)) ∂P =
      ENNReal.ofReal ((a (b n) (b (n + 1)) + stepCount b n (b n) (b (n + 1))) /
        ∑ u ∈ T.nbrs (b n), (a (b n) u + stepCount b n (b n) u)) *
          ∫⁻ x, G (b n) ((env x).prob (b n)) ∂P := by
    simp only [hG', if_true, hG]
    exact h.lintegral_prod_mul ha (b n) (stepCount b n (b n)) (hb n (Nat.lt_succ_self n))
  rw [h3, h4]
  ring

end RWRETrees
