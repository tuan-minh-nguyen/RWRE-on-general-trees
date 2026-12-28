module

public import RWRETrees.Walk.Lyapunov

/-! # Random environments

* `IsRandomEnv P env`: the map `env` is a random environment on the probability space `(Ω, P)`: the
  random vectors `ω_v = (ω_{v,u})_u` are independent, and `ω_{v,u}` is positive almost surely for
  neighbours `u, v`.
* `Env.replaceOn ω F`: the environment `ω` with the vectors `ω_v`, `v ∈ F`, replaced by the uniform
  probability vector on the neighbours of `v`.
* `Env.isTransient_iff_of_finite`: changing finitely many of the vectors `ω_v` does not change
  transience.
* `IsRandomEnv.ae_isTransient_or`: the zero-one law. The walk is almost surely transient or almost
  surely recurrent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

/-! ### Changing the environment -/

namespace Env

open scoped Classical in
/-- The uniform probability vector on the neighbours of `v`. -/
noncomputable def uniformProb (T : RootedTree V) (v u : V) : ℝ :=
  if u ∈ T.nbrs v then (#(T.nbrs v) : ℝ)⁻¹ else 0

theorem uniformProb_pos {v u : V} (h : u ∈ T.nbrs v) : 0 < uniformProb T v u := by
  classical
  rw [uniformProb, if_pos h]
  have : 0 < #(T.nbrs v) := Finset.card_pos.2 ⟨u, h⟩
  positivity

open scoped Classical in
/-- The environment `ω` with the vectors `ω_v`, `v ∈ F`, replaced by the uniform probability
vectors. -/
noncomputable def replaceOn (ω : Env T) (F : Set V) : Env T where
  prob v u := if v ∈ F then uniformProb T v u else ω.prob v u
  nonneg v u := by
    split_ifs
    · rw [uniformProb]
      split_ifs <;> positivity
    · exact ω.nonneg v u
  eq_zero v u h := by
    split_ifs
    · exact if_neg h
    · exact ω.eq_zero v u h
  sum_eq_one v := by
    split_ifs
    · have h1 : ∀ u ∈ T.nbrs v, uniformProb T v u = (#(T.nbrs v) : ℝ)⁻¹ := fun u hu ↦ if_pos hu
      have h2 : (#(T.nbrs v) : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 (ω.nbrs_nonempty v)).ne'
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h2]
    · exact ω.sum_eq_one v

theorem replaceOn_of_mem (ω : Env T) {F : Set V} {v : V} (h : v ∈ F) (u : V) :
    (ω.replaceOn F).prob v u = uniformProb T v u := by
  classical
  exact if_pos h

theorem replaceOn_of_notMem (ω : Env T) {F : Set V} {v : V} (h : v ∉ F) (u : V) :
    (ω.replaceOn F).prob v u = ω.prob v u := by
  classical
  exact if_neg h

theorem replaceOn_pos {ω : Env T} {F : Set V} (h : ∀ v ∉ F, ∀ u ∈ T.nbrs v, 0 < ω.prob v u) :
    (ω.replaceOn F).Pos := by
  intro v u hu
  by_cases hv : v ∈ F
  · rw [ω.replaceOn_of_mem hv]
    exact uniformProb_pos hu
  · rw [ω.replaceOn_of_notMem hv]
    exact h v hv u hu

/-- The vertices at which the transition vector has a zero entry. -/
def badSet (ω : Env T) : Set V := {v | ¬∀ u ∈ T.nbrs v, 0 < ω.prob v u}

/-- The environment `ω` with the vectors that have a zero entry replaced by uniform ones. -/
noncomputable def positivePart (ω : Env T) : Env T := ω.replaceOn ω.badSet

theorem positivePart_pos (ω : Env T) : ω.positivePart.Pos :=
  replaceOn_pos fun v hv ↦ by simpa [badSet] using hv

theorem positivePart_eq {ω : Env T} (h : ω.Pos) : ω.positivePart = ω := by
  refine Env.ext fun v u ↦ ω.replaceOn_of_notMem (F := ω.badSet) (v := v) ?_ u
  exact fun hv : ¬_ ↦ hv (h v)

theorem ratio_congr {ω ω' : Env T} {v : V} (h : ω.prob (T.parent v) = ω'.prob (T.parent v)) :
    ω.ratio v = ω'.ratio v := by
  classical
  rw [ratio, ratio]
  split_ifs with hp
  · rw [← hp, h]
  · rw [h]

/-- Changing finitely many of the vectors `ω_v` changes the conductances at most by a constant
factor. -/
theorem exists_cond_le {ω ω' : Env T} (hω' : ω'.Pos) {F : Set V} (hF : F.Finite)
    (h : ∀ v ∉ F, ω.prob v = ω'.prob v) : ∃ K : ℝ, ∀ v, ω.cond v ≤ K * ω'.cond v := by
  classical
  set U : Finset V := hF.toFinset.biUnion T.children with hU
  set r : V → ℝ := fun u ↦ ω.ratio u / ω'.ratio u with hr
  have hr1 : ∀ u, u ≠ T.root → u ∉ U → r u = 1 := by
    intro u hu huU
    have h1 : T.parent u ∉ F := fun h2 ↦ huU (Finset.mem_biUnion.2
      ⟨T.parent u, hF.mem_toFinset.2 h2, T.mem_children_parent hu⟩)
    rw [hr]
    simp only
    rw [ratio_congr (h _ h1)]
    exact div_self (ratio_pos hω' hu).ne'
  refine ⟨∏ u ∈ U, max 1 (r u), fun v ↦ ?_⟩
  have h2 : ω.cond v = (∏ u ∈ T.path v, r u) * ω'.cond v := by
    rw [cond, cond, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    exact (div_mul_cancel₀ _ (ratio_pos hω' (T.mem_path.1 hu).1).ne').symm
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (cond_pos hω' v).le
  have h3 : ∏ u ∈ T.path v, r u = ∏ u ∈ T.path v ∩ U, r u := by
    refine (Finset.prod_subset Finset.inter_subset_left fun u hu hu' ↦ ?_).symm
    exact hr1 u (T.mem_path.1 hu).1 fun h4 ↦ hu' (Finset.mem_inter.2 ⟨hu, h4⟩)
  have hr0 : ∀ u, 0 ≤ r u := fun u ↦ div_nonneg (ω.ratio_nonneg u) (ω'.ratio_nonneg u)
  rw [h3]
  calc ∏ u ∈ T.path v ∩ U, r u ≤ ∏ u ∈ T.path v ∩ U, max 1 (r u) :=
        Finset.prod_le_prod (fun u _ ↦ hr0 u) fun u _ ↦ le_max_right _ _
    _ ≤ ∏ u ∈ U, max 1 (r u) := by
        rw [← Finset.prod_sdiff (Finset.inter_subset_right : T.path v ∩ U ⊆ U)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun u _ ↦ le_trans zero_le_one
          (le_max_left _ _)) (Finset.one_le_prod fun u _ ↦ le_max_left _ _)

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Changing finitely many of the vectors `ω_v` does not change transience. -/
theorem isTransient_iff_of_finite {ω ω' : Env T} (hω : ω.Pos) (hω' : ω'.Pos) {F : Set V}
    (hF : F.Finite) (h : ∀ v ∉ F, ω.prob v = ω'.prob v) : ω.IsTransient ↔ ω'.IsTransient := by
  have key : ∀ {ω ω' : Env T}, ω.Pos → ω'.Pos → (∀ v ∉ F, ω.prob v = ω'.prob v) →
      ω.IsTransient → ω'.IsTransient := by
    intro ω ω' hω hω' h hT
    obtain ⟨K, hK⟩ := exists_cond_le hω' hF h
    exact hT.of_le (hasConductance_cond hω) (fun v _ ↦ cond_pos hω v) (hasConductance_cond hω')
      (fun v _ ↦ cond_pos hω' v) fun v _ ↦ hK v
  exact ⟨key hω hω' h, key hω' hω fun v hv ↦ (h v hv).symm⟩

end Env

/-! ### Random environments -/

variable {Ω : Type*}

/-- The map `env` is a random environment on `(Ω, P)`: the random vectors `(ω_{v,u})_u`, `v ∈ V`, are
independent, and `ω_{v,u}` is positive almost surely for neighbours `u, v`. -/
structure IsRandomEnv [MeasurableSpace Ω] (P : Measure Ω) (env : Ω → Env T) : Prop where
  measurable : ∀ v u, Measurable fun x ↦ (env x).prob v u
  indep : iIndepFun (fun v x ↦ (env x).prob v) P
  pos : ∀ᵐ x ∂P, (env x).Pos

section Measurability

variable [MeasurableSpace Ω] {env : Ω → Env T} [MeasurableSpace V] [DiscreteMeasurableSpace V]

theorem measurable_hitLe (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (W B : Set V) (n : ℕ)
    (v : V) : Measurable fun x ↦ (env x).hitLe W B n v := by
  by_cases hB : v ∈ B
  · simp only [Env.hitLe_eq_zero _ hB]
    exact measurable_const
  by_cases hW : v ∈ W
  · simp only [Env.hitLe_eq_one _ hW hB]
    exact measurable_const
  induction n generalizing v with
  | zero =>
    simp only [Env.hitLe_zero _ hW]
    exact measurable_const
  | succ n ih =>
    simp only [Env.hitLe_succ _ hW hB]
    refine Finset.measurable_fun_sum _ fun u _ ↦ (h v u).mul ?_
    by_cases hB' : u ∈ B
    · simp only [Env.hitLe_eq_zero _ hB']
      exact measurable_const
    by_cases hW' : u ∈ W
    · simp only [Env.hitLe_eq_one _ hW' hB']
      exact measurable_const
    exact ih u hB' hW'

/-- The hitting probabilities are measurable functions of the environment. -/
theorem measurable_hit (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (W B : Set V) (v : V) :
    Measurable fun x ↦ (env x).hit W B v :=
  measurable_of_tendsto_metrizable (fun n ↦ measurable_hitLe h W B n v)
    (tendsto_pi_nhds.2 fun x ↦ (env x).tendsto_hitLe v)

theorem measurableSet_isTransient (h : ∀ v u, Measurable fun x ↦ (env x).prob v u)
    (hpos : ∀ x, (env x).Pos) : MeasurableSet {x | (env x).IsTransient} := by
  have := T.countable
  have h1 : {x | (env x).IsTransient} = ⋃ v, {x | (env x).hitRoot v < 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact (env x).isTransient_iff (hpos x)
  rw [h1]
  exact MeasurableSet.iUnion fun v ↦ measurableSet_lt (measurable_hit h _ _ v) measurable_const

end Measurability

namespace IsRandomEnv

variable [MeasurableSpace Ω] {P : Measure Ω} {env : Ω → Env T}

theorem measurable_vector (h : IsRandomEnv P env) (v : V) : Measurable fun x ↦ (env x).prob v :=
  measurable_pi_iff.2 (h.measurable v)

/-- Applying a measurable function to each of the vectors `ω_v`. -/
theorem map (h : IsRandomEnv P env) {env' : Ω → Env T} (g : V → (V → ℝ) → V → ℝ)
    (hg : ∀ v, Measurable (g v)) (heq : ∀ x v, (env' x).prob v = g v ((env x).prob v))
    (hpos : ∀ᵐ x ∂P, (env' x).Pos) : IsRandomEnv P env' := by
  have h1 : ∀ v, (fun x ↦ (env' x).prob v) = fun x ↦ g v ((env x).prob v) := fun v ↦
    funext fun x ↦ heq x v
  refine ⟨fun v u ↦ ?_, ?_, hpos⟩
  · have h2 : Measurable fun x ↦ (env' x).prob v := by
      rw [h1]
      exact (hg v).comp (h.measurable_vector v)
    exact (measurable_pi_apply u).comp h2
  · have h2 := h.indep.comp g hg
    convert! h2 using 1
    funext v
    exact h1 v

/-- Replacing the vectors `ω_v`, `v ∈ F`, by uniform vectors. -/
theorem replaceOn (h : IsRandomEnv P env) (F : Set V) :
    IsRandomEnv P fun x ↦ (env x).replaceOn F := by
  classical
  refine h.map (fun v y ↦ if v ∈ F then Env.uniformProb T v else y) (fun v ↦ ?_) (fun x v ↦ ?_) ?_
  · split_ifs
    exacts [measurable_const, measurable_id]
  · funext u
    by_cases hv : v ∈ F
    · rw [(env x).replaceOn_of_mem hv, if_pos hv]
    · rw [(env x).replaceOn_of_notMem hv, if_neg hv]
  · filter_upwards [h.pos] with x hx
    exact Env.replaceOn_pos fun v _ ↦ hx v

/-- Almost surely the environment is equal to its positive part. -/
theorem ae_positivePart_eq (h : IsRandomEnv P env) : ∀ᵐ x ∂P, (env x).positivePart = env x :=
  h.pos.mono fun _ hx ↦ Env.positivePart_eq hx

theorem positivePart (h : IsRandomEnv P env) : IsRandomEnv P fun x ↦ (env x).positivePart := by
  classical
  refine h.map (fun v y ↦ if ∀ u ∈ T.nbrs v, 0 < y u then y else Env.uniformProb T v) (fun v ↦ ?_)
    (fun x v ↦ ?_) (Eventually.of_forall fun x ↦ (env x).positivePart_pos)
  · refine Measurable.ite ?_ measurable_id measurable_const
    have : {y : V → ℝ | ∀ u ∈ T.nbrs v, 0 < y u} = ⋂ u ∈ T.nbrs v, {y | 0 < y u} := by
      ext y
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun u _ ↦
      measurableSet_lt measurable_const (measurable_pi_apply u)
  · funext u
    by_cases hv : ∀ u ∈ T.nbrs v, 0 < (env x).prob v u
    · have h1 : v ∉ (env x).badSet := fun h' : ¬_ ↦ h' hv
      rw [if_pos hv, Env.positivePart, (env x).replaceOn_of_notMem h1]
    · rw [if_neg hv, Env.positivePart, (env x).replaceOn_of_mem hv]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The zero-one law for a random environment which is positive everywhere. -/
theorem measure_isTransient_eq [Infinite V] (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos) :
    P {x | (env x).IsTransient} = 0 ∨ P {x | (env x).IsTransient} = 1 := by
  have := T.countable
  obtain ⟨e⟩ : Nonempty (ℕ ≃ V) := nonempty_equiv_of_countable
  set s : ℕ → MeasurableSpace Ω := fun n ↦
    MeasurableSpace.comap (fun x ↦ (env x).prob (e n)) inferInstance with hs
  have hsle : ∀ n, s n ≤ ‹MeasurableSpace Ω› := fun n ↦ (h.measurable_vector (e n)).comap_le
  have hindep : iIndep s P := (h.indep.precomp e.injective).iIndep
  refine measure_zero_or_one_of_measurableSet_limsup_atTop hsle hindep ?_
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  -- replace the vectors with index smaller than `n`
  set F : Set V := e '' {i | i < n} with hF
  have hFfin : F.Finite := (Set.finite_lt_nat n).image e
  have h1 : {x | (env x).IsTransient} = {x | ((env x).replaceOn F).IsTransient} := by
    ext x
    refine Env.isTransient_iff_of_finite (hpos x) (Env.replaceOn_pos fun v _ ↦ hpos x v) hFfin
      fun v hv ↦ funext fun u ↦ ((env x).replaceOn_of_notMem hv u).symm
  rw [h1]
  refine @measurableSet_isTransient V T Ω (⨆ i ≥ n, s i) (fun x ↦ (env x).replaceOn F) _ _ ?_
    fun x ↦ Env.replaceOn_pos fun v _ ↦ hpos x v
  intro v u
  by_cases hv : v ∈ F
  · simp only [Env.replaceOn_of_mem _ hv]
    exact measurable_const
  · simp only [Env.replaceOn_of_notMem _ hv]
    have h2 : n ≤ e.symm v := by
      by_contra! hlt
      exact hv ⟨e.symm v, hlt, e.apply_symm_apply v⟩
    have h3 : s (e.symm v) ≤ ⨆ i ≥ n, s i := le_iSup₂ (f := fun i (_ : i ≥ n) ↦ s i) _ h2
    refine Measurable.mono ?_ h3 le_rfl
    have h4 : Measurable[s (e.symm v)] fun x ↦ (env x).prob (e (e.symm v)) := comap_measurable _
    rw [e.apply_symm_apply] at h4
    exact (measurable_pi_apply u).comp h4

/-- **The zero-one law.** The walk is almost surely transient or almost surely recurrent. -/
theorem ae_isTransient_or [Infinite V] [IsProbabilityMeasure P] (h : IsRandomEnv P env) :
    (∀ᵐ x ∂P, (env x).IsTransient) ∨ ∀ᵐ x ∂P, (env x).IsRecurrent := by
  have hmeas : MeasurableSet {x | (env x).positivePart.IsTransient} :=
    measurableSet_isTransient h.positivePart.measurable fun x ↦ (env x).positivePart_pos
  rcases h.positivePart.measure_isTransient_eq fun x ↦ (env x).positivePart_pos with h1 | h1
  · right
    rw [measure_eq_zero_iff_ae_notMem] at h1
    filter_upwards [h1, h.pos] with x hx hx'
    have hx2 : ¬(env x).positivePart.IsTransient := hx
    rw [Env.positivePart_eq hx'] at hx2
    exact ((env x).not_isTransient_iff hx').1 hx2
  · left
    rw [← prob_compl_eq_zero_iff hmeas, measure_eq_zero_iff_ae_notMem] at h1
    filter_upwards [h1, h.pos] with x hx hx'
    rw [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, Env.positivePart_eq hx'] at hx
    exact hx

end IsRandomEnv

end RWRETrees
