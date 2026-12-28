module

public import RWRETrees.RandomEnv.Independence
public import RWRETrees.Walk.CoreHitting

/-! # Moments of ratios of hitting probabilities

This file contains the bound (49) for the moments of `h_{ω,N}(v_r) / h_{ω,N}(v)` in the proof of
Lemma 5.2, by backward induction on the level.

* `mom P t f`: the moment `E[f^t]`, with values in `[0, ∞]`.
* `mom_sum_le`: the bound (50), Jensen's inequality for sums.
* `measurable_hit_of_subset`: hitting probabilities depend only on the transition vectors at the
  vertices which the walk can visit before.
* `IsRandomEnv.mom_diff_le`: the bound (51).
* `IsRandomEnv.mom_ratio_le`: the bound (49).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Jensen's inequality -/

/-- The moment `E[f^t]`, with values in `[0, ∞]`. -/
noncomputable def mom (P : Measure Ω) (t : ℝ) (f : Ω → ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (f x ^ t) ∂P

/-- The function `x ↦ x^t` is convex on `(0, ∞)` for `t ≤ 0` and for `t ≥ 1`. -/
theorem convexOn_rpow_Ioi {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ ↦ x ^ t := by
  rcases ht with ht | ht
  · have h1 : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ ↦ t * Real.log x := by
      have h2 := strictConcaveOn_log_Ioi.concaveOn.neg.smul (neg_nonneg.2 ht)
      refine h2.congr fun x _ ↦ ?_
      simp
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    have h2 := h1.2 hx hy ha hb hab
    have h3 := convexOn_exp.2 (Set.mem_univ (t * Real.log x)) (Set.mem_univ (t * Real.log y))
      ha hb hab
    simp only
    rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, mul_comm _ t,
      mul_comm _ t, mul_comm _ t]
    exact (Real.exp_le_exp.2 h2).trans h3
  · exact (convexOn_rpow ht).subset (fun x hx ↦ Set.mem_Ici.2 (Set.mem_Ioi.1 hx).le) (convex_Ioi 0)

/-- **The bound (50).** If `E[Z_i^t] ≤ z_i^t` for all `i`, then `E[(∑ Z_i)^t] ≤ (∑ z_i)^t`. -/
theorem mom_sum_le {P : Measure Ω} {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {t : ℝ}
    (ht : t ≤ 0 ∨ 1 ≤ t) {Z : ι → Ω → ℝ} {z : ι → ℝ} (hZm : ∀ i ∈ s, Measurable (Z i))
    (hZ : ∀ i ∈ s, ∀ x, 0 < Z i x) (hz : ∀ i ∈ s, 0 < z i)
    (h : ∀ i ∈ s, mom P t (Z i) ≤ ENNReal.ofReal (z i ^ t)) :
    mom P t (fun x ↦ ∑ i ∈ s, Z i x) ≤ ENNReal.ofReal ((∑ i ∈ s, z i) ^ t) := by
  set S := ∑ i ∈ s, z i with hS
  have hS0 : 0 < S := Finset.sum_pos hz hs
  -- the coefficients in Jensen's inequality
  set a : ι → ℝ := fun i ↦ S ^ t * (z i / S) * (z i ^ t)⁻¹ with ha
  have ha0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ by
    have := hz i hi
    positivity
  have h1 : ∀ x, ENNReal.ofReal ((∑ i ∈ s, Z i x) ^ t) ≤
      ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (Z i x ^ t) := by
    intro x
    have h2 := (convexOn_rpow_Ioi ht).map_sum_le (t := s) (w := fun i ↦ z i / S)
      (p := fun i ↦ Z i x / z i) (fun i hi ↦ (div_pos (hz i hi) hS0).le)
      (by rw [← Finset.sum_div, div_self hS0.ne']) fun i hi ↦ div_pos (hZ i hi x) (hz i hi)
    simp only [smul_eq_mul] at h2
    have h3 : ∑ i ∈ s, z i / S * (Z i x / z i) = (∑ i ∈ s, Z i x) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := (hz i hi).ne'
      field_simp
    have hsum : 0 ≤ ∑ i ∈ s, Z i x := Finset.sum_nonneg fun i hi ↦ (hZ i hi x).le
    rw [h3, Real.div_rpow hsum hS0.le, div_le_iff₀ (Real.rpow_pos_of_pos hS0 t)] at h2
    have h4 : (∑ i ∈ s, Z i x) ^ t ≤ ∑ i ∈ s, a i * Z i x ^ t := by
      refine h2.trans_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (hZ i hi x).le (hz i hi).le, ha]
      ring
    refine (ENNReal.ofReal_le_ofReal h4).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦
      mul_nonneg (ha0 i hi) (Real.rpow_nonneg (hZ i hi x).le t)]
    exact Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_mul (ha0 i hi)
  calc mom P t (fun x ↦ ∑ i ∈ s, Z i x)
      ≤ ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (Z i x ^ t) ∂P := lintegral_mono h1
    _ = ∑ i ∈ s, ENNReal.ofReal (a i) * mom P t (Z i) := by
        rw [lintegral_finsetSum' _ fun i hi ↦
          (((hZm i hi).pow_const t).ennreal_ofReal.const_mul _).aemeasurable]
        exact Finset.sum_congr rfl fun i hi ↦
          lintegral_const_mul _ ((hZm i hi).pow_const t).ennreal_ofReal
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (z i ^ t) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_right (h i hi) _
    _ = ENNReal.ofReal (S ^ t) := by
        rw [Finset.sum_congr rfl fun i hi ↦ (ENNReal.ofReal_mul (ha0 i hi)).symm,
          ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
            mul_nonneg (ha0 i hi) (Real.rpow_nonneg (hz i hi).le t)]
        congr 1
        calc ∑ i ∈ s, a i * z i ^ t = ∑ i ∈ s, S ^ t * (z i / S) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [ha]
              exact inv_mul_cancel_right₀ (Real.rpow_pos_of_pos (hz i hi) t).ne' _
          _ = S ^ t := by rw [← Finset.mul_sum, ← Finset.sum_div, div_self hS0.ne', mul_one]

/-! ### Dependence of the hitting probabilities on the environment -/

variable {V : Type*} {T : RootedTree V} {env : Ω → Env T}

/-- The σ-field generated by the transition vectors at the vertices in `D`. -/
@[reducible] def vecField (env : Ω → Env T) (D : Set V) : MeasurableSpace Ω :=
  ⨆ i ∈ D, MeasurableSpace.comap (fun x ↦ (env x).prob i) inferInstance

omit [MeasurableSpace Ω] in
theorem vecField_mono {D D' : Set V} (h : D ⊆ D') : vecField env D ≤ vecField env D' :=
  iSup₂_le fun i hi ↦ le_iSup₂ (f := fun i (_ : i ∈ D') ↦
    MeasurableSpace.comap (fun x ↦ (env x).prob i) inferInstance) i (h hi)

omit [MeasurableSpace Ω] in
theorem measurable_comp_prob_vecField {D : Set V} {v : V} (hv : v ∈ D) {g : (V → ℝ) → ℝ}
    (hg : Measurable g) : Measurable[vecField env D] fun x ↦ g ((env x).prob v) := by
  have h1 : Measurable[MeasurableSpace.comap (fun x ↦ (env x).prob v) inferInstance]
      fun x ↦ (env x).prob v := comap_measurable _
  exact (hg.comp h1).mono (le_iSup₂ (f := fun i (_ : i ∈ D) ↦
    MeasurableSpace.comap (fun x ↦ (env x).prob i) inferInstance) v hv) le_rfl

omit [MeasurableSpace Ω] in
theorem measurable_prob_vecField {D : Set V} {v : V} (hv : v ∈ D) (u : V) :
    Measurable[vecField env D] fun x ↦ (env x).prob v u :=
  measurable_comp_prob_vecField hv (measurable_pi_apply u)

theorem IsRandomEnv.vecField_le {P : Measure Ω} (h : IsRandomEnv P env) (D : Set V) :
    vecField env D ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun i _ ↦ (h.measurable_vector i).comap_le

theorem IsRandomEnv.indep_vecField {P : Measure Ω} (h : IsRandomEnv P env) {D D' : Set V}
    (hD : Disjoint D D') : Indep (vecField env D) (vecField env D') P :=
  indep_iSup_of_disjoint (fun i ↦ (h.measurable_vector i).comap_le) h.indep.iIndep hD

/-- Moments of products of random variables that depend on disjoint sets of vectors. -/
theorem IsRandomEnv.mom_mul_eq {P : Measure Ω} (h : IsRandomEnv P env) {D D' : Set V}
    (hD : Disjoint D D') {f g : Ω → ℝ} (hf : Measurable[vecField env D] f)
    (hg : Measurable[vecField env D'] g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (t : ℝ) :
    mom P t (fun x ↦ f x * g x) = mom P t f * mom P t g := by
  have h1 := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (h.vecField_le D) (h.vecField_le D') (h.indep_vecField hD)
    (f := fun x ↦ ENNReal.ofReal (f x ^ t)) (g := fun x ↦ ENNReal.ofReal (g x ^ t))
    (@Measurable.ennreal_ofReal _ (vecField env D) _ (@Measurable.pow_const _ _ _ _ _ _ _
      (vecField env D) _ hf t))
    (@Measurable.ennreal_ofReal _ (vecField env D') _ (@Measurable.pow_const _ _ _ _ _ _ _
      (vecField env D') _ hg t))
  rw [mom, mom, mom, ← h1]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.mul_rpow (hf0 x) (hg0 x), ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 x) t)]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

omit [MeasurableSpace Ω] in
/-- If the walk started in `D` can leave `D` only through `W` and `B`, then the probability to reach
`W` before `B` depends only on the transition vectors at the vertices in `D`. -/
theorem measurable_hit_of_subset {W B D : Set V}
    (hD : ∀ v ∈ D, v ∉ W → v ∉ B → ∀ u ∈ T.nbrs v, u ∈ D ∨ u ∈ W ∨ u ∈ B) {v : V} (hv : v ∈ D) :
    Measurable[vecField env D] fun x ↦ (env x).hit W B v := by
  have h1 : ∀ n : ℕ, ∀ v ∈ D, Measurable[vecField env D] fun x ↦ (env x).hitLe W B n v := by
    intro n
    induction n with
    | zero =>
      intro v _
      by_cases hB : v ∈ B
      · simp only [Env.hitLe_eq_zero _ hB]
        exact measurable_const
      by_cases hW : v ∈ W
      · simp only [Env.hitLe_eq_one _ hW hB]
        exact measurable_const
      simp only [Env.hitLe_zero _ hW]
      exact measurable_const
    | succ n ih =>
      intro v hv
      by_cases hB : v ∈ B
      · simp only [Env.hitLe_eq_zero _ hB]
        exact measurable_const
      by_cases hW : v ∈ W
      · simp only [Env.hitLe_eq_one _ hW hB]
        exact measurable_const
      simp only [Env.hitLe_succ _ hW hB]
      refine Finset.measurable_fun_sum _ fun u hu ↦ (measurable_prob_vecField hv u).mul ?_
      by_cases hB' : u ∈ B
      · simp only [Env.hitLe_eq_zero _ hB']
        exact measurable_const
      by_cases hW' : u ∈ W
      · simp only [Env.hitLe_eq_one _ hW' hB']
        exact measurable_const
      rcases hD v hv hW hB u hu with h2 | h2 | h2
      exacts [ih u h2, absurd h2 hW', absurd h2 hB']
  let _ : MeasurableSpace Ω := vecField env D
  exact measurable_of_tendsto_metrizable (fun n ↦ h1 n v hv)
    (tendsto_pi_nhds.2 fun x ↦ (env x).tendsto_hitLe v)

omit [MeasurableSpace Ω] in
/-- For a child `w` of `u` and a descendant `v` of `w`, the probability to reach `u` before `B`
depends only on the transition vectors at `w` and its descendants. -/
theorem measurable_hit_of_isAnc {B : Set V} {u w v : V} (hw : w ∈ T.children u) (hv : T.IsAnc w v) :
    Measurable[vecField env {y | T.IsAnc w y}] fun x ↦ (env x).hit {u} B v := by
  refine measurable_hit_of_subset (fun y (hy : T.IsAnc w y) _ _ z hz ↦ ?_) hv
  rcases T.mem_nbrs.1 hz with ⟨-, rfl⟩ | hz
  · by_cases h1 : w = y
    · right
      left
      rw [← h1, RootedTree.parent_of_mem_children hw]
      rfl
    · exact Or.inl (hy.isAnc_parent h1)
  · exact Or.inl (hy.trans (RootedTree.isAnc_of_mem_children hz))

omit [MeasurableSpace Ω] in
theorem measurable_hit_of_isAnc_of_subset {B D : Set V} {u w v : V} (hw : w ∈ T.children u)
    (hv : T.IsAnc w v) (hD : {y | T.IsAnc w y} ⊆ D) :
    Measurable[vecField env D] fun x ↦ (env x).hit {u} B v :=
  (measurable_hit_of_isAnc hw hv).mono (vecField_mono hD) le_rfl

/-! ### The induction -/

/-- The random variable `h_{ω,N}(v)`. -/
noncomputable def hitN (env : Ω → Env T) (N : ℕ) (v : V) (x : Ω) : ℝ :=
  (env x).hit {T.root} (T.coreSet N) v

/-- The assumption on the numbers `R_k`: for each vertex `u ∈ V_∞` with `|u| = k - 1 > r` and `m`
children in `𝒯_∞`, and each child `w` of `u` in `𝒯_∞`, `m^t E[A_w^t] ≤ (R_{k-1} / R_k)^t`. This follows
from the definition (47) of `R_k`. -/
def IsResistance (P : Measure Ω) (env : Ω → Env T) (t : ℝ) (r : ℕ) (R : ℕ → ℝ) : Prop :=
  (∀ k, 0 < R k) ∧ ∀ u ∈ T.core, r < T.level u → ∀ w ∈ T.coreChildren u,
    ENNReal.ofReal ((#(T.coreChildren u) : ℝ) ^ t) * mom P t (fun x ↦ (env x).ratio w) ≤
      ENNReal.ofReal ((R (T.level u) / R (T.level u + 1)) ^ t)

/-- The bound (51) for all edges `{u⁻¹, u}` of `𝒯_∞` at level `j`. -/
def DiffBound (P : Measure Ω) (env : Ω → Env T) (t : ℝ) (R : ℕ → ℝ) (N j : ℕ) : Prop :=
  ∀ u ∈ T.core, T.level u = j → ∀ v ∈ T.core, T.level v < N → (v = T.parent u ∨ T.IsAnc u v) →
    mom P t (fun x ↦ (hitN env N (T.parent u) x - hitN env N u x) / hitN env N v x) ≤
      ENNReal.ofReal ((R j / ∑ k ∈ Ioc (T.level v) N, R k) ^ t)

variable {P : Measure Ω} {t : ℝ} {r N : ℕ} {R : ℕ → ℝ}

theorem measurable_hitN (h : IsRandomEnv P env) (v : V) : Measurable (hitN env N v) :=
  measurable_hit h.measurable _ _ v

omit [MeasurableSpace Ω] in
theorem hitN_pos (hpos : ∀ x, (env x).Pos) {v : V} (hv : T.level v < N) (x : Ω) :
    0 < hitN env N v x := Env.hit_coreSet_pos (hpos x) hv

omit [MeasurableSpace Ω] in
theorem hitN_lt_parent (hpos : ∀ x, (env x).Pos) {u : V} (hu : u ∈ T.core) (hu0 : u ≠ T.root)
    (huN : T.level u ≤ N) (x : Ω) : hitN env N u x < hitN env N (T.parent u) x :=
  Env.hit_coreSet_lt_parent (hpos x) hu hu0 huN

theorem sum_resistance_pos (hR : ∀ k, 0 < R k) {n : ℕ} (hn : n < N) : 0 < ∑ k ∈ Ioc n N, R k :=
  Finset.sum_pos (fun k _ ↦ hR k) ⟨N, Finset.mem_Ioc.2 ⟨hn, le_rfl⟩⟩

omit [MeasurableSpace Ω] in
/-- The telescoping identity (53). -/
theorem hitN_telescope (env : Ω → Env T) {u v : V} (huv : T.IsAnc u v) (x : Ω) :
    ∑ k ∈ Ioc (T.level u) (T.level v),
      (hitN env N (T.parent (T.anc v k)) x - hitN env N (T.anc v k) x) =
        hitN env N u x - hitN env N v x := by
  have h1 : ∀ n, T.level u ≤ n → n ≤ T.level v → ∑ k ∈ Ioc (T.level u) n,
      (hitN env N (T.parent (T.anc v k)) x - hitN env N (T.anc v k) x) =
        hitN env N u x - hitN env N (T.anc v n) x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      rw [huv.anc_eq]
      simp
    | succ n hn ih =>
      intro hnv
      rw [Finset.sum_Ioc_succ_top hn, ih (by omega), T.parent_anc (by omega)]
      ring
  have h2 := h1 (T.level v) huv.level_le le_rfl
  rwa [T.anc_level] at h2

variable [IsProbabilityMeasure P]

/-- **The bound (54).** -/
theorem mom_path_le (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos) (ht : t ≤ 0 ∨ 1 ≤ t)
    (hR : ∀ k, 0 < R k) {u v : V} (hv : v ∈ T.core) (hvN : T.level v < N) (huv : T.IsAnc u v)
    (hD : ∀ i, T.level u < i → i ≤ N → DiffBound P env t R N i) :
    mom P t (fun x ↦ hitN env N u x / hitN env N v x) ≤
      ENNReal.ofReal (((∑ k ∈ Ioc (T.level u) N, R k) / ∑ k ∈ Ioc (T.level v) N, R k) ^ t) := by
  classical
  set j := T.level u with hj
  set n := T.level v with hn
  have hjn : j ≤ n := huv.level_le
  set S := ∑ k ∈ Ioc n N, R k with hS
  have hS0 : 0 < S := sum_resistance_pos hR hvN
  -- the summands in (53)
  set Z : ℕ → Ω → ℝ := fun k x ↦ if k = j then 1 else
    (hitN env N (T.parent (T.anc v k)) x - hitN env N (T.anc v k) x) / hitN env N v x with hZ
  set z : ℕ → ℝ := fun k ↦ if k = j then 1 else R k / S with hz
  have hcore : ∀ k, T.anc v k ∈ T.core := fun k ↦ RootedTree.mem_core_of_isAnc (T.anc_isAnc v k) hv
  have hZsum : ∀ x, hitN env N u x / hitN env N v x = ∑ k ∈ Icc j n, Z k x := by
    intro x
    have hvpos := hitN_pos (N := N) hpos hvN x
    rw [← Finset.Ioc_insert_left hjn, Finset.sum_insert Finset.left_notMem_Ioc]
    have h1 : ∑ k ∈ Ioc j n, Z k x = (hitN env N u x - hitN env N v x) / hitN env N v x := by
      rw [← hitN_telescope env huv x, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ if_neg ?_
      rw [Finset.mem_Ioc] at hk
      omega
    rw [h1, hZ]
    simp only [if_true]
    field_simp
    ring
  have hzsum : ∑ k ∈ Icc j n, z k = (∑ k ∈ Ioc j N, R k) / S := by
    rw [← Finset.Ioc_insert_left hjn, Finset.sum_insert Finset.left_notMem_Ioc,
      ← Finset.sum_Ioc_consecutive R hjn hvN.le, add_div, ← hS, div_self hS0.ne']
    have h1 : ∑ k ∈ Ioc j n, z k = (∑ k ∈ Ioc j n, R k) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ if_neg ?_
      rw [Finset.mem_Ioc] at hk
      omega
    rw [h1, hz]
    simp only [if_true]
    ring
  simp only [hZsum]
  rw [← hzsum]
  refine mom_sum_le (Finset.nonempty_Icc.2 hjn) ht (fun k hk ↦ ?_) (fun k hk x ↦ ?_)
    (fun k hk ↦ ?_) fun k hk ↦ ?_
  · simp only [hZ]
    split_ifs
    · exact measurable_const
    · exact ((measurable_hitN h _).sub (measurable_hitN h _)).div (measurable_hitN h _)
  · simp only [hZ]
    split_ifs with h1
    · exact zero_lt_one
    · rw [Finset.mem_Icc] at hk
      have hlev : T.level (T.anc v k) = k := T.level_anc hk.2
      exact div_pos (sub_pos.2 (hitN_lt_parent hpos (hcore k)
        (T.anc_ne_root (by omega) hk.2) (by omega) x)) (hitN_pos hpos hvN x)
  · simp only [hz]
    split_ifs
    exacts [zero_lt_one, div_pos (hR k) hS0]
  · by_cases h1 : k = j
    · simp only [hZ, hz, if_pos h1, mom, Real.one_rpow, ENNReal.ofReal_one, lintegral_one,
        measure_univ, le_refl]
    · simp only [hZ, hz, if_neg h1]
      rw [Finset.mem_Icc] at hk
      exact hD k (by omega) (by omega) _ (hcore k) (T.level_anc hk.2) v hv hvN
        (Or.inr (T.anc_isAnc v k))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The identity (52) for the ratios. -/
theorem hitN_div_eq (hpos : ∀ x, (env x).Pos) {u v : V} (huv : T.IsAnc u v) (hu : T.level u < N)
    (x : Ω) : hitN env N v x / hitN env N u x = (env x).hit {u} (T.coreSet N) v :=
  (Env.hit_eq_div (hpos x) huv hu).symm

/-- **The bound (55)** for each child `w` of `u` in `𝒯_∞`. -/
theorem mom_child_le (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos) (ht : t ≤ 0 ∨ 1 ≤ t)
    (hR : ∀ k, 0 < R k) {u v w : V} (hv : v ∈ T.core) (hvN : T.level v < N) (huv : T.IsAnc u v)
    (hw : w ∈ T.coreChildren u)
    (hD : ∀ i, T.level u < i → i ≤ N → DiffBound P env t R N i) :
    mom P t (fun x ↦ (hitN env N u x - hitN env N w x) / hitN env N v x) ≤
      ENNReal.ofReal ((R (T.level u + 1) / ∑ k ∈ Ioc (T.level v) N, R k) ^ t) := by
  obtain ⟨hw1, hwc⟩ := RootedTree.mem_coreChildren.1 hw
  have hwl := RootedTree.level_of_mem_children hw1
  have hwp := RootedTree.parent_of_mem_children hw1
  have hjn := huv.level_le
  have huc : u ∈ T.core := RootedTree.mem_core_of_isAnc huv hv
  have huN : T.level u < N := hjn.trans_lt hvN
  -- the bound (51) for `w`
  have hDw := hD (T.level u + 1) (by omega) (by omega) w hwc hwl
  rw [hwp] at hDw
  by_cases hvu : v = u
  · exact hDw v hv hvN (Or.inl hvu)
  by_cases hwv : T.IsAnc w v
  · exact hDw v hv hvN (Or.inr hwv)
  -- the child `w'` of `u` on the path to `v`
  obtain ⟨w', hw', hw'v⟩ := huv.exists_mem_children (Ne.symm hvu)
  have hww' : w ≠ w' := fun h1 ↦ hwv (h1 ▸ hw'v)
  have hdisj : Disjoint {y | T.IsAnc w y} {y | T.IsAnc w' y} := by
    rw [Set.disjoint_left]
    intro y (hy : T.IsAnc w y) (hy' : T.IsAnc w' y)
    refine hww' ((hy.of_level_le hy' ?_).eq_of_level_eq ?_) <;>
      rw [hwl, RootedTree.level_of_mem_children hw']
  -- the two factors
  set f : Ω → ℝ := fun x ↦ (hitN env N u x - hitN env N w x) / hitN env N u x with hf
  set g : Ω → ℝ := fun x ↦ hitN env N u x / hitN env N v x with hg
  have hf1 : f = fun x ↦ 1 - (env x).hit {u} (T.coreSet N) w := by
    funext x
    have h1 := (hitN_pos (N := N) hpos huN x).ne'
    rw [hf]
    simp only
    rw [sub_div, div_self h1, hitN_div_eq hpos (RootedTree.isAnc_of_mem_children hw1) huN]
  have hg1 : g = fun x ↦ ((env x).hit {u} (T.coreSet N) v)⁻¹ := by
    funext x
    rw [hg]
    simp only
    rw [← hitN_div_eq hpos huv huN, inv_div]
  have hfm : Measurable[vecField env {y | T.IsAnc w y}] f := by
    rw [hf1]
    exact measurable_const.sub (measurable_hit_of_isAnc hw1 (T.isAnc_refl w))
  have hgm : Measurable[vecField env {y | T.IsAnc w' y}] g := by
    rw [hg1]
    exact (measurable_hit_of_isAnc hw' hw'v).inv
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ div_nonneg (sub_nonneg.2 (by
    have := hitN_lt_parent (N := N) hpos hwc (RootedTree.ne_root_of_mem_children hw1)
      (by omega) x
    rw [hwp] at this
    exact this.le)) (hitN_pos hpos huN x).le
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (hitN_pos hpos huN x).le (hitN_pos hpos hvN x).le
  have hfg : (fun x ↦ (hitN env N u x - hitN env N w x) / hitN env N v x) =
      fun x ↦ f x * g x := by
    funext x
    have h1 := (hitN_pos (N := N) hpos huN x).ne'
    have h2 := (hitN_pos (N := N) hpos hvN x).ne'
    simp only [hf, hg]
    field_simp
  rw [hfg, h.mom_mul_eq hdisj hfm hgm hf0 hg0]
  have hS1 := sum_resistance_pos hR huN
  have hS2 := sum_resistance_pos hR hvN
  refine (mul_le_mul' (hDw u huc huN (Or.inl rfl))
    (mom_path_le h hpos ht hR hv hvN huv hD)).trans_eq ?_
  have hR1 := hR (T.level u + 1)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

theorem measurable_one_sub_mul_inv {Ω' : Type*} [MeasurableSpace Ω'] {f g : Ω' → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ (1 - f x) * (g x)⁻¹ :=
  (measurable_const.sub hf).mul hg.inv

omit [MeasurableSpace Ω] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The ratio `A_w` depends only on the transition vector at the parent of `w`. -/
theorem measurable_ratio_vecField {u w : V} (hw : w ∈ T.children u) :
    Measurable[vecField env {u}] fun x ↦ (env x).ratio w := by
  have h1 : (fun x ↦ (env x).ratio w) = fun x ↦ vecRatio T w ((env x).prob u) := by
    funext x
    rw [ratio_eq_vecRatio, RootedTree.parent_of_mem_children hw]
  rw [h1]
  exact measurable_comp_prob_vecField (Set.mem_singleton u) (measurable_vecRatio w)

/-- The induction step for (51), if `v` is `u` or a descendant of `u`. -/
theorem mom_diff_le_of_isAnc (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos)
    (ht : t ≤ 0 ∨ 1 ≤ t) (hR : IsResistance P env t r R) {u v : V} (hur : r < T.level u)
    (hv : v ∈ T.core) (hvN : T.level v < N) (huv : T.IsAnc u v)
    (hD : ∀ i, T.level u < i → i ≤ N → DiffBound P env t R N i) :
    mom P t (fun x ↦ (hitN env N (T.parent u) x - hitN env N u x) / hitN env N v x) ≤
      ENNReal.ofReal ((R (T.level u) / ∑ k ∈ Ioc (T.level v) N, R k) ^ t) := by
  have hu0 : u ≠ T.root := T.level_pos_iff.1 (by omega)
  have huc : u ∈ T.core := RootedTree.mem_core_of_isAnc huv hv
  have huN : T.level u < N := huv.level_le.trans_lt hvN
  set j := T.level u with hj
  set S := ∑ k ∈ Ioc (T.level v) N, R k with hS
  have hS0 : 0 < S := sum_resistance_pos hR.1 hvN
  have hRj := hR.1 j
  have hRj1 := hR.1 (j + 1)
  set m := #(T.coreChildren u) with hm
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast Finset.card_pos.2 (RootedTree.coreChildren_nonempty huc)
  -- the recursion
  set Z : V → Ω → ℝ := fun w x ↦
    (env x).ratio w * ((hitN env N u x - hitN env N w x) / hitN env N v x) with hZ
  have hrec : ∀ x, (hitN env N (T.parent u) x - hitN env N u x) / hitN env N v x =
      ∑ w ∈ T.coreChildren u, Z w x := by
    intro x
    have h1 := Env.hit_parent_sub_eq (N := N) (hpos x) hu0 huN
    simp only [hitN, hZ]
    rw [h1, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ ↦ mul_div_assoc _ _ _
  have hdiff : ∀ w ∈ T.coreChildren u, ∀ x, 0 < (hitN env N u x - hitN env N w x) /
      hitN env N v x := by
    intro w hw x
    obtain ⟨hw1, hwc⟩ := RootedTree.mem_coreChildren.1 hw
    have h1 := hitN_lt_parent (N := N) hpos hwc (RootedTree.ne_root_of_mem_children hw1)
      (by rw [RootedTree.level_of_mem_children hw1]; omega) x
    rw [RootedTree.parent_of_mem_children hw1] at h1
    exact div_pos (sub_pos.2 h1) (hitN_pos hpos hvN x)
  have hratio : ∀ w ∈ T.coreChildren u, ∀ x, 0 < (env x).ratio w := fun w hw x ↦
    Env.ratio_pos (hpos x) (RootedTree.ne_root_of_mem_children (RootedTree.mem_coreChildren.1 hw).1)
  have hsum : ∑ _w ∈ T.coreChildren u, R j / (m * S) = R j / S := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hm]
    field_simp
  simp only [hrec]
  rw [← hsum]
  refine mom_sum_le (RootedTree.coreChildren_nonempty huc) ht (fun w hw ↦ ?_)
    (fun w hw x ↦ mul_pos (hratio w hw x) (hdiff w hw x)) (fun w hw ↦ by positivity) fun w hw ↦ ?_
  · exact (measurable_ratio h.measurable w).mul
      (((measurable_hitN h _).sub (measurable_hitN h _)).div (measurable_hitN h _))
  -- independence of `A_w` and the second factor
  obtain ⟨hw1, hwc⟩ := RootedTree.mem_coreChildren.1 hw
  have hsub : ∀ {w' : V}, w' ∈ T.children u → {y | T.IsAnc w' y} ⊆ {u}ᶜ := by
    intro w' hw' y (hy : T.IsAnc w' y) (hyu : y = u)
    have := hy.level_le
    rw [hyu, RootedTree.level_of_mem_children hw'] at this
    omega
  have hgm : Measurable[vecField env {u}ᶜ] fun x ↦
      (hitN env N u x - hitN env N w x) / hitN env N v x := by
    have h1 : (fun x ↦ (hitN env N u x - hitN env N w x) / hitN env N v x) = fun x ↦
        (1 - (env x).hit {u} (T.coreSet N) w) * ((env x).hit {u} (T.coreSet N) v)⁻¹ := by
      funext x
      have h2 := (hitN_pos (N := N) hpos huN x).ne'
      have h3 := (hitN_pos (N := N) hpos hvN x).ne'
      rw [← hitN_div_eq hpos huv huN, ← hitN_div_eq hpos (RootedTree.isAnc_of_mem_children hw1) huN]
      field_simp
    rw [h1]
    refine @measurable_one_sub_mul_inv Ω (vecField env {u}ᶜ) _ _
      (measurable_hit_of_isAnc_of_subset hw1 (T.isAnc_refl w) (hsub hw1)) ?_
    by_cases hvu : v = u
    · have h2 : (fun x ↦ (env x).hit {u} (T.coreSet N) v) = fun _ ↦ 1 := funext fun x ↦
        (env x).hit_eq_one (by simpa using hvu) (Env.notMem_coreSet hvN)
      rw [h2]
      exact measurable_const
    · obtain ⟨w', hw', hw'v⟩ := huv.exists_mem_children (Ne.symm hvu)
      exact measurable_hit_of_isAnc_of_subset hw' hw'v (hsub hw')
  rw [hZ]
  simp only
  rw [h.mom_mul_eq disjoint_compl_right (measurable_ratio_vecField hw1) hgm
    (fun x ↦ (hratio w hw x).le) (fun x ↦ (hdiff w hw x).le)]
  have h1 := mom_child_le h hpos ht hR.1 hv hvN huv hw hD
  have h2 := hR.2 u huc hur w hw
  rw [← hj, ← hm] at h2
  have hmt : ENNReal.ofReal ((m : ℝ) ^ t) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [← ENNReal.mul_le_mul_iff_right hmt ENNReal.ofReal_ne_top, ← mul_assoc]
  refine (mul_le_mul' h2 h1).trans_eq ?_
  rw [← hj, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
    ← hS]
  congr 2
  field_simp

/-- **The bound (51)**, by backward induction on the level. -/
theorem IsRandomEnv.mom_diff_le (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos)
    (ht : t ≤ -1 ∨ 1 ≤ t) (hR : IsResistance P env t r R) {j : ℕ} (hrj : r < j) (hjN : j ≤ N) :
    DiffBound P env t R N j := by
  have ht' : t ≤ 0 ∨ 1 ≤ t := ht.imp_left fun h1 ↦ by linarith
  induction hk : N - j using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    have hD : ∀ i, j < i → i ≤ N → DiffBound P env t R N i := fun i h1 h2 ↦
      ih (N - i) (by omega) (by omega) h2 rfl
    intro u hu huj v hv hvN huv
    have hu0 : u ≠ T.root := T.level_pos_iff.1 (by omega)
    subst huj
    rcases huv with rfl | huv
    · -- the case `v = u⁻¹`
      have hpl : T.level (T.parent u) = T.level u - 1 := T.level_parent u
      have hRj := hR.1 (T.level u)
      have hsum : ∑ k ∈ Ioc (T.level (T.parent u)) N, R k =
          R (T.level u) + ∑ k ∈ Ioc (T.level u) N, R k := by
        rw [hpl, ← Finset.sum_Ioc_consecutive R (Nat.sub_le (T.level u) 1) hjN]
        congr 1
        obtain ⟨l, hl⟩ : ∃ l, T.level u = l + 1 := ⟨T.level u - 1, by omega⟩
        rw [hl, Nat.add_sub_cancel, Finset.sum_Ioc_succ_top le_rfl]
        simp
      rcases hjN.eq_or_lt with hjN | hjN
      · -- level `N`
        have h1 : ∀ x, (hitN env N (T.parent u) x - hitN env N u x) / hitN env N (T.parent u) x =
            1 := fun x ↦ by
          have h2 : hitN env N u x = 0 := Env.hit_coreSet_eq_zero hu hjN _
          rw [h2, sub_zero, div_self (hitN_pos hpos hvN x).ne']
        simp only [h1, mom, Real.one_rpow, ENNReal.ofReal_one, lintegral_one, measure_univ]
        rw [hsum, hjN]
        simp only [Finset.Ioc_self, Finset.sum_empty, add_zero]
        rw [div_self (hR.1 N).ne', Real.one_rpow, ENNReal.ofReal_one]
      · set S := ∑ k ∈ Ioc (T.level u) N, R k with hS
        have hS0 : 0 < S := sum_resistance_pos hR.1 hjN
        -- the bound for `v = u`
        have h1 := mom_diff_le_of_isAnc h hpos ht' hR hrj hu hjN (T.isAnc_refl u) hD
        rw [← hS] at h1
        have hdiff : ∀ x, 0 < hitN env N (T.parent u) x - hitN env N u x := fun x ↦
          sub_pos.2 (hitN_lt_parent hpos hu hu0 hjN.le x)
        -- apply (50) with exponent `-t`
        set Z : Bool → Ω → ℝ := fun b x ↦ if b then 1 else
          hitN env N u x / (hitN env N (T.parent u) x - hitN env N u x) with hZ
        set z : Bool → ℝ := fun b ↦ if b then 1 else S / R (T.level u) with hz
        have h2 : mom P t (fun x ↦ (hitN env N (T.parent u) x - hitN env N u x) /
            hitN env N (T.parent u) x) = mom P (-t) fun x ↦ ∑ b ∈ Finset.univ, Z b x := by
          refine lintegral_congr fun x ↦ ?_
          have h3 := hdiff x
          have h4 := hitN_pos (N := N) hpos hvN x
          simp only [hZ, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
          have h5 : (1 : ℝ) + hitN env N u x / (hitN env N (T.parent u) x - hitN env N u x) =
              ((hitN env N (T.parent u) x - hitN env N u x) / hitN env N (T.parent u) x)⁻¹ := by
            field_simp
            ring
          rw [h5, Real.inv_rpow (div_pos h3 h4).le, Real.rpow_neg (div_pos h3 h4).le, inv_inv]
        have h3 : (R (T.level u) / (R (T.level u) + S)) ^ t = (∑ b ∈ Finset.univ, z b) ^ (-t) := by
          simp only [hz, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
          have h5 : (1 : ℝ) + S / R (T.level u) = (R (T.level u) / (R (T.level u) + S))⁻¹ := by
            field_simp
          rw [h5, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        rw [h2, hsum, h3]
        refine mom_sum_le Finset.univ_nonempty ?_ (fun b _ ↦ ?_) (fun b _ x ↦ ?_) (fun b _ ↦ ?_)
          fun b _ ↦ ?_
        · rcases ht with ht | ht
          · right
            linarith
          · left
            linarith
        · cases b
          · exact (measurable_hitN h _).div ((measurable_hitN h _).sub (measurable_hitN h _))
          · exact measurable_const
        · cases b
          · exact div_pos (hitN_pos hpos hjN x) (hdiff x)
          · exact zero_lt_one
        · cases b
          · exact div_pos hS0 hRj
          · exact zero_lt_one
        · cases b
          · -- the reciprocal
            have h4 : mom P (-t) (Z false) = mom P t fun x ↦
                (hitN env N (T.parent u) x - hitN env N u x) / hitN env N u x := by
              refine lintegral_congr fun x ↦ ?_
              have h5 := div_pos (hdiff x) (hitN_pos (N := N) hpos hjN x)
              simp only [hZ, Bool.false_eq_true, if_false]
              rw [← inv_div, Real.inv_rpow h5.le, Real.rpow_neg h5.le, inv_inv]
            have h5 : z false ^ (-t) = (R (T.level u) / S) ^ t := by
              simp only [hz, Bool.false_eq_true, if_false]
              rw [← inv_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
            rw [h4, h5]
            exact h1
          · simp [hZ, hz, mom]
    · -- the case `v ≥ u`
      exact mom_diff_le_of_isAnc h hpos ht' hR hrj hv hvN huv hD

/-- **The bound (49)**: `E[(h_{ω,N}(v_r) / h_{ω,N}(v))^t] ≤ (∑_{k = r+1}^N R_k / ∑_{k = n+1}^N R_k)^t`
for `v ∈ V_∞` with `r ≤ n = |v| < N`, where `v_r` is the ancestor of `v` at level `r`. -/
theorem IsRandomEnv.mom_ratio_le (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos)
    (ht : t ≤ -1 ∨ 1 ≤ t) (hR : IsResistance P env t r R) {v : V} (hv : v ∈ T.core)
    (hrv : r ≤ T.level v) (hvN : T.level v < N) :
    mom P t (fun x ↦ hitN env N (T.anc v r) x / hitN env N v x) ≤
      ENNReal.ofReal (((∑ k ∈ Ioc r N, R k) / ∑ k ∈ Ioc (T.level v) N, R k) ^ t) := by
  have h1 := mom_path_le h hpos (ht.imp_left fun h1 ↦ by linarith) hR.1 hv hvN (T.anc_isAnc v r)
    fun i hi hiN ↦ h.mom_diff_le hpos ht hR (by rwa [T.level_anc hrv] at hi) hiN
  rwa [T.level_anc hrv] at h1

end RWRETrees
