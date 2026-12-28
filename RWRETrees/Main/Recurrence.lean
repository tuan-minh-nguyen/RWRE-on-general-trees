module

public import RWRETrees.LargeDeviation.Kappa
public import RWRETrees.LargeDeviation.PathBound
public import RWRETrees.RandomEnv.Independence
public import RWRETrees.Tree.BoundaryMeasure

/-! # Proof of recurrence in Theorem 1.1

* `Env.isRecurrent_of_minCut_eq_zero`: if `inf_π ∑_{e ∈ π} κ(e) = 0` for
  `κ(e) = (∑_{g ≤ e} c(g)⁻¹)⁻¹`, then the walk is recurrent.
* `exists_lintegral_kappa_le`: the bound `E[κ(e)] ≤ C |e|^(b - λ)`.
* `IsRandomEnv.ae_isRecurrent`: the first part of Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

/-! ### Energy and recurrence -/

/-- The identity `∑_{|e| ≤ n} θ(e)² / c(e) = ∑_{|v| = n} θ(v) f(v)`, by the node law. -/
theorem RootedTree.sum_energy_eq (c : V → ℝ) (θ : T.Flow) (n : ℕ) :
    ∑ k ∈ range n, ∑ e ∈ T.levelSet (k + 1), θ e ^ 2 / c e =
      ∑ v ∈ T.levelSet n, θ v * T.lyapunov c θ v := by
  induction n with
  | zero => simp [T.lyapunov_root]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, T.sum_levelSet_succ, T.sum_levelSet_succ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : ∀ w ∈ T.children v, θ w * T.lyapunov c θ w =
        θ w * T.lyapunov c θ v + θ w ^ 2 / c w := fun w hw ↦ by
      rw [T.lyapunov_of_mem_children c θ hw]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, θ.node_law]

/-- A unit flow with bounded Lyapunov function has finite energy. -/
theorem RootedTree.tsum_energy_le {c : V → ℝ} (hc : ∀ v, v ≠ T.root → 0 < c v) {θ : T.Flow}
    (hθ : θ.IsUnit) {S : ℝ} (hS : ∀ v, T.lyapunov c θ v ≤ S) :
    ∑' e : T.Edge, ENNReal.ofReal (θ e ^ 2 / c e) ≤ ENNReal.ofReal S := by
  rw [T.tsum_edge_eq_tsum_levelSet fun e ↦ ENNReal.ofReal (θ e ^ 2 / c e), ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  have h0 : ∀ k, ∀ e ∈ T.levelSet (k + 1), 0 ≤ θ e ^ 2 / c e := fun k e he ↦
    div_nonneg (sq_nonneg _) (hc e (T.level_pos_iff.1 (by rw [T.mem_levelSet.1 he]; omega))).le
  have h1 : ∑ k ∈ range n, ∑ e ∈ T.levelSet (k + 1), ENNReal.ofReal (θ e ^ 2 / c e) =
      ENNReal.ofReal (∑ k ∈ range n, ∑ e ∈ T.levelSet (k + 1), θ e ^ 2 / c e) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg (h0 k)]
    exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_sum_of_nonneg (h0 k)).symm
  rw [h1, T.sum_energy_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ v ∈ T.levelSet n, θ v * T.lyapunov c θ v ≤ ∑ v ∈ T.levelSet n, θ v * S :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hS v) (θ.nonneg v)
    _ = S := by rw [← Finset.sum_mul, θ.sum_levelSet, show θ.strength = 1 from hθ, one_mul]

/-- The number `κ(e) = (∑_{g ≤ e} c(g)⁻¹)⁻¹`. -/
noncomputable def Env.pathKappa (ω : Env T) (e : V) : ℝ := (∑ g ∈ T.path e, (ω.cond g)⁻¹)⁻¹

theorem Env.pathKappa_nonneg {ω : Env T} (e : V) : 0 ≤ ω.pathKappa e :=
  inv_nonneg.2 (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.2
    (Finset.prod_nonneg fun u _ ↦ ω.ratio_nonneg u))

/-- If `inf_π ∑_{e ∈ π} κ(e) = 0`, then the walk is recurrent: by Proposition 2.3 there is no unit
flow of finite energy. -/
theorem Env.isRecurrent_of_minCut_eq_zero [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {ω : Env T} (hω : ω.Pos) (h : T.minCut (fun e ↦ ENNReal.ofReal (ω.pathKappa e)) = 0) :
    ω.IsRecurrent := by
  rw [← ω.not_isTransient_iff hω, isTransient_iff_exists_flow hω]
  rintro ⟨θ, hθ, S, hS⟩
  have hc : ∀ v, v ≠ T.root → 0 < ω.cond v := fun v _ ↦ cond_pos hω v
  have h1 := RootedTree.tsum_energy_le hc hθ fun v ↦ hS ⟨v, rfl⟩
  have h2 : (ENNReal.ofReal S)⁻¹ ≤ T.minCut fun e ↦ ENNReal.ofReal (ω.pathKappa e) := by
    refine le_iInf₂ fun π hπ ↦ ?_
    exact ENNReal.inv_le_iff_inv_le.1 ((RootedTree.Flow.inv_le_energy hθ hc hπ).trans h1)
  rw [h, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h2
  exact ENNReal.ofReal_ne_top h2

/-! ### The expectation of `κ(e)` -/

/-- A uniform bound for products of the moments along paths. -/
theorem RootedTree.exists_prod_le {E : V → ℝ≥0∞} (hE : ∀ e, e ≠ T.root → E e ≠ ∞) {b : ℝ}
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ e, m < T.level e → E e ≤ ENNReal.ofReal (Real.exp (b / T.level e))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v, ∀ k ∈ Icc 1 (T.level v),
      ∏ j ∈ Ioc 1 k, E (T.anc v j) ≤ ENNReal.ofReal (C * (k : ℝ) ^ b) := by
  classical
  -- a bound for the finitely many edges close to the root
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ e, e ≠ T.root → T.level e ≤ m →
      E e ≤ ENNReal.ofReal M := by
    set F := (T.finite_level_le m).toFinset.filter (· ≠ T.root) with hF
    refine ⟨1 + ∑ e ∈ F, (E e).toReal, le_add_of_nonneg_right
      (Finset.sum_nonneg fun e _ ↦ ENNReal.toReal_nonneg), fun e he hle ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (hE e he)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
    exact Finset.single_le_sum (f := fun e ↦ (E e).toReal) (fun e _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_filter.2 ⟨by simpa using hle, he⟩)
  set C := M ^ m * ((m : ℝ) + 1) ^ |b| with hC
  have hm0 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1)
    (Real.one_le_rpow hm0 (abs_nonneg b))
  refine ⟨C, hC1, fun v k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  -- the bound by induction on `k`
  have key : ∀ k, 1 ≤ k → k ≤ T.level v → ∏ j ∈ Ioc 1 k, E (T.anc v j) ≤
      ENNReal.ofReal (M ^ min k m * Real.exp (b * ∑ j ∈ Ioc m k, (1 / j : ℝ))) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      simp only [Finset.Ioc_self, Finset.prod_empty]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
      exact one_le_pow₀ hM1
    | succ k hk ih =>
      intro hk'
      have hlev : T.level (T.anc v (k + 1)) = k + 1 := T.level_anc hk'
      rw [Finset.prod_Ioc_succ_top hk]
      by_cases hle : k + 1 ≤ m
      · have h1 := hM _ (T.anc_ne_root (by omega) hk') (by rw [hlev]; exact hle)
        refine (mul_le_mul' (ih (by omega)) h1).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), Finset.Ioc_eq_empty (by omega),
          Finset.Ioc_eq_empty (by omega), min_eq_left (by omega), min_eq_left hle, pow_succ]
        congr 1
        ring
      · have h1 := hm (T.anc v (k + 1)) (by rw [hlev]; omega)
        rw [hlev] at h1
        refine (mul_le_mul' (ih (by omega)) h1).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), Finset.sum_Ioc_succ_top (by omega),
          min_eq_right (by omega), min_eq_right (by omega), mul_assoc, ← Real.exp_add]
        congr 3
        ring
  refine (key k hk.1 hk.2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  rw [hC, mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ hM1 (min_le_right _ _)) ?_ (Real.exp_pos _).le
    (by positivity)
  rw [Real.rpow_def_of_pos hmpos, Real.rpow_def_of_pos hk0, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- `|∑_{m < j ≤ k} 1 / j - log k| ≤ log (m + 1)`
  have h1 : |∑ j ∈ Ioc m k, (1 / j : ℝ) - Real.log k| ≤ Real.log ((m : ℝ) + 1) := by
    have hlogm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg hm0
    rcases le_total k m with hle | hle
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, zero_sub, abs_neg,
        abs_of_nonneg (Real.log_nonneg hk1)]
      refine Real.log_le_log hk0 ?_
      have : (k : ℝ) ≤ m := by exact_mod_cast hle
      linarith
    · have h2 := sum_inv_le_log hm1 hle
      have h3 := log_le_sum_inv hle
      have h4 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
      have h5 : Real.log k ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hk0 (by linarith)
      rw [abs_le]
      constructor <;> linarith
  have h2 : b * (∑ j ∈ Ioc m k, (1 / j : ℝ) - Real.log k) ≤ |b| * Real.log ((m : ℝ) + 1) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {env : Ω → Env T}

theorem ratio_le_one_of_level_one (ω : Env T) {e : V} (he : T.level e = 1) : ω.ratio e ≤ 1 := by
  have h1 : e ∈ T.children T.root := by
    rw [← T.levelSet_one, T.mem_levelSet]
    exact he
  rw [ω.ratio_of_mem_children_root h1]
  exact ω.prob_le_one _ _

/-- The bound `E[κ(e)] ≤ C |e|^(b - λ)` for all edges `e`, by Proposition 4.4. -/
theorem exists_lintegral_kappa_le (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos) {lam b : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : b < lam)
    (hfin : ∀ e, e ≠ T.root → edgeMoment P env lam e ≠ ∞) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ e, m < T.level e → edgeMoment P env lam e ≤
      ENNReal.ofReal (Real.exp (b / T.level e))) :
    ∃ C : ℝ, 0 < C ∧ ∀ e, e ≠ T.root → ∫⁻ x, ENNReal.ofReal ((env x).pathKappa e) ∂P ≤
      ENNReal.ofReal (C * (T.level e : ℝ) ^ (b - lam)) := by
  classical
  obtain ⟨C, hC1, hC⟩ := RootedTree.exists_prod_le hfin hm1 hm
  obtain ⟨C', hC'0, hC'⟩ := lintegral_kappa_le hlam0 hlam1 hb
  have hC0 : 0 < C := by linarith
  refine ⟨max 1 (C' * C), lt_max_of_lt_left zero_lt_one, fun v hv ↦ ?_⟩
  have hlev : 1 ≤ T.level v := T.level_pos_iff.2 hv
  rcases hlev.eq_or_lt with h1 | hlt
  · -- the case `|e| = 1`
    have h2 : ∀ x, (env x).pathKappa v ≤ 1 := fun x ↦ by
      have h3 : T.path v = {v} := by
        rw [T.path_of_ne_root hv, T.level_eq_zero_iff.1 (by rw [T.level_parent]; omega :
          T.level (T.parent v) = 0), T.path_root]
        rfl
      have h4 : (env x).cond v ≤ 1 := by
        rw [Env.cond, h3, Finset.prod_singleton]
        exact ratio_le_one_of_level_one _ h1.symm
      rw [Env.pathKappa, h3, Finset.sum_singleton, inv_inv]
      exact h4
    calc ∫⁻ x, ENNReal.ofReal ((env x).pathKappa v) ∂P ≤ ∫⁻ _, 1 ∂P :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 (h2 x)
      _ = 1 := by simp
      _ ≤ _ := by
          rw [← h1, Nat.cast_one, Real.one_rpow, mul_one]
          exact ENNReal.one_le_ofReal.2 (le_max_left _ _)
  -- the random variables `Y_j = B_{e_j}`
  set n := T.level v with hn
  set Y : ℕ → Ω → ℝ := fun j x ↦ if 1 ≤ j ∧ j ≤ n then Real.log ((env x).ratio (T.anc v j)) else 0
    with hY
  have hYm : ∀ j, Measurable (Y j) := fun j ↦ by
    simp only [hY]
    split_ifs
    · exact (measurable_ratio h.measurable _).log
    · exact measurable_const
  have hYind : iIndepFun Y P := h.iIndepFun_ratio (J := {j | 1 ≤ j ∧ j ≤ n}) (e := fun j ↦ T.anc v j)
    (injOn_parent_anc v) (φ := fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log)
    (fun j hj ↦ funext fun x ↦ if_pos hj) (c := fun _ ↦ 0) fun j hj ↦ funext fun x ↦ if_neg hj
  have hr : ∀ x j, 1 ≤ j → j ≤ n → 0 < (env x).ratio (T.anc v j) := fun x j hj1 hj2 ↦
    Env.ratio_pos (hpos x) (T.anc_ne_root hj1 hj2)
  have hexpY : ∀ x j, 1 ≤ j → j ≤ n → Real.exp (Y j x) = (env x).ratio (T.anc v j) :=
    fun x j hj1 hj2 ↦ by
      simp only [hY, if_pos (And.intro hj1 hj2)]
      exact Real.exp_log (hr x j hj1 hj2)
  -- `e^{S_k}` is the conductance of `e_k`
  have hcond : ∀ x k, k ≤ n → Real.exp (walkSum Y k x) = (env x).cond (T.anc v k) := by
    intro x k hk
    rw [walkSum, Real.exp_sum, Env.cond, T.prod_path_eq_prod_Icc, T.level_anc hk]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hexpY x j hj.1 (hj.2.trans hk), T.anc_anc hj.2 hk]
  have hκ : ∀ x, (env x).pathKappa v ≤ kappa Y n x := by
    intro x
    rw [Env.pathKappa, kappa, T.sum_path_eq_sum_Icc]
    have h2 : ∀ k ∈ Icc 1 (n - 1), Real.exp (-walkSum Y k x) = ((env x).cond (T.anc v k))⁻¹ :=
      fun k hk ↦ by
        rw [Real.exp_neg, hcond x k (by rw [Finset.mem_Icc] at hk; omega)]
    rw [Finset.sum_congr rfl h2]
    refine inv_anti₀ ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (by omega)) fun k _ _ ↦
        inv_nonneg.2 (Env.cond_pos (hpos x) _).le)
    exact Finset.sum_pos (fun k _ ↦ inv_pos.2 (Env.cond_pos (hpos x) _))
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  -- the moments of the partial sums
  have hmom : ∀ k ∈ Icc 1 n, ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (walkSum Y k x - Y 1 x))) ∂P ≤
      ENNReal.ofReal (C * (k : ℝ) ^ b) := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have h2 : ∀ x, ENNReal.ofReal (Real.exp (lam * (walkSum Y k x - Y 1 x))) =
        ∏ j ∈ Ioc 1 k, ENNReal.ofReal (Real.exp (lam * Y j x)) := by
      intro x
      have h3 : Y 1 x = walkSum Y 1 x := by simp [walkSum]
      rw [h3, walkSum_sub Y hk'.1, ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le,
        Finset.mul_sum, Real.exp_sum]
    simp only [h2]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Ioc 1 k)
      (fun j x ↦ ENNReal.ofReal (Real.exp (lam * Y j x)))
      (hYind.comp (fun _ y ↦ ENNReal.ofReal (Real.exp (lam * y))) fun _ ↦ by fun_prop)
      fun j ↦ by have := hYm j; fun_prop]
    refine le_trans (le_of_eq ?_) (hC v k hk)
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ioc] at hj
    rw [edgeMoment]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.rpow_def_of_pos (hr x j (by omega) (by omega))]
    simp only [hY, if_pos (show 1 ≤ j ∧ j ≤ n by omega)]
    rw [mul_comm]
  have hY1 : ∫⁻ x, ENNReal.ofReal (Real.exp (Y 1 x)) ∂P ≤ 1 := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (Y 1 x)) ∂P ≤ ∫⁻ _, 1 ∂P := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 ?_
          rw [hexpY x 1 le_rfl (by omega)]
          exact ratio_le_one_of_level_one _ (T.level_anc (by omega))
      _ = 1 := by simp
  calc ∫⁻ x, ENNReal.ofReal ((env x).pathKappa v) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal (kappa Y n x) ∂P :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hκ x)
    _ ≤ ENNReal.ofReal (C' * C) * (∫⁻ x, ENNReal.ofReal (Real.exp (Y 1 x)) ∂P) *
        ENNReal.ofReal ((n : ℝ) ^ (b - lam)) := hC' hYm hYind (by omega) hmom
    _ ≤ ENNReal.ofReal (C' * C) * 1 * ENNReal.ofReal ((n : ℝ) ^ (b - lam)) := by gcongr
    _ = ENNReal.ofReal (C' * C * (n : ℝ) ^ (b - lam)) := by
        rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem measurable_minCut {f : Ω → V → ℝ≥0∞} (hf : ∀ e, Measurable fun x ↦ f x e) :
    Measurable fun x ↦ T.minCut (f x) := by
  have := T.countable
  unfold RootedTree.minCut
  exact Measurable.biInf {π | T.IsCutset π} T.countable_setOf_isCutset fun π _ ↦
    Measurable.tsum fun e ↦ hf e

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Recurrence for a random environment which is positive everywhere and has finite moments. -/
theorem ae_isRecurrent_of_moments (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos) {lam b : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : (T.brr : EReal) < ((lam - b : ℝ) : EReal))
    (hfin : ∀ e, e ≠ T.root → edgeMoment P env lam e ≠ ∞) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ e, m < T.level e → edgeMoment P env lam e ≤
      ENNReal.ofReal (Real.exp (b / T.level e))) :
    ∀ᵐ x ∂P, (env x).IsRecurrent := by
  have hs : 0 < lam - b := by
    have : (0 : EReal) < ((lam - b : ℝ) : EReal) := (EReal.coe_ennreal_nonneg _).trans_lt hb
    exact_mod_cast this
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_kappa_le h hpos hlam0 hlam1 (by linarith) hfin hm1 hm
  -- `inf_π ∑_{e ∈ π} |e|^(b - λ) = 0`
  have hzero : T.minCut (T.powWeight (lam - b)) = 0 := by
    refine RootedTree.minCut_powWeight_eq_zero ?_
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hs.le]
    exact hb
  have hκm : ∀ e, Measurable fun x ↦ ENNReal.ofReal ((env x).pathKappa e) := fun e ↦
    (Finset.measurable_fun_sum _ fun g _ ↦ (measurable_cond h.measurable g).inv).inv.ennreal_ofReal
  -- a sequence of cutsets along which the expectations of `∑_{e ∈ π} κ(e)` tend to zero
  choose π hπ hsum using fun n : ℕ ↦ RootedTree.exists_isCutset_of_minCut_eq_zero hzero
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top (n + 1)))
  have hint : ∀ n, ∫⁻ x, ∑' e : π n, ENNReal.ofReal ((env x).pathKappa e) ∂P ≤
      ENNReal.ofReal C * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    have := (hπ n).finite.countable.to_subtype
    calc ∫⁻ x, ∑' e : π n, ENNReal.ofReal ((env x).pathKappa e) ∂P
        = ∑' e : π n, ∫⁻ x, ENNReal.ofReal ((env x).pathKappa e) ∂P :=
          lintegral_tsum fun e ↦ (hκm e).aemeasurable
      _ ≤ ∑' e : π n, ENNReal.ofReal C * T.powWeight (lam - b) e := ENNReal.tsum_le_tsum fun e ↦ by
          refine (hC e ((hπ n).ne_root e.2)).trans_eq ?_
          rw [RootedTree.powWeight, ← ENNReal.ofReal_mul hC0.le, neg_sub]
      _ = ENNReal.ofReal C * ∑' e : π n, T.powWeight (lam - b) e := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (hsum n).le _
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
      ((tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h1
  -- (34) by Fatou's lemma
  have hfatou : ∫⁻ x, liminf (fun n ↦ ∑' e : π n, ENNReal.ofReal ((env x).pathKappa e)) atTop ∂P = 0 := by
    refine le_antisymm ((lintegral_liminf_le fun n ↦ ?_).trans ?_) zero_le
    · have := (hπ n).finite.countable.to_subtype
      exact Measurable.tsum fun e ↦ hκm e
    · exact (liminf_le_liminf (Eventually.of_forall hint)).trans_eq hlim.liminf_eq
  rw [lintegral_eq_zero_iff (Measurable.liminf fun n ↦ ?_)] at hfatou
  · filter_upwards [hfatou] with x hx
    refine Env.isRecurrent_of_minCut_eq_zero (hpos x) (le_antisymm ?_ zero_le)
    refine le_trans ?_ hx.le
    exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ RootedTree.minCut_le (hπ n) _)
  · have := (hπ n).finite.countable.to_subtype
    exact Measurable.tsum fun e ↦ hκm e

/-- **Theorem 1.1**, first part: the walk is almost surely recurrent if `br_r(𝒯) < q̄`. -/
theorem IsRandomEnv.ae_isRecurrent [Infinite V] (h : IsRandomEnv P env)
    (hq : (T.brr : EReal) < upperQ P env) : ∀ᵐ x ∂P, (env x).IsRecurrent := by
  obtain ⟨lam, b, hlam0, hlam1, hφ, hb⟩ := exists_exponent h hq
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (eventually_edgeMoment_le hφ)
  -- replace the vectors at the finitely many vertices close to the root by uniform vectors
  set m := max m₀ 1 with hm
  set F : Set V := {v | T.level v < m} with hF
  have hFfin : F.Finite := T.finite_level_lt m
  set env' : Ω → Env T := fun x ↦ (env x).positivePart.replaceOn F with henv'
  have h' : IsRandomEnv P env' := h.positivePart.replaceOn F
  have hpos' : ∀ x, (env' x).Pos := fun x ↦
    Env.replaceOn_pos fun v _ ↦ (env x).positivePart_pos v
  have hmoment : ∀ e, m < T.level e → edgeMoment P env' lam e = edgeMoment P env lam e := by
    intro e he
    refine lintegral_congr_ae ?_
    filter_upwards [h.pos] with x hx
    have h1 : T.parent e ∉ F := by
      rw [hF, Set.mem_ofPred_eq, T.level_parent]
      omega
    have h2 : (env' x).ratio e = (env x).ratio e := by
      refine Env.ratio_congr (funext fun u ↦ ?_)
      rw [henv']
      simp only
      rw [Env.replaceOn_of_notMem _ h1, Env.positivePart_eq hx]
    rw [h2]
  have hrec : ∀ᵐ x ∂P, (env' x).IsRecurrent := by
    refine ae_isRecurrent_of_moments h' hpos' hlam0 hlam1 hb (m := m) (fun e he ↦ ?_)
      (le_max_right _ _) fun e he ↦ ?_
    · by_cases hle : T.level e ≤ m
      · -- the ratio is constant
        have h1 : T.parent e ∈ F := by
          rw [hF, Set.mem_ofPred_eq, T.level_parent]
          have := T.level_pos_iff.2 he
          omega
        obtain ⟨x₀⟩ : Nonempty Ω := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          have := measure_univ (μ := P)
          rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at this
          exact zero_ne_one this
        have h2 : ∀ x, (env' x).ratio e = (env' x₀).ratio e := fun x ↦ by
          refine Env.ratio_congr (funext fun u ↦ ?_)
          rw [henv']
          simp only
          rw [Env.replaceOn_of_mem _ h1, Env.replaceOn_of_mem _ h1]
        rw [edgeMoment]
        simp only [h2]
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_ne_top
      · rw [hmoment e (not_le.1 hle)]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (hm₀ _ ((le_max_left _ _).trans (not_le.1 hle).le) e rfl)
    · rw [hmoment e he]
      exact hm₀ _ ((le_max_left _ _).trans he.le) e rfl
  filter_upwards [hrec, h.pos] with x hx hx'
  rw [← (env x).not_isTransient_iff hx']
  rw [← (env' x).not_isTransient_iff (hpos' x)] at hx
  refine fun hT ↦ hx ((Env.isTransient_iff_of_finite hx' (hpos' x) hFfin fun v hv ↦ ?_).1 hT)
  funext u
  rw [henv']
  simp only
  rw [Env.replaceOn_of_notMem _ hv, Env.positivePart_eq hx']

end RWRETrees
