module

public import RWRETrees.AsymptoticDrift.Assumption
public import RWRETrees.Tree.Growth
public import RWRETrees.Tree.Edge

/-! # Concentration of the conductances

This file contains Proposition 5.1: under Assumption 1.3(a)-(c), almost surely
`|e|^(-α - ε) ≤ c(e) ≤ |e|^(-α + ε)` for all edges `e` far from the root.

* `AsymptoticDrift.exists_tail_bound`: the bound (32), by the method of Bernstein.
* `AsymptoticDrift.exists_mean_bound`: the bound (35) for the sum of the means.
* `AsymptoticDrift.ae_cond_bounds`: Proposition 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {env : Ω → Env T} {α : ℝ}

/-- The sum of the centred random variables `B_σ - E[B_σ]` over the edges `σ ≤ e` with `|σ| > m`. -/
noncomputable def centredSum (P : Measure Ω) (env : Ω → Env T) (m : ℕ) (e : V) (x : Ω) : ℝ :=
  ∑ j ∈ Ioc m (T.level e),
    (logRatio env (T.anc e j) x - ∫ y, logRatio env (T.anc e j) y ∂P)

/-- **The bound (32)**: for each `β, a > 0` we have
`P(|∑_{σ ≤ e, |σ| > m} (B_σ - E[B_σ])| ≥ a log |e|) ≤ 2 |e|^(-β)` for all `e` far from the root. -/
theorem AsymptoticDrift.exists_tail_bound [IsProbabilityMeasure P] (h : AsymptoticDrift P env α)
    (henv : IsRandomEnv P env) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop, ∀ e, T.level e = n →
      P {x | a * Real.log n ≤ |centredSum P env m e x|} ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-β)) := by
  set δ := 2 * β / a with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨m₀, K, hK, hm₀⟩ := h.exists_exp_moment_bounds henv hδ0
  refine ⟨m₀, fun m hm ↦ ?_⟩
  filter_upwards [h.variance (2 * β / K) (by positivity), eventually_ge_atTop 1] with n hn hn1 e he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  -- the centred random variables on the path to `e`
  set X : ℕ → Ω → ℝ := fun j x ↦ if m < j ∧ j ≤ n then
    logRatio env (T.anc e j) x - ∫ y, logRatio env (T.anc e j) y ∂P else 0 with hX
  have hXm : ∀ j, Measurable (X j) := fun j ↦ by
    simp only [hX]
    split_ifs
    · exact (measurable_logRatio henv.measurable _).sub_const _
    · exact measurable_const
  have hXind : iIndepFun X P := by
    refine henv.iIndepFun_ratio (J := {j | m < j ∧ j ≤ n}) (e := fun j ↦ T.anc e j)
      ((injOn_parent_anc e).mono fun j (hj : m < j ∧ j ≤ n) ↦
        (⟨by omega, he ▸ hj.2⟩ : 1 ≤ j ∧ j ≤ T.level e))
      (φ := fun j y ↦ Real.log y - ∫ y, logRatio env (T.anc e j) y ∂P)
      (fun j ↦ Real.measurable_log.sub_const _) (fun j hj ↦ funext fun x ↦ if_pos hj)
      (c := fun _ ↦ 0) fun j hj ↦ funext fun x ↦ if_neg hj
  have hsum : ∀ x, centredSum P env m e x = (∑ j ∈ Ioc m n, X j) x := fun x ↦ by
    rw [centredSum, he, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj ↦ (if_pos (Finset.mem_Ioc.1 hj)).symm
  -- the exponential moments of the sum
  have hmgf : ∀ t : ℝ, |t| ≤ δ → Integrable (fun x ↦ Real.exp (t * (∑ j ∈ Ioc m n, X j) x)) P ∧
      mgf (∑ j ∈ Ioc m n, X j) P t ≤ (n : ℝ) ^ β := by
    intro t ht
    have h1 : ∀ j ∈ Ioc m n, Integrable (fun x ↦ Real.exp (t * X j x)) P ∧
        mgf (X j) P t ≤ Real.exp (K / 2 * Var[logRatio env (T.anc e j); P]) := by
      intro j hj
      have hj' := Finset.mem_Ioc.1 hj
      have h2 := (hm₀ (T.anc e j) (by rw [T.level_anc (he ▸ hj'.2)]; omega)).2 t ht
      have h3 : X j = fun x ↦ logRatio env (T.anc e j) x - ∫ y, logRatio env (T.anc e j) y ∂P :=
        funext fun x ↦ if_pos hj'
      rw [h3]
      exact ⟨h2.1, h2.2.2⟩
    refine ⟨hXind.integrable_exp_mul_sum hXm fun j hj ↦ (h1 j hj).1, ?_⟩
    rw [hXind.mgf_sum hXm]
    calc ∏ j ∈ Ioc m n, mgf (X j) P t
        ≤ ∏ j ∈ Ioc m n, Real.exp (K / 2 * Var[logRatio env (T.anc e j); P]) :=
          Finset.prod_le_prod (fun j _ ↦ mgf_nonneg) fun j hj ↦ (h1 j hj).2
      _ = Real.exp (K / 2 * ∑ j ∈ Ioc m n, Var[logRatio env (T.anc e j); P]) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (K / 2 * (2 * β / K * Real.log n)) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine le_trans ?_ (hn e he)
          rw [T.sum_path_eq_sum_Icc, he]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_Icc.2 ⟨by have := Finset.mem_Ioc.1 hj; omega,
              (Finset.mem_Ioc.1 hj).2⟩) fun j _ _ ↦ variance_nonneg _ _
      _ = (n : ℝ) ^ β := by
          rw [Real.rpow_def_of_pos hn0]
          congr 1
          field_simp
  -- Markov's inequality for `t = δ` and `t = -δ`
  have hlog : (n : ℝ) ^ (-(2 * β)) = Real.exp (-(δ * (a * Real.log n))) := by
    rw [Real.rpow_def_of_pos hn0]
    congr 1
    rw [hδ]
    field_simp
  have hbound : (n : ℝ) ^ (-(2 * β)) * (n : ℝ) ^ β = (n : ℝ) ^ (-β) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have h1 : P.real {x | a * Real.log n ≤ (∑ j ∈ Ioc m n, X j) x} ≤ (n : ℝ) ^ (-β) := by
    obtain ⟨h2, h3⟩ := hmgf δ (abs_of_pos hδ0).le
    refine (measure_ge_le_exp_mul_mgf _ hδ0.le h2).trans ?_
    rw [← hbound, hlog, neg_mul]
    gcongr
  have h2 : P.real {x | (∑ j ∈ Ioc m n, X j) x ≤ -(a * Real.log n)} ≤ (n : ℝ) ^ (-β) := by
    obtain ⟨h2, h3⟩ := hmgf (-δ) (by rw [abs_neg, abs_of_pos hδ0])
    refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.2 hδ0.le) h2).trans ?_
    rw [← hbound, hlog, neg_neg, mul_neg]
    gcongr
  have h3 : {x | a * Real.log n ≤ |centredSum P env m e x|} ⊆
      {x | a * Real.log n ≤ (∑ j ∈ Ioc m n, X j) x} ∪
        {x | (∑ j ∈ Ioc m n, X j) x ≤ -(a * Real.log n)} := by
    intro x hx
    rw [Set.mem_ofPred_eq, hsum, le_abs] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by rw [Set.mem_ofPred_eq]; linarith)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono h3).trans ((measureReal_union_le _ _).trans ?_))
  linarith

/-- **The bound (35)**: `|∑_{σ ≤ e, |σ| > m} E[B_σ] + α log |e|| ≤ a log |e|` for all `e` far from the
root. -/
theorem AsymptoticDrift.exists_mean_bound (h : AsymptoticDrift P env α) {a : ℝ} (ha : 0 < a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop, ∀ e, T.level e = n →
      |∑ j ∈ Ioc m n, ∫ y, logRatio env (T.anc e j) y ∂P + α * Real.log n| ≤ a * Real.log n := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (h.mean (a / 2) (by positivity))
  refine ⟨max m₀ 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * (|α| * Real.log (m + 1)) / a)
  filter_upwards [hlog, eventually_ge_atTop m] with n hn hmn e he
  rw [Function.comp_apply, div_le_iff₀ ha] at hn
  set S := ∑ j ∈ Ioc m n, (1 / j : ℝ) with hS
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm1.trans hmn)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ by positivity
  have hS1 : S ≤ Real.log n := by
    have h1 := sum_inv_le_log hm1 hmn
    have h2 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
    linarith
  have hS2 : Real.log n - S ≤ Real.log (m + 1) := by
    have h1 := log_le_sum_inv hmn
    have h2 : Real.log n ≤ Real.log (n + 1) := Real.log_le_log hn0 (by linarith)
    linarith
  have h1 : |∑ j ∈ Ioc m n, (∫ y, logRatio env (T.anc e j) y ∂P + α * (1 / j))| ≤ a / 2 * S := by
    rw [hS, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj' := Finset.mem_Ioc.1 hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have h2 := (hm₀ j (((le_max_left _ _).trans hm).trans hj'.1.le) (T.anc e j)
      (T.level_anc (he ▸ hj'.2))).2
    have h3 : ∫ y, logRatio env (T.anc e j) y ∂P + α * (1 / j) =
        (j * ∫ y, logRatio env (T.anc e j) y ∂P + α) * (1 / j) := by field_simp
    rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / j)]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hS] at h1
  have h2 : |α * (Real.log n - S)| ≤ |α| * Real.log (m + 1) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.log n - S)]
    exact mul_le_mul_of_nonneg_left hS2 (abs_nonneg _)
  have h3 : ∑ j ∈ Ioc m n, ∫ y, logRatio env (T.anc e j) y ∂P + α * Real.log n =
      (∑ j ∈ Ioc m n, ∫ y, logRatio env (T.anc e j) y ∂P + α * S) + α * (Real.log n - S) := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  have h4 : a / 2 * S ≤ a / 2 * Real.log n := mul_le_mul_of_nonneg_left hS1 (by positivity)
  linarith

/-- **Proposition 5.1.** If `gr_p(𝒯) < ∞` and Assumption 1.3(a)-(c) holds, then for each `ε > 0`,
almost surely `|e|^(-α - ε) ≤ c(e) ≤ |e|^(-α + ε)` for all edges `e` far from the root. -/
theorem AsymptoticDrift.ae_cond_bounds [Infinite V] [IsProbabilityMeasure P]
    (h : AsymptoticDrift P env α) (henv : IsRandomEnv P env) (hgr : T.grp < ⊤) {ε : ℝ}
    (hε : 0 < ε) : ∀ᵐ x ∂P, ∃ n : ℕ, ∀ e, n ≤ T.level e →
      (T.level e : ℝ) ^ (-α - ε) ≤ (env x).cond e ∧
        (env x).cond e ≤ (T.level e : ℝ) ^ (-α + ε) := by
  classical
  have := T.countable
  -- choose `β > gr_p(𝒯) + 1`
  obtain ⟨β, hβ, -⟩ : ∃ β : ℝ, T.grp + 1 < β ∧ (β : EReal) < ⊤ := by
    refine EReal.lt_iff_exists_real_btwn.1 ?_
    generalize T.grp = y at hgr
    induction y with
    | bot => simp
    | top => exact absurd hgr (lt_irrefl _)
    | coe y => exact_mod_cast EReal.coe_lt_top (y + 1)
  have hβ0 : 0 < β := by
    have h1 : (0 : EReal) < β := lt_of_le_of_lt (add_nonneg T.grp_nonneg zero_le_one) hβ
    exact_mod_cast h1
  obtain ⟨m₁, hm₁⟩ := h.exists_tail_bound henv hβ0 (a := ε / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := h.exists_mean_bound (a := ε / 3) (by positivity)
  set m := max m₁ m₂ with hm
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hm₁ m (le_max_left _ _))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hm₂ m (le_max_right _ _))
  -- the edges for which the sum of the centred random variables is large
  set s : V → Set Ω := fun e ↦ if n₁ + 1 ≤ T.level e then
    {x | ε / 3 * Real.log (T.level e) ≤ |centredSum P env m e x|} else ∅ with hs
  have hfin : ∑' e, P (s e) ≠ ∞ := by
    have h1 : ∀ e, P (s e) ≤ {v | v ≠ T.root}.indicator
        (fun e ↦ ENNReal.ofReal (2 * (T.level e : ℝ) ^ (-β))) e := by
      intro e
      by_cases he : n₁ + 1 ≤ T.level e
      · have he0 : e ≠ T.root := T.level_pos_iff.1 (by omega)
        rw [Set.indicator_of_mem he0, hs]
        simp only [if_pos he]
        exact hn₁ _ (by omega) e rfl
      · rw [hs]
        simp only [if_neg he, measure_empty]
        exact zero_le
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← T.tsum_edge, T.tsum_edge_eq_tsum_levelSet
      fun e ↦ ENNReal.ofReal (2 * (T.level e : ℝ) ^ (-β))]
    have h2 : ∀ n : ℕ, ∑ v ∈ T.levelSet (n + 1), ENNReal.ofReal (2 * (T.level v : ℝ) ^ (-β)) =
        ENNReal.ofReal (2 * ((T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-β))) := by
      intro n
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [T.mem_levelSet.1 hv], Finset.sum_const,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      rw [RootedTree.levelCard]
      ring
    simp only [h2]
    exact ((T.summable_levelCard_of_lt hβ).mul_left 2).tsum_ofReal_ne_top
  filter_upwards [ae_finite_setOfPred_mem hfin, henv.pos] with x hx hω
  -- the finitely many exceptional edges
  obtain ⟨N, hN⟩ := (hx.image T.level).bddAbove
  set C := ∑ e ∈ (T.finite_level_le m).toFinset, |logRatio env e x| with hC
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 * C / ε))
  refine ⟨max (max (n₁ + 1) (N + 1)) (max (max n₂ n₃) (m + 1)), fun e he ↦ ?_⟩
  simp only [max_le_iff] at he
  obtain ⟨⟨he1, he2⟩, ⟨he3, he4⟩, he5⟩ := he
  set n := T.level e with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : |centredSum P env m e x| < ε / 3 * Real.log n := by
    by_contra! hle
    have h2 : e ∈ {i | x ∈ s i} := by
      change x ∈ if n₁ + 1 ≤ T.level e then
        {x | ε / 3 * Real.log (T.level e) ≤ |centredSum P env m e x|} else ∅
      rw [if_pos he1]
      exact hle
    have := hN (Set.mem_image_of_mem _ h2)
    omega
  have h2 := hn₂ n he3 e rfl
  have h3 : |∑ j ∈ Icc 1 m, logRatio env (T.anc e j) x| ≤ ε / 3 * Real.log n := by
    have h4 : |∑ j ∈ Icc 1 m, logRatio env (T.anc e j) x| ≤ C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h5 : Set.InjOn (T.anc e) (Icc 1 m) := (T.anc_injOn e).mono (by
        intro j hj
        rw [Finset.coe_Icc, Set.mem_Icc] at hj ⊢
        omega)
      rw [← Finset.sum_image (f := fun σ ↦ |logRatio env σ x|) h5]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ ↦ ?_) fun _ _ _ ↦ abs_nonneg _
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hσ
      rw [Finset.mem_Icc] at hj
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, T.level_anc (by omega)]
      exact hj.2
    have h6 := hn₃ n he4
    rw [Function.comp_apply, div_le_iff₀ hε] at h6
    linarith
  -- the logarithm of the conductance
  have hlog : Real.log ((env x).cond e) = ∑ j ∈ Icc 1 m, logRatio env (T.anc e j) x +
      (centredSum P env m e x + ∑ j ∈ Ioc m n, ∫ y, logRatio env (T.anc e j) y ∂P) := by
    rw [log_cond_eq_sum hω, T.sum_path_eq_sum_Icc, centredSum, ← Finset.sum_add_distrib, ← hn]
    simp only [sub_add_cancel]
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    · rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_Ioc] at hj'
      omega
  have hc := Env.cond_pos hω e
  rw [abs_lt] at h1
  rw [abs_le] at h2 h3
  rw [← Real.exp_log hc, hlog, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end RWRETrees
