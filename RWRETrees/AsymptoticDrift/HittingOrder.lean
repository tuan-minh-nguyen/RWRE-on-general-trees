module

public import RWRETrees.AsymptoticDrift.Resistance
public import RWRETrees.Tree.Edge

/-! # The order of the hitting probabilities

This file contains Lemma 5.2: under the assumptions of Theorem 1.4(b), if `α < br_r(𝒯) - 1`, then almost
surely `log h_ω(v) / log |v| → α - br_r(𝒯) + 1` as `|v| → ∞`.

* `IsRandomEnv.mom_hitRoot_le`: the bound (49) for `N → ∞`, by Fatou's lemma.
* `HasExpBound.measure_hitRoot_le`: the bound for the probability that `log h_ω(v)` deviates, by Markov's
  inequality.
* `AsymptoticDrift.ae_hitRoot_core`: Lemma 5.2 for the vertices of `𝒯_∞`.
* `AsymptoticDrift.ae_hitRoot`: Lemma 5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : RootedTree V}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {env : Ω → Env T} {α t : ℝ} {r : ℕ}

theorem tendsto_sum_Ioc_tsum {R : ℕ → ℝ} (hR : Summable R) (n : ℕ) :
    Tendsto (fun N ↦ ∑ k ∈ Ioc n N, R k) atTop (𝓝 (∑' k : ℕ, R (n + (k + 1)))) := by
  have h1 : Summable fun k : ℕ ↦ R (n + (k + 1)) := by
    refine ((summable_nat_add_iff (n + 1)).2 hR).congr fun k ↦ ?_
    congr 1
    omega
  have h2 := h1.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat n)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [Function.comp_apply, sum_Ioc_eq_sum_range R hN]
  exact Finset.sum_congr rfl fun i _ ↦ by
    congr 1
    omega

/-- The bound (49) for `N → ∞`: `E[(h_ω(v_r) / h_ω(v))^t] ≤ (∑_{k > r} R_k / ∑_{k > n} R_k)^t` for
`v ∈ V_∞` with `|v| = n ≥ r`. -/
theorem IsRandomEnv.mom_hitRoot_le [IsProbabilityMeasure P] (h : IsRandomEnv P env)
    (hpos : ∀ x, (env x).Pos) (ht : t ≤ -1 ∨ 1 ≤ t) {R : ℕ → ℝ} (hR : IsResistance P env t r R)
    (hRs : Summable R) {v : V} (hv : v ∈ T.core) (hrv : r ≤ T.level v) :
    mom P t (fun x ↦ (env x).hitRoot (T.anc v r) / (env x).hitRoot v) ≤
      ENNReal.ofReal (((∑' k : ℕ, R (r + (k + 1))) / ∑' k : ℕ, R (T.level v + (k + 1))) ^ t) := by
  have hTpos : ∀ n, 0 < ∑' k : ℕ, R (n + (k + 1)) := fun n ↦ by
    have h1 : Summable fun k : ℕ ↦ R (n + (k + 1)) := by
      refine ((summable_nat_add_iff (n + 1)).2 hRs).congr fun k ↦ ?_
      congr 1
      omega
    exact h1.tsum_pos (fun k ↦ (hR.1 _).le) 0 (hR.1 _)
  -- the limit of the bounds
  have hlim : Tendsto (fun N ↦ ENNReal.ofReal (((∑ k ∈ Ioc r N, R k) /
      ∑ k ∈ Ioc (T.level v) N, R k) ^ t)) atTop (𝓝 (ENNReal.ofReal
        (((∑' k : ℕ, R (r + (k + 1))) / ∑' k : ℕ, R (T.level v + (k + 1))) ^ t))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.rpow_const ?_ (Or.inl (div_pos (hTpos _) (hTpos _)).ne'))
    exact (tendsto_sum_Ioc_tsum hRs r).div (tendsto_sum_Ioc_tsum hRs _) (hTpos _).ne'
  -- the limit of the random variables
  have hlim' : ∀ x, Tendsto (fun N ↦ ENNReal.ofReal ((hitN env N (T.anc v r) x / hitN env N v x) ^ t))
      atTop (𝓝 (ENNReal.ofReal (((env x).hitRoot (T.anc v r) / (env x).hitRoot v) ^ t))) := by
    intro x
    have h1 := (env x).hitRoot_pos (hpos x)
    refine ENNReal.tendsto_ofReal (Tendsto.rpow_const ?_ (Or.inl (div_pos (h1 _) (h1 _)).ne'))
    exact ((env x).tendsto_hit_coreSet _).div ((env x).tendsto_hit_coreSet _) (h1 _).ne'
  calc mom P t (fun x ↦ (env x).hitRoot (T.anc v r) / (env x).hitRoot v)
      = ∫⁻ x, liminf (fun N ↦ ENNReal.ofReal
          ((hitN env N (T.anc v r) x / hitN env N v x) ^ t)) atTop ∂P :=
        lintegral_congr fun x ↦ (hlim' x).liminf_eq.symm
    _ ≤ liminf (fun N ↦ mom P t fun x ↦ hitN env N (T.anc v r) x / hitN env N v x) atTop :=
        lintegral_liminf_le fun N ↦
          (((measurable_hitN h _).div (measurable_hitN h _)).pow_const t).ennreal_ofReal
    _ ≤ liminf (fun N ↦ ENNReal.ofReal (((∑ k ∈ Ioc r N, R k) /
          ∑ k ∈ Ioc (T.level v) N, R k) ^ t)) atTop := by
        refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_gt_atTop (T.level v)] with N hN
        exact h.mom_ratio_le hpos ht hR hv hrv hN
    _ = _ := hlim.liminf_eq

/-- Markov's inequality for the moment `E[W^t]`. -/
theorem measure_rpow_ge_le {W : Ω → ℝ} (hW : Measurable W) {a : ℝ} (ha : 0 < a) :
    P {x | a ≤ W x ^ t} ≤ ENNReal.ofReal a⁻¹ * mom P t W := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := P)
    (f := fun x ↦ ENNReal.ofReal (W x ^ t)) (hW.pow_const t).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal a)
  have h2 : {x | a ≤ W x ^ t} ⊆ {x | ENNReal.ofReal a ≤ ENNReal.ofReal (W x ^ t)} := fun x hx ↦
    ENNReal.ofReal_le_ofReal hx
  have ha' : ENNReal.ofReal a ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact ha
  calc P {x | a ≤ W x ^ t} ≤ P {x | ENNReal.ofReal a ≤ ENNReal.ofReal (W x ^ t)} := measure_mono h2
    _ = ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a *
          P {x | ENNReal.ofReal a ≤ ENNReal.ofReal (W x ^ t)}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 ha).le, inv_mul_cancel₀ ha.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right h1 _

/-- The bound for one of the two exponents in the application of Markov's inequality. -/
theorem HasExpBound.measure_hitRoot_le [Infinite V] [IsProbabilityMeasure P] {K L : ℝ}
    (hK0 : 0 < K) (hK : HasExpBound P env t K r) (henv : IsRandomEnv P env)
    (hpos : ∀ x, (env x).Pos) (ht : t ≤ -1 ∨ 1 ≤ t) (h : AsymptoticDrift P env α)
    (hV : HasSmallCoreVariance P env)
    (h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop
      (𝓝 L))
    (h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop
      (𝓝 L)) (hα : α < L - 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ T.core, T.level v = n →
      P {x | (n : ℝ) ^ (|t| * ε) ≤ ((n : ℝ) ^ (α - L + 1) *
        ((env x).hitRoot (T.anc v r) / (env x).hitRoot v)) ^ t} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-(|t| * ε / 2))) := by
  have ht0 : t ≠ 0 := by
    rcases ht with ht | ht <;> intro h0 <;> linarith
  set R := resistance P env t r with hR
  have hRpos := hK.resistance_pos hpos
  have hres := hK.isResistance hpos ht0
  have hlog := hK.tendsto_log_resistance hK0 hpos ht0 h hV h1 h2
  obtain ⟨hsum, htail⟩ := tendsto_log_tail hRpos (s := L - α) (by linarith)
    (by rwa [neg_sub])
  -- the tail sums
  set S : ℕ → ℝ := fun n ↦ ∑' k : ℕ, R (n + (k + 1)) with hS
  have hSpos : ∀ n, 0 < S n := fun n ↦ by
    have h1 : Summable fun k : ℕ ↦ R (n + (k + 1)) := by
      refine ((summable_nat_add_iff (n + 1)).2 hsum).congr fun k ↦ ?_
      congr 1
      omega
    exact h1.tsum_pos (fun k ↦ (hRpos _).le) 0 (hRpos _)
  have h3 : Tendsto (fun n : ℕ ↦ (α - L + 1) + Real.log (S r) / Real.log n -
      Real.log (S n) / Real.log n) atTop (𝓝 0) := by
    have h4 := ((tendsto_log_natCast.const_div_atTop (Real.log (S r))).const_add (α - L + 1)).sub
      htail
    have h5 : α - L + 1 + 0 - (1 - (L - α)) = 0 := by ring
    rwa [h5] at h4
  filter_upwards [h3.abs.eventually_lt_const (show |(0 : ℝ)| < ε / 2 by rw [abs_zero]; positivity),
    eventually_ge_atTop (max r 2)] with n hn hn2 v hv hvn
  have hrn : r ≤ n := (le_max_left _ _).trans hn2
  have hn2' : 2 ≤ n := (le_max_right _ _).trans hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hhm : ∀ u, Measurable fun x ↦ (env x).hitRoot u := fun u ↦ measurable_hit henv.measurable _ _ u
  have hhpos : ∀ x u, 0 < (env x).hitRoot u := fun x u ↦ (env x).hitRoot_pos (hpos x) u
  -- the moment
  have hmom : mom P t (fun x ↦ (n : ℝ) ^ (α - L + 1) *
      ((env x).hitRoot (T.anc v r) / (env x).hitRoot v)) ≤
        ENNReal.ofReal ((n : ℝ) ^ (|t| * ε / 2)) := by
    have h4 : mom P t (fun x ↦ (n : ℝ) ^ (α - L + 1) *
        ((env x).hitRoot (T.anc v r) / (env x).hitRoot v)) =
        ENNReal.ofReal (((n : ℝ) ^ (α - L + 1)) ^ t) *
          mom P t (fun x ↦ (env x).hitRoot (T.anc v r) / (env x).hitRoot v) := by
      have hm : Measurable fun x ↦
          ENNReal.ofReal (((env x).hitRoot (T.anc v r) / (env x).hitRoot v) ^ t) :=
        (((hhm _).div (hhm _)).pow_const t).ennreal_ofReal
      rw [mom, mom, ← lintegral_const_mul _ hm]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.mul_rpow (by positivity) (div_pos (hhpos x _) (hhpos x _)).le,
        ENNReal.ofReal_mul (by positivity)]
    have h5 := henv.mom_hitRoot_le hpos ht hres hsum hv (by rwa [hvn])
    rw [h4]
    refine (mul_le_mul_right h5 _).trans ?_
    rw [hvn, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change ((n : ℝ) ^ (α - L + 1)) ^ t * (S r / S n) ^ t ≤ _
    have hSr := hSpos r
    have hSn := hSpos n
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h6 : (n : ℝ) ^ (α - L + 1) * (S r / S n) =
        Real.exp (((α - L + 1) + Real.log (S r) / Real.log n - Real.log (S n) / Real.log n) *
          Real.log n) := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne', Real.exp_sub,
        Real.exp_add, Real.exp_log hSr, Real.exp_log hSn, Real.rpow_def_of_pos hn0,
        mul_comm (Real.log (n : ℝ))]
      ring
    rw [h6, ← Real.exp_mul, Real.rpow_def_of_pos hn0]
    refine Real.exp_le_exp.2 ?_
    set y := (α - L + 1) + Real.log (S r) / Real.log n - Real.log (S n) / Real.log n with hy
    calc y * Real.log n * t = Real.log n * (y * t) := by ring
      _ ≤ Real.log n * (ε / 2 * |t|) := by
          refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hL.le
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hn.le (abs_nonneg t)
      _ = Real.log n * (|t| * ε / 2) := by ring
  refine (measure_rpow_ge_le (((hhm _).div (hhm _)).const_mul _)
    (Real.rpow_pos_of_pos hn0 _)).trans ((mul_le_mul_right hmom _).trans_eq ?_)
  rw [← Real.rpow_neg hn0.le, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn0]
  congr 2
  ring

/-- **Lemma 5.2** for the vertices of `𝒯_∞`: almost surely
`|log h_ω(v) - (α - L + 1) log |v|| ≤ ε log |v|` for all `v ∈ V_∞` far from the root, where
`L = br_r(𝒯)` is the common limit in (6). -/
theorem AsymptoticDrift.ae_hitRoot_core [Infinite V] [IsProbabilityMeasure P]
    (h : AsymptoticDrift P env α) (henv : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos)
    (hgr : T.grp < ⊤) (hV : HasSmallCoreVariance P env) {L : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop
      (𝓝 L))
    (h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop
      (𝓝 L)) (hα : α < L - 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂P, ∃ n : ℕ, ∀ v ∈ T.core, n ≤ T.level v →
      |Real.log ((env x).hitRoot v) - (α - L + 1) * Real.log (T.level v)| ≤
        ε * Real.log (T.level v) := by
  classical
  have := T.countable
  -- choose `p > 1` with `p ε / 4 > gr_p(𝒯) + 1`
  obtain ⟨β, hβ, -⟩ : ∃ β : ℝ, T.grp + 1 < β ∧ (β : EReal) < ⊤ := by
    refine EReal.lt_iff_exists_real_btwn.1 ?_
    generalize T.grp = y at hgr
    induction y with
    | bot => simp
    | top => exact absurd hgr (lt_irrefl _)
    | coe y => exact_mod_cast EReal.coe_lt_top (y + 1)
  have hβ0 : 0 < β := by
    have h3 : (0 : EReal) < β := lt_of_le_of_lt (add_nonneg T.grp_nonneg zero_le_one) hβ
    exact_mod_cast h3
  set p := max 2 (4 * β / ε) with hp
  have hp2 : 2 ≤ p := le_max_left _ _
  have hpβ : β ≤ p * (ε / 2) / 2 := by
    have h3 : 4 * β / ε ≤ p := le_max_right _ _
    rw [div_le_iff₀ hε] at h3
    linarith
  -- choose `r` such that (41) holds with `δ = p` for `|e| > r`
  obtain ⟨m, K, hK0, hm⟩ := h.exists_exp_moment_bounds henv (δ := p) (by linarith)
  set r := max m 1 with hr
  have hKt : ∀ t : ℝ, |t| ≤ p → HasExpBound P env t K r := fun t ht e he ↦
    (hm e ((le_max_left _ _).trans he.le)).2 t ht
  have habs1 : |p| = p := abs_of_pos (by linarith)
  have habs2 : |(-p)| = p := by rw [abs_neg, habs1]
  have hb1 := (hKt p habs1.le).measure_hitRoot_le hK0 henv hpos (Or.inr (by linarith)) h hV h1 h2 hα
    (ε := ε / 2) (by positivity)
  have hb2 := (hKt (-p) habs2.le).measure_hitRoot_le hK0 henv hpos (Or.inl (by linarith)) h hV h1 h2
    hα (ε := ε / 2) (by positivity)
  rw [habs1] at hb1
  rw [habs2] at hb2
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hb1.and hb2)
  -- the exceptional events
  set W : V → Ω → ℝ := fun v x ↦ (T.level v : ℝ) ^ (α - L + 1) *
    ((env x).hitRoot (T.anc v r) / (env x).hitRoot v) with hW
  set s : V → Set Ω := fun v ↦ if v ∈ T.core ∧ n₁ + 1 ≤ T.level v then
    {x | (T.level v : ℝ) ^ (p * (ε / 2)) ≤ W v x ^ p} ∪
      {x | (T.level v : ℝ) ^ (p * (ε / 2)) ≤ W v x ^ (-p)} else ∅ with hs
  have hfin : ∑' v, P (s v) ≠ ∞ := by
    have h3 : ∀ v, P (s v) ≤ {v | v ≠ T.root}.indicator
        (fun v ↦ ENNReal.ofReal (2 * (T.level v : ℝ) ^ (-β))) v := by
      intro v
      by_cases hv : v ∈ T.core ∧ n₁ + 1 ≤ T.level v
      · have hv0 : v ≠ T.root := T.level_pos_iff.1 (by omega)
        have hlev : (1 : ℝ) ≤ T.level v := RootedTree.one_le_level hv0
        rw [Set.indicator_of_mem hv0, hs]
        simp only [if_pos hv]
        obtain ⟨h4, h5⟩ := hn₁ (T.level v) (by omega)
        have h6 : (T.level v : ℝ) ^ (-(p * (ε / 2) / 2)) ≤ (T.level v : ℝ) ^ (-β) :=
          Real.rpow_le_rpow_of_exponent_le hlev (by linarith)
        refine (measure_union_le _ _).trans ((add_le_add (h4 v hv.1 rfl) (h5 v hv.1 rfl)).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [hs]
        simp only [if_neg hv, measure_empty]
        exact zero_le
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h3)
    rw [← T.tsum_edge, T.tsum_edge_eq_tsum_levelSet
      fun e ↦ ENNReal.ofReal (2 * (T.level e : ℝ) ^ (-β))]
    have h4 : ∀ n : ℕ, ∑ v ∈ T.levelSet (n + 1), ENNReal.ofReal (2 * (T.level v : ℝ) ^ (-β)) =
        ENNReal.ofReal (2 * ((T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-β))) := by
      intro n
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [T.mem_levelSet.1 hv], Finset.sum_const,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      rw [RootedTree.levelCard]
      ring
    simp only [h4]
    exact ((T.summable_levelCard_of_lt hβ).mul_left 2).tsum_ofReal_ne_top
  -- the Borel-Cantelli lemma
  filter_upwards [ae_finite_setOfPred_mem hfin] with x hx
  obtain ⟨N, hN⟩ := (hx.image T.level).bddAbove
  set C := ∑ u ∈ T.levelSet r, |Real.log ((env x).hitRoot u)| with hC
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 (tendsto_log_natCast.eventually_ge_atTop (2 * C / ε))
  refine ⟨max (max (n₁ + 1) (N + 1)) (max n₃ (max r 2)), fun v hv hle ↦ ?_⟩
  simp only [max_le_iff] at hle
  obtain ⟨⟨hv1, hv2⟩, hv3, hv4, hv5⟩ := hle
  set n := T.level v with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hhpos : ∀ u, 0 < (env x).hitRoot u := fun u ↦ (env x).hitRoot_pos (hpos x) u
  have hWpos : 0 < W v x := mul_pos (Real.rpow_pos_of_pos hn0 _) (div_pos (hhpos _) (hhpos _))
  have h3 : x ∉ s v := fun h4 ↦ by
    have := hN (Set.mem_image_of_mem _ (show v ∈ {i | x ∈ s i} from h4))
    omega
  have h4 : ¬((n : ℝ) ^ (p * (ε / 2)) ≤ W v x ^ p ∨ (n : ℝ) ^ (p * (ε / 2)) ≤ W v x ^ (-p)) := by
    intro h5
    refine h3 ?_
    change x ∈ if v ∈ T.core ∧ n₁ + 1 ≤ T.level v then
      {x | (T.level v : ℝ) ^ (p * (ε / 2)) ≤ W v x ^ p} ∪
        {x | (T.level v : ℝ) ^ (p * (ε / 2)) ≤ W v x ^ (-p)} else ∅
    rw [if_pos ⟨hv, hv1⟩]
    exact h5
  push Not at h4
  have hp0 : 0 < p := by linarith
  -- the logarithm of `W`
  have h5 : |Real.log (W v x)| ≤ ε / 2 * Real.log n := by
    obtain ⟨h6, h7⟩ := h4
    rw [Real.rpow_def_of_pos hWpos, Real.rpow_def_of_pos hn0, Real.exp_lt_exp] at h6 h7
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have h6 : Real.log (W v x) = (α - L + 1) * Real.log n +
      (Real.log ((env x).hitRoot (T.anc v r)) - Real.log ((env x).hitRoot v)) := by
    rw [hW]
    simp only
    rw [Real.log_mul (Real.rpow_pos_of_pos hn0 _).ne' (div_pos (hhpos _) (hhpos _)).ne',
      Real.log_rpow hn0, Real.log_div (hhpos _).ne' (hhpos _).ne']
  have h7 : |Real.log ((env x).hitRoot (T.anc v r))| ≤ ε / 2 * Real.log n := by
    have h8 : |Real.log ((env x).hitRoot (T.anc v r))| ≤ C :=
      Finset.single_le_sum (f := fun u ↦ |Real.log ((env x).hitRoot u)|)
        (fun u _ ↦ abs_nonneg _) (T.mem_levelSet.2 (T.level_anc hv4))
    have h9 := hn₃ n hv3
    rw [div_le_iff₀ hε] at h9
    linarith
  rw [h6] at h5
  rw [abs_le] at h5 h7 ⊢
  constructor <;> linarith [h5.1, h5.2, h7.1, h7.2]

/-- **Lemma 5.2.** Under the assumptions of Theorem 1.4(b), if `α < br_r(𝒯) - 1`, then almost surely
`|log h_ω(v) - (α - L + 1) log |v|| ≤ ε log |v|` for all vertices `v` far from the root, where
`L = br_r(𝒯)` is the common limit in (6). -/
theorem AsymptoticDrift.ae_hitRoot [Infinite V] [IsProbabilityMeasure P]
    (h : AsymptoticDrift P env α) (henv : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos)
    (hgr : T.grp < ⊤) (hV : HasSmallCoreVariance P env) {L : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop
      (𝓝 L))
    (h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop
      (𝓝 L))
    (h3 : ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n →
      1 - η ≤ Real.log (1 + T.level (T.coreAnc v)) / Real.log (1 + n))
    (hα : α < L - 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂P, ∃ n : ℕ, ∀ v, n ≤ T.level v →
      |Real.log ((env x).hitRoot v) - (α - L + 1) * Real.log (T.level v)| ≤
        ε * Real.log (T.level v) := by
  set κ := α - L + 1 with hκ
  have hκ0 : κ < 0 := by linarith
  filter_upwards [h.ae_hitRoot_core henv hpos hgr hV h1 h2 hα (ε := ε / 2) (by positivity)]
    with x ⟨n₁, hn₁⟩
  -- choose `η` with `η |κ| ≤ ε / 4`
  set η := min (1 / 2) (ε / (8 * |κ|)) with hη
  have hκ' : 0 < |κ| := abs_pos.2 hκ0.ne
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * |κ| ≤ ε / 8 := by
    have h4 : η ≤ ε / (8 * |κ|) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (h3 η hη0)
  -- the levels `|v_*|` tend to infinity
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 ((tendsto_log_natCast.eventually_ge_atTop
    (max (2 * Real.log (n₁ + 2)) (Real.log 2 / η))).and (eventually_ge_atTop 2))
  refine ⟨max n₂ n₃, fun v hv ↦ ?_⟩
  obtain ⟨hv1, hv2⟩ := max_le_iff.1 hv
  set n := T.level v with hn
  set m := T.level (T.coreAnc v) with hm
  have hmn : m ≤ n := (RootedTree.coreAnc_isAnc v).level_le
  obtain ⟨h4, h5⟩ := hn₃ n hv2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLn' : Real.log n ≤ Real.log (1 + n) := Real.log_le_log hn0 (by linarith)
  have h6 := hn₂ n hv1 v rfl
  rw [le_div_iff₀ (hLn.trans_le hLn')] at h6
  -- `|v_*| ≥ n₁` and `|v_*| ≥ 2`
  have h7 : Real.log (n₁ + 2) ≤ Real.log (1 + m) := by
    have h8 := (le_max_left _ _).trans h4
    nlinarith
  have h8 : (n₁ : ℝ) + 2 ≤ 1 + m :=
    (Real.log_le_log_iff (by positivity) (by positivity)).1 h7
  have h9 : n₁ + 1 ≤ m := by
    have h10 : ((n₁ + 2 : ℕ) : ℝ) ≤ ((1 + m : ℕ) : ℝ) := by
      push_cast
      exact h8
    have h11 : n₁ + 2 ≤ 1 + m := by exact_mod_cast h10
    omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  -- comparison of `log |v_*|` and `log |v|`
  have h10 : Real.log m ≤ Real.log n := Real.log_le_log hm0 (by exact_mod_cast hmn)
  have h11 : (1 - 2 * η) * Real.log n ≤ Real.log m := by
    have h12 : Real.log (1 + m) ≤ Real.log 2 + Real.log m := by
      rw [← Real.log_mul two_ne_zero hm0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have h13 := (le_max_right _ _).trans h4
    rw [div_le_iff₀ hη0] at h13
    nlinarith
  have h12 := hn₁ (T.coreAnc v) (RootedTree.coreAnc_mem_core v) (by omega)
  rw [Env.hitRoot_coreAnc (hpos x), ← hm] at h12
  have h13 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have h14 : |κ| * (Real.log n - Real.log m) ≤ ε / 4 * Real.log n := by
    calc |κ| * (Real.log n - Real.log m) ≤ |κ| * (2 * η * Real.log n) :=
          mul_le_mul_of_nonneg_left (by linarith) hκ'.le
      _ = 2 * (η * |κ|) * Real.log n := by ring
      _ ≤ 2 * (ε / 8) * Real.log n := by gcongr
      _ = ε / 4 * Real.log n := by ring
  have h15 : ε / 2 * Real.log m ≤ ε / 2 * Real.log n :=
    mul_le_mul_of_nonneg_left h10 (by positivity)
  rw [abs_of_neg hκ0] at h14
  rw [abs_le] at h12 ⊢
  constructor <;> nlinarith [h12.1, h12.2]

end RWRETrees
