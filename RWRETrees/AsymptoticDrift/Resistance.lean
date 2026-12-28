module

public import RWRETrees.AsymptoticDrift.Assumption
public import RWRETrees.AsymptoticDrift.HittingMoments
public import RWRETrees.Appendix.ZetaSum

/-! # The comparison resistances

This file contains the numbers `R_k(t)` in the proof of Lemma 5.2 and their asymptotics.

* `tendsto_log_tail`: if `log a_n / log n → -s` with `s > 1`, then
  `log (∑_{k > n} a_k) / log n → 1 - s`, by Lemma C.1.
* `HasSmallCoreVariance P env`: Assumption 1.3(d).
* `resistance P env t r`: the numbers `R_k(t)` in (47).
* `HasExpBound.isResistance`: these numbers satisfy the assumption for the bound (49).
* `tendsto_log_resistance`: the limit (48).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

/-! ### Tails of series of polynomial order -/

theorem tendsto_log_natCast : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- By Lemma C.1, `log (∑_{k > n} k^(-s)) / log n → 1 - s`. -/
theorem tendsto_log_tsum_rpow {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n : ℕ ↦ Real.log (∑' k : ℕ, ((n : ℝ) + (k + 1 : ℕ)) ^ (-s)) / Real.log n) atTop
      (𝓝 (1 - s)) := by
  have hs1 : 0 < s - 1 := by linarith
  have h1 := (isEquivalent_tsum_add_rpow_neg hs).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hne : ∀ᶠ n : ℕ in atTop, ((fun x : ℝ ↦ (s - 1)⁻¹ * x ^ (-s + 1)) ∘ ((↑) : ℕ → ℝ)) n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (mul_pos (inv_pos.2 hs1) (Real.rpow_pos_of_pos this _)).ne'
  have h2 := (Asymptotics.isEquivalent_iff_tendsto_one hne).1 h1
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  rw [Real.log_one] at h3
  have h4 : Tendsto (fun n : ℕ ↦ (Real.log (s - 1)⁻¹) / Real.log n) atTop (𝓝 0) :=
    tendsto_log_natCast.const_div_atTop _
  have h5 : Tendsto (fun n : ℕ ↦ Real.log ((∑' k : ℕ, ((n : ℝ) + (k + 1 : ℕ)) ^ (-s)) /
      ((s - 1)⁻¹ * (n : ℝ) ^ (-s + 1))) / Real.log n) atTop (𝓝 0) := by
    have h6 := h3.mul (tendsto_inv_atTop_zero.comp tendsto_log_natCast)
    rw [mul_zero] at h6
    exact h6
  have h7 := (h5.add h4).add_const (1 - s)
  rw [zero_add, zero_add] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsum := summable_add_rpow_neg hs hn0
  have hpos : 0 < ∑' k : ℕ, ((n : ℝ) + (k + 1 : ℕ)) ^ (-s) :=
    hsum.tsum_pos (fun k ↦ by positivity) 0 (by positivity)
  rw [Real.log_div hpos.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hn0]
  field_simp
  ring

/-- If `log a_n / log n → -s` with `s > 1`, then the series `∑ a_k` converges and
`log (∑_{k > n} a_k) / log n → 1 - s`. This is the argument for (57). -/
theorem tendsto_log_tail {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) {s : ℝ} (hs : 1 < s)
    (h : Tendsto (fun n : ℕ ↦ Real.log (a n) / Real.log n) atTop (𝓝 (-s))) :
    Summable a ∧ Tendsto (fun n : ℕ ↦ Real.log (∑' k : ℕ, a (n + (k + 1))) / Real.log n) atTop
      (𝓝 (1 - s)) := by
  -- bounds by powers
  have hle : ∀ η > 0, ∀ᶠ k : ℕ in atTop, a k ≤ (k : ℝ) ^ (-(s - η)) := by
    intro η hη
    filter_upwards [h.eventually_lt_const (show -s < -(s - η) by linarith), eventually_ge_atTop 2]
      with k hk hk2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [div_lt_iff₀ hL] at hk
    rw [Real.rpow_def_of_pos hk0, ← Real.log_le_iff_le_exp (ha k)]
    linarith
  have hge : ∀ η > 0, ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-(s + η)) ≤ a k := by
    intro η hη
    filter_upwards [h.eventually_const_lt (show -(s + η) < -s by linarith), eventually_ge_atTop 2]
      with k hk hk2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [lt_div_iff₀ hL] at hk
    rw [Real.rpow_def_of_pos hk0, ← Real.le_log_iff_exp_le (ha k)]
    linarith
  have hsum : Summable a := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_nat_rpow.2
      (by linarith : -(s - (s - 1) / 2) < -1)) ?_
    filter_upwards [hle ((s - 1) / 2) (by linarith)] with k hk
    rwa [Real.norm_of_nonneg (ha k).le]
  refine ⟨hsum, ?_⟩
  have htail : ∀ n, Summable fun k : ℕ ↦ a (n + (k + 1)) := fun n ↦ by
    have h1 := (summable_nat_add_iff (n + 1)).2 hsum
    refine h1.congr fun k ↦ ?_
    congr 1
    omega
  have hTpos : ∀ n, 0 < ∑' k : ℕ, a (n + (k + 1)) := fun n ↦
    (htail n).tsum_pos (fun k ↦ (ha _).le) 0 (ha _)
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · -- lower bound
    set η := (1 - s - c) / 2 with hη
    have hη0 : 0 < η := by linarith
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hge η hη0)
    have h1 := (tendsto_log_tsum_rpow (s := s + η) (by linarith)).eventually_const_lt
      (show c < 1 - (s + η) by linarith)
    filter_upwards [h1, eventually_ge_atTop k₀, eventually_ge_atTop 2] with n hn hnk hn2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    refine hn.trans_le (div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) hL.le)
    · exact (summable_add_rpow_neg (by linarith) hn0).tsum_pos (fun k ↦ by positivity) 0
        (by positivity)
    · refine (summable_add_rpow_neg (by linarith) hn0).tsum_le_tsum (fun k ↦ ?_) (htail n)
      have h2 := hk₀ (n + (k + 1)) (by omega)
      push_cast at h2 ⊢
      exact h2
  · -- upper bound
    set η := min ((c - (1 - s)) / 2) ((s - 1) / 2) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ (c - (1 - s)) / 2 := min_le_left _ _
    have hη2 : η ≤ (s - 1) / 2 := min_le_right _ _
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hle η hη0)
    have h1 := (tendsto_log_tsum_rpow (s := s - η) (by linarith)).eventually_lt_const
      (show 1 - (s - η) < c by linarith)
    filter_upwards [h1, eventually_ge_atTop k₀, eventually_ge_atTop 2] with n hn hnk hn2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Real.log_le_log (hTpos n) ?_) hL.le) hn
    refine (htail n).tsum_le_tsum (fun k ↦ ?_) (summable_add_rpow_neg (by linarith) hn0)
    have h2 := hk₀ (n + (k + 1)) (by omega)
    push_cast at h2 ⊢
    exact h2

/-- If `|x_i| ≤ η / i + c V_i` for all large `i`, for each `η > 0`, and `∑_{i ≤ n} V_i = o(log n)`,
then `∑_{m < i ≤ n} x_i = o(log n)`. -/
theorem tendsto_sum_div_log_zero {x W : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hW : ∀ i, 0 ≤ W i)
    (hWs : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∑ i ∈ Icc 1 n, W i ≤ ε * Real.log n)
    (hx : ∀ η > 0, ∀ᶠ i : ℕ in atTop, |x i| ≤ η / i + c * W i) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Ioc m n, x i) / Real.log n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hx (ε / 4) (by positivity))
  set k := max (max m i₀) 1 with hk
  have hk1 : 1 ≤ k := le_max_right _ _
  have hmk : m ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hik : i₀ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  set C := ∑ i ∈ Ioc m k, |x i| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hWs (ε / (4 * c)) (by positivity)).and
    ((tendsto_log_natCast.eventually_gt_atTop (4 * C / ε)).and (eventually_ge_atTop (max k 2))))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hn₀ n hn.le
  have hkn : k ≤ n := (le_max_left _ _).trans h3
  have hn2 : 2 ≤ n := (le_max_right _ _).trans h3
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_lt_iff₀ hε] at h2
  have h4 : |∑ i ∈ Ioc m n, x i| ≤ C + (ε / 4 * Real.log n + ε / 4 * Real.log n) := by
    rw [← Finset.sum_Ioc_consecutive x hmk hkn]
    refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Ioc k n, |x i| ≤ ∑ i ∈ Ioc k n, (ε / 4 / i + c * W i) :=
          Finset.sum_le_sum fun i hi ↦ hi₀ i (hik.trans (Finset.mem_Ioc.1 hi).1.le)
      _ = ε / 4 * ∑ i ∈ Ioc k n, (1 / i : ℝ) + c * ∑ i ∈ Ioc k n, W i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ε / 4 * Real.log n + c * (ε / (4 * c) * Real.log n) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_le_mul_of_nonneg_left ?_ hc.le)
          · have h5 := sum_inv_le_log hk1 hkn
            have h6 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
            linarith
          · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
              fun i _ _ ↦ hW i) h1
            rw [Finset.mem_Ioc] at hi
            exact Finset.mem_Icc.2 ⟨by omega, hi.2⟩
      _ = _ := by
          field_simp
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, div_lt_iff₀ hL]
  linarith

/-- `(∑_{m < i ≤ n} 1 / i) / log n → 1`. -/
theorem tendsto_sum_inv_div_log (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Ioc m n, (1 / i : ℝ)) / Real.log n) atTop (𝓝 1) := by
  -- it suffices to consider the difference to `log n`
  set k := max m 1 with hk
  have hk1 : 1 ≤ k := le_max_right _ _
  have hmk : m ≤ k := le_max_left _ _
  have h1 : ∀ᶠ n : ℕ in atTop, |∑ i ∈ Ioc m n, (1 / i : ℝ) - Real.log n| ≤
      ∑ i ∈ Ioc m k, (1 / i : ℝ) + Real.log (k + 1) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hk1.trans hn
    have h2 := sum_inv_le_log hk1 hn
    have h3 := log_le_sum_inv hn
    have h4 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
    have h5 : Real.log n ≤ Real.log (n + 1) := Real.log_le_log hn0 (by linarith)
    have h6 : 0 ≤ ∑ i ∈ Ioc m k, (1 / i : ℝ) := Finset.sum_nonneg fun i _ ↦ by positivity
    have h7 : 0 ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [← Finset.sum_Ioc_consecutive (fun i : ℕ ↦ (1 / i : ℝ)) hmk hn, abs_le]
    constructor <;> linarith
  have h2 : Tendsto (fun n : ℕ ↦ (∑ i ∈ Ioc m n, (1 / i : ℝ) - Real.log n) / Real.log n) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_log_natCast).const_div_atTop
      (∑ i ∈ Ioc m k, (1 / i : ℝ) + Real.log (k + 1)))
    filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hL.le]
    exact div_le_div_of_nonneg_right hn hL.le
  have h3 := h2.add_const 1
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  field_simp
  ring

/-! ### The numbers `R_k(t)` -/

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {env : Ω → Env T} {α t : ℝ} {r : ℕ}

/-- The maximum of the variances `Var(B_e)` over the edges `e` of `𝒯_∞` at level `k`. -/
noncomputable def maxCoreVariance (P : Measure Ω) (env : Ω → Env T) (k : ℕ) : ℝ :=
  ⨆ e : T.coreLevel k, Var[logRatio env (e : V); P]

/-- Assumption 1.3(d): `∑_{k = 1}^n max_{e ∈ E_∞, |e| = k} Var(B_e) = o(log n)`. -/
def HasSmallCoreVariance (P : Measure Ω) (env : Ω → Env T) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∑ k ∈ Icc 1 n, maxCoreVariance P env k ≤ ε * Real.log n

theorem maxCoreVariance_nonneg (k : ℕ) : 0 ≤ maxCoreVariance P env k :=
  Real.iSup_nonneg fun _ ↦ variance_nonneg _ _

theorem variance_le_maxCoreVariance {k : ℕ} {e : V} (he : e ∈ T.coreLevel k) :
    Var[logRatio env e; P] ≤ maxCoreVariance P env k :=
  le_ciSup (f := fun e : T.coreLevel k ↦ Var[logRatio env (e : V); P])
    (Set.finite_range _).bddAbove ⟨e, he⟩

/-- The maximum of the moments `E[A_e^t]` over the edges `e` of `𝒯_∞` at level `k`. -/
noncomputable def coreMoment (P : Measure Ω) (env : Ω → Env T) (t : ℝ) (k : ℕ) : ℝ :=
  ⨆ e : T.coreLevel k, (mom P t fun x ↦ (env x).ratio (e : V)).toReal

/-- The number `max {(d_k^-)^t, (d_k^+)^t}`. -/
noncomputable def childFactor (T : RootedTree V) (t : ℝ) (k : ℕ) : ℝ :=
  max ((T.minChildren k : ℝ) ^ t) ((T.maxChildren k : ℝ) ^ t)

/-- The numbers `R_k(t)` in (47): `R_k(t) = 1` for `k ≤ r + 1` and
`(R_{k-1}(t) / R_k(t))^t = max {(d_k^-)^t, (d_k^+)^t} max_{e ∈ E_∞, |e| = k} E[A_e^t]` for
`k ≥ r + 2`. -/
noncomputable def resistance (P : Measure Ω) (env : Ω → Env T) (t : ℝ) (r k : ℕ) : ℝ :=
  ∏ i ∈ Ioc (r + 1) k, (childFactor T t i * coreMoment P env t i) ^ (-t⁻¹)

/-- The bound (41) for the edges `e` with `|e| > r` and the exponent `t`. -/
def HasExpBound (P : Measure Ω) (env : Ω → Env T) (t K : ℝ) (r : ℕ) : Prop :=
  ∀ e, r < T.level e →
    Integrable (fun x ↦ Real.exp (t * (logRatio env e x - ∫ y, logRatio env e y ∂P))) P ∧
    1 ≤ ∫ x, Real.exp (t * (logRatio env e x - ∫ y, logRatio env e y ∂P)) ∂P ∧
    ∫ x, Real.exp (t * (logRatio env e x - ∫ y, logRatio env e y ∂P)) ∂P ≤
      Real.exp (K / 2 * Var[logRatio env e; P])

/-- The bounds `e^{t E[B_e]} ≤ E[A_e^t] ≤ e^{t E[B_e] + K Var(B_e) / 2}`. -/
theorem HasExpBound.mom_ratio {K : ℝ} (hK : HasExpBound P env t K r) (hpos : ∀ x, (env x).Pos)
    {e : V} (he : r < T.level e) : mom P t (fun x ↦ (env x).ratio e) ≠ ∞ ∧
      Real.exp (t * ∫ y, logRatio env e y ∂P) ≤ (mom P t fun x ↦ (env x).ratio e).toReal ∧
      (mom P t fun x ↦ (env x).ratio e).toReal ≤
        Real.exp (t * ∫ y, logRatio env e y ∂P + K / 2 * Var[logRatio env e; P]) := by
  have he0 : e ≠ T.root := T.level_pos_iff.1 (by omega)
  obtain ⟨h1, h2, h3⟩ := hK e he
  set c := ∫ y, logRatio env e y ∂P with hc
  set I := ∫ x, Real.exp (t * (logRatio env e x - c)) ∂P with hI
  have h4 : mom P t (fun x ↦ (env x).ratio e) = ENNReal.ofReal (Real.exp (t * c) * I) := by
    rw [hI, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h1.const_mul _)
      (Eventually.of_forall fun x ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.rpow_def_of_pos (Env.ratio_pos (hpos x) he0), ← Real.exp_add]
    congr 2
    rw [logRatio]
    ring
  have h5 : 0 < Real.exp (t * c) := Real.exp_pos _
  rw [h4, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨ENNReal.ofReal_ne_top, le_mul_of_one_le_right h5.le h2, ?_⟩
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left h3 h5.le

theorem rpow_le_childFactor {k m : ℕ} (hm1 : T.minChildren k ≤ m) (hm2 : m ≤ T.maxChildren k)
    (h1 : 1 ≤ T.minChildren k) : (m : ℝ) ^ t ≤ childFactor T t k := by
  have h0 : (0 : ℝ) < T.minChildren k := by exact_mod_cast h1
  have h2 : (T.minChildren k : ℝ) ≤ m := by exact_mod_cast hm1
  have h3 : (m : ℝ) ≤ T.maxChildren k := by exact_mod_cast hm2
  rcases le_total t 0 with ht | ht
  · exact (Real.rpow_le_rpow_of_nonpos h0 h2 ht).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow (h0.le.trans h2) h3 ht).trans (le_max_right _ _)

variable [Infinite V]

theorem childFactor_pos (T : RootedTree V) (t : ℝ) (k : ℕ) : 0 < childFactor T t k := by
  have h0 : (0 : ℝ) < T.minChildren k := by
    exact_mod_cast RootedTree.one_le_minChildren (T := T) k
  exact lt_max_of_lt_left (Real.rpow_pos_of_pos h0 t)

/-- `log d_k^- ≤ t⁻¹ log max {(d_k^-)^t, (d_k^+)^t} ≤ log d_k^+`. -/
theorem log_childFactor_mem (T : RootedTree V) (ht : t ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (T.minChildren k) ≤ t⁻¹ * Real.log (childFactor T t k) ∧
      t⁻¹ * Real.log (childFactor T t k) ≤ Real.log (T.maxChildren k) := by
  have h0 : (0 : ℝ) < T.minChildren k := by
    exact_mod_cast RootedTree.one_le_minChildren (T := T) k
  have h1 : (T.minChildren k : ℝ) ≤ T.maxChildren k := by
    exact_mod_cast RootedTree.minChildren_le_maxChildren (T := T) k hk
  have h2 : 0 < (T.maxChildren k : ℝ) := h0.trans_le h1
  have h3 := Real.log_le_log h0 h1
  rcases lt_or_gt_of_ne ht with ht' | ht'
  · have h4 : childFactor T t k = (T.minChildren k : ℝ) ^ t :=
      max_eq_left (Real.rpow_le_rpow_of_nonpos h0 h1 ht'.le)
    rw [h4, Real.log_rpow h0, inv_mul_cancel_left₀ ht]
    exact ⟨le_rfl, h3⟩
  · have h4 : childFactor T t k = (T.maxChildren k : ℝ) ^ t :=
      max_eq_right (Real.rpow_le_rpow h0.le h1 ht'.le)
    rw [h4, Real.log_rpow h2, inv_mul_cancel_left₀ ht]
    exact ⟨h3, le_rfl⟩

theorem exists_coreMoment_eq (P : Measure Ω) (env : Ω → Env T) (t : ℝ) (k : ℕ) :
    ∃ e ∈ T.coreLevel k, coreMoment P env t k = (mom P t fun x ↦ (env x).ratio e).toReal := by
  have : Nonempty (T.coreLevel k) := (T.coreLevel_nonempty k).to_subtype
  obtain ⟨e, he⟩ := exists_eq_ciSup_of_finite
    (f := fun e : T.coreLevel k ↦ (mom P t fun x ↦ (env x).ratio (e : V)).toReal)
  exact ⟨e, e.2, he.symm⟩

omit [Infinite V] in
theorem le_coreMoment {k : ℕ} {e : V} (he : e ∈ T.coreLevel k) :
    (mom P t fun x ↦ (env x).ratio e).toReal ≤ coreMoment P env t k :=
  le_ciSup (f := fun e : T.coreLevel k ↦ (mom P t fun x ↦ (env x).ratio (e : V)).toReal)
    (Set.finite_range _).bddAbove ⟨e, he⟩

theorem HasExpBound.coreMoment_pos {K : ℝ} (hK : HasExpBound P env t K r)
    (hpos : ∀ x, (env x).Pos) {k : ℕ} (hk : r < k) : 0 < coreMoment P env t k := by
  obtain ⟨e, he, heq⟩ := exists_coreMoment_eq P env t k
  rw [heq]
  exact (Real.exp_pos _).trans_le
    (hK.mom_ratio hpos (by rwa [(RootedTree.mem_coreLevel.1 he).1])).2.1

theorem HasExpBound.resistance_pos {K : ℝ} (hK : HasExpBound P env t K r)
    (hpos : ∀ x, (env x).Pos) (k : ℕ) : 0 < resistance P env t r k := by
  refine Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (mul_pos (childFactor_pos T t i)
    (hK.coreMoment_pos hpos ?_)) _
  rw [Finset.mem_Ioc] at hi
  omega

/-- The numbers `R_k(t)` satisfy the assumption for the bound (49). -/
theorem HasExpBound.isResistance {K : ℝ} (hK : HasExpBound P env t K r) (hpos : ∀ x, (env x).Pos)
    (ht : t ≠ 0) : IsResistance P env t r (resistance P env t r) := by
  refine ⟨hK.resistance_pos hpos, fun u hu hur w hw ↦ ?_⟩
  obtain ⟨hw1, hwc⟩ := RootedTree.mem_coreChildren.1 hw
  have hwl := RootedTree.level_of_mem_children hw1
  set k := T.level u + 1 with hk
  have hM := hK.coreMoment_pos hpos (k := k) (by omega)
  have hF : 0 < childFactor T t k * coreMoment P env t k := mul_pos (childFactor_pos T t k) hM
  -- the quotient of consecutive terms
  have h1 : (resistance P env t r (T.level u) / resistance P env t r k) ^ t =
      childFactor T t k * coreMoment P env t k := by
    have h2 : resistance P env t r k = resistance P env t r (T.level u) *
        (childFactor T t k * coreMoment P env t k) ^ (-t⁻¹) := by
      rw [resistance, resistance, hk, Finset.prod_Ioc_succ_top (by omega)]
    have h3 := hK.resistance_pos hpos (T.level u)
    have h4 := Real.rpow_pos_of_pos hF (-t⁻¹)
    rw [h2, ← div_div, div_self h3.ne', one_div, Real.rpow_neg hF.le, inv_inv,
      ← Real.rpow_mul hF.le, inv_mul_cancel₀ ht, Real.rpow_one]
  rw [h1, ENNReal.ofReal_mul (childFactor_pos T t k).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (rpow_le_childFactor
    (RootedTree.minChildren_le hu) (RootedTree.le_maxChildren hu)
    (RootedTree.one_le_minChildren _))) ?_
  have h2 := hK.mom_ratio hpos (e := w) (by omega)
  rw [← ENNReal.ofReal_toReal h2.1]
  exact ENNReal.ofReal_le_ofReal (le_coreMoment (RootedTree.mem_coreLevel.2 ⟨hwl, hwc⟩))

/-- **The limit (48)**: `log R_n(t) / log n → α - L`, where `L` is the common limit in (6). -/
theorem HasExpBound.tendsto_log_resistance {K L : ℝ} (hK0 : 0 < K) (hK : HasExpBound P env t K r)
    (hpos : ∀ x, (env x).Pos) (ht : t ≠ 0) (h : AsymptoticDrift P env α)
    (hV : HasSmallCoreVariance P env)
    (h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop
      (𝓝 L))
    (h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop
      (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ Real.log (resistance P env t r n) / Real.log n) atTop (𝓝 (α - L)) := by
  -- the numbers of children
  have hD : Tendsto (fun n : ℕ ↦ (∑ i ∈ Ioc (r + 1) n, t⁻¹ * Real.log (childFactor T t i)) /
      Real.log n) atTop (𝓝 L) := by
    -- the limits do not change if the first terms are omitted
    have h3 : ∀ {f : ℕ → ℝ}, Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, f k) / Real.log n) atTop (𝓝 L) →
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Ioc (r + 1) n, f k) / Real.log n) atTop (𝓝 L) := by
      intro f hf
      have h4 := hf.sub (tendsto_log_natCast.const_div_atTop (∑ k ∈ Icc 1 (r + 1), f k))
      rw [sub_zero] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop (r + 1)] with n hn
      rw [← sub_div]
      congr 1
      have h5 : Icc 1 n = Icc 1 (r + 1) ∪ Ioc (r + 1) n := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      rw [h5, Finset.sum_union, add_sub_cancel_left]
      rw [Finset.disjoint_left]
      intro k hk hk'
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ioc] at hk'
      omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h3 h1) (h3 h2) ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk ↦ ?_) hL.le
      rw [Finset.mem_Ioc] at hk
      have h4 := log_childFactor_mem T ht (k := k) (by omega)
      first | exact h4.1 | exact h4.2
  -- the moments
  have hM : Tendsto (fun n : ℕ ↦ (∑ i ∈ Ioc (r + 1) n,
      (t⁻¹ * Real.log (coreMoment P env t i) + α * (1 / i))) / Real.log n) atTop (𝓝 0) := by
    refine tendsto_sum_div_log_zero (c := |t|⁻¹ * (K / 2)) (by positivity)
      (maxCoreVariance_nonneg (P := P) (env := env)) hV (fun η hη ↦ ?_) _
    filter_upwards [h.mean η hη, eventually_gt_atTop r] with i hi hir
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    obtain ⟨e, he, heq⟩ := exists_coreMoment_eq P env t i
    have hel := (RootedTree.mem_coreLevel.1 he).1
    obtain ⟨-, h4, h5⟩ := hK.mom_ratio hpos (e := e) (by omega)
    rw [← heq] at h4 h5
    have hMpos := hK.coreMoment_pos hpos hir
    rw [← Real.le_log_iff_exp_le hMpos] at h4
    rw [← Real.log_le_iff_le_exp hMpos] at h5
    set c := ∫ y, logRatio env e y ∂P with hc
    have h6 := variance_le_maxCoreVariance (P := P) (env := env) he
    have h7 := (hi e hel).2
    have h8 : |c + α * (1 / i)| ≤ η / i := by
      have h9 : c + α * (1 / i) = (i * c + α) / i := by field_simp
      rw [h9, abs_div, abs_of_pos hi0]
      exact div_le_div_of_nonneg_right h7 hi0.le
    have h9 : |t⁻¹ * (Real.log (coreMoment P env t i) - t * c)| ≤
        |t|⁻¹ * (K / 2) * maxCoreVariance P env i := by
      rw [abs_mul, abs_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_of_nonneg (by linarith)]
      have h10 : K / 2 * Var[logRatio env e; P] ≤ K / 2 * maxCoreVariance P env i :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      linarith
    have h10 : t⁻¹ * Real.log (coreMoment P env t i) + α * (1 / i) =
        (c + α * (1 / i)) + t⁻¹ * (Real.log (coreMoment P env t i) - t * c) := by
      field_simp
      ring
    rw [h10]
    exact (abs_add_le _ _).trans (add_le_add h8 h9)
  have h3 := (hD.neg.sub hM).add ((tendsto_sum_inv_div_log (r + 1)).const_mul α)
  have h4 : -L - 0 + α * 1 = α - L := by ring
  rw [h4] at h3
  refine h3.congr fun n ↦ ?_
  have h5 : Real.log (resistance P env t r n) = -∑ i ∈ Ioc (r + 1) n,
      t⁻¹ * Real.log (childFactor T t i) - ∑ i ∈ Ioc (r + 1) n,
        (t⁻¹ * Real.log (coreMoment P env t i) + α * (1 / i)) +
          α * ∑ i ∈ Ioc (r + 1) n, (1 / i : ℝ) := by
    have h6 : ∀ i ∈ Ioc (r + 1) n, 0 < childFactor T t i * coreMoment P env t i := fun i hi ↦ by
      rw [Finset.mem_Ioc] at hi
      exact mul_pos (childFactor_pos T t i) (hK.coreMoment_pos hpos (by omega))
    rw [resistance, Real.log_prod fun i hi ↦ (Real.rpow_pos_of_pos (h6 i hi) _).ne',
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h7 := hK.coreMoment_pos hpos (k := i) (by rw [Finset.mem_Ioc] at hi; omega)
    rw [Real.log_rpow (h6 i hi), Real.log_mul (childFactor_pos T t i).ne' h7.ne']
    ring
  rw [h5]
  ring

end RWRETrees
