module

public import RWRETrees.LargeDeviation.Functional

/-! # The reciprocal of the sum of the resistances along a path

* `kappa Y n`: the random variable `κ_n = (∑_{k = 1}^{n - 1} e^{-S_k})⁻¹` in (31).
* `lintegral_kappa_le`: Proposition 4.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace RWRETrees

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The random variable `κ_n = (∑_{k = 1}^{n - 1} e^{-S_k})⁻¹` in (31). -/
noncomputable def kappa (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Icc 1 (n - 1), Real.exp (-walkSum Y k ω))⁻¹

/-- The integral `∫_1^n s^(-c) ds` as a sum over the unit intervals. -/
theorem sum_le_of_forall_lt {n : ℕ} (hn : 1 ≤ n) {c K : ℝ} (hc : c < 1) {S : ℕ → ℝ}
    (h : ∀ s : ℝ, 1 ≤ s → s ≤ n → s ^ (-c) * K ≤ S ⌊s⌋₊) :
    ((n : ℝ) ^ (1 - c) - 1) / (1 - c) * K ≤ ∑ k ∈ Icc 1 (n - 1), S k := by
  have hint : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ ↦ s ^ (-c)) volume k (k + 1 : ℕ) := fun k ↦
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : ∑ k ∈ Ico 1 n, ∫ s in (k : ℝ)..((k + 1 : ℕ) : ℝ), s ^ (-c) =
      ∫ s in ((1 : ℕ) : ℝ)..n, s ^ (-c) :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hn fun k _ ↦ hint k
  have h2 : ∫ s in ((1 : ℕ) : ℝ)..n, s ^ (-c) = ((n : ℝ) ^ (1 - c) - 1) / (1 - c) := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp only [Nat.cast_one, Real.one_rpow]
    ring_nf
  have h3 : Icc 1 (n - 1) = Ico 1 n := by
    ext k
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [← h2, ← h1, h3, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [← intervalIntegral.integral_mul_const]
  have h4 : ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), S k = S k := by
    rw [intervalIntegral.integral_const]
    simp
  rw [← h4]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by simp) ((hint k).mul_const _)
    intervalIntegrable_const fun s hs ↦ ?_
  have h5 : ⌊s⌋₊ = k := by
    rw [Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hs.1.le)]
    exact ⟨hs.1.le, by have := hs.2; push_cast at this; exact this⟩
  have h6 : (1 : ℝ) ≤ s := le_trans (by exact_mod_cast hk.1) hs.1.le
  have h7 : s ≤ n := hs.2.le.trans (by exact_mod_cast hk.2)
  have h8 := h s h6 h7
  rwa [h5] at h8

variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}

/-- The tail of `κ_n`, if `Y_1 = 0`. -/
theorem measure_kappa_gt_le (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hY1 : ∀ ω, Y 1 ω = 0) {n : ℕ} (hn : 2 ≤ n) {lam b C : ℝ} (hlam : 0 < lam) (hb : b < lam)
    (hC : ∀ k ∈ Icc 1 n, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * walkSum Y k ω)) ∂P ≤
      ENNReal.ofReal (C * (k : ℝ) ^ b)) {u : ℝ} (hu : 0 < u) :
    P {ω | u < kappa Y n ω} ≤ ENNReal.ofReal ((2 : ℝ) ^ |b| * C *
      ((1 - b / lam) / (u * ((n : ℝ) ^ (1 - b / lam) - 1))) ^ lam) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hn1
  set a := 1 - b / lam with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, div_lt_one hlam]
    exact hb
  have hna : 0 < (n : ℝ) ^ a - 1 := by
    rw [sub_pos]
    exact Real.one_lt_rpow hn1 ha0
  -- the number `x` with `a n^x = u (n^a - 1)`
  set q := u * ((n : ℝ) ^ a - 1) / a with hq
  have hq0 : 0 < q := div_pos (mul_pos hu hna) ha0
  set x := Real.log q / Real.log n with hx
  have hnx : (n : ℝ) ^ x = q := by
    rw [Real.rpow_def_of_pos hn0, hx, mul_div_cancel₀ _ hlog.ne', Real.exp_log hq0]
  have hS1 : ∀ ω, walkSum Y 1 ω = 0 := fun ω ↦ by simp [walkSum, hY1 ω]
  set γ : ℝ → ℝ := fun t ↦ b * t / lam + x with hγ
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    simp only [hS1, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, measure_univ,
      Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact zero_le_one.trans (ENNReal.one_le_ofReal.1 h1)
  have hintk : ∀ k ∈ Icc 1 n, Integrable (fun ω ↦ Real.exp (lam * walkSum Y k ω)) P :=
    fun k hk ↦ by
      refine ⟨?_, ?_⟩
      · refine Measurable.aestronglyMeasurable (Measurable.exp (Measurable.const_mul ?_ _))
        exact Finset.measurable_fun_sum _ fun j _ ↦ hY j
      · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
        exact (hC k hk).trans_lt ENNReal.ofReal_lt_top
  have hE : ∀ k ∈ Icc 1 n, ∫ ω, Real.exp (lam * walkSum Y k ω) ∂P ≤ C * (k : ℝ) ^ b :=
    fun k hk ↦ by
      have h1 := hC k hk
      rw [← ofReal_integral_eq_lintegral_ofReal (hintk k hk)
        (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hLDP := measure_sup_rescaled_le hY hind (N := 1) hn hlam (by
    simp only [one_mul, hS1, sub_zero]
    exact hintk n (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)) γ
  refine (measure_mono fun ω hω ↦ ?_).trans (hLDP.trans (iSup₂_le fun t ht ↦ ?_))
  · -- on the event `sup (W - γ) < 0` we have `κ_n ≤ u`
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ∀ s : ℝ, 1 ≤ s → s ≤ n →
        s ^ (-(b / lam)) * q⁻¹ ≤ Real.exp (-walkSum Y ⌊s⌋₊ ω) := by
      intro s hs1 hsn
      have hs0 : 0 < s := by linarith
      set t := Real.log s / Real.log n with ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Real.log_nonneg hs1) hlog.le,
          (div_le_one hlog).2 (Real.log_le_log hs0 hsn)⟩
      have hnt : (n : ℝ) ^ t = s := by
        rw [Real.rpow_def_of_pos hn0, ht, mul_div_cancel₀ _ hlog.ne', Real.exp_log hs0]
      have h2 : ((rescaled Y 1 n t ω - γ t : ℝ) : EReal) < 0 :=
        lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) 1) ↦
          ((rescaled Y 1 n t ω - γ t : ℝ) : EReal)) t ht01) hlt
      have h3 : rescaled Y 1 n t ω < γ t := by
        have : rescaled Y 1 n t ω - γ t < 0 := by exact_mod_cast h2
        linarith
      rw [rescaled, hS1, sub_zero, timeIndex, Nat.cast_one, one_mul, hnt, div_lt_iff₀ hlog] at h3
      have h4 : γ t * Real.log n = b / lam * Real.log s + Real.log q := by
        rw [hγ, ht, hx]
        field_simp
      rw [h4] at h3
      have h5 : s ^ (-(b / lam)) * q⁻¹ = Real.exp (-(b / lam * Real.log s + Real.log q)) := by
        rw [Real.rpow_def_of_pos hs0, neg_add, Real.exp_add, Real.exp_neg (Real.log q),
          Real.exp_log hq0]
        ring_nf
      rw [h5]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 := sum_le_of_forall_lt (S := fun k ↦ Real.exp (-walkSum Y k ω))
      (by omega : 1 ≤ n) ((div_lt_one hlam).2 hb) h1
    have h3 : ((n : ℝ) ^ (1 - b / lam) - 1) / (1 - b / lam) * q⁻¹ = u⁻¹ := by
      rw [← ha, hq]
      field_simp
    rw [h3] at h2
    have h4 : kappa Y n ω ≤ u := by
      rw [kappa]
      exact (inv_anti₀ (inv_pos.2 hu) h2).trans_eq (inv_inv u)
    exact absurd hω (not_lt.2 h4)
  · -- the bound for the right-hand side
    have h2 : timeIndex 1 n t = ⌊(n : ℝ) ^ t⌋₊ := by rw [timeIndex, Nat.cast_one, one_mul]
    have hk1 := le_timeIndex (N := 1) (by omega : 1 ≤ n) ht.1
    have hk2 := timeIndex_le (N := 1) (by omega : 1 ≤ n) ht.2
    rw [one_mul] at hk2
    have hk := Finset.mem_Icc.2 ⟨hk1, hk2⟩
    simp only [hS1, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnt0 : 0 < (n : ℝ) ^ t := by positivity
    have hnt1 : 1 ≤ (n : ℝ) ^ t := Real.one_le_rpow hn1.le ht.1
    have hkb : ((timeIndex 1 n t : ℕ) : ℝ) ^ b ≤ (2 : ℝ) ^ |b| * ((n : ℝ) ^ t) ^ b := by
      have h3 : ((timeIndex 1 n t : ℕ) : ℝ) ≤ (n : ℝ) ^ t := by
        rw [h2]
        exact Nat.floor_le hnt0.le
      have h4 : (n : ℝ) ^ t / 2 ≤ ((timeIndex 1 n t : ℕ) : ℝ) := by
        have h5 := Nat.lt_floor_add_one ((n : ℝ) ^ t)
        have h6 : (1 : ℝ) ≤ ((timeIndex 1 n t : ℕ) : ℝ) := by exact_mod_cast hk1
        rw [h2] at h6 ⊢
        linarith
      have h0 : (0 : ℝ) < ((timeIndex 1 n t : ℕ) : ℝ) := by exact_mod_cast hk1
      rcases le_total 0 b with hb0 | hb0
      · refine (Real.rpow_le_rpow h0.le h3 hb0).trans ?_
        exact le_mul_of_one_le_left (by positivity)
          (Real.one_le_rpow one_le_two (abs_nonneg b))
      · refine (Real.rpow_le_rpow_of_nonpos (by positivity) h4 hb0).trans_eq ?_
        rw [Real.div_rpow hnt0.le two_pos.le, abs_of_nonpos hb0, Real.rpow_neg two_pos.le,
          div_eq_mul_inv, mul_comm]
    calc (n : ℝ) ^ (-lam * γ t) * ∫ ω, Real.exp (lam * walkSum Y (timeIndex 1 n t) ω) ∂P
        ≤ (n : ℝ) ^ (-lam * γ t) * (C * ((2 : ℝ) ^ |b| * ((n : ℝ) ^ t) ^ b)) :=
          mul_le_mul_of_nonneg_left ((hE _ hk).trans (mul_le_mul_of_nonneg_left hkb hC0))
            (by positivity)
      _ = (2 : ℝ) ^ |b| * C * (q ^ (-lam)) := by
          rw [← hnx, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le]
          have h7 : (n : ℝ) ^ (-lam * γ t) * (n : ℝ) ^ (t * b) = (n : ℝ) ^ (x * -lam) := by
            rw [← Real.rpow_add hn0]
            congr 1
            rw [hγ]
            field_simp
            ring
          rw [← h7]
          ring
      _ = _ := by
          rw [Real.rpow_neg hq0.le, ← Real.inv_rpow hq0.le, hq, inv_div]

/-- Proposition 4.4 in the case `Y_1 = 0`. -/
theorem lintegral_kappa_le_of_zero (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hY1 : ∀ ω, Y 1 ω = 0) {n : ℕ} (hn : 2 ≤ n) {lam b C : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hb : b < lam)
    (hC : ∀ k ∈ Icc 1 n, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * walkSum Y k ω)) ∂P ≤
      ENNReal.ofReal (C * (k : ℝ) ^ b)) :
    ∫⁻ ω, ENNReal.ofReal (kappa Y n ω) ∂P ≤ ENNReal.ofReal ((2 : ℝ) ^ |b| / (1 - lam) *
      ((1 - b / lam) / (1 - (2 : ℝ) ^ (-(1 - b / lam)))) ^ lam * C * (n : ℝ) ^ (b - lam)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set a := 1 - b / lam with ha
  have ha0 : 0 < a := by
    rw [ha, sub_pos, div_lt_one hlam]
    exact hb
  have hna : 0 < (n : ℝ) ^ a - 1 := by
    rw [sub_pos]
    exact Real.one_lt_rpow hn1 ha0
  have hS1 : ∀ ω, walkSum Y 1 ω = 0 := fun ω ↦ by simp [walkSum, hY1 ω]
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
    simp only [hS1, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, measure_univ,
      Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact zero_le_one.trans (ENNReal.one_le_ofReal.1 h1)
  have hκ0 : ∀ ω, 0 ≤ kappa Y n ω := fun ω ↦
    inv_nonneg.2 (Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le)
  have hκ1 : ∀ ω, kappa Y n ω ≤ 1 := fun ω ↦ by
    refine inv_le_one_of_one_le₀ ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ Real.exp (-walkSum Y k ω))
      (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 (n - 1)))
    rw [hS1, neg_zero, Real.exp_zero]
  have hκm : Measurable (kappa Y n) := by
    refine Measurable.inv (Finset.measurable_fun_sum _ fun k _ ↦ Measurable.exp ?_)
    exact (Finset.measurable_fun_sum _ fun j _ ↦ hY j).neg
  set B := (2 : ℝ) ^ |b| * C * (a / ((n : ℝ) ^ a - 1)) ^ lam with hB
  have hB0 : 0 ≤ B := by positivity
  -- the tail bound, integrated over `u ∈ (0, 1]`
  have h1 : ∫⁻ ω, ENNReal.ofReal (kappa Y n ω) ∂P ≤ ENNReal.ofReal (B / (1 - lam)) := by
    rw [lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall hκ0) hκm.aemeasurable]
    have h2 : ∀ u ∈ Set.Ioi (0 : ℝ), P {ω | u < kappa Y n ω} ≤
        (Set.Ioc (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (B * u ^ (-lam))) u := by
      intro u hu
      rw [Set.mem_Ioi] at hu
      by_cases hu1 : u ≤ 1
      · rw [Set.indicator_of_mem (show u ∈ Set.Ioc (0 : ℝ) 1 from ⟨hu, hu1⟩)]
        refine (measure_kappa_gt_le hY hind hY1 hn hlam hb hC hu).trans_eq ?_
        congr 1
        rw [← ha, hB, mul_comm u, ← div_div, Real.div_rpow (by positivity) hu.le,
          Real.rpow_neg hu.le]
        ring
      · rw [Set.indicator_of_notMem fun h ↦ hu1 h.2]
        refine le_of_eq (measure_mono_null (fun ω (hω : u < kappa Y n ω) ↦ ?_) measure_empty)
        exact absurd (hω.trans_le (hκ1 ω)).le hu1
    refine (setLIntegral_mono' measurableSet_Ioi h2).trans ?_
    rw [setLIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self,
      ← ofReal_integral_eq_lintegral_ofReal]
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith))]
      rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, neg_add_eq_sub, mul_one_div]
    · refine Integrable.const_mul ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu ↦ ?_)
      exact mul_nonneg hB0 (Real.rpow_nonneg hu.1.le _)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the bound `n^a - 1 ≥ (1 - 2^(-a)) n^a`
  have h2a : 0 < 1 - (2 : ℝ) ^ (-a) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h3 : (1 - (2 : ℝ) ^ (-a)) * (n : ℝ) ^ a ≤ (n : ℝ) ^ a - 1 := by
    have h4 : 1 ≤ (2 : ℝ) ^ (-a) * (n : ℝ) ^ a := by
      rw [Real.rpow_neg two_pos.le, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact Real.rpow_le_rpow two_pos.le (by exact_mod_cast hn) ha0.le
    linarith
  have h4 : (a / ((n : ℝ) ^ a - 1)) ^ lam ≤
      (a / (1 - (2 : ℝ) ^ (-a))) ^ lam * (n : ℝ) ^ (b - lam) := by
    have h5 : a / ((n : ℝ) ^ a - 1) ≤ a / (1 - (2 : ℝ) ^ (-a)) * (n : ℝ) ^ (-a) := by
      rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left ha0.le (by positivity) h3
    refine (Real.rpow_le_rpow (by positivity) h5 hlam.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]
    congr 2
    rw [ha]
    field_simp
    ring
  calc B / (1 - lam) ≤ (2 : ℝ) ^ |b| * C * ((a / (1 - (2 : ℝ) ^ (-a))) ^ lam *
        (n : ℝ) ^ (b - lam)) / (1 - lam) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- **Proposition 4.4.** Let `λ ∈ (0, 1)`, `b < λ` and assume that
`E[e^{λ (S_k - Y_1)}] ≤ C k^b` for `1 ≤ k ≤ n`. Then
`E[κ_n] ≤ C_{λ,b} C E[e^{Y_1}] n^(b - λ)` for a constant `C_{λ,b}` that depends only on `λ` and
`b`. -/
theorem lintegral_kappa_le {lam b : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hb : b < lam) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Y : ℕ → Ω → ℝ}, (∀ j, Measurable (Y j)) → iIndepFun Y P → ∀ {n : ℕ}, 2 ≤ n → ∀ {C : ℝ},
      (∀ k ∈ Icc 1 n, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (walkSum Y k ω - Y 1 ω))) ∂P ≤
        ENNReal.ofReal (C * (k : ℝ) ^ b)) →
      ∫⁻ ω, ENNReal.ofReal (kappa Y n ω) ∂P ≤ ENNReal.ofReal (C' * C) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (Y 1 ω)) ∂P) * ENNReal.ofReal ((n : ℝ) ^ (b - lam)) := by
  have ha0 : 0 < 1 - b / lam := by
    rw [sub_pos, div_lt_one hlam]
    exact hb
  have h2a : 0 < 1 - (2 : ℝ) ^ (-(1 - b / lam)) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1l : 0 < 1 - lam := by linarith
  refine ⟨(2 : ℝ) ^ |b| / (1 - lam) *
    ((1 - b / lam) / (1 - (2 : ℝ) ^ (-(1 - b / lam)))) ^ lam, by positivity, ?_⟩
  intro Ω _ P _ Y hY hind n hn C hC
  -- replace `Y_1` by zero
  set Y' : ℕ → Ω → ℝ := fun j ω ↦ if j = 1 then 0 else Y j ω with hY'
  have hY'm : ∀ j, Measurable (Y' j) := fun j ↦ by
    simp only [hY']
    split_ifs
    exacts [measurable_const, hY j]
  have hind' : iIndepFun Y' P := by
    have h := hind.comp (fun j y ↦ if j = 1 then (0 : ℝ) else y) fun j ↦ by
      split_ifs <;> fun_prop
    exact h
  have hS : ∀ k, 1 ≤ k → ∀ ω, walkSum Y' k ω = walkSum Y k ω - Y 1 ω := by
    intro k hk ω
    have h1 : (1 : ℕ) ∈ Icc 1 k := Finset.mem_Icc.2 ⟨le_rfl, hk⟩
    rw [walkSum, walkSum, ← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1]
    have h2 : ∑ j ∈ (Icc 1 k).erase 1, Y' j ω = ∑ j ∈ (Icc 1 k).erase 1, Y j ω :=
      Finset.sum_congr rfl fun j hj ↦ if_neg (Finset.ne_of_mem_erase hj)
    rw [h2, show Y' 1 ω = 0 from if_pos rfl]
    ring
  have hbound := lintegral_kappa_le_of_zero hY'm hind' (fun ω ↦ if_pos rfl) hn hlam hlam1 hb
    (C := C) fun k hk ↦ by
      simp only [hS k (Finset.mem_Icc.1 hk).1]
      exact hC k hk
  -- `κ_n = e^{Y_1} κ'_n`
  have hκ : ∀ ω, ENNReal.ofReal (kappa Y n ω) =
      ENNReal.ofReal (Real.exp (Y 1 ω)) * ENNReal.ofReal (kappa Y' n ω) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [kappa, kappa]
    have h1 : ∀ k ∈ Icc 1 (n - 1), Real.exp (-walkSum Y k ω) =
        Real.exp (-Y 1 ω) * Real.exp (-walkSum Y' k ω) := fun k hk ↦ by
      rw [← Real.exp_add, hS k (Finset.mem_Icc.1 hk).1]
      ring_nf
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_inv, ← Real.exp_neg, neg_neg]
  have hκ'm : Measurable (kappa Y' n) := by
    refine Measurable.inv (Finset.measurable_fun_sum _ fun k _ ↦ Measurable.exp ?_)
    exact (Finset.measurable_fun_sum _ fun j _ ↦ hY'm j).neg
  have hindep : IndepFun (fun ω ↦ ENNReal.ofReal (Real.exp (Y 1 ω)))
      (fun ω ↦ ENNReal.ofReal (kappa Y' n ω)) P := by
    have h1 := hind.indepFun_finset {1} (Icc 2 n)
      (by rw [Finset.disjoint_left]; intro j hj; simp at hj ⊢; omega) hY
    set φ : (({1} : Finset ℕ) → ℝ) → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (Real.exp (y ⟨1, Finset.mem_singleton_self 1⟩)) with hφ
    set ψ : (Icc 2 n → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (∑ k ∈ Icc 1 (n - 1),
      Real.exp (-∑ j ∈ Icc 1 k, if h : j ∈ Icc 2 n then y ⟨j, h⟩ else 0))⁻¹ with hψ
    have hφm : Measurable φ := by
      rw [hφ]
      fun_prop
    have hψm : Measurable ψ := by
      refine ENNReal.measurable_ofReal.comp (Measurable.inv
        (Finset.measurable_fun_sum _ fun k _ ↦ Measurable.exp (Measurable.neg ?_)))
      refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
      split_ifs with hj
      · exact measurable_pi_apply _
      · exact measurable_const
    have h2 := h1.comp hφm hψm
    have h3 : (fun ω ↦ ENNReal.ofReal (kappa Y' n ω)) = ψ ∘ fun ω (j : Icc 2 n) ↦ Y j ω := by
      funext ω
      have h4 : ∀ k ∈ Icc 1 (n - 1), ∑ j ∈ Icc 1 k, Y' j ω =
          ∑ j ∈ Icc 1 k, if h : j ∈ Icc 2 n then Y j ω else 0 := by
        intro k hk
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj hk
        by_cases hj1 : j = 1
        · rw [show Y' j ω = 0 from if_pos hj1, dif_neg]
          rw [Finset.mem_Icc]
          omega
        · rw [show Y' j ω = Y j ω from if_neg hj1, dif_pos]
          rw [Finset.mem_Icc]
          omega
      simp only [Function.comp_apply, hψ, kappa, walkSum]
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [h4 k hk]]
    rw [h3]
    exact h2
  simp only [hκ]
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (by have := hY 1; fun_prop) hκ'm.ennreal_ofReal hindep
  simp only [Pi.mul_apply] at hmul
  rw [hmul]
  refine (mul_le_mul_right hbound _).trans_eq ?_
  rw [ENNReal.ofReal_mul']
  · ring
  · positivity

end RWRETrees
