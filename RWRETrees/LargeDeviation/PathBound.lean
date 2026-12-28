module

public import RWRETrees.LargeDeviation.RateFunction

/-! # The lower bound for paths of partial sums

This file contains Theorem 4.3, the functional lower bound for the process `W_{N,n}`.

* `sum_inv_le_log`, `log_le_sum_inv`: bounds for `∑_{j = N + 1}^k 1 / j`.
* `mul_le_integral_of_convexOn`: Jensen's inequality for the derivative of an absolutely continuous
  function.
* `BoundedPsi.exists_path_bound`: the bound for `N ≥ J`, by Proposition 4.2.
* `BoundedPsi.path_laplace`: Theorem 4.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

universe u

/-! ### Preliminaries -/

theorem sum_inv_le_log {N k : ℕ} (hN : 1 ≤ N) (hk : N ≤ k) :
    ∑ j ∈ Ioc N k, (1 / j : ℝ) ≤ Real.log k - Real.log N := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hN.trans hk
    have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [Finset.sum_Ioc_succ_top hk]
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1 hk0)
    rw [inv_div, Real.log_div hk1.ne' hk0.ne'] at h1
    have h2 : 1 - (k : ℝ) / (k + 1 : ℕ) = 1 / (k + 1 : ℕ) := by
      push_cast
      field_simp
      ring
    linarith

theorem log_le_sum_inv {N k : ℕ} (hk : N ≤ k) :
    Real.log (k + 1) - Real.log (N + 1) ≤ ∑ j ∈ Ioc N k, (1 / j : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hk2 : (0 : ℝ) < k + 1 + 1 := by positivity
    rw [Finset.sum_Ioc_succ_top hk]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
    rw [Real.log_div hk2.ne' hk1.ne'] at h1
    have h2 : ((k : ℝ) + 1 + 1) / (k + 1) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    push_cast at h2 ⊢
    linarith

/-- Jensen's inequality for the derivative of an absolutely continuous function. -/
theorem mul_le_integral_of_convexOn {F γ : ℝ → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (hFc : Continuous F) (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    (hint : IntervalIntegrable (fun t ↦ F (deriv γ t)) volume 0 1) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) :
    (b - a) * F ((γ b - γ a) / (b - a)) ≤ ∫ t in a..b, F (deriv γ t) := by
  have hsub : Set.uIcc a b ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha hb
  have h1 := (hγ.mono hsub).integral_deriv_eq_sub
  have h2 := hγ.intervalIntegrable_deriv.mono_set hsub
  have h3 := hint.mono_set hsub
  have hvol : volume (Set.Ioc a b) = ENNReal.ofReal (b - a) := Real.volume_Ioc
  have hba : 0 < b - a := sub_pos.2 hab
  have h4 := hF.map_set_average_le (μ := volume) (t := Set.Ioc a b) (f := deriv γ)
    hFc.continuousOn isClosed_univ (by rw [hvol, Ne, ENNReal.ofReal_eq_zero, not_le]; exact hba)
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) (Eventually.of_forall fun _ ↦ trivial)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 h2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 h3)
  have hreal : volume.real (Set.Ioc a b) = b - a := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hba.le]
  rw [setAverage_eq, setAverage_eq, hreal, smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le, h1,
    ← div_eq_inv_mul, ← div_eq_inv_mul, le_div_iff₀ hba] at h4
  linarith

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ}

namespace BoundedPsi

/-- The function `v ↦ I(v) + η (1 + |v|)`. -/
noncomputable def penalised (P : Measure Ω) (Y : ℕ → Ω → ℝ) (η v : ℝ) : ℝ :=
  rate P Y v + η * (1 + |v|)

variable (h : BoundedPsi P Y)

include h

theorem convexOn_penalised {η : ℝ} (hη : 0 ≤ η) : ConvexOn ℝ Set.univ (penalised P Y η) := by
  have h1 : ConvexOn ℝ Set.univ fun v : ℝ ↦ η * (1 + |v|) := by
    have h2 : ConvexOn ℝ Set.univ fun v : ℝ ↦ ‖v‖ := convexOn_univ_norm
    have h3 := ((convexOn_const (1 : ℝ) convex_univ).add h2).smul hη
    simpa only [Pi.add_apply, Real.norm_eq_abs, smul_eq_mul] using h3
  exact h.convexOn_rate.add h1

theorem continuous_penalised (η : ℝ) : Continuous (penalised P Y η) :=
  h.continuous_rate.add (continuous_const.mul (continuous_const.add continuous_abs))

theorem penalised_nonneg {η : ℝ} (hη : 0 ≤ η) (v : ℝ) : 0 ≤ penalised P Y η v :=
  add_nonneg (h.rate_nonneg v) (mul_nonneg hη (by positivity))

variable {γ : ℝ → ℝ} (hγ : AbsolutelyContinuousOnInterval γ 0 1)

include hγ

theorem intervalIntegrable_rate_deriv :
    IntervalIntegrable (fun t ↦ rate P Y (deriv γ t)) volume 0 1 := by
  obtain ⟨C, hC0, hC⟩ := h.exists_rate_le
  have h1 := hγ.intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1 ⊢
  refine Integrable.mono' ((integrable_const C).add h1.abs)
    (h.continuous_rate.comp_aestronglyMeasurable h1.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (h.rate_nonneg _)]
  exact hC _

theorem intervalIntegrable_penalised (η : ℝ) :
    IntervalIntegrable (fun t ↦ penalised P Y η (deriv γ t)) volume 0 1 :=
  (h.intervalIntegrable_rate_deriv hγ).add
    ((intervalIntegrable_const.add (hγ.intervalIntegrable_deriv.abs)).const_mul η)

theorem integral_penalised (η : ℝ) : ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t) =
    (∫ t in (0 : ℝ)..1, rate P Y (deriv γ t)) + η * (1 + ∫ t in (0 : ℝ)..1, |deriv γ t|) := by
  have h1 := hγ.intervalIntegrable_deriv.abs
  have h2 : ∀ t, penalised P Y η (deriv γ t) =
      rate P Y (deriv γ t) + η * (1 + |deriv γ t|) := fun _ ↦ rfl
  simp only [h2]
  rw [intervalIntegral.integral_add (h.intervalIntegrable_rate_deriv hγ)
    ((intervalIntegrable_const.add h1).const_mul η), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const h1]
  simp

variable (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) (hγ0 : γ 0 = 0)

include hY hind hγ0

/-- The main step in the proof of Theorem 4.3, for `N ≥ J`. The numbers `m_j` are the means of the
`Y_j` under the tilted measure. -/
theorem exists_path_bound {η : ℝ} (hη : 0 < η) : ∃ J : ℕ, 1 ≤ J ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, 2 ≤ n ∧
    ∀ N ≥ J, ∃ (m : ℕ → ℝ) (b : ℝ), b ≤ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ t + b - η ≤ (∑ j ∈ Ioc N (timeIndex N n t), m j) / Real.log n) ∧
      ENNReal.ofReal ((n : ℝ) ^ (-η - b - ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t))) ≤
        P {ω | ∀ k, N ≤ k → k ≤ N * n → |∑ j ∈ Ioc N k, (Y j ω - m j)| < η * Real.log n} := by
  obtain ⟨δ, B, hδ0, hδ1, hB0, htilt⟩ := h.exists_tilt hη
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 htilt
  refine ⟨max J₀ 1, le_max_right _ _, ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_le_measure_partial_sums.{u} (2 * B) hη hη
  -- uniform continuity of `γ`
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s - t| ≤ τ →
      |γ s - γ t| ≤ η := by
    have h1 := hγ.uniformContinuousOn
    rw [Set.uIcc_of_le zero_le_one, Metric.uniformContinuousOn_iff_le] at h1
    obtain ⟨τ, hτ0, hτ⟩ := h1 η hη
    exact ⟨τ, hτ0, fun s hs t ht hst ↦ hτ s hs t ht hst⟩
  have hlim : ∀ᶠ n : ℕ in atTop, 1 / τ ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / τ)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 hlim
  refine ⟨max n₀ n₂, fun n hn ↦ ?_⟩
  obtain ⟨hn2, key⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hnτ := hn₂ n ((le_max_right _ _).trans hn)
  refine ⟨hn2, fun N hN ↦ ?_⟩
  have hNJ : J₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set L := Real.log n with hL
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  have hNn : N ≤ N * n := Nat.le_mul_of_pos_right N (by omega)
  have hlogNn : Real.log ((N * n : ℕ) : ℝ) = Real.log N + L := by
    push_cast
    rw [Real.log_mul hN0.ne' hn0.ne']
  -- the times `s_k`
  set s : ℕ → ℝ := fun k ↦ (∑ j ∈ Ioc N k, (1 / j : ℝ)) / L with hs
  have hsN : s N = 0 := by simp [hs]
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity) hL0.le
  have hs1 : ∀ k, N ≤ k → k ≤ N * n → s k ≤ 1 := fun k hk hk' ↦ by
    rw [hs, div_le_one hL0]
    refine (sum_inv_le_log hN1 hk).trans ?_
    have h1 : Real.log k ≤ Real.log ((N * n : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hN1.trans hk) (by exact_mod_cast hk')
    linarith
  have hssucc : ∀ k, N ≤ k → s (k + 1) - s k = 1 / ((k + 1 : ℕ) * L) := fun k hk ↦ by
    simp only [hs]
    rw [Finset.sum_Ioc_succ_top hk, add_div, add_sub_cancel_left, div_div]
  -- the averages `v_j` of `γ'`
  set v : ℕ → ℝ := fun j ↦ j * L * (γ (s j) - γ (s (j - 1))) with hv
  have hchoice : ∀ j, ∃ lam : ℝ, J₀ ≤ j → lam ∈ Set.Icc δ (1 - δ) ∧
      lam * deriv (psi P Y j) lam - psi P Y j lam - min (deriv (psi P Y j) lam - v j) 0 ≤
        penalised P Y η (v j) := fun j ↦ by
    by_cases hj : J₀ ≤ j
    · obtain ⟨lam, h1, h2⟩ := (hJ₀ j hj).2 (v j)
      exact ⟨lam, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
  choose lam hlam using hchoice
  have hjJ : ∀ j ∈ Ioc N (N * n), J₀ ≤ j := fun j hj ↦ by
    rw [Finset.mem_Ioc] at hj
    omega
  have hj0 : ∀ j ∈ Ioc N (N * n), (0 : ℝ) < j := fun j hj ↦ by
    rw [Finset.mem_Ioc] at hj
    exact_mod_cast (by omega : 0 < j)
  set b := (∑ j ∈ Ioc N (N * n), min (deriv (psi P Y j) (lam j) - v j) 0 / j) / L with hb
  have hminle : ∀ j ∈ Ioc N (N * n), min (deriv (psi P Y j) (lam j) - v j) 0 / j ≤ 0 :=
    fun j hj ↦ div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hj0 j hj).le
  -- the inequality (30), by Jensen's inequality
  set F := penalised P Y η with hF
  have hFint := h.intervalIntegrable_penalised hγ η
  have hF0 : ∀ v, 0 ≤ F v := h.penalised_nonneg hη.le
  have hJensen : ∀ k, N ≤ k → k ≤ N * n →
      ∑ j ∈ Ioc N k, F (v j) / j ≤ L * ∫ t in (0 : ℝ)..s k, F (deriv γ t) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; simp [hsN]
    | succ k hk ih =>
      intro hk'
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff := hssucc k hk
      have hlt : s k < s (k + 1) := by
        rw [← sub_pos, hdiff]
        positivity
      have hsk1 := hs1 (k + 1) (by omega) hk'
      have h1 := mul_le_integral_of_convexOn (h.convexOn_penalised hη.le)
        (h.continuous_penalised η) hγ hFint (hs0 k) hlt hsk1
      have h2 : (γ (s (k + 1)) - γ (s k)) / (s (k + 1) - s k) = v (k + 1) := by
        rw [hdiff, hv]
        simp only [Nat.add_sub_cancel]
        field_simp
      rw [h2, hdiff] at h1
      have h3 : IntervalIntegrable (fun t ↦ F (deriv γ t)) volume 0 (s k) :=
        hFint.mono_set (by
          rw [Set.uIcc_of_le (hs0 k), Set.uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc le_rfl (hlt.le.trans hsk1))
      have h4 : IntervalIntegrable (fun t ↦ F (deriv γ t)) volume (s k) (s (k + 1)) :=
        hFint.mono_set (by
          rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc (hs0 k) hsk1)
      rw [Finset.sum_Ioc_succ_top hk, ← intervalIntegral.integral_add_adjacent_intervals h3 h4,
        mul_add]
      refine add_le_add (ih (by omega)) ?_
      calc F (v (k + 1)) / ((k + 1 : ℕ) : ℝ)
          = L * (1 / (((k + 1 : ℕ) : ℝ) * L) * F (v (k + 1))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hL0.le
  have hJensen' : ∑ j ∈ Ioc N (N * n), F (v j) / j ≤ L * ∫ t in (0 : ℝ)..1, F (deriv γ t) := by
    refine (hJensen _ hNn le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hL0.le)
    exact intervalIntegral.integral_mono_interval le_rfl (hs0 _) (hs1 _ hNn le_rfl)
      (Eventually.of_forall fun t ↦ hF0 _) hFint
  refine ⟨fun j ↦ deriv (psi P Y j) (lam j) / j, b,
    div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos hminle) hL0.le, fun t ht ↦ ?_, ?_⟩
  · -- the lower bound for the mean path
    set k := timeIndex N n t with hk
    have hk1 : N ≤ k := le_timeIndex hn1 ht.1
    have hk2 : k ≤ N * n := timeIndex_le hn1 ht.2
    have hksub : Ioc N k ⊆ Ioc N (N * n) := Finset.Ioc_subset_Ioc_right hk2
    -- `|t - s_k| ≤ 1 / log n`
    have hst : |s k - t| ≤ τ := by
      have hnt : (0 : ℝ) < (n : ℝ) ^ t := by positivity
      have hlogt : Real.log ((N : ℝ) * (n : ℝ) ^ t) = Real.log N + t * L := by
        rw [Real.log_mul hN0.ne' hnt.ne', Real.log_rpow hn0]
      have hkt1 : (k : ℝ) ≤ N * (n : ℝ) ^ t := Nat.floor_le (by positivity)
      have hkt2 : N * (n : ℝ) ^ t < k + 1 := Nat.lt_floor_add_one _
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hN1.trans hk1
      have h1 : s k * L ≤ t * L := by
        rw [hs, div_mul_cancel₀ _ hL0.ne']
        have h2 := sum_inv_le_log hN1 hk1
        have h3 := Real.log_le_log hk0 hkt1
        linarith
      have h2 : t * L - 1 ≤ s k * L := by
        rw [hs, div_mul_cancel₀ _ hL0.ne']
        have h3 := log_le_sum_inv hk1
        have h4 := Real.log_le_log (by positivity) hkt2.le
        have h5 : Real.log ((N : ℝ) + 1) - Real.log N ≤ 1 := by
          rw [← Real.log_div (by positivity) hN0.ne']
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
          rw [add_div, div_self hN0.ne', add_sub_cancel_left, div_le_one hN0]
          exact_mod_cast hN1
        linarith
      have h3 : 1 ≤ τ * L := by
        rw [div_le_iff₀ hτ0] at hnτ
        linarith
      rw [abs_le]
      constructor
      · by_contra! hlt
        have := mul_lt_mul_of_pos_right hlt hL0
        linarith
      · have : s k ≤ t := le_of_mul_le_mul_right h1 hL0
        linarith
    have hγk := (abs_le.1 (hτ (s k) ⟨hs0 k, hs1 k hk1 hk2⟩ t ht hst)).1
    -- the telescoping sum of the `v_j / j`
    have htel : ∀ k, N ≤ k → k ≤ N * n → ∑ j ∈ Ioc N k, v j / j = L * γ (s k) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; simp [hsN, hγ0]
      | succ k hk ih =>
        intro hk'
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Finset.sum_Ioc_succ_top hk, ih (by omega), hv]
        simp only [Nat.add_sub_cancel]
        field_simp
        ring
    rw [le_div_iff₀ hL0]
    have h1 : ∑ j ∈ Ioc N k, deriv (psi P Y j) (lam j) / j =
        ∑ j ∈ Ioc N k, (deriv (psi P Y j) (lam j) - v j) / j + L * γ (s k) := by
      rw [← htel k hk1 hk2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : b * L ≤ ∑ j ∈ Ioc N k, (deriv (psi P Y j) (lam j) - v j) / j := by
      rw [hb, div_mul_cancel₀ _ hL0.ne']
      rw [← Finset.sum_sdiff hksub]
      refine (add_le_of_nonpos_left (Finset.sum_nonpos fun j hj ↦
        hminle j (Finset.mem_sdiff.1 hj).1)).trans ?_
      exact Finset.sum_le_sum fun j hj ↦
        div_le_div_of_nonneg_right (min_le_left _ _) (hj0 j (hksub hj)).le
    have h3 := mul_le_mul_of_nonneg_left hγk hL0.le
    rw [h1]
    linarith
  · -- the lower bound for the probability, by Proposition 4.2
    have h1 : ∑ j ∈ Ioc N (N * n), (1 + lam j ^ 2) * deriv (deriv (psi P Y j)) (lam j) / j ≤
        2 * B * L := by
      calc _ ≤ ∑ j ∈ Ioc N (N * n), 2 * B * (1 / j : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have h2 := (hlam j (hjJ j hj)).1
            have h3 := ((hJ₀ j (hjJ j hj)).1 _ h2).2
            rw [← mul_one_div]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h4 : lam j ^ 2 ≤ 1 := by
              have := h2.1
              have := h2.2
              nlinarith
            calc _ ≤ (1 + lam j ^ 2) * B := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ ≤ 2 * B := mul_le_mul_of_nonneg_right (by linarith) hB0
        _ = 2 * B * ∑ j ∈ Ioc N (N * n), (1 / j : ℝ) := by rw [Finset.mul_sum]
        _ ≤ 2 * B * L := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := sum_inv_le_log hN1 hNn
            linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (key N hN1 hY hind lam (fun j hj ↦ ((hJ₀ j (hjJ j hj)).1 _ (hlam j (hjJ j hj)).1).1) h1)
    have h2 : ∑ j ∈ Ioc N (N * n), (lam j * deriv (psi P Y j) (lam j) - psi P Y j (lam j)) / j ≤
        L * (∫ t in (0 : ℝ)..1, F (deriv γ t)) + b * L := by
      calc _ ≤ ∑ j ∈ Ioc N (N * n),
            (F (v j) / j + min (deriv (psi P Y j) (lam j) - v j) 0 / j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [← add_div]
            refine div_le_div_of_nonneg_right ?_ (hj0 j hj).le
            have := (hlam j (hjJ j hj)).2
            linarith
        _ = ∑ j ∈ Ioc N (N * n), F (v j) / j + b * L := by
            rw [Finset.sum_add_distrib, hb, div_mul_cancel₀ _ hL0.ne']
        _ ≤ _ := by linarith
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← hL]
    nlinarith

omit h hγ hY hind hγ0 [IsProbabilityMeasure P] in
theorem measurableSet_partial_sums (m : ℕ → ℝ) (N K : ℕ) (c : ℝ) :
    MeasurableSet {y : ℕ → ℝ | ∀ k, N ≤ k → k ≤ K → |∑ j ∈ Ioc N k, (y j - m j)| < c} := by
  have : {y : ℕ → ℝ | ∀ k, N ≤ k → k ≤ K → |∑ j ∈ Ioc N k, (y j - m j)| < c} =
      ⋂ k ∈ Finset.Icc N K, {y : ℕ → ℝ | |∑ j ∈ Ioc N k, (y j - m j)| < c} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, and_imp]
  rw [this]
  refine Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_lt (Measurable.abs ?_)
    measurable_const
  exact Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).sub_const _

omit h hγ hY hind hγ0 [IsProbabilityMeasure P] in
/-- A uniform random variable on `(0, 1)` is in `(0, c]` with probability at least `c`. -/
theorem le_measure_uniform {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Set.Ioo 0 1)) {c : ℝ} (hc1 : c ≤ 1) :
    ENNReal.ofReal c ≤ P (U ⁻¹' Set.Ioc 0 c) := by
  rw [← Measure.map_apply hU measurableSet_Ioc, hUlaw, Measure.restrict_apply measurableSet_Ioc]
  have h1 : Set.Ioo 0 c ⊆ Set.Ioc 0 c ∩ Set.Ioo 0 1 := fun u hu ↦
    ⟨⟨hu.1, hu.2.le⟩, hu.1, hu.2.trans_le hc1⟩
  refine le_trans (le_of_eq ?_) (measure_mono h1)
  rw [Real.volume_Ioo, sub_zero]

/-- **Theorem 4.3.** Assume that `limsup_j |ψ_j(x)| < ∞` for each `x ∈ (0, 1)`. Let `U` be uniformly
distributed on `(0, 1)` and independent of `(Y_j)`. Then for each absolutely continuous function `γ`
on `[0, 1]` with `γ(0) = 0` and each `ε > 0`, for all sufficiently large `n` and each `N ≥ 1`,
`P(W_{N,n}(t) ≥ γ(t) + log U / log n for all t ∈ [0, 1]) ≥ n^(-∫_0^1 I(γ'(t)) dt - ε)`. -/
theorem path_laplace {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Set.Ioo 0 1))
    (hUY : IndepFun U (fun ω j ↦ Y j ω) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N ≥ 1,
      ENNReal.ofReal ((n : ℝ) ^ (-(∫ t in (0 : ℝ)..1, rate P Y (deriv γ t)) - ε)) ≤
        P {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          γ t + Real.log (U ω) / Real.log n ≤ rescaled Y N n t ω} := by
  have hYm : Measurable fun ω (j : ℕ) ↦ Y j ω := measurable_pi_iff.2 hY
  -- choose `η` with `η (7 + ∫ |γ'|) ≤ ε`
  set A := ∫ t in (0 : ℝ)..1, |deriv γ t| with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ abs_nonneg _
  set η := ε / (7 + A) with hη
  have hη0 : 0 < η := by positivity
  have hηε : η * (7 + A) = ε := by
    rw [hη]
    field_simp
  obtain ⟨J, hJ1, n₁, hn₁⟩ := h.exists_path_bound hγ hY hind hγ0 hη0
  set I := ∫ t in (0 : ℝ)..1, rate P Y (deriv γ t) with hI
  have hFI : ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t) = I + η * (1 + A) :=
    h.integral_penalised hγ η
  -- uniform continuity of `γ`
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s - t| ≤ τ →
      |γ s - γ t| ≤ η := by
    have h1 := hγ.uniformContinuousOn
    rw [Set.uIcc_of_le zero_le_one, Metric.uniformContinuousOn_iff_le] at h1
    obtain ⟨τ, hτ0, hτ⟩ := h1 η hη0
    exact ⟨τ, hτ0, fun s hs t ht hst ↦ hτ s hs t ht hst⟩
  -- choose `K` with `P(∑_{j ≤ J} |Y_j| ≤ K) ≥ 1 / 2`
  set Z : Ω → ℝ := fun ω ↦ ∑ j ∈ Icc 1 J, |Y j ω| with hZ
  have hZm : Measurable Z := Finset.measurable_fun_sum _ fun j _ ↦ (hY j).abs
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℕ, 0 < K ∧ ENNReal.ofReal (1 / 2) ≤ P {ω | Z ω ≤ K} := by
    have h1 : Tendsto (fun K : ℕ ↦ P {ω | Z ω ≤ K}) atTop (𝓝 (P (⋃ K : ℕ, {ω | Z ω ≤ K}))) :=
      tendsto_measure_iUnion_atTop fun K K' hKK' ω (hω : Z ω ≤ K) ↦
        hω.trans (by exact_mod_cast hKK')
    have h2 : (⋃ K : ℕ, {ω | Z ω ≤ K}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (Z ω)
    rw [h2, measure_univ] at h1
    have h3 : ENNReal.ofReal (1 / 2) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      norm_num
    obtain ⟨K, hK1, hK2⟩ := ((h1.eventually_const_lt h3).and (eventually_gt_atTop 0)).exists
    exact ⟨K, hK2, hK1.le⟩
  have hlogtop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop n₁, hlogtop.eventually_ge_atTop (Real.log J / τ),
    hlogtop.eventually_ge_atTop (K / η), hlogtop.eventually_ge_atTop (Real.log 2 / η)]
    with n hn hnJ hnK hn2' N hN
  simp only [Function.comp_apply] at hnJ hnK hn2'
  obtain ⟨hn2, hpath⟩ := hn₁ n hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L := Real.log n with hL
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  -- if `0 < U ≤ n^q` then `log U / log n ≤ q`
  have hlogU : ∀ {q : ℝ} {ω : Ω}, U ω ∈ Set.Ioc 0 ((n : ℝ) ^ q) → Real.log (U ω) / L ≤ q := by
    intro q ω hω
    rw [div_le_iff₀ hL0, ← Real.log_rpow hn0]
    exact Real.log_le_log hω.1 hω.2
  -- the partial sums on the event of Proposition 4.2
  have hW : ∀ {N' : ℕ} {m : ℕ → ℝ} {ω : Ω}, (∀ k, N' ≤ k → k ≤ N' * n →
      |∑ j ∈ Ioc N' k, (Y j ω - m j)| < η * L) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ j ∈ Ioc N' (timeIndex N' n t), m j) / L - η < rescaled Y N' n t ω := by
    intro N' m ω hω t ht
    have h1 := le_timeIndex (N := N') hn1 ht.1
    have h2 := (abs_lt.1 (hω _ h1 (timeIndex_le hn1 ht.2))).1
    rw [Finset.sum_sub_distrib] at h2
    rw [rescaled, walkSum_sub Y h1, ← sub_pos]
    have h3 : (∑ j ∈ Ioc N' (timeIndex N' n t), Y j ω) / L -
        ((∑ j ∈ Ioc N' (timeIndex N' n t), m j) / L - η) =
        (∑ j ∈ Ioc N' (timeIndex N' n t), Y j ω - ∑ j ∈ Ioc N' (timeIndex N' n t), m j +
          η * L) / L := by
      field_simp
      ring
    rw [h3]
    exact div_pos (by linarith) hL0
  rcases le_or_gt J N with hJN | hNJ
  · -- the case `N ≥ J`
    obtain ⟨m, b, hb0, hmean, hprob⟩ := hpath N hJN
    set G := {ω | ∀ k, N ≤ k → k ≤ N * n → |∑ j ∈ Ioc N k, (Y j ω - m j)| < η * L} with hG
    have hGpre : G = (fun ω j ↦ Y j ω) ⁻¹' {y : ℕ → ℝ | ∀ k, N ≤ k → k ≤ N * n →
      |∑ j ∈ Ioc N k, (y j - m j)| < η * L} := rfl
    have hc1 : (n : ℝ) ^ (b - 2 * η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
    have hindep : P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 2 * η)) ∩ G) =
        P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 2 * η))) * P G := by
      rw [hGpre]
      exact hUY.measure_inter_preimage_eq_mul _ _ measurableSet_Ioc
        (measurableSet_partial_sums m N (N * n) _)
    calc ENNReal.ofReal ((n : ℝ) ^ (-I - ε))
        ≤ ENNReal.ofReal ((n : ℝ) ^ (b - 2 * η)) * ENNReal.ofReal ((n : ℝ) ^
          (-η - b - ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn0, hFI]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1' ?_)
          nlinarith
      _ ≤ P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 2 * η))) * P G :=
          mul_le_mul' (le_measure_uniform hU hUlaw hc1) hprob
      _ = P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 2 * η)) ∩ G) := hindep.symm
      _ ≤ _ := measure_mono ?_
    rintro ω ⟨hω1, hω2⟩ t ht
    have h1 := hW hω2 t ht
    have h2 := hmean t ht
    have h3 := hlogU hω1
    linarith
  · -- the case `N < J`: compare with the process for `N = J`
    obtain ⟨m, b, hb0, hmean, hprob⟩ := hpath J le_rfl
    set G := {ω | ∀ k, J ≤ k → k ≤ J * n → |∑ j ∈ Ioc J k, (Y j ω - m j)| < η * L} with hG
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
    have hc1 : (n : ℝ) ^ (b - 4 * η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
    -- independence of `Y_1, …, Y_J` and `Y_{J + 1}, …, Y_{J n}`
    have hindep1 : P ({ω | Z ω ≤ K} ∩ G) = P {ω | Z ω ≤ K} * P G := by
      have h1 := hind.indepFun_finset (Icc 1 J) (Ioc J (J * n))
        (by
          rw [Finset.disjoint_left]
          intro j hj hj'
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_Ioc] at hj'
          omega) hY
      have h2 : {ω | Z ω ≤ K} = (fun ω (j : Icc 1 J) ↦ Y j ω) ⁻¹'
          {y | ∑ j : Icc 1 J, |y j| ≤ K} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hZ]
        rw [← Finset.sum_coe_sort (Icc 1 J) fun j ↦ |Y j ω|]
      have h3 : G = (fun ω (j : Ioc J (J * n)) ↦ Y j ω) ⁻¹'
          {y | ∀ k ∈ Finset.Icc J (J * n), |∑ j ∈ Ioc J k,
            ((if hj : j ∈ Ioc J (J * n) then y ⟨j, hj⟩ else 0) - m j)| < η * L} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hG, Finset.mem_Icc, and_imp]
        refine forall₃_congr fun k hk hk' ↦ ?_
        have h4 : ∀ j ∈ Ioc J k, (if _ : j ∈ Ioc J (J * n) then Y j ω else 0) = Y j ω :=
          fun j hj ↦ dif_pos (Finset.Ioc_subset_Ioc_right hk' hj)
        have h5 : ∑ j ∈ Ioc J k, ((if _ : j ∈ Ioc J (J * n) then Y j ω else 0) - m j) =
            ∑ j ∈ Ioc J k, (Y j ω - m j) := Finset.sum_congr rfl fun j hj ↦ by rw [h4 j hj]
        rw [h5]
      rw [h2, h3]
      refine h1.measure_inter_preimage_eq_mul _ _ ?_ ?_
      · exact measurableSet_le (Finset.measurable_fun_sum _ fun j _ ↦
          (measurable_pi_apply j).abs) measurable_const
      · have h4 : {y : Ioc J (J * n) → ℝ | ∀ k ∈ Finset.Icc J (J * n), |∑ j ∈ Ioc J k,
            ((if hj : j ∈ Ioc J (J * n) then y ⟨j, hj⟩ else 0) - m j)| < η * L} =
            ⋂ k ∈ Finset.Icc J (J * n), {y | |∑ j ∈ Ioc J k,
              ((if hj : j ∈ Ioc J (J * n) then y ⟨j, hj⟩ else 0) - m j)| < η * L} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [h4]
        refine Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_lt (Measurable.abs ?_)
          measurable_const
        refine Finset.measurable_fun_sum _ fun j _ ↦ Measurable.sub_const ?_ _
        split_ifs with hj
        · exact measurable_pi_apply _
        · exact measurable_const
    have hindep2 : P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 4 * η)) ∩ ({ω | Z ω ≤ K} ∩ G)) =
        P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 4 * η))) * P ({ω | Z ω ≤ K} ∩ G) := by
      have h1 : {ω | Z ω ≤ K} ∩ G = (fun ω j ↦ Y j ω) ⁻¹' ({y : ℕ → ℝ | ∑ j ∈ Icc 1 J, |y j| ≤ K} ∩
        {y : ℕ → ℝ | ∀ k, J ≤ k → k ≤ J * n → |∑ j ∈ Ioc J k, (y j - m j)| < η * L}) := rfl
      rw [h1]
      refine hUY.measure_inter_preimage_eq_mul _ _ measurableSet_Ioc
        (MeasurableSet.inter ?_ (measurableSet_partial_sums m J (J * n) _))
      exact measurableSet_le (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).abs)
        measurable_const
    calc ENNReal.ofReal ((n : ℝ) ^ (-I - ε))
        ≤ ENNReal.ofReal ((n : ℝ) ^ (b - 4 * η)) * (ENNReal.ofReal (1 / 2) *
          ENNReal.ofReal ((n : ℝ) ^
            (-η - b - ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t)))) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), hFI]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (n : ℝ) ^ (-η) ≤ 1 / 2 := by
            rw [Real.rpow_def_of_pos hn0, ← hL]
            have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log two_pos, one_div]
            rw [h2]
            refine Real.exp_le_exp.2 ?_
            rw [div_le_iff₀ hη0] at hn2'
            linarith
          calc (n : ℝ) ^ (-I - ε) ≤ (n : ℝ) ^ (b - 4 * η) *
                ((n : ℝ) ^ (-η) * (n : ℝ) ^ (-η - b - (I + η * (1 + A)))) := by
                rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
                refine Real.rpow_le_rpow_of_exponent_le hn1' ?_
                nlinarith
            _ ≤ _ := by gcongr
      _ ≤ P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 4 * η))) * (P {ω | Z ω ≤ K} * P G) :=
          mul_le_mul' (le_measure_uniform hU hUlaw hc1) (mul_le_mul' hK hprob)
      _ = P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - 4 * η)) ∩ ({ω | Z ω ≤ K} ∩ G)) := by
          rw [hindep2, hindep1]
      _ ≤ _ := measure_mono ?_
    rintro ω ⟨hω1, hω3, hω2⟩ t ht
    rw [Set.mem_ofPred_eq] at hω3
    have h3 := hlogU hω1
    -- the time change
    set s := max 0 (t - (Real.log J - Real.log N) / L) with hs
    have hJN' : 0 ≤ Real.log J - Real.log N :=
      sub_nonneg.2 (Real.log_le_log hN0 (by exact_mod_cast hNJ.le))
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have := div_nonneg hJN' hL0.le
      linarith [ht.2]
    have hst : |s - t| ≤ τ := by
      have h4 : (Real.log J - Real.log N) / L ≤ τ := by
        rw [div_le_iff₀ hL0]
        rw [div_le_iff₀ hτ0] at hnJ
        have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
        linarith
      have h5 := div_nonneg hJN' hL0.le
      rw [abs_le]
      constructor
      · have := le_max_right 0 (t - (Real.log J - Real.log N) / L)
        linarith
      · have : s ≤ t := max_le ht.1 (by linarith)
        linarith
    have hγst := (abs_le.1 (hτ s hs01 t ht hst)).1
    have hKL : (K : ℝ) / L ≤ η := by
      rw [div_le_iff₀ hη0] at hnK
      rw [div_le_iff₀ hL0]
      linarith
    -- the comparison `W_{N,n}(t) ≥ W_{J,n}(s) - K / log n`
    have hcomp : rescaled Y J n s ω - K / L ≤ rescaled Y N n t ω := by
      have hsumle : ∀ k, N ≤ k → k ≤ J → |∑ j ∈ Ioc N k, Y j ω| ≤ K := by
        intro k hk hk'
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hω3)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ abs_nonneg _
        rw [Finset.mem_Ioc] at hj
        rw [Finset.mem_Icc]
        omega
      have hkt := le_timeIndex (N := N) hn1 ht.1
      have hks := le_timeIndex (N := J) hn1 hs01.1
      rw [rescaled, rescaled, ← sub_div, walkSum_sub Y hkt, walkSum_sub Y hks]
      refine div_le_div_of_nonneg_right ?_ hL0.le
      rcases le_or_gt 0 (t - (Real.log J - Real.log N) / L) with hcase | hcase
      · -- `N n^t = J n^s`
        have h4 : s = t - (Real.log J - Real.log N) / L := max_eq_right hcase
        have h5 : (J : ℝ) * (n : ℝ) ^ s = N * (n : ℝ) ^ t := by
          rw [h4, Real.rpow_sub hn0, Real.rpow_def_of_pos hn0 ((Real.log J - Real.log N) / L),
            ← hL, mul_div_cancel₀ _ hL0.ne', Real.exp_sub, Real.exp_log hJ0, Real.exp_log hN0]
          field_simp
        have h6 : timeIndex J n s = timeIndex N n t := by rw [timeIndex, timeIndex, h5]
        rw [h6] at hks ⊢
        have h7 : ∑ j ∈ Ioc N (timeIndex N n t), Y j ω =
            ∑ j ∈ Ioc N J, Y j ω + ∑ j ∈ Ioc J (timeIndex N n t), Y j ω :=
          (Finset.sum_Ioc_consecutive _ hNJ.le hks).symm
        have h8 := (abs_le.1 (hsumle J hNJ.le le_rfl)).1
        rw [h7]
        linarith
      · -- `s = 0`
        have h4 : s = 0 := max_eq_left hcase.le
        have h5 : timeIndex N n t ≤ J := by
          refine Nat.cast_le.1 ((Nat.floor_le (by positivity)).trans ?_ : ((_ : ℕ) : ℝ) ≤ J)
          rw [sub_neg, lt_div_iff₀ hL0] at hcase
          rw [← Real.log_le_log_iff (by positivity) hJ0, Real.log_mul hN0.ne' (by positivity),
            Real.log_rpow hn0]
          linarith
        have h6 := (abs_le.1 (hsumle _ hkt h5)).1
        rw [h4, timeIndex_zero]
        simpa using h6
    have h1 := hW hω2 s hs01
    have h2 := hmean s hs01
    linarith

end BoundedPsi

end RWRETrees
