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

/-- The main step in the proof of Theorem 4.3, for `N ≥ J`. The numbers `m_j = ψ_j'(λ_j) / j` are the
means of the `Y_j` under the tilted measure, and `b = inf_t (g(t) - γ(t))` for the function
`g(t) = (log n)⁻¹ ∑_{N < j ≤ N n^t} m_j`. -/
theorem exists_path_bound {η : ℝ} (hη : 0 < η) : ∃ J : ℕ, 1 ≤ J ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, 2 ≤ n ∧
    ∀ N ≥ J, ∃ (m : ℕ → ℝ) (b : ℝ), b ≤ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t + b ≤ (∑ j ∈ Ioc N (timeIndex N n t), m j) / Real.log n) ∧
      ENNReal.ofReal ((n : ℝ) ^ (-(2 * η) - b - ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t))) ≤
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
  -- the sum of the negative parts, which is a lower bound for `b + η`
  set b₀ := (∑ j ∈ Ioc N (N * n), min (deriv (psi P Y j) (lam j) - v j) 0 / j) / L with hb₀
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
  -- the function `g`, and `b = inf_t (g(t) - γ(t))`
  set g : ℝ → ℝ := fun t ↦ (∑ j ∈ Ioc N (timeIndex N n t), deriv (psi P Y j) (lam j) / j) / L with hg
  have hmean : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t + b₀ - η ≤ g t := by
    intro t ht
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
    have h2 : b₀ * L ≤ ∑ j ∈ Ioc N k, (deriv (psi P Y j) (lam j) - v j) / j := by
      rw [hb₀, div_mul_cancel₀ _ hL0.ne']
      rw [← Finset.sum_sdiff hksub]
      refine (add_le_of_nonpos_left (Finset.sum_nonpos fun j hj ↦
        hminle j (Finset.mem_sdiff.1 hj).1)).trans ?_
      exact Finset.sum_le_sum fun j hj ↦
        div_le_div_of_nonneg_right (min_le_left _ _) (hj0 j (hksub hj)).le
    have h3 := mul_le_mul_of_nonneg_left hγk hL0.le
    rw [h1]
    linarith
  set b := ⨅ t : Set.Icc (0 : ℝ) 1, (g t - γ t) with hb
  have hbdd : BddBelow (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ g t - γ t) := by
    refine ⟨b₀ - η, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := hmean t t.2
    beta_reduce
    linarith
  have hble : ∀ t ∈ Set.Icc (0 : ℝ) 1, b ≤ g t - γ t := fun t ht ↦ ciInf_le hbdd ⟨t, ht⟩
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  have hb₀b : b₀ - η ≤ b := le_ciInf fun t ↦ by
    have := hmean t t.2
    linarith
  have hb0 : b ≤ 0 := by
    have h1 := hble 0 (by simp)
    have h2 : g 0 = 0 := by simp [hg, timeIndex_zero]
    rwa [h2, hγ0, sub_zero] at h1
  refine ⟨fun j ↦ deriv (psi P Y j) (lam j) / j, b, hb0, fun t ht ↦ ?_, ?_⟩
  · have := hble t ht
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
        L * (∫ t in (0 : ℝ)..1, F (deriv γ t)) + b₀ * L := by
      calc _ ≤ ∑ j ∈ Ioc N (N * n),
            (F (v j) / j + min (deriv (psi P Y j) (lam j) - v j) 0 / j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [← add_div]
            refine div_le_div_of_nonneg_right ?_ (hj0 j hj).le
            have := (hlam j (hjJ j hj)).2
            linarith
        _ = ∑ j ∈ Ioc N (N * n), F (v j) / j + b₀ * L := by
            rw [Finset.sum_add_distrib, hb₀, div_mul_cancel₀ _ hL0.ne']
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

/-- The bound of Theorem 4.3 for all `N ≥ J`, where `J` depends on `ε`. -/
theorem exists_path_laplace {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Set.Ioo 0 1))
    (hUY : IndepFun U (fun ω j ↦ Y j ω) P) {ε : ℝ} (hε : 0 < ε) :
    ∃ J ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ N ≥ J,
      ENNReal.ofReal ((n : ℝ) ^ (-(∫ t in (0 : ℝ)..1, rate P Y (deriv γ t)) - ε)) ≤
        P {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          γ t + Real.log (U ω) / Real.log n ≤ rescaled Y N n t ω} := by
  -- choose `η` with `η (4 + ∫ |γ'|) ≤ ε`
  set A := ∫ t in (0 : ℝ)..1, |deriv γ t| with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ abs_nonneg _
  set η := ε / (4 + A) with hη
  have hη0 : 0 < η := by positivity
  have hηε : η * (4 + A) = ε := by
    rw [hη]
    field_simp
  obtain ⟨J, hJ1, n₁, hn₁⟩ := h.exists_path_bound hγ hY hind hγ0 hη0
  refine ⟨J, hJ1, ?_⟩
  set I := ∫ t in (0 : ℝ)..1, rate P Y (deriv γ t) with hI
  have hFI : ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t) = I + η * (1 + A) :=
    h.integral_penalised hγ η
  filter_upwards [eventually_ge_atTop n₁] with n hn N hN
  obtain ⟨hn2, hpath⟩ := hn₁ n hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set L := Real.log n with hL
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  obtain ⟨m, b, hb0, hmean, hprob⟩ := hpath N hN
  -- the event `{sup_t |W_{N,n}(t) - g(t)| < η} ∩ {U ≤ n^(b - η)}`
  set G := {ω | ∀ k, N ≤ k → k ≤ N * n → |∑ j ∈ Ioc N k, (Y j ω - m j)| < η * L} with hG
  have hGpre : G = (fun ω j ↦ Y j ω) ⁻¹' {y : ℕ → ℝ | ∀ k, N ≤ k → k ≤ N * n →
    |∑ j ∈ Ioc N k, (y j - m j)| < η * L} := rfl
  have hc1 : (n : ℝ) ^ (b - η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hindep : P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - η)) ∩ G) =
      P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - η))) * P G := by
    rw [hGpre]
    exact hUY.measure_inter_preimage_eq_mul _ _ measurableSet_Ioc
      (measurableSet_partial_sums m N (N * n) _)
  calc ENNReal.ofReal ((n : ℝ) ^ (-I - ε))
      ≤ ENNReal.ofReal ((n : ℝ) ^ (b - η)) * ENNReal.ofReal ((n : ℝ) ^
        (-(2 * η) - b - ∫ t in (0 : ℝ)..1, penalised P Y η (deriv γ t))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn0, hFI]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1' ?_)
        nlinarith
    _ ≤ P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - η))) * P G :=
        mul_le_mul' (le_measure_uniform hU hUlaw hc1) hprob
    _ = P (U ⁻¹' Set.Ioc 0 ((n : ℝ) ^ (b - η)) ∩ G) := hindep.symm
    _ ≤ _ := measure_mono ?_
  rintro ω ⟨hω1, hω2⟩ t ht
  have h1 : (∑ j ∈ Ioc N (timeIndex N n t), m j) / L - η < rescaled Y N n t ω := by
    have h1 := le_timeIndex (N := N) hn1 ht.1
    have h2 := (abs_lt.1 (hω2 _ h1 (timeIndex_le hn1 ht.2))).1
    rw [Finset.sum_sub_distrib] at h2
    rw [rescaled, walkSum_sub Y h1, ← sub_pos]
    have h3 : (∑ j ∈ Ioc N (timeIndex N n t), Y j ω) / L -
        ((∑ j ∈ Ioc N (timeIndex N n t), m j) / L - η) =
        (∑ j ∈ Ioc N (timeIndex N n t), Y j ω - ∑ j ∈ Ioc N (timeIndex N n t), m j +
          η * L) / L := by
      field_simp
      ring
    rw [h3]
    exact div_pos (by linarith) hL0
  have h2 := hmean t ht
  have h3 : Real.log (U ω) / L ≤ b - η := by
    rw [div_le_iff₀ hL0, ← Real.log_rpow hn0]
    exact Real.log_le_log hω1.1 hω1.2
  linarith

omit h hγ hY hind hγ0 in
/-- Let `U` be uniformly distributed on `(0, 1)` and independent of `X`, and let `0 < c ≤ 1`. Conditionally
on `{U ≤ c}`, the random variable `U / c` is uniformly distributed on `(0, 1)` and independent of `X`. -/
theorem measure_scaled_uniform {E : Type*} [MeasurableSpace E] {U : Ω → ℝ} {X : Ω → E}
    (hU : Measurable U) (hX : Measurable X) (hUlaw : P.map U = volume.restrict (Set.Ioo 0 1))
    (hUX : IndepFun U X P) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {B : Set (ℝ × E)}
    (hB : MeasurableSet B) :
    P {ω | U ω ≤ c ∧ (U ω / c, X ω) ∈ B} = ENNReal.ofReal c * P {ω | (U ω, X ω) ∈ B} := by
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hX.aemeasurable).1 hUX
  have hdiv : Measurable fun u : ℝ ↦ u / c := measurable_id.div_const c
  -- the law of `U / c` on the event `{U ≤ c}`
  have h1 : ((P.map U).restrict (Set.Iic c)).map (fun u ↦ u / c) = ENNReal.ofReal c • P.map U := by
    have h2 : (fun u : ℝ ↦ u / c) ⁻¹' Set.Ioo 0 1 = Set.Ioo 0 c := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Ioo, div_lt_one hc0]
      refine and_congr_left fun _ ↦ ⟨fun hu ↦ ?_, fun hu ↦ div_pos hu hc0⟩
      have := mul_pos hu hc0
      rwa [div_mul_cancel₀ _ hc0.ne'] at this
    have h3 : (volume.restrict (Set.Iic c ∩ Set.Ioo 0 1) : Measure ℝ) =
        volume.restrict ((fun u : ℝ ↦ u / c) ⁻¹' Set.Ioo 0 1) := by
      rw [h2]
      refine Measure.restrict_congr_set ?_
      have h4 : Set.Ioo 0 c ⊆ Set.Iic c ∩ Set.Ioo 0 1 := fun u hu ↦
        ⟨hu.2.le, hu.1, hu.2.trans_le hc1⟩
      have h5 : Set.Iic c ∩ Set.Ioo 0 1 ⊆ Set.Ioc 0 c := fun u hu ↦ ⟨hu.2.1, hu.1⟩
      exact (h5.eventuallyLE.trans Ioo_ae_eq_Ioc.symm.le).antisymm h4.eventuallyLE
    have h4 : (volume : Measure ℝ).map (fun u ↦ u / c) = ENNReal.ofReal c • volume := by
      have := Real.map_volume_mul_right (inv_ne_zero hc0.ne')
      simpa only [div_eq_mul_inv, inv_inv, abs_of_pos hc0] using this
    rw [hUlaw, Measure.restrict_restrict measurableSet_Iic, h3,
      ← Measure.restrict_map hdiv measurableSet_Ioo, h4, Measure.restrict_smul]
  have h2 : MeasurableSet ((Prod.map (fun u : ℝ ↦ u / c) id) ⁻¹' B : Set (ℝ × E)) :=
    (hdiv.prodMap measurable_id) hB
  calc P {ω | U ω ≤ c ∧ (U ω / c, X ω) ∈ B}
      = P.map (fun ω ↦ (U ω, X ω)) ((Prod.map (fun u : ℝ ↦ u / c) id) ⁻¹' B ∩ Set.Iic c ×ˢ Set.univ) := by
        rw [Measure.map_apply (hU.prodMk hX) (h2.inter (measurableSet_Iic.prod MeasurableSet.univ))]
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Prod.map_apply, id_eq,
          Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true]
        exact and_comm
    _ = (((P.map U).restrict (Set.Iic c)).prod (P.map X)).map (Prod.map (fun u : ℝ ↦ u / c) id) B := by
        rw [Measure.map_apply (hdiv.prodMap measurable_id) hB, Measure.restrict_prod_eq_prod_univ,
          Measure.restrict_apply h2, hlaw]
    _ = ENNReal.ofReal c * P {ω | (U ω, X ω) ∈ B} := by
        rw [← Measure.map_prod_map _ _ hdiv measurable_id, h1, Measure.map_id, Measure.prod_smul_left,
          Measure.smul_apply, smul_eq_mul, ← hlaw, Measure.map_apply (hU.prodMk hX) hB]
        rfl

omit h hγ hY hind hγ0 in
/-- If `U` is independent of `(Z, D)` and `Z` is independent of `D`, then `Z` is independent of
`(U, D)`. -/
theorem measure_inter_eq_mul {E : Type*} [MeasurableSpace E] {U Z : Ω → ℝ} {D : Ω → E}
    (hU : Measurable U) (hZ : Measurable Z) (hD : Measurable D)
    (hUZD : IndepFun U (fun ω ↦ (Z ω, D ω)) P) (hZD : IndepFun Z D P) {A : Set ℝ}
    (hA : MeasurableSet A) {B : Set (ℝ × E)} (hB : MeasurableSet B) :
    P {ω | Z ω ∈ A ∧ (U ω, D ω) ∈ B} = P {ω | Z ω ∈ A} * P {ω | (U ω, D ω) ∈ B} := by
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable
    (hZ.prodMk hD).aemeasurable).1 hUZD
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hD.aemeasurable).1 hZD
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hD.aemeasurable).1
    (hUZD.comp measurable_id measurable_snd)
  have h4 : MeasurableSet {p : ℝ × ℝ × E | p.2.1 ∈ A ∧ (p.1, p.2.2) ∈ B} :=
    (measurable_snd.fst hA).inter ((measurable_fst.prodMk measurable_snd.snd) hB)
  calc P {ω | Z ω ∈ A ∧ (U ω, D ω) ∈ B}
      = P.map (fun ω ↦ (U ω, Z ω, D ω)) {p : ℝ × ℝ × E | p.2.1 ∈ A ∧ (p.1, p.2.2) ∈ B} := by
        rw [Measure.map_apply (hU.prodMk (hZ.prodMk hD)) h4]
        rfl
    _ = ∫⁻ u, P.map Z A * P.map D {d | (u, d) ∈ B} ∂P.map U := by
        rw [h1, h2, Measure.prod_apply h4]
        refine lintegral_congr fun u ↦ ?_
        rw [← Measure.prod_prod]
        rfl
    _ = P.map Z A * P.map (fun ω ↦ (U ω, D ω)) B := by
        have h5 : Measurable fun u ↦ P.map D {d | (u, d) ∈ B} := measurable_measure_prodMk_left hB
        have h6 : P.map (fun ω ↦ (U ω, D ω)) = (P.map U).prod (P.map D) := h3
        rw [lintegral_const_mul _ h5, h6, Measure.prod_apply hB]
        rfl
    _ = P {ω | Z ω ∈ A} * P {ω | (U ω, D ω) ∈ B} := by
        rw [Measure.map_apply hZ hA, Measure.map_apply (hU.prodMk hD) hB]
        rfl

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
  -- the bound for `N ≥ J`
  obtain ⟨J, hJ1, hJ⟩ := h.exists_path_laplace hγ hY hind hγ0 hU hUlaw hUY (half_pos hε)
  set I := ∫ t in (0 : ℝ)..1, rate P Y (deriv γ t) with hI
  -- uniform continuity of `γ`
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s - t| ≤ τ →
      |γ s - γ t| ≤ ε / 8 := by
    have h1 := hγ.uniformContinuousOn
    rw [Set.uIcc_of_le zero_le_one, Metric.uniformContinuousOn_iff_le] at h1
    obtain ⟨τ, hτ0, hτ⟩ := h1 (ε / 8) (by positivity)
    exact ⟨τ, hτ0, fun s hs t ht hst ↦ hτ s hs t ht hst⟩
  -- choose `K` with `P(∑_{j ≤ J} |Y_j| ≤ K) > 0`
  set Z : Ω → ℝ := fun ω ↦ ∑ j ∈ Icc 1 J, |Y j ω| with hZ
  have hZm : Measurable Z := Finset.measurable_fun_sum _ fun j _ ↦ (hY j).abs
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℕ, 0 < K ∧ 0 < P {ω | Z ω ≤ K} := by
    have h1 : Tendsto (fun K : ℕ ↦ P {ω | Z ω ≤ K}) atTop (𝓝 (P (⋃ K : ℕ, {ω | Z ω ≤ K}))) :=
      tendsto_measure_iUnion_atTop fun K K' hKK' ω (hω : Z ω ≤ K) ↦
        hω.trans (by exact_mod_cast hKK')
    have h2 : (⋃ K : ℕ, {ω | Z ω ≤ K}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (Z ω)
    rw [h2, measure_univ] at h1
    obtain ⟨K, hK1, hK2⟩ := ((h1.eventually_const_lt zero_lt_one).and (eventually_gt_atTop 0)).exists
    exact ⟨K, hK2, hK1⟩
  -- `n^(-ε / 4) ≤ P(∑_{j ≤ J} |Y_j| ≤ K)` for large `n`
  have hsmall : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((n : ℝ) ^ (-(ε / 4))) ≤ P {ω | Z ω ≤ K} := by
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (-(ε / 4)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (by positivity : 0 < ε / 4)).comp
        tendsto_natCast_atTop_atTop)
      simpa using this
    exact (h1.eventually_lt_const hK).mono fun n hn ↦ hn.le
  have hlogtop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hJ, hsmall, eventually_ge_atTop 2, hlogtop.eventually_ge_atTop (Real.log J / τ),
    hlogtop.eventually_ge_atTop (K / (ε / 8))] with n hnJ hnK' hn2 hnτ hnK N hN
  simp only [Function.comp_apply] at hnτ hnK
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L := Real.log n with hL
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  rcases le_or_gt J N with hJN | hNJ
  · -- the case `N ≥ J`
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1' ?_)) (hnJ N hJN)
    linarith
  -- the case `N < J`: the sums over the indices between `J` and `J n`
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  set D : Ω → ℕ → ℝ := fun ω k ↦ ∑ j ∈ Ioc J (J * n), if j ≤ k then Y j ω else 0 with hD
  have hDm : Measurable D := measurable_pi_iff.2 fun k ↦ Finset.measurable_fun_sum _ fun j _ ↦ by
    split_ifs
    · exact hY j
    · exact measurable_const
  have hD' : ∀ ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, rescaled Y J n t ω = D ω (timeIndex J n t) / L := by
    intro ω t ht
    rw [rescaled, walkSum_sub Y (le_timeIndex hn1 ht.1), hD]
    beta_reduce
    rw [← Finset.sum_filter]
    congr 2
    ext j
    have := timeIndex_le (N := J) hn1 ht.2
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  -- independence of `Y_1, …, Y_J`, the random variables `Y_{J + 1}, …, Y_{J n}` and `U`
  have hZD : IndepFun Z D P := by
    have h1 := hind.indepFun_finset (Icc 1 J) (Ioc J (J * n))
      (by
        rw [Finset.disjoint_left]
        intro j hj hj'
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_Ioc] at hj'
        omega) hY
    have h2 : Measurable fun y : Icc 1 J → ℝ ↦ ∑ j, |y j| :=
      Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).abs
    have h3 : Measurable fun (y : Ioc J (J * n) → ℝ) (k : ℕ) ↦
        ∑ j : Ioc J (J * n), if (j : ℕ) ≤ k then y j else 0 :=
      measurable_pi_iff.2 fun k ↦ Finset.measurable_fun_sum _ fun j _ ↦ by
        split_ifs
        · exact measurable_pi_apply j
        · exact measurable_const
    have h4 := h1.comp h2 h3
    have h5 : Z = (fun y : Icc 1 J → ℝ ↦ ∑ j, |y j|) ∘ fun ω (j : Icc 1 J) ↦ Y j ω := by
      ext ω
      exact (Finset.sum_coe_sort (Icc 1 J) fun j ↦ |Y j ω|).symm
    have h6 : D = (fun (y : Ioc J (J * n) → ℝ) (k : ℕ) ↦
        ∑ j : Ioc J (J * n), if (j : ℕ) ≤ k then y j else 0) ∘ fun ω (j : Ioc J (J * n)) ↦ Y j ω := by
      ext ω k
      exact (Finset.sum_coe_sort (Ioc J (J * n)) fun j ↦ if j ≤ k then Y j ω else 0).symm
    rw [h5, h6]
    exact h4
  have hUZD : IndepFun U (fun ω ↦ (Z ω, D ω)) P := by
    have h1 : Measurable fun y : ℕ → ℝ ↦ ((∑ j ∈ Icc 1 J, |y j|,
        fun k ↦ ∑ j ∈ Ioc J (J * n), if j ≤ k then y j else 0) : ℝ × (ℕ → ℝ)) := by
      refine (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).abs).prodMk
        (measurable_pi_iff.2 fun k ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_)
      split_ifs
      · exact measurable_pi_apply j
      · exact measurable_const
    exact hUY.comp measurable_id h1
  -- the event `{W_{J,n}(t) ≥ γ(t) + log U / log n for all t}`
  set B : Set (ℝ × (ℕ → ℝ)) := {q | ∀ t ∈ Set.Icc (0 : ℝ) 1,
    γ t + Real.log q.1 / L ≤ q.2 (timeIndex J n t) / L} with hB
  have hBm : MeasurableSet B := by
    have h1 : B = ⋂ k : ℕ, (fun q : ℝ × (ℕ → ℝ) ↦ q.2 k / L - Real.log q.1 / L) ⁻¹'
        ⋂ t ∈ {t ∈ Set.Icc (0 : ℝ) 1 | timeIndex J n t = k}, Set.Ici (γ t) := by
      ext q
      simp only [hB, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, and_imp]
      refine ⟨fun hq k t ht hk ↦ ?_, fun hq t ht ↦ ?_⟩
      · have := hq t ht
        rw [hk] at this
        linarith
      · have := hq _ t ht rfl
        linarith
    rw [h1]
    refine MeasurableSet.iInter fun k ↦ ?_
    have h2 : Measurable fun q : ℝ × (ℕ → ℝ) ↦ q.2 k / L - Real.log q.1 / L := by
      have h3 : Measurable fun q : ℝ × (ℕ → ℝ) ↦ q.2 k := (measurable_pi_apply k).comp measurable_snd
      have h4 : Measurable fun q : ℝ × (ℕ → ℝ) ↦ Real.log q.1 := Real.measurable_log.comp measurable_fst
      exact (h3.div_const L).sub (h4.div_const L)
    exact h2 (isClosed_biInter fun t _ ↦ isClosed_Ici).measurableSet
  have hPB : ENNReal.ofReal ((n : ℝ) ^ (-I - ε / 2)) ≤ P {ω | (U ω, D ω) ∈ B} := by
    refine (hnJ J le_rfl).trans (measure_mono fun ω hω t ht ↦ ?_)
    have := hω t ht
    rwa [hD' ω t ht] at this
  -- conditionally on `{U ≤ n^(-ε / 4)}`, the random variable `n^(ε / 4) U` is uniformly distributed
  set c := (n : ℝ) ^ (-(ε / 4)) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hBm' : MeasurableSet {q : ℝ × ℝ × (ℕ → ℝ) | q.2.1 ∈ Set.Iic (K : ℝ) ∧ (q.1, q.2.2) ∈ B} :=
    (measurable_snd.fst measurableSet_Iic).inter ((measurable_fst.prodMk measurable_snd.snd) hBm)
  have hscaled := measure_scaled_uniform hU (hZm.prodMk hDm) hUlaw hUZD hc0 hc1 hBm'
  have hprod := measure_inter_eq_mul hU hZm hDm hUZD hZD (measurableSet_Iic (a := (K : ℝ))) hBm
  calc ENNReal.ofReal ((n : ℝ) ^ (-I - ε))
      = ENNReal.ofReal c * (ENNReal.ofReal c * ENNReal.ofReal ((n : ℝ) ^ (-I - ε / 2))) := by
        rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul hc0.le, hc, ← Real.rpow_add hn0,
          ← Real.rpow_add hn0]
        congr 2
        ring
    _ ≤ ENNReal.ofReal c * (P {ω | Z ω ∈ Set.Iic (K : ℝ)} * P {ω | (U ω, D ω) ∈ B}) :=
        mul_le_mul_right (mul_le_mul' hnK' hPB) _
    _ = P {ω | U ω ≤ c ∧ Z ω ∈ Set.Iic (K : ℝ) ∧ (U ω / c, D ω) ∈ B} := by
        rw [← hprod]
        exact hscaled.symm
    _ ≤ _ := measure_mono_ae ?_
  have hUpos : ∀ᵐ ω ∂P, 0 < U ω := by
    refine ae_of_ae_map hU.aemeasurable (p := fun u ↦ 0 < u) ?_
    rw [hUlaw]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ hu.1
  filter_upwards [hUpos] with ω hU0
  rintro ⟨-, hω3, hω2⟩ t ht
  rw [Set.mem_Iic] at hω3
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
      rw [div_le_iff₀ hτ0] at hnτ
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
  have hKL : (K : ℝ) / L ≤ ε / 8 := by
    rw [div_le_iff₀ (by positivity)] at hnK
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
  -- `log (n^(ε / 4) U) / log n = log U / log n + ε / 4`
  have hlog : Real.log (U ω / c) / L = Real.log (U ω) / L + ε / 4 := by
    rw [Real.log_div hU0.ne' hc0.ne', hc, Real.log_rpow hn0, ← hL]
    field_simp
    ring
  have h1 := hω2 s hs01
  rw [← hD' ω s hs01] at h1
  change γ s + Real.log (U ω / c) / L ≤ rescaled Y J n s ω at h1
  linarith

end BoundedPsi

end RWRETrees
