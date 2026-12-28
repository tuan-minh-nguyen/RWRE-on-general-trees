module

public import RWRETrees.LargeDeviation.ChangeOfMeasure
public import RWRETrees.LargeDeviation.Maximal

/-! # Functional large deviation bounds

For independent random variables `(Y_j)_{j ≥ 1}` let `S_k = ∑_{j = 1}^k Y_j` and
`W_{N,n}(t) = (S_{⌊N n^t⌋} - S_N) / log n` for `t ∈ [0, 1]`.

* `psi P Y j`: the function `ψ_j(x) = j log E[e^{x Y_j}]` in (21).
* `rescaled Y N n t`: the process `W_{N,n}(t)` in (22).
* `measure_sup_rescaled_le`: Proposition 4.1, the upper bound.
* `le_measure_sup_rescaled`: Proposition 4.2, the lower bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace RWRETrees

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The function `ψ_j(x) = j log E[e^{x Y_j}]` in (21). -/
noncomputable def psi (P : Measure Ω) (Y : ℕ → Ω → ℝ) (j : ℕ) (x : ℝ) : ℝ := j * cgf (Y j) P x

/-- The partial sums `S_k = ∑_{j = 1}^k Y_j`. -/
noncomputable def walkSum (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Icc 1 k, Y j ω

/-- The index `⌊N n^t⌋`. -/
noncomputable def timeIndex (N n : ℕ) (t : ℝ) : ℕ := ⌊(N : ℝ) * (n : ℝ) ^ t⌋₊

/-- The process `W_{N,n}(t) = (S_{⌊N n^t⌋} - S_N) / log n` in (22). -/
noncomputable def rescaled (Y : ℕ → Ω → ℝ) (N n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (walkSum Y (timeIndex N n t) ω - walkSum Y N ω) / Real.log n

theorem timeIndex_zero (N n : ℕ) : timeIndex N n 0 = N := by simp [timeIndex]

theorem timeIndex_one (N n : ℕ) : timeIndex N n 1 = N * n := by
  rw [timeIndex, Real.rpow_one, ← Nat.cast_mul, Nat.floor_natCast]

theorem le_timeIndex {N n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) : N ≤ timeIndex N n t := by
  refine Nat.le_floor ?_
  exact le_mul_of_one_le_right (Nat.cast_nonneg N)
    (Real.one_le_rpow (by exact_mod_cast hn) ht)

theorem timeIndex_le {N n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≤ 1) : timeIndex N n t ≤ N * n := by
  rw [← timeIndex_one N n]
  refine Nat.floor_le_floor (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ht

omit [MeasurableSpace Ω] in
theorem walkSum_sub (Y : ℕ → Ω → ℝ) {N k : ℕ} (h : N ≤ k) (ω : Ω) :
    walkSum Y k ω - walkSum Y N ω = ∑ j ∈ Ioc N k, Y j ω := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    simp only [walkSum] at ih ⊢
    rw [Finset.sum_Ioc_succ_top hk, ← ih, Finset.sum_Icc_succ_top (by omega)]
    ring

theorem sum_Ioc_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N k : ℕ} (h : N ≤ k) :
    ∑ j ∈ Ioc N k, f j = ∑ i ∈ range (k - N), f (N + 1 + i) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, ih, Nat.succ_sub hk, Finset.sum_range_succ]
    congr 2
    omega

theorem prod_Ioc_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) {N k : ℕ} (h : N ≤ k) :
    ∏ j ∈ Ioc N k, f j = ∏ i ∈ range (k - N), f (N + 1 + i) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ioc_succ_top hk, ih, Nat.succ_sub hk, Finset.prod_range_succ]
    congr 2
    omega

variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}

/-- If `E[e^{λ ∑_{j ∈ s} Y_j}]` is finite for independent random variables, then so is each factor. -/
theorem integrable_exp_of_sum (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) {lam : ℝ}
    {s : Finset ℕ} (h : Integrable (fun ω ↦ Real.exp (lam * ∑ j ∈ s, Y j ω)) P) :
    ∀ j ∈ s, Integrable (fun ω ↦ Real.exp (lam * Y j ω)) P := by
  classical
  have h1 : ∫⁻ ω, ∏ j ∈ s, ENNReal.ofReal (Real.exp (lam * Y j ω)) ∂P =
      ∏ j ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y j ω)) ∂P :=
    lintegral_prod_eq_prod_lintegral_of_indepFun s
      (fun j ω ↦ ENNReal.ofReal (Real.exp (lam * Y j ω)))
      (hind.comp (fun _ y ↦ ENNReal.ofReal (Real.exp (lam * y))) fun _ ↦ by fun_prop)
      fun j ↦ by have := hY j; fun_prop
  have h2 : ∏ j ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y j ω)) ∂P ≠ ∞ := by
    rw [← h1]
    have h3 : ∀ ω, ∏ j ∈ s, ENNReal.ofReal (Real.exp (lam * Y j ω)) =
        ENNReal.ofReal (Real.exp (lam * ∑ j ∈ s, Y j ω)) := fun ω ↦ by
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le, Finset.mul_sum,
        Real.exp_sum]
    simp only [h3]
    exact h.lintegral_lt_top.ne
  intro j hj
  have h4 : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y j ω)) ∂P ≠ ∞ := by
    intro htop
    refine h2 ?_
    rw [← Finset.mul_prod_erase _ _ hj, htop]
    refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun i _ h0 ↦ ?_)
    rw [lintegral_eq_zero_iff (by have := hY i; fun_prop)] at h0
    obtain ⟨ω, hω⟩ := h0.exists
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
    exact absurd (Real.exp_pos _) (not_lt.2 hω)
  refine ⟨by have := hY j; fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
  exact lt_top_iff_ne_top.2 h4

/-- **Proposition 4.1.** Let `λ > 0` with `E[e^{λ (S_{Nn} - S_N)}] < ∞`. Then
`P(sup_t (W_{N,n}(t) - γ(t)) ≥ 0) ≤ sup_t n^(-λ γ(t)) E[e^{λ (S_{⌊N n^t⌋} - S_N)}]` for each function
`γ`. -/
theorem measure_sup_rescaled_le (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) {N n : ℕ}
    (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ω ↦ Real.exp (lam * (walkSum Y (N * n) ω - walkSum Y N ω))) P)
    (γ : ℝ → ℝ) :
    P {ω | (0 : EReal) ≤ ⨆ t ∈ Set.Icc (0 : ℝ) 1, ((rescaled Y N n t ω - γ t : ℝ) : EReal)} ≤
      ⨆ t ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) ^ (-lam * γ t) *
        ∫ ω, Real.exp (lam * (walkSum Y (timeIndex N n t) ω - walkSum Y N ω)) ∂P) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hNn : N ≤ N * n := Nat.le_mul_of_pos_right N (by omega)
  -- the factors `E[e^{λ Y_j}]`
  have hintj : ∀ j ∈ Ioc N (N * n), Integrable (fun ω ↦ Real.exp (lam * Y j ω)) P := by
    refine integrable_exp_of_sum hY hind ?_
    refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [walkSum_sub Y hNn]
  have hmgf : ∀ j ∈ Ioc N (N * n), 0 < mgf (Y j) P lam := fun j hj ↦ mgf_pos (hintj j hj)
  set E : ℕ → ℝ := fun k ↦ ∏ j ∈ Ioc N k, mgf (Y j) P lam with hE
  have hEpos : ∀ k ≤ N * n, 0 < E k := fun k hk ↦
    Finset.prod_pos fun j hj ↦ hmgf j (Finset.Ioc_subset_Ioc_right hk hj)
  have hEeq : ∀ k, N ≤ k → ∫ ω, Real.exp (lam * (walkSum Y k ω - walkSum Y N ω)) ∂P = E k := by
    intro k hk
    have h1 := hind.mgf_sum (t := lam) hY (Ioc N k)
    refine Eq.trans ?_ h1
    rw [mgf]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [walkSum_sub Y hk, Finset.sum_apply]
  set R := ⨆ t ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) ^ (-lam * γ t) *
    ∫ ω, Real.exp (lam * (walkSum Y (timeIndex N n t) ω - walkSum Y N ω)) ∂P) with hR
  rcases le_or_gt 1 R with h1R | hR1
  · exact prob_le_one.trans h1R
  have hRtop : R ≠ ∞ := (hR1.trans ENNReal.one_lt_top).ne
  set r := R.toReal with hr
  have hRr : R = ENNReal.ofReal r := (ENNReal.ofReal_toReal hRtop).symm
  have hkmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, N ≤ timeIndex N n t ∧ timeIndex N n t ≤ N * n :=
    fun t ht ↦ ⟨le_timeIndex hn1 ht.1, timeIndex_le hn1 ht.2⟩
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, (n : ℝ) ^ (-lam * γ t) * E (timeIndex N n t) ≤ r := by
    intro t ht
    have h2 : ENNReal.ofReal ((n : ℝ) ^ (-lam * γ t) * E (timeIndex N n t)) ≤ R := by
      rw [← hEeq _ (hkmem t ht).1]
      exact le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) 1) ↦
        ENNReal.ofReal ((n : ℝ) ^ (-lam * γ t) *
          ∫ ω, Real.exp (lam * (walkSum Y (timeIndex N n t) ω - walkSum Y N ω)) ∂P)) t ht
    rw [hRr] at h2
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h2
  have hrpos : 0 < r := by
    refine lt_of_lt_of_le ?_ (hbound 0 ⟨le_rfl, zero_le_one⟩)
    exact mul_pos (by positivity) (hEpos _ (hkmem 0 ⟨le_rfl, zero_le_one⟩).2)
  have hr1 : r < 1 := by
    rw [hRr] at hR1
    exact ENNReal.ofReal_lt_one.1 hR1
  -- the martingale `M_k = e^{λ (S_k - S_N)} / E[e^{λ (S_k - S_N)}]`
  set g : ℕ → ℝ → ℝ := fun i y ↦ if N + 1 + i ∈ Ioc N (N * n) then
    Real.exp (lam * y) / mgf (Y (N + 1 + i)) P lam else 1 with hg
  have hgm : ∀ i, Measurable (g i) := fun i ↦ by
    simp only [hg]
    split_ifs
    · fun_prop
    · fun_prop
  set X : ℕ → Ω → ℝ := fun i ω ↦ g i (Y (N + 1 + i) ω) with hX
  have hXm : ∀ i, Measurable (X i) := fun i ↦ (hgm i).comp (hY _)
  have hXind : iIndepFun X P :=
    (hind.precomp (g := fun i : ℕ ↦ N + 1 + i) fun i j h ↦ by simpa using h).comp g hgm
  have hX0 : ∀ i ω, 0 ≤ X i ω := fun i ω ↦ by
    simp only [hX, hg]
    split_ifs with hi
    · exact div_nonneg (Real.exp_pos _).le (hmgf _ hi).le
    · exact zero_le_one
  have hXint : ∀ i, Integrable (X i) P := fun i ↦ by
    by_cases hi : N + 1 + i ∈ Ioc N (N * n)
    · simp only [hX, hg, if_pos hi]
      exact (hintj _ hi).div_const _
    · simp only [hX, hg, if_neg hi]
      exact integrable_const _
  have hX1 : ∀ i, ∫ ω, X i ω ∂P = 1 := fun i ↦ by
    by_cases hi : N + 1 + i ∈ Ioc N (N * n)
    · simp only [hX, hg, if_pos hi]
      rw [integral_div]
      exact div_self (hmgf _ hi).ne'
    · simp only [hX, hg, if_neg hi]
      simp
  have hM : ∀ k, N ≤ k → k ≤ N * n → ∀ ω, ∏ i ∈ range (k - N), X i ω =
      Real.exp (lam * (walkSum Y k ω - walkSum Y N ω)) / E k := by
    intro k hk hk' ω
    rw [walkSum_sub Y hk, Finset.mul_sum, Real.exp_sum, hE, ← Finset.prod_div_distrib,
      prod_Ioc_eq_prod_range _ hk]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have : N + 1 + i ∈ Ioc N (N * n) := by
      rw [Finset.mem_Ioc]
      omega
    simp only [hX, hg, if_pos this]
  -- the maximal inequality with a level `a < 1 / r`
  have hkey : ∀ a, 1 < a → a < r⁻¹ → P {ω | (0 : EReal) ≤
      ⨆ t ∈ Set.Icc (0 : ℝ) 1, ((rescaled Y N n t ω - γ t : ℝ) : EReal)} ≤ ENNReal.ofReal a⁻¹ := by
    intro a ha1 har
    have ha0 : 0 < a := zero_lt_one.trans ha1
    have har' : 1 < (a * r)⁻¹ := (one_lt_inv₀ (mul_pos ha0 hrpos)).2 (by
      calc a * r < r⁻¹ * r := mul_lt_mul_of_pos_right har hrpos
        _ = 1 := inv_mul_cancel₀ hrpos.ne')
    -- choose `δ > 0` with `n^(-λ δ) ≥ a r`
    set δ := Real.log (a * r)⁻¹ / (lam * Real.log n) with hδ
    have hδ0 : 0 < δ := div_pos (Real.log_pos har') (mul_pos hlam hlog)
    refine le_trans (measure_mono fun ω hω ↦ ?_)
      (measure_exists_le_prod_le hXm hXind hX0 hXint hX1 ha0 (N * n))
    have h3 : ((-δ : ℝ) : EReal) <
        ⨆ t ∈ Set.Icc (0 : ℝ) 1, ((rescaled Y N n t ω - γ t : ℝ) : EReal) :=
      lt_of_lt_of_le (by exact_mod_cast neg_lt_zero.2 hδ0) hω
    simp only [lt_iSup_iff] at h3
    obtain ⟨t, ht, h3⟩ := h3
    have h4 : γ t - δ < rescaled Y N n t ω := by
      have : -δ < rescaled Y N n t ω - γ t := by exact_mod_cast h3
      linarith
    obtain ⟨hk1, hk2⟩ := hkmem t ht
    set k := timeIndex N n t with hk
    have hMk : a ≤ ∏ i ∈ range (k - N), X i ω := by
      rw [hM k hk1 hk2, le_div_iff₀ (hEpos k hk2)]
      rw [rescaled, lt_div_iff₀ hlog] at h4
      have h5 := hbound t ht
      have h6 : (n : ℝ) ^ (-lam * γ t) = Real.exp (-(lam * γ t * Real.log n)) := by
        rw [Real.rpow_def_of_pos hn0]
        ring_nf
      rw [h6] at h5
      have h7 : E k ≤ r * Real.exp (lam * γ t * Real.log n) := by
        rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)] at h5
        exact h5
      calc a * E k ≤ a * (r * Real.exp (lam * γ t * Real.log n)) :=
            mul_le_mul_of_nonneg_left h7 ha0.le
        _ = Real.exp (lam * (γ t - δ) * Real.log n) := by
            have h8 : lam * (γ t - δ) * Real.log n =
                lam * γ t * Real.log n + Real.log (a * r) := by
              have : lam * δ * Real.log n = -Real.log (a * r) := by
                rw [hδ, Real.log_inv]
                field_simp
              linarith
            rw [h8, Real.exp_add, Real.exp_log (mul_pos ha0 hrpos)]
            ring
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left h4.le hlam.le
            linarith
    -- the level `N` is excluded since `M_N = 1 < a`
    have hkN : N < k := by
      refine lt_of_le_of_ne hk1 fun h ↦ ?_
      rw [← h, Nat.sub_self, Finset.range_zero, Finset.prod_empty] at hMk
      linarith
    refine ⟨k - N - 1, by omega, ?_⟩
    rwa [show k - N - 1 + 1 = k - N by omega]
  -- let `a → 1 / r`
  rw [hRr]
  refine le_of_forall_gt_imp_ge_of_dense fun q hq ↦ ?_
  rcases eq_or_ne q ∞ with rfl | hqtop
  · exact le_top
  have hrq : r < q.toReal := by rwa [← ENNReal.ofReal_lt_iff_lt_toReal hrpos.le hqtop]
  have hq0 : 0 < q.toReal := hrpos.trans hrq
  have hmax : max q.toReal⁻¹ 1 < r⁻¹ :=
    max_lt ((inv_lt_inv₀ hq0 hrpos).2 hrq) ((one_lt_inv₀ hrpos).2 hr1)
  obtain ⟨s, hs1, hs2⟩ := exists_between hmax
  have hs3 : q.toReal⁻¹ < s := (le_max_left _ _).trans_lt hs1
  have hs4 : 1 < s := (le_max_right _ _).trans_lt hs1
  refine (hkey s hs4 hs2).trans ?_
  rw [ENNReal.ofReal_le_iff_le_toReal hqtop]
  exact (inv_le_comm₀ hq0 (zero_lt_one.trans hs4)).1 hs3.le

/-! ### The lower bound -/

theorem deriv_psi (P : Measure Ω) (Y : ℕ → Ω → ℝ) (j : ℕ) (x : ℝ) :
    deriv (psi P Y j) x = j * deriv (cgf (Y j) P) x := deriv_const_mul_field _

theorem deriv_deriv_psi (P : Measure Ω) (Y : ℕ → Ω → ℝ) (j : ℕ) (x : ℝ) :
    deriv (deriv (psi P Y j)) x = j * iteratedDeriv 2 (cgf (Y j) P) x := by
  have h : deriv (psi P Y j) = fun x ↦ j * deriv (cgf (Y j) P) x := funext (deriv_psi P Y j)
  rw [h, iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_const_mul_field _

/-- The exponential densities. -/
noncomputable def expDensity (P : Measure Ω) (Y : ℕ → Ω → ℝ) (lam : ℕ → ℝ) (j : ℕ) (y : ℝ) :
    ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam j * y) / mgf (Y j) P (lam j))

/-- The lower bound in Proposition 4.2, in terms of the partial sums. Let `m_j` and `v_j` be the
mean and the variance of `Y_j` under the exponentially tilted measure with parameter `λ_j`. -/
theorem le_measure_partial_sums (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) {N K : ℕ}
    (hNK : N ≤ K) {lam : ℕ → ℝ}
    (hlam : ∀ j ∈ Ioc N K, lam j ∈ interior (integrableExpSet (Y j) P)) {a b C : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hC : ∑ j ∈ Ioc N K, (1 + lam j ^ 2) * iteratedDeriv 2 (cgf (Y j) P) (lam j) ≤ C)
    (hCa : C / a ^ 2 ≤ 1 / 4) (hCb : C / b ^ 2 ≤ 1 / 4) :
    ENNReal.ofReal (1 / 2 * Real.exp (-b - ∑ j ∈ Ioc N K,
      (lam j * deriv (cgf (Y j) P) (lam j) - cgf (Y j) P (lam j)))) ≤
      P {ω | ∀ k, N ≤ k → k ≤ K →
        |∑ j ∈ Ioc N k, (Y j ω - deriv (cgf (Y j) P) (lam j))| < a} := by
  have hintj : ∀ j ∈ Ioc N K, Integrable (fun ω ↦ Real.exp (lam j * Y j ω)) P := fun j hj ↦
    interior_subset (s := integrableExpSet (Y j) P) (hlam j hj)
  have hmgf : ∀ j ∈ Ioc N K, 0 < mgf (Y j) P (lam j) := fun j hj ↦ mgf_pos (hintj j hj)
  set D := expDensity P Y lam with hD
  have hDm : ∀ j, Measurable (D j) := fun j ↦ by
    rw [hD]
    unfold expDensity
    fun_prop
  have hD1 : ∀ j ∈ Ioc N K, ∫⁻ ω, D j (Y j ω) ∂P = 1 := fun j hj ↦ by
    rw [hD]
    unfold expDensity
    rw [← ofReal_integral_eq_lintegral_ofReal ((hintj j hj).div_const _)
      (Filter.Eventually.of_forall fun ω ↦ div_nonneg (Real.exp_pos _).le (hmgf j hj).le),
      integral_div]
    rw [show ∫ ω, Real.exp (lam j * Y j ω) ∂P = mgf (Y j) P (lam j) from rfl,
      div_self (hmgf j hj).ne', ENNReal.ofReal_one]
  -- the tilted measure
  set P' := productTilt P Y D (Ioc N K) with hP'
  have hprob : IsProbabilityMeasure P' := isProbabilityMeasure_productTilt hY hind hDm hD1
  have hind' : iIndepFun Y P' := iIndepFun_productTilt hY hind hDm hD1
  have hident : ∀ j ∈ Ioc N K, IdentDistrib (Y j) (Y j) P' (P.tilted (lam j * Y j ·)) := by
    intro j hj
    refine ⟨(hY j).aemeasurable, (hY j).aemeasurable, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply (hY j) hB, Measure.map_apply (hY j) hB,
      productTilt_preimage hY hind hDm hD1 hj hB, tilted_mul_apply_mgf' (hY j hB)]
    rfl
  set m : ℕ → ℝ := fun j ↦ deriv (cgf (Y j) P) (lam j) with hm
  set v : ℕ → ℝ := fun j ↦ iteratedDeriv 2 (cgf (Y j) P) (lam j) with hv
  have hmean : ∀ j ∈ Ioc N K, ∫ ω, Y j ω ∂P' = m j := fun j hj ↦ by
    rw [(hident j hj).integral_eq]
    exact integral_tilted_mul_self (hlam j hj)
  have hvar : ∀ j ∈ Ioc N K, Var[Y j; P'] = v j := fun j hj ↦ by
    rw [(hident j hj).variance_eq]
    exact variance_tilted_mul (hlam j hj)
  have hL2 : ∀ j ∈ Ioc N K, MemLp (Y j) 2 P' := fun j hj ↦
    (hident j hj).memLp_iff.2 (memLp_tilted_mul (hlam j hj) 2)
  have hv0 : ∀ j ∈ Ioc N K, 0 ≤ v j := fun j hj ↦ by
    rw [← hvar j hj]
    exact variance_nonneg _ _
  have hC1 : ∑ j ∈ Ioc N K, v j ≤ C := le_trans (Finset.sum_le_sum fun j hj ↦
    le_mul_of_one_le_left (hv0 j hj) (by nlinarith [sq_nonneg (lam j)])) hC
  have hC2 : ∑ j ∈ Ioc N K, lam j ^ 2 * v j ≤ C := le_trans (Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (by linarith) (hv0 j hj)) hC
  -- Doob's maximal inequality for the centred sums
  set g : ℕ → ℝ → ℝ := fun i y ↦ if N + 1 + i ∈ Ioc N K then y - m (N + 1 + i) else 0 with hg
  have hgm : ∀ i, Measurable (g i) := fun i ↦ by
    simp only [hg]
    split_ifs <;> fun_prop
  set ξ : ℕ → Ω → ℝ := fun i ω ↦ g i (Y (N + 1 + i) ω) with hξ
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ (hgm i).comp (hY _)
  have hξind : iIndepFun ξ P' :=
    (hind'.precomp (g := fun i : ℕ ↦ N + 1 + i) fun i j h ↦ by simpa using h).comp g hgm
  have hξ1 : ∀ i, N + 1 + i ∈ Ioc N K → ξ i = fun ω ↦ Y (N + 1 + i) ω - m (N + 1 + i) :=
    fun i hi ↦ by
      funext ω
      simp only [hξ, hg, if_pos hi]
  have hξ2 : ∀ i, N + 1 + i ∉ Ioc N K → ξ i = fun _ ↦ 0 := fun i hi ↦ by
    funext ω
    simp only [hξ, hg, if_neg hi]
  have hξL2 : ∀ i, MemLp (ξ i) 2 P' := fun i ↦ by
    by_cases hi : N + 1 + i ∈ Ioc N K
    · rw [hξ1 i hi]
      exact (hL2 _ hi).sub (memLp_const _)
    · rw [hξ2 i hi]
      exact memLp_const _
  have hξ0 : ∀ i, ∫ ω, ξ i ω ∂P' = 0 := fun i ↦ by
    by_cases hi : N + 1 + i ∈ Ioc N K
    · rw [hξ1 i hi, integral_sub ((hL2 _ hi).integrable one_le_two) (integrable_const _),
        hmean _ hi]
      simp
    · rw [hξ2 i hi]
      simp
  have hξvar : ∀ i, Var[ξ i; P'] = if N + 1 + i ∈ Ioc N K then v (N + 1 + i) else 0 := fun i ↦ by
    split_ifs with hi
    · rw [hξ1 i hi, variance_sub_const (hY _).aestronglyMeasurable, hvar _ hi]
    · rw [hξ2 i hi]
      simp [variance_eq_integral]
  have hmax : P' {ω | ∃ k ≤ K, a ≤ |∑ i ∈ range (k + 1), ξ i ω|} ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_exists_le_abs_sum_le hξm hξind hξL2 hξ0 ha K).trans
      (ENNReal.ofReal_le_ofReal (le_trans ?_ hCa))
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) hC1) (by positivity)
    simp only [hξvar]
    rw [sum_Ioc_eq_sum_range v hNK, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  -- Chebyshev's inequality for the density
  set Z : Ω → ℝ := fun ω ↦ ∑ j ∈ Ioc N K, lam j * Y j ω with hZ
  have hZL2 : MemLp Z 2 P' := memLp_finsetSum _ fun j hj ↦ (hL2 j hj).const_mul _
  have hZmean : ∫ ω, Z ω ∂P' = ∑ j ∈ Ioc N K, lam j * m j := by
    rw [hZ, integral_finsetSum _ fun j hj ↦ ((hL2 j hj).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [integral_const_mul, hmean j hj]
  have hZvar : Var[Z; P'] = ∑ j ∈ Ioc N K, lam j ^ 2 * v j := by
    have h1 : Z = ∑ j ∈ Ioc N K, fun ω ↦ lam j * Y j ω := by
      funext ω
      simp only [hZ, Finset.sum_apply]
    rw [h1, IndepFun.variance_sum (fun j hj ↦ (hL2 j hj).const_mul _)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [variance_const_mul, hvar j hj]
    · intro i _ j _ hij
      exact (hind'.indepFun hij).comp (φ := fun y ↦ lam i * y) (ψ := fun y ↦ lam j * y)
        (by fun_prop) (by fun_prop)
  have hcheb : P' {ω | b ≤ |Z ω - ∑ j ∈ Ioc N K, lam j * m j|} ≤ ENNReal.ofReal (1 / 4) := by
    have h1 := meas_ge_le_variance_div_sq hZL2 hb
    rw [hZmean, hZvar] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hCb))
    exact div_le_div_of_nonneg_right hC2 (by positivity)
  -- the complement of the two events
  set G : Set Ω := {ω | ∃ k ≤ K, a ≤ |∑ i ∈ range (k + 1), ξ i ω|}ᶜ ∩
    {ω | b ≤ |Z ω - ∑ j ∈ Ioc N K, lam j * m j|}ᶜ with hG
  have hA1 : MeasurableSet {ω | ∃ k ≤ K, a ≤ |∑ i ∈ range (k + 1), ξ i ω|} := by
    have : {ω | ∃ k ≤ K, a ≤ |∑ i ∈ range (k + 1), ξ i ω|} =
        ⋃ k ∈ Finset.range (K + 1), {ω | a ≤ |∑ i ∈ range (k + 1), ξ i ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
    rw [this]
    refine Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_le measurable_const ?_
    exact (Finset.measurable_fun_sum _ fun i _ ↦ hξm i).abs
  have hA2 : MeasurableSet {ω | b ≤ |Z ω - ∑ j ∈ Ioc N K, lam j * m j|} := by
    refine measurableSet_le measurable_const (Measurable.abs (Measurable.sub_const ?_ _))
    exact Finset.measurable_fun_sum _ fun j _ ↦ (hY j).const_mul _
  have hGm : MeasurableSet G := hA1.compl.inter hA2.compl
  have hPG : ENNReal.ofReal (1 / 2) ≤ P' G := by
    have h1 : P' Gᶜ ≤ ENNReal.ofReal (1 / 2) := by
      rw [hG, Set.compl_inter, compl_compl, compl_compl]
      refine (measure_union_le _ _).trans ((add_le_add hmax hcheb).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h2 := prob_add_prob_compl (μ := P') hGm
    have h3 : (1 : ℝ≥0∞) ≤ P' G + ENNReal.ofReal (1 / 2) := h2.symm.le.trans (add_le_add_right h1 _)
    have h4 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [h4] at h3
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
  -- the bound for the density on the event `G`
  set A := ∑ j ∈ Ioc N K, (lam j * m j - cgf (Y j) P (lam j)) with hA
  have hdens : ∀ ω ∈ G, ∏ j ∈ Ioc N K, D j (Y j ω) ≤ ENNReal.ofReal (Real.exp (b + A)) := by
    rintro ω ⟨-, h2⟩
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at h2
    have h3 : ∏ j ∈ Ioc N K, D j (Y j ω) =
        ENNReal.ofReal (Real.exp (Z ω - ∑ j ∈ Ioc N K, cgf (Y j) P (lam j))) := by
      rw [hD]
      unfold expDensity
      rw [← ENNReal.ofReal_prod_of_nonneg fun j hj ↦
        div_nonneg (Real.exp_pos _).le (hmgf j hj).le, hZ, ← Finset.sum_sub_distrib, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Real.exp_sub, exp_cgf (hintj j hj)]
    rw [h3]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h4 := (abs_lt.1 h2).2
    rw [hA, Finset.sum_sub_distrib]
    linarith
  have h5 : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (Real.exp (b + A)) * P G := by
    refine hPG.trans ?_
    rw [hP', productTilt, withDensity_apply _ hGm]
    refine (setLIntegral_mono' hGm hdens).trans_eq ?_
    rw [setLIntegral_const]
  have h6 : ENNReal.ofReal (1 / 2 * Real.exp (-b - A)) ≤ P G := by
    have h7 : ENNReal.ofReal (Real.exp (-(b + A))) * ENNReal.ofReal (Real.exp (b + A)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    calc ENNReal.ofReal (1 / 2 * Real.exp (-b - A))
        = ENNReal.ofReal (Real.exp (-(b + A))) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
          ring_nf
      _ ≤ ENNReal.ofReal (Real.exp (-(b + A))) * (ENNReal.ofReal (Real.exp (b + A)) * P G) :=
          mul_le_mul_right h5 _
      _ = P G := by rw [← mul_assoc, h7, one_mul]
  refine h6.trans (measure_mono ?_)
  rintro ω ⟨h1, -⟩ k hk hkK
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at h1
  push Not at h1
  rcases hk.eq_or_lt with rfl | hlt
  · simpa using ha
  · have h2 := h1 (k - N - 1) (by omega)
    rw [show k - N - 1 + 1 = k - N by omega] at h2
    convert! h2 using 2
    rw [sum_Ioc_eq_sum_range _ hk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hξ1 i (by rw [Finset.mem_Ioc]; omega)]

/-- Proposition 4.2 in terms of the partial sums, with a threshold for `n` that depends only on
`C, η, ε`. -/
theorem exists_le_measure_partial_sums (C : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n ∧ ∀ N ≥ 1, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}, (∀ j, Measurable (Y j)) → iIndepFun Y P →
      ∀ lam : ℕ → ℝ, (∀ j ∈ Ioc N (N * n), lam j ∈ interior (integrableExpSet (Y j) P)) →
      ∑ j ∈ Ioc N (N * n), (1 + lam j ^ 2) * deriv (deriv (psi P Y j)) (lam j) / j ≤
        C * Real.log n →
      ENNReal.ofReal ((n : ℝ) ^ (-ε) * Real.exp (-∑ j ∈ Ioc N (N * n),
        (lam j * deriv (psi P Y j) (lam j) - psi P Y j (lam j)) / j)) ≤
      P {ω | ∀ k, N ≤ k → k ≤ N * n →
        |∑ j ∈ Ioc N k, (Y j ω - deriv (psi P Y j) (lam j) / j)| < η * Real.log n} := by
  -- the threshold for `n`
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n ∧ 4 * |C| / η ^ 2 ≤ Real.log n ∧
      16 * |C| / ε ^ 2 ≤ Real.log n ∧ 2 * Real.log 2 / ε ≤ Real.log n := by
    have h1 := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 := (Filter.eventually_ge_atTop 2).and ((h1.eventually_ge_atTop (4 * |C| / η ^ 2)).and
      ((h1.eventually_ge_atTop (16 * |C| / ε ^ 2)).and
        (h1.eventually_ge_atTop (2 * Real.log 2 / ε))))
    exact Filter.eventually_atTop.1 h2
  refine ⟨n₀, fun n hn ↦ ⟨(hn₀ n hn).1, fun N hN Ω _ P _ Y hY hind lam hlam hC ↦ ?_⟩⟩
  obtain ⟨hn2, hC1, hC2, hlog2⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hj0 : ∀ j ∈ Ioc N (N * n), (j : ℝ) ≠ 0 := fun j hj ↦ by
    rw [Finset.mem_Ioc] at hj
    exact_mod_cast (by omega : j ≠ 0)
  have h1 : ∀ j ∈ Ioc N (N * n), (1 + lam j ^ 2) * deriv (deriv (psi P Y j)) (lam j) / j =
      (1 + lam j ^ 2) * iteratedDeriv 2 (cgf (Y j) P) (lam j) := fun j hj ↦ by
    rw [deriv_deriv_psi]
    have := hj0 j hj
    field_simp
  have h2 : ∀ j ∈ Ioc N (N * n), (lam j * deriv (psi P Y j) (lam j) - psi P Y j (lam j)) / j =
      lam j * deriv (cgf (Y j) P) (lam j) - cgf (Y j) P (lam j) := fun j hj ↦ by
    rw [deriv_psi, psi]
    have := hj0 j hj
    field_simp
  have h3 : ∀ j ∈ Ioc N (N * n), deriv (psi P Y j) (lam j) / j =
      deriv (cgf (Y j) P) (lam j) := fun j hj ↦ by
    rw [deriv_psi]
    have := hj0 j hj
    field_simp
  rw [Finset.sum_congr rfl h1] at hC
  rw [Finset.sum_congr rfl h2]
  have hle : C * Real.log n ≤ |C| * Real.log n :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hlog.le
  have key := le_measure_partial_sums hY hind (Nat.le_mul_of_pos_right N (by omega)) hlam
    (a := η * Real.log n) (b := ε / 2 * Real.log n) (mul_pos hη hlog)
    (mul_pos (by positivity) hlog) (hC.trans hle)
    (by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hC1
      nlinarith)
    (by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hC2
      nlinarith)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans (measure_mono fun ω hω k hk hk' ↦ ?_))
  · -- `n^(-ε) ≤ n^(-ε/2) / 2`
    set A := ∑ j ∈ Ioc N (N * n), (lam j * deriv (cgf (Y j) P) (lam j) - cgf (Y j) P (lam j))
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h3 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [Real.rpow_def_of_pos hn0, h3, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ hε] at hlog2
    linarith
  · rw [Finset.sum_congr rfl fun j hj ↦ by rw [h3 j (Finset.Ioc_subset_Ioc_right hk' hj)]]
    exact hω k hk hk'

/-- **Proposition 4.2.** For `N < j ≤ Nn` let `ψ_j` be finite in a neighbourhood of `λ_j` and
assume that `∑_j (1 + λ_j²) ψ_j''(λ_j) / j ≤ C log n`. Let
`γ(t) = (log n)⁻¹ ∑_{j = N + 1}^{⌊N n^t⌋} ψ_j'(λ_j) / j`. Then for all `η, ε > 0` and all
sufficiently large `n`, depending only on `C, η, ε`,
`P(sup_t |W_{N,n}(t) - γ(t)| < η) ≥ n^(-ε) exp(-∑_j (λ_j ψ_j'(λ_j) - ψ_j(λ_j)) / j)`. -/
theorem le_measure_sup_rescaled (C : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ 1, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}, (∀ j, Measurable (Y j)) → iIndepFun Y P →
      ∀ lam : ℕ → ℝ, (∀ j ∈ Ioc N (N * n), lam j ∈ interior (integrableExpSet (Y j) P)) →
      ∑ j ∈ Ioc N (N * n), (1 + lam j ^ 2) * deriv (deriv (psi P Y j)) (lam j) / j ≤
        C * Real.log n →
      ENNReal.ofReal ((n : ℝ) ^ (-ε) * Real.exp (-∑ j ∈ Ioc N (N * n),
        (lam j * deriv (psi P Y j) (lam j) - psi P Y j (lam j)) / j)) ≤
      P {ω | ⨆ t ∈ Set.Icc (0 : ℝ) 1, ((|rescaled Y N n t ω -
        (∑ j ∈ Ioc N (timeIndex N n t), deriv (psi P Y j) (lam j) / j) / Real.log n| : ℝ) : EReal)
          < (η : EReal)} := by
  obtain ⟨n₀, hn₀⟩ := exists_le_measure_partial_sums.{u} C hη hε
  refine ⟨n₀, fun n hn N hN Ω _ P _ Y hY hind lam hlam hC ↦ ?_⟩
  obtain ⟨hn2, key⟩ := hn₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  refine (key N hN hY hind lam hlam hC).trans (measure_mono fun ω hω ↦ ?_)
  -- the supremum is attained since the functions are constant on finitely many intervals
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hb : ∀ k ∈ Finset.Icc N (N * n),
      |∑ j ∈ Ioc N k, (Y j ω - deriv (psi P Y j) (lam j) / j)| / Real.log n < η := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [div_lt_iff₀ hlog]
    exact hω k hk.1 hk.2
  have hne : (Finset.Icc N (N * n)).Nonempty :=
    ⟨N, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_mul_of_pos_right N (by omega)⟩⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ (fun k ↦
    |∑ j ∈ Ioc N k, (Y j ω - deriv (psi P Y j) (lam j) / j)| / Real.log n) hne
  refine lt_of_le_of_lt (iSup₂_le fun t ht ↦ ?_) (EReal.coe_lt_coe_iff.2 (hb k₀ hk₀))
  have hk : timeIndex N n t ∈ Finset.Icc N (N * n) :=
    Finset.mem_Icc.2 ⟨le_timeIndex hn1 ht.1, timeIndex_le hn1 ht.2⟩
  refine EReal.coe_le_coe_iff.2 (le_trans (le_of_eq ?_) (hmax _ hk))
  rw [rescaled, walkSum_sub Y (Finset.mem_Icc.1 hk).1, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos hlog]

end RWRETrees
