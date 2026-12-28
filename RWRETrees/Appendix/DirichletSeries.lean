module

public import Mathlib

/-! # Dirichlet series (Appendix A)

For a sequence `a_1, a_2, …` of complex numbers let `L = ∑ a_k` if this series converges, and
`L = 0` otherwise. The abscissa of convergence of the Dirichlet series `∑ a_n / n^s` is
`σ = limsup_n log |∑_{k ≤ n} a_k - L| / log n`.

* `dirichletConverges_of_abscissa_lt`, `not_dirichletConverges_of_lt_abscissa`: Lemma A.1, that is
  Theorem 7 in Hardy and Riesz, *The general theory of Dirichlet's series*: the series converges for
  `Re s > σ` and diverges for `Re s < σ`. -/

@[expose] public section

open Filter Finset
open scoped ENNReal Topology

namespace RWRETrees

/-- The partial sums `∑_{k = 1}^n a_k`. -/
noncomputable def partialSum (a : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, a k

/-- The Dirichlet series `∑ a_n / n^s` converges. -/
def DirichletConverges (a : ℕ → ℂ) (s : ℂ) : Prop :=
  ∃ l, Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ s) atTop (𝓝 l)

open scoped Classical in
/-- The number `L`: the sum of the series `∑ a_k` if it converges, and `0` otherwise. -/
noncomputable def seriesLimit (a : ℕ → ℂ) : ℂ :=
  if ∃ l, Tendsto (partialSum a) atTop (𝓝 l) then limUnder atTop (partialSum a) else 0

/-- The abscissa of convergence `limsup_n log |∑_{k ≤ n} a_k - L| / log n`, with `log 0 = -∞`. -/
noncomputable def abscissa (a : ℕ → ℂ) : EReal :=
  limsup (fun n : ℕ ↦ ENNReal.log ‖partialSum a n - seriesLimit a‖ₑ / (Real.log n : EReal)) atTop

theorem partialSum_succ (a : ℕ → ℂ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  rw [partialSum, partialSum, Finset.sum_Icc_succ_top (by omega)]

theorem seriesLimit_of_tendsto {a : ℕ → ℂ} {l : ℂ} (h : Tendsto (partialSum a) atTop (𝓝 l)) :
    seriesLimit a = l := by
  rw [seriesLimit, if_pos ⟨l, h⟩]
  exact h.limUnder_eq

theorem seriesLimit_of_not_tendsto {a : ℕ → ℂ}
    (h : ¬ ∃ l, Tendsto (partialSum a) atTop (𝓝 l)) : seriesLimit a = 0 := if_neg h

/-! ### Growth of the partial sums and the abscissa -/

theorem log_div_log_le_iff {x : ℂ} {n : ℕ} (hn : 2 ≤ n) {r : ℝ} :
    ENNReal.log ‖x‖ₑ / (Real.log n : EReal) ≤ r ↔ ‖x‖ ≤ (n : ℝ) ^ r := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast hlog) (EReal.coe_ne_top _), ← EReal.coe_mul,
    ← Real.log_exp (Real.log n * r), ← ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    ENNReal.log_le_log_iff, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    Real.rpow_def_of_pos hn0]

theorem abscissa_le_of_bound {a : ℕ → ℂ} {r C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ‖partialSum a n - seriesLimit a‖ ≤ C * (n : ℝ) ^ r) :
    abscissa a ≤ r := by
  refine EReal.le_of_forall_lt_iff_le.1 fun q hq ↦ ?_
  have hqr : r < q := by exact_mod_cast hq
  refine limsup_le_of_le (by isBoundedDefault) ?_
  have h1 : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ (q - r) :=
    ((tendsto_rpow_atTop (sub_pos.2 hqr)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [h, h1, eventually_ge_atTop 2] with n hn1 hn2 hn3
  have hn0 : (0 : ℝ) < n := by positivity
  rw [log_div_log_le_iff hn3]
  calc ‖partialSum a n - seriesLimit a‖ ≤ C * (n : ℝ) ^ r := hn1
    _ ≤ (n : ℝ) ^ (q - r) * (n : ℝ) ^ r := by gcongr
    _ = (n : ℝ) ^ q := by rw [← Real.rpow_add hn0, sub_add_cancel]

theorem eventually_le_of_abscissa_lt {a : ℕ → ℂ} {r : ℝ} (h : abscissa a < r) :
    ∀ᶠ n : ℕ in atTop, ‖partialSum a n - seriesLimit a‖ ≤ (n : ℝ) ^ r := by
  filter_upwards [eventually_lt_of_limsup_lt h (by isBoundedDefault), eventually_ge_atTop 2]
    with n hn1 hn2
  exact (log_div_log_le_iff hn2).1 hn1.le

/-! ### Summation by parts -/

/-- `|(n + 1)^w - n^w| ≤ C n^(Re w - 1)`. -/
theorem norm_cpow_succ_sub_le (w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖((n + 1 : ℕ) : ℂ) ^ w - (n : ℂ) ^ w‖ ≤
      ‖w‖ * 2 ^ |w.re - 1| * (n : ℝ) ^ (w.re - 1) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) (n + 1),
      HasDerivWithinAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) (Set.Icc (n : ℝ) (n + 1))
        t := by
    intro t ht
    have ht0 : 0 < t := hn0.trans_le ht.1
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (t : ℂ) ^ (w - 1) * 1) (t : ℂ) :=
      (hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simpa using ht0))
    rw [mul_one] at h1
    exact h1.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) (n + 1), ‖w * (t : ℂ) ^ (w - 1)‖ ≤
      ‖w‖ * 2 ^ |w.re - 1| * (n : ℝ) ^ (w.re - 1) := by
    intro t ht
    have ht0 : 0 < t := hn0.trans_le ht.1
    have ht2 : t ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [ht.2]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, mul_assoc, Complex.sub_re,
      Complex.one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total 0 (w.re - 1) with h | h
    · rw [abs_of_nonneg h, ← Real.mul_rpow (by norm_num) hn0.le]
      exact Real.rpow_le_rpow ht0.le ht2 h
    · calc t ^ (w.re - 1) ≤ (n : ℝ) ^ (w.re - 1) := Real.rpow_le_rpow_of_nonpos hn0 ht.1 h
        _ ≤ 2 ^ |w.re - 1| * (n : ℝ) ^ (w.re - 1) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg _))
  have h := (convex_Icc (n : ℝ) (n + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  simpa using h

/-- Summation by parts. -/
theorem sum_Ico_sub_mul (S u : ℕ → ℂ) {m N : ℕ} (h : m ≤ N) :
    ∑ k ∈ Ico m N, (S (k + 1) - S k) * u (k + 1) =
      S N * u N - S m * u m - ∑ k ∈ Ico m N, S k * (u (k + 1) - u k) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, Finset.sum_Ico_succ_top hN, ih]
    ring

theorem sum_Icc_eq_add_sum_Ico (f : ℕ → ℂ) {m N : ℕ} (h : m ≤ N) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ Icc 1 m, f n + ∑ k ∈ Ico m N, f (k + 1) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hN, add_assoc]

/-- If `|S(k)| ≤ C k^r` for `k ≥ m` and `r + Re w < 0`, then `∑ S(k) ((k+1)^w - k^w)` is absolutely
convergent. -/
theorem summable_mul_cpow_sub {S : ℕ → ℂ} {w : ℂ} {r C : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ k, m ≤ k → ‖S k‖ ≤ C * (k : ℝ) ^ r) (hr : r + w.re < 0) :
    Summable fun k : ℕ ↦ ‖S (k + m) * (((k + m + 1 : ℕ) : ℂ) ^ w - ((k + m : ℕ) : ℂ) ^ w)‖ := by
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) ^ (r + w.re - 1) :=
    Real.summable_nat_rpow.2 (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_nat_add_iff m).2 h1).mul_left (C * (‖w‖ * 2 ^ |w.re - 1|)))
  have hk0 : (0 : ℝ) < (k + m : ℕ) := by exact_mod_cast (by omega : 0 < k + m)
  rw [norm_mul]
  calc ‖S (k + m)‖ * ‖((k + m + 1 : ℕ) : ℂ) ^ w - ((k + m : ℕ) : ℂ) ^ w‖
      ≤ (C * ((k + m : ℕ) : ℝ) ^ r) *
          (‖w‖ * 2 ^ |w.re - 1| * ((k + m : ℕ) : ℝ) ^ (w.re - 1)) :=
        mul_le_mul (hS _ (by omega)) (norm_cpow_succ_sub_le w (by omega)) (norm_nonneg _)
          ((norm_nonneg _).trans (hS _ (by omega)))
    _ = C * (‖w‖ * 2 ^ |w.re - 1|) * ((k + m : ℕ) : ℝ) ^ (r + w.re - 1) := by
        rw [add_sub_assoc, Real.rpow_add hk0]
        ring

theorem tendsto_mul_cpow {S : ℕ → ℂ} {w : ℂ} {r C : ℝ} {m : ℕ}
    (hS : ∀ k, m ≤ k → ‖S k‖ ≤ C * (k : ℝ) ^ r) (hr : r + w.re < 0) :
    Tendsto (fun N : ℕ ↦ S N * (N : ℂ) ^ w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (r + w.re)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := -(r + w.re)) (by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with N hN1 hN2
  have hN0 : (0 : ℝ) < N := by positivity
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN0,
    Real.rpow_add hN0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hS N hN1) (by positivity)

/-- The Dirichlet series converges at `s` if the partial sums grow slower than `n^(Re s)`. -/
theorem dirichletConverges_of_bound {a : ℕ → ℂ} {l s : ℂ} {r C : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ k, m ≤ k → ‖partialSum a k - l‖ ≤ C * (k : ℝ) ^ r) (hr : r < s.re) :
    DirichletConverges a s := by
  have hr' : r + (-s).re < 0 := by rw [Complex.neg_re]; linarith
  set S : ℕ → ℂ := fun k ↦ partialSum a k - l with hSdef
  have hsum := (summable_mul_cpow_sub hm hS hr').of_norm.hasSum.tendsto_sum_nat
  have hbd := tendsto_mul_cpow hS hr'
  have hN : ∀ N, m ≤ N → ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ s =
      ∑ n ∈ Icc 1 m, a n / (n : ℂ) ^ s + (S N * (N : ℂ) ^ (-s) - S m * (m : ℂ) ^ (-s) -
        ∑ k ∈ range (N - m), S (k + m) *
          (((k + m + 1 : ℕ) : ℂ) ^ (-s) - ((k + m : ℕ) : ℂ) ^ (-s))) := by
    intro N hN
    rw [sum_Icc_eq_add_sum_Ico _ hN]
    congr 1
    have h1 := sum_Ico_sub_mul S (fun k ↦ (k : ℂ) ^ (-s)) hN
    have h2 : ∑ k ∈ Ico m N, a (k + 1) / ((k + 1 : ℕ) : ℂ) ^ s =
        ∑ k ∈ Ico m N, (S (k + 1) - S k) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hSdef, Complex.cpow_neg, div_eq_mul_inv]
      simp only [partialSum_succ]
      ring
    rw [h2, h1, Finset.sum_Ico_eq_sum_range]
    simp only [add_comm m]
  refine ⟨_, Tendsto.congr' ?_ ((((hbd.sub_const (S m * (m : ℂ) ^ (-s))).sub
    (hsum.comp (tendsto_sub_atTop_nat m)))).const_add (∑ n ∈ Icc 1 m, a n / (n : ℂ) ^ s))⟩
  filter_upwards [eventually_ge_atTop m] with N hN'
  exact (hN N hN').symm

/-- **Lemma A.1**, first part: the Dirichlet series converges for `Re s > σ`. -/
theorem dirichletConverges_of_abscissa_lt {a : ℕ → ℂ} {s : ℂ} (h : abscissa a < s.re) :
    DirichletConverges a s := by
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨m, hm⟩ := eventually_atTop.1 (eventually_le_of_abscissa_lt hr1)
  refine dirichletConverges_of_bound (l := seriesLimit a) (r := r) (C := 1) (m := max m 1)
    (le_max_right _ _) (fun k hk ↦ ?_) (by exact_mod_cast hr2)
  rw [one_mul]
  exact hm k ((le_max_left _ _).trans hk)

theorem dirichletConverges_zero_iff {a : ℕ → ℂ} :
    DirichletConverges a 0 ↔ ∃ l, Tendsto (partialSum a) atTop (𝓝 l) := by
  simp only [DirichletConverges, Complex.cpow_zero, div_one]
  rfl

/-- The terms `a_n / n^s` of the Dirichlet series as a new sequence of coefficients. -/
theorem partialSum_div_cpow (a : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    partialSum (fun n ↦ a n / (n : ℂ) ^ s) N = ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ s := rfl

theorem DirichletConverges.exists_bound {a : ℕ → ℂ} {s : ℂ} (h : DirichletConverges a s) :
    ∃ B, ∀ N, ‖∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ s‖ ≤ B := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hl).exists_norm_le
  exact ⟨B, fun N ↦ hB _ ⟨N, rfl⟩⟩

/-- **Lemma A.1**, second part: the Dirichlet series diverges for `Re s < σ`. -/
theorem not_dirichletConverges_of_lt_abscissa {a : ℕ → ℂ} {s : ℂ} (h : s.re < abscissa a) :
    ¬ DirichletConverges a s := by
  intro hs
  obtain ⟨B, hB⟩ := hs.exists_bound
  set T : ℕ → ℂ := fun N ↦ ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ s with hT
  have hTsucc : ∀ k, (T (k + 1) - T k) * ((k + 1 : ℕ) : ℂ) ^ s = a (k + 1) := by
    intro k
    have h0 : ((k + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)) h.1
    rw [hT]
    simp only
    rw [Finset.sum_Icc_succ_top (by omega), add_sub_cancel_left, div_mul_cancel₀ _ h0]
  -- it suffices to bound the partial sums by a multiple of `n^r` for every `r > Re s`
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hsr : s.re < r := by exact_mod_cast hr1
  refine (lt_irrefl _ (hr2.trans_le ?_))
  have hsumm : Summable fun k : ℕ ↦ (k : ℝ) ^ (s.re - r - 1) :=
    Real.summable_nat_rpow.2 (by linarith)
  set K : ℝ := ∑' k : ℕ, (k : ℝ) ^ (s.re - r - 1) with hK
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set C₀ : ℝ := ‖s‖ * 2 ^ |s.re - 1| with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hterm : ∀ k : ℕ, 1 ≤ k →
      ‖T k * (((k + 1 : ℕ) : ℂ) ^ s - (k : ℂ) ^ s)‖ ≤ B * C₀ * (k : ℝ) ^ (s.re - 1) := by
    intro k hk
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hB k) (norm_cpow_succ_sub_le s hk) (norm_nonneg _) hB0
  have hdiff : ∀ m N, 1 ≤ m → m ≤ N → partialSum a N - partialSum a m =
      T N * (N : ℂ) ^ s - T m * (m : ℂ) ^ s -
        ∑ k ∈ Ico m N, T k * (((k + 1 : ℕ) : ℂ) ^ s - (k : ℂ) ^ s) := by
    intro m N _ hmN
    rw [← sum_Ico_sub_mul T (fun k ↦ (k : ℂ) ^ s) hmN]
    simp only [hTsucc]
    rw [partialSum, partialSum, sum_Icc_eq_add_sum_Ico _ hmN, add_sub_cancel_left]
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖T n * (n : ℂ) ^ s‖ ≤ B * (n : ℝ) ^ s.re := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by positivity
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    exact mul_le_mul_of_nonneg_right (hB n) (by positivity)
  by_cases hconv : ∃ l, Tendsto (partialSum a) atTop (𝓝 l)
  · -- the series `∑ a_k` converges to `L`
    obtain ⟨l, hl⟩ := hconv
    have hL := seriesLimit_of_tendsto hl
    rcases le_or_gt 0 r with hr0 | hr0
    · refine (abscissa_le_of_bound (r := 0) (C := 1) ?_).trans (by exact_mod_cast hr0)
      have h1 : Tendsto (fun n ↦ ‖partialSum a n - seriesLimit a‖) atTop (𝓝 0) := by
        rw [hL]
        simpa using (hl.sub_const l).norm
      filter_upwards [h1.eventually_le_const zero_lt_one] with n hn
      simpa using hn
    · refine abscissa_le_of_bound (C := B + B + B * C₀ * K) ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (0 : ℝ) < m := by positivity
      have h1 : Tendsto (fun N ↦ ‖partialSum a N - partialSum a m‖) atTop
          (𝓝 ‖l - partialSum a m‖) := (hl.sub_const _).norm
      rw [hL, norm_sub_rev]
      refine le_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop m] with N hN
      have hanti : ∀ k : ℕ, m ≤ k → (k : ℝ) ^ r ≤ (m : ℝ) ^ r := fun k hk ↦
        Real.rpow_le_rpow_of_nonpos hm0 (by exact_mod_cast hk) hr0.le
      have hsr' : ∀ k : ℕ, m ≤ k → (k : ℝ) ^ s.re ≤ (m : ℝ) ^ r := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hm.trans hk
        exact (Real.rpow_le_rpow_of_exponent_le hk1 hsr.le).trans (hanti k hk)
      have h2 : ‖∑ k ∈ Ico m N, T k * (((k + 1 : ℕ) : ℂ) ^ s - (k : ℂ) ^ s)‖ ≤
          B * C₀ * K * (m : ℝ) ^ r := by
        calc _ ≤ ∑ k ∈ Ico m N, B * C₀ * ((m : ℝ) ^ r * (k : ℝ) ^ (s.re - r - 1)) := by
              refine norm_sum_le_of_le _ fun k hk ↦ ?_
              rw [Finset.mem_Ico] at hk
              have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
              refine (hterm k (by omega)).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (k : ℝ) ^ (s.re - 1) = (k : ℝ) ^ r * (k : ℝ) ^ (s.re - r - 1) := by
                    rw [← Real.rpow_add hk0]
                    ring_nf
                _ ≤ _ := mul_le_mul_of_nonneg_right (hanti k hk.1) (by positivity)
          _ = B * C₀ * (m : ℝ) ^ r * ∑ k ∈ Ico m N, (k : ℝ) ^ (s.re - r - 1) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ B * C₀ * (m : ℝ) ^ r * K := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hsumm.sum_le_tsum _ fun k _ ↦ by positivity
          _ = _ := by ring
      rw [hdiff m N hm hN]
      calc _ ≤ ‖T N * (N : ℂ) ^ s‖ + ‖T m * (m : ℂ) ^ s‖ +
            ‖∑ k ∈ Ico m N, T k * (((k + 1 : ℕ) : ℂ) ^ s - (k : ℂ) ^ s)‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ B * (m : ℝ) ^ r + B * (m : ℝ) ^ r + B * C₀ * K * (m : ℝ) ^ r := by
            refine add_le_add (add_le_add ?_ ?_) h2
            · exact (hnorm N (hm.trans hN)).trans (mul_le_mul_of_nonneg_left (hsr' N hN) hB0)
            · exact (hnorm m hm).trans (mul_le_mul_of_nonneg_left (hsr' m le_rfl) hB0)
        _ = _ := by ring
  · -- the series `∑ a_k` diverges, so that `Re s ≥ 0`
    have hL := seriesLimit_of_not_tendsto hconv
    have hs0 : 0 ≤ s.re := by
      by_contra hneg
      rw [not_le] at hneg
      refine hconv (dirichletConverges_zero_iff.1 ?_)
      have h1 : DirichletConverges (fun n ↦ a n / (n : ℂ) ^ s) (-s) :=
        dirichletConverges_of_bound (l := 0) (r := 0) (C := B) (m := 1) le_rfl
          (fun k _ ↦ by simpa [partialSum_div_cpow] using hB k) (by simpa using hneg)
      obtain ⟨l, hl⟩ := h1
      refine ⟨l, hl.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_⟩
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hn).1; omega)
      rw [Complex.cpow_neg, Complex.cpow_zero, div_one, div_inv_eq_mul,
        div_mul_cancel₀ _ (by simp [Complex.cpow_eq_zero_iff, hn0])]
    have hr0 : 0 < r := hs0.trans_lt hsr
    refine abscissa_le_of_bound (C := ‖partialSum a 1‖ + B + B + B * C₀ * K) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hmono : ∀ k : ℕ, k ≤ N → (k : ℝ) ^ r ≤ (N : ℝ) ^ r := fun k hk ↦
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) hr0.le
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ r := Real.one_le_rpow hN1 hr0.le
    have h2 : ‖∑ k ∈ Ico 1 N, T k * (((k + 1 : ℕ) : ℂ) ^ s - (k : ℂ) ^ s)‖ ≤
        B * C₀ * K * (N : ℝ) ^ r := by
      calc _ ≤ ∑ k ∈ Ico 1 N, B * C₀ * ((N : ℝ) ^ r * (k : ℝ) ^ (s.re - r - 1)) := by
            refine norm_sum_le_of_le _ fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
            refine (hterm k (by omega)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (k : ℝ) ^ (s.re - 1) = (k : ℝ) ^ r * (k : ℝ) ^ (s.re - r - 1) := by
                  rw [← Real.rpow_add hk0]
                  ring_nf
              _ ≤ _ := mul_le_mul_of_nonneg_right (hmono k hk.2.le) (by positivity)
        _ = B * C₀ * (N : ℝ) ^ r * ∑ k ∈ Ico 1 N, (k : ℝ) ^ (s.re - r - 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ B * C₀ * (N : ℝ) ^ r * K := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hsumm.sum_le_tsum _ fun k _ ↦ by positivity
        _ = _ := by ring
    have h3 : partialSum a N = partialSum a 1 + (T N * (N : ℂ) ^ s - T 1 * ((1 : ℕ) : ℂ) ^ s -
        ∑ k ∈ Ico 1 N, T k * (((k + 1 : ℕ) : ℂ) ^ s - (k : ℂ) ^ s)) := by
      rw [← hdiff 1 N le_rfl hN]
      ring
    rw [hL, sub_zero, h3]
    calc _ ≤ ‖partialSum a 1‖ + (‖T N * (N : ℂ) ^ s‖ + ‖T 1 * ((1 : ℕ) : ℂ) ^ s‖ +
          ‖∑ k ∈ Ico 1 N, T k * (((k + 1 : ℕ) : ℂ) ^ s - (k : ℂ) ^ s)‖) :=
          (norm_add_le _ _).trans (add_le_add_right
            ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
      _ ≤ ‖partialSum a 1‖ * (N : ℝ) ^ r + (B * (N : ℝ) ^ r + B * (N : ℝ) ^ r +
          B * C₀ * K * (N : ℝ) ^ r) := by
          refine add_le_add (le_mul_of_one_le_right (norm_nonneg _) hone)
            (add_le_add (add_le_add ?_ ?_) h2)
          · exact (hnorm N hN).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1 hsr.le) hB0)
          · refine (hnorm 1 le_rfl).trans ?_
            simpa using le_mul_of_one_le_right hB0 hone
      _ = _ := by ring

end RWRETrees
