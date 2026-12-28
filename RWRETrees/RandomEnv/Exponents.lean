module

public import RWRETrees.RandomEnv.Basic
public import RWRETrees.Tree.Growth

/-! # The functions `φ̄`, `φ̲` and the parameters `q̄`, `q̲`

For a random environment let `ψ_e(x) = |e| log E[A_e^x]`, with values in `[-∞, ∞]`.

* `edgeLog P env x e`: the number `|e| log E[A_e^x]`.
* `upperPhi P env x`: the upper limit `φ̄(x) = limsup_n max_{|e| = n} |e| log E[A_e^x]`.
* `lowerPhi P env x`: the lower limit `φ̲(x) = liminf_n min_{|e| = n} |e| log E[A_e^x]`.
* `upperQ P env`, `lowerQ P env`: the parameters `q̄ = sup_{x ∈ [0,1]} (x - φ̄(x))` and
  `q̲ = sup_{x ∈ [0,1]} (x - φ̲(x))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω]

/-- The moment `E[A_e^x]`, with values in `[0, ∞]`. -/
noncomputable def edgeMoment (P : Measure Ω) (env : Ω → Env T) (x : ℝ) (e : V) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((env ω).ratio e ^ x) ∂P

/-- The number `ψ_e(x) = |e| log E[A_e^x]`, with values in `[-∞, ∞]`. -/
noncomputable def edgeLog (P : Measure Ω) (env : Ω → Env T) (x : ℝ) (e : V) : EReal :=
  (T.level e : EReal) * ENNReal.log (edgeMoment P env x e)

/-- The function `φ̄(x) = limsup_n max_{|e| = n} |e| log E[A_e^x]`. -/
noncomputable def upperPhi (P : Measure Ω) (env : Ω → Env T) (x : ℝ) : EReal :=
  limsup (fun n ↦ ⨆ e ∈ T.levelSet n, edgeLog P env x e) atTop

/-- The function `φ̲(x) = liminf_n min_{|e| = n} |e| log E[A_e^x]`. -/
noncomputable def lowerPhi (P : Measure Ω) (env : Ω → Env T) (x : ℝ) : EReal :=
  liminf (fun n ↦ ⨅ e ∈ T.levelSet n, edgeLog P env x e) atTop

/-- The parameter `q̄ = sup_{x ∈ [0,1]} (x - φ̄(x))`. -/
noncomputable def upperQ (P : Measure Ω) (env : Ω → Env T) : EReal :=
  ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - upperPhi P env x)

/-- The parameter `q̲ = sup_{x ∈ [0,1]} (x - φ̲(x))`. -/
noncomputable def lowerQ (P : Measure Ω) (env : Ω → Env T) : EReal :=
  ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - lowerPhi P env x)

variable {P : Measure Ω} {env : Ω → Env T}

theorem measurable_ratio (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (e : V) :
    Measurable fun x ↦ (env x).ratio e := by
  classical
  by_cases hp : T.parent e = T.root
  · have : (fun x ↦ (env x).ratio e) = fun x ↦ (env x).prob T.root e := by
      funext x
      rw [Env.ratio, if_pos hp]
    rw [this]
    exact h _ _
  · have : (fun x ↦ (env x).ratio e) = fun x ↦
        (env x).prob (T.parent e) e / (env x).prob (T.parent e) (T.parent (T.parent e)) := by
      funext x
      rw [Env.ratio, if_neg hp]
    rw [this]
    exact (h _ _).div (h _ _)

theorem measurable_cond (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (e : V) :
    Measurable fun x ↦ (env x).cond e :=
  Finset.measurable_fun_prod _ fun u _ ↦ measurable_ratio h u

theorem edgeMoment_congr_ae {env' : Ω → Env T} (h : ∀ᵐ ω ∂P, env ω = env' ω) (x : ℝ) (e : V) :
    edgeMoment P env x e = edgeMoment P env' x e :=
  lintegral_congr_ae (h.mono fun ω hω ↦ by simp only [hω])

theorem edgeMoment_comp {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {f : Ω' → Ω}
    (hf : MeasurePreserving f Q P) (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (x : ℝ) (e : V) :
    edgeMoment Q (fun ω ↦ env (f ω)) x e = edgeMoment P env x e :=
  hf.lintegral_comp ((measurable_ratio h e).pow_const x).ennreal_ofReal

theorem upperPhi_congr {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {env' : Ω' → Env T} {x : ℝ}
    (h : ∀ e, edgeMoment P env x e = edgeMoment Q env' x e) : upperPhi P env x = upperPhi Q env' x := by
  simp only [upperPhi, edgeLog, h]

theorem lowerPhi_congr {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {env' : Ω' → Env T} {x : ℝ}
    (h : ∀ e, edgeMoment P env x e = edgeMoment Q env' x e) : lowerPhi P env x = lowerPhi Q env' x := by
  simp only [lowerPhi, edgeLog, h]

theorem lowerQ_congr {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {env' : Ω' → Env T}
    (h : ∀ x e, edgeMoment P env x e = edgeMoment Q env' x e) : lowerQ P env = lowerQ Q env' := by
  simp only [lowerQ, lowerPhi_congr (h _)]

/-- The moments are positive. -/
theorem edgeMoment_ne_zero [IsProbabilityMeasure P] (h : IsRandomEnv P env) (x : ℝ) {e : V}
    (he : e ≠ T.root) : edgeMoment P env x e ≠ 0 := by
  rw [edgeMoment, Ne, lintegral_eq_zero_iff
    ((measurable_ratio h.measurable e).pow_const x).ennreal_ofReal]
  intro h0
  obtain ⟨ω, hω, hω'⟩ := (h0.and h.pos).exists
  rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω
  exact absurd (Real.rpow_pos_of_pos (Env.ratio_pos hω' he) x) (not_lt.2 hω)

/-- By Hölder's inequality, `E[A_e^x] ≤ E[A_e]^x` for `0 < x < 1`. -/
theorem edgeMoment_le_rpow [IsProbabilityMeasure P] (h : IsRandomEnv P env) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (e : V) : edgeMoment P env x e ≤ edgeMoment P env 1 e ^ x := by
  have hm := (measurable_ratio h.measurable e).ennreal_ofReal
  have h1 : ∀ ω, ENNReal.ofReal ((env ω).ratio e ^ x) = ENNReal.ofReal ((env ω).ratio e) ^ x :=
    fun ω ↦ (ENNReal.ofReal_rpow_of_nonneg ((env ω).ratio_nonneg e) hx0.le).symm
  simp only [edgeMoment, h1, Real.rpow_one]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 1 / x) (q := 1 / (1 - x))
    (by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hx0).2 hx1, ?_⟩
      rw [one_div, one_div, inv_inv, inv_inv]
      ring)
    (f := fun ω ↦ ENNReal.ofReal ((env ω).ratio e) ^ x) (g := fun _ ↦ 1)
    (hm.pow_const x).aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, measure_univ, one_div,
    inv_inv, ← ENNReal.rpow_mul, mul_inv_cancel₀ hx0.ne', ENNReal.rpow_one] at h2
  exact h2

theorem edgeLog_le_mul [IsProbabilityMeasure P] (h : IsRandomEnv P env) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (e : V) : edgeLog P env x e ≤ (x : EReal) * edgeLog P env 1 e := by
  have h1 : ENNReal.log (edgeMoment P env x e) ≤
      (x : EReal) * ENNReal.log (edgeMoment P env 1 e) := by
    rw [← ENNReal.log_rpow]
    exact ENNReal.log_monotone (edgeMoment_le_rpow h hx0 hx1 e)
  rw [edgeLog, edgeLog, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- A bound for `n log E` with `n ≥ 1` gives a bound for `E`. -/
theorem le_ofReal_exp_of_mul_log_le {n : ℕ} (hn : 1 ≤ n) {E : ℝ≥0∞} {b : ℝ}
    (h : (n : EReal) * ENNReal.log E ≤ b) : E ≤ ENNReal.ofReal (Real.exp (b / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_ne E 0 with rfl | h0
  · exact zero_le
  rcases eq_or_ne E ∞ with rfl | htop
  · rw [ENNReal.log_top, EReal.mul_top_of_pos (by exact_mod_cast hn)] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top b))
  have hE : 0 < E.toReal := ENNReal.toReal_pos h0 htop
  rw [← ENNReal.ofReal_toReal htop, ENNReal.log_ofReal_of_pos hE] at h
  have h1 : (n : ℝ) * Real.log E.toReal ≤ b := by exact_mod_cast h
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.log_le_iff_le_exp hE, le_div_iff₀ hn0]
  linarith

theorem ofReal_exp_le_of_le_mul_log {n : ℕ} (hn : 1 ≤ n) {E : ℝ≥0∞} {b : ℝ}
    (h : (b : EReal) ≤ (n : EReal) * ENNReal.log E) : ENNReal.ofReal (Real.exp (b / n)) ≤ E := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_ne E ∞ with rfl | htop
  · exact le_top
  rcases eq_or_ne E 0 with rfl | h0
  · rw [ENNReal.log_zero, EReal.mul_bot_of_pos (by exact_mod_cast hn)] at h
    exact absurd h (not_le.2 (EReal.bot_lt_coe b))
  have hE : 0 < E.toReal := ENNReal.toReal_pos h0 htop
  rw [← ENNReal.ofReal_toReal htop, ENNReal.log_ofReal_of_pos hE] at h
  have h1 : b ≤ (n : ℝ) * Real.log E.toReal := by exact_mod_cast h
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.le_log_iff_exp_le hE, div_le_iff₀ hn0]
  linarith

/-- If `φ̄(x) < b`, then `E[A_e^x] ≤ e^{b / |e|}` for all edges far from the root. -/
theorem eventually_edgeMoment_le {x b : ℝ} (h : upperPhi P env x < b) :
    ∀ᶠ n in atTop, ∀ e, T.level e = n → edgeMoment P env x e ≤
      ENNReal.ofReal (Real.exp (b / n)) := by
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_ge_atTop 1] with n hn hn1 e he
  refine le_ofReal_exp_of_mul_log_le hn1 ?_
  have h1 : edgeLog P env x e ≤ ⨆ e ∈ T.levelSet n, edgeLog P env x e :=
    le_iSup₂ (f := fun e (_ : e ∈ T.levelSet n) ↦ edgeLog P env x e) e (T.mem_levelSet.2 he)
  rw [edgeLog, he] at h1
  exact h1.trans hn.le

/-- If `b < φ̲(x)`, then `E[A_e^x] ≥ e^{b / |e|}` for all edges far from the root. -/
theorem eventually_le_edgeMoment {x b : ℝ} (h : (b : EReal) < lowerPhi P env x) :
    ∀ᶠ n in atTop, ∀ e, T.level e = n →
      ENNReal.ofReal (Real.exp (b / n)) ≤ edgeMoment P env x e := by
  filter_upwards [eventually_lt_of_lt_liminf h, eventually_ge_atTop 1] with n hn hn1 e he
  refine ofReal_exp_le_of_le_mul_log hn1 ?_
  have h1 : ⨅ e ∈ T.levelSet n, edgeLog P env x e ≤ edgeLog P env x e :=
    iInf₂_le (f := fun e (_ : e ∈ T.levelSet n) ↦ edgeLog P env x e) e (T.mem_levelSet.2 he)
  rw [edgeLog, he] at h1
  exact hn.le.trans h1

theorem lt_coe_sub_of_lt_sub {r x : ℝ} {y : EReal} (h : (r : EReal) < (x : EReal) - y) :
    y < ((x - r : ℝ) : EReal) := by
  induction y with
  | bot => exact EReal.bot_lt_coe _
  | top => simp at h
  | coe y =>
    have h1 : r < x - y := by exact_mod_cast h
    exact_mod_cast (by linarith : y < x - r)

/-- By Hölder's inequality, `φ̄(x) ≤ x φ̄(1)` for `0 < x < 1`. -/
theorem upperPhi_le_mul [IsProbabilityMeasure P] (h : IsRandomEnv P env) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : upperPhi P env x ≤ (x : EReal) * upperPhi P env 1 := by
  refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_
  have h1 : upperPhi P env 1 < ((c / x : ℝ) : EReal) := by
    generalize upperPhi P env 1 = y at hc
    induction y with
    | bot => exact EReal.bot_lt_coe _
    | top =>
      rw [EReal.coe_mul_top_of_pos hx0] at hc
      exact absurd hc (not_lt.2 le_top)
    | coe y =>
      have h2 : x * y < c := by exact_mod_cast hc
      exact_mod_cast (lt_div_iff₀ hx0).2 (by linarith)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt h1] with n hn
  refine iSup₂_le fun e he ↦ (edgeLog_le_mul h hx0 hx1 e).trans ?_
  have h2 : edgeLog P env 1 e ≤ ((c / x : ℝ) : EReal) :=
    (le_iSup₂ (f := fun e (_ : e ∈ T.levelSet n) ↦ edgeLog P env 1 e) e he).trans hn.le
  refine (mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hx0.le)).trans_eq ?_
  rw [← EReal.coe_mul]
  congr 1
  field_simp

theorem edgeLog_zero [IsProbabilityMeasure P] (e : V) : edgeLog P env 0 e = 0 := by
  simp [edgeLog, edgeMoment]

theorem upperPhi_zero [Infinite V] [IsProbabilityMeasure P] : upperPhi P env 0 = 0 := by
  have h1 : ∀ n, ⨆ e ∈ T.levelSet n, edgeLog P env 0 e = 0 := fun n ↦ by
    simp only [edgeLog_zero]
    exact biSup_const (T.levelSet_nonempty n)
  simp only [upperPhi, h1]
  exact limsup_const 0

theorem lowerPhi_zero [Infinite V] [IsProbabilityMeasure P] : lowerPhi P env 0 = 0 := by
  have h1 : ∀ n, ⨅ e ∈ T.levelSet n, edgeLog P env 0 e = 0 := fun n ↦ by
    simp only [edgeLog_zero]
    exact biInf_const (T.levelSet_nonempty n)
  simp only [lowerPhi, h1]
  exact liminf_const 0

/-- The choice of `λ` and `b` in the proof of recurrence: `λ ∈ (0, 1)` and
`φ̄(λ) < b < λ - br_r(𝒯)`. -/
theorem exists_exponent [Infinite V] [IsProbabilityMeasure P] (h : IsRandomEnv P env)
    (hq : (T.brr : EReal) < upperQ P env) : ∃ lam b : ℝ, 0 < lam ∧ lam < 1 ∧
      upperPhi P env lam < b ∧ (T.brr : EReal) < ((lam - b : ℝ) : EReal) := by
  simp only [upperQ, lt_iSup_iff] at hq
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := hq
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hx
  have hr0 : 0 < r := by
    have : (0 : EReal) < (r : EReal) := (EReal.coe_ennreal_nonneg _).trans_lt hr1
    exact_mod_cast this
  have hφ := lt_coe_sub_of_lt_sub hr2
  rcases hx0.eq_or_lt with rfl | hx0
  · -- `x = 0` is impossible
    rw [upperPhi_zero] at hφ
    have : (0 : ℝ) < 0 - r := by exact_mod_cast hφ
    linarith
  rcases hx1.eq_or_lt with rfl | hx1
  · -- for `x = 1` take `λ < 1` close to `1`
    obtain ⟨r', hr'1, hr'2⟩ := EReal.lt_iff_exists_real_btwn.1 hr1
    have hr'r : r' < r := by exact_mod_cast hr'2
    have hr'0 : 0 < r' := by
      have : (0 : EReal) < (r' : EReal) := (EReal.coe_ennreal_nonneg _).trans_lt hr'1
      exact_mod_cast this
    obtain ⟨lam, hlam1, hlam2⟩ := exists_between ((div_lt_one hr0).2 hr'r)
    have hlam0 : 0 < lam := (div_pos hr'0 hr0).trans hlam1
    have hlamr : r' < lam * r := (div_lt_iff₀ hr0).1 hlam1
    refine ⟨lam, lam - r', hlam0, hlam2, ?_, by rwa [sub_sub_cancel]⟩
    refine (upperPhi_le_mul h hlam0 hlam2).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hφ.le (by exact_mod_cast hlam0.le)).trans_lt ?_
    rw [← EReal.coe_mul]
    exact_mod_cast (by linarith : lam * (1 - r) < lam - r')
  · exact ⟨x, x - r, hx0, hx1, hφ, by rwa [sub_sub_cancel]⟩

end RWRETrees
