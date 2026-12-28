module

public import RWRETrees.Appendix.Stirling
public import RWRETrees.Main.Criterion
public import RWRETrees.RandomEnv.Limits
public import RWRETrees.Reinforced.PolyaUrn

/-! # The phase transition of the edge-reinforced random walk

* `errwLog x d`: the logarithm of `E[A_e^x]` for an edge `e = {v, u}` with `v = u⁻¹` and `δ(v) = d`.
* `errwS₁`, `errwS₂`: the terms `S_1` and `S_2`, with `log E[A_e^x] = S_1 + S_2 + O(δ(v)^3)`.
* `isBigO_errwLog`: the expansion `log E[A_e^x] = x (2x - 1) δ(v) + O(δ(v)^2)`.
* `errwThreshold β`: the number `q_β`.
* `IsERRW.recurrence_transience`: Theorem 1.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics
open scoped ENNReal Topology

namespace RWRETrees

/-! ### The expansion of the moments -/

/-- The logarithm of `E[A_e^x]` for an edge `e = {v, u}` with `v = u⁻¹` and `δ(v) = d`. -/
noncomputable def errwLog (x d : ℝ) : ℝ :=
  Real.log (Real.Gamma ((1 + d) / (2 * d) - x)) + Real.log (Real.Gamma (1 / (2 * d) + x)) -
    Real.log (Real.Gamma ((1 + d) / (2 * d))) - Real.log (Real.Gamma (1 / (2 * d)))

/-- The term `S_1` in the expansion of `log E[A_e^x]`. -/
noncomputable def errwS₁ (x d : ℝ) : ℝ :=
  (1 / (2 * d) - x) * Real.log ((1 + d) / (2 * d) - x) +
      ((1 - d) / (2 * d) + x) * Real.log (1 / (2 * d) + x) -
    1 / (2 * d) * Real.log ((1 + d) / (2 * d)) - (1 - d) / (2 * d) * Real.log (1 / (2 * d))

/-- The term `S_2` in the expansion of `log E[A_e^x]`. -/
noncomputable def errwS₂ (x d : ℝ) : ℝ :=
  1 / 6 * (d / (1 + (1 - 2 * x) * d) + d / (1 + 2 * x * d) - d / (1 + d) - d)

/-- For small `d > 0` the numbers `|c| d` are small. -/
theorem eventually_abs_mul_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, |c| * d ≤ ε := by
  have h1 : Tendsto (fun d : ℝ ↦ |c| * d) (𝓝[>] 0) (𝓝 (|c| * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h1
  exact (h1.eventually (gt_mem_nhds hε)).mono fun d hd ↦ hd.le

theorem half_le_one_add_mul {c d : ℝ} (hd : 0 < d) (h : |c| * d ≤ 1 / 2) : 1 / 2 ≤ 1 + c * d := by
  have h1 : |c * d| ≤ 1 / 2 := by rwa [abs_mul, abs_of_pos hd]
  linarith [(abs_le.1 h1).1]

/-- The Taylor expansion `log (1 + y) = y - y^2 / 2 + O(y^3)` for `y = c d` and `d → 0`. -/
theorem isBigO_log_one_add_mul (c : ℝ) :
    (fun d : ℝ ↦ Real.log (1 + c * d) - (c * d - c ^ 2 * d ^ 2 / 2)) =O[𝓝[>] 0] fun d ↦ d ^ 3 := by
  refine IsBigO.of_bound (2 * |c| ^ 3) ?_
  filter_upwards [eventually_abs_mul_le c one_half_pos, self_mem_nhdsWithin] with d hd (hd0 : 0 < d)
  have h6 : |-(c * d)| = |c| * d := by rw [abs_neg, abs_mul, abs_of_pos hd0]
  have h7 := Real.abs_log_sub_add_sum_range_le (x := -(c * d)) (by rw [h6]; linarith) 2
  rw [h6, sub_neg_eq_add] at h7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h7
  have h8 : 1 / 2 ≤ 1 - |c| * d := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < d ^ 3)]
  refine le_trans (le_of_eq ?_) (h7.trans ?_)
  · congr 1
    push_cast
    ring
  · rw [div_le_iff₀ (by linarith)]
    have h9 : 0 ≤ |c| ^ 3 * d ^ 3 := by positivity
    calc (|c| * d) ^ (2 + 1) = 2 * (|c| ^ 3 * d ^ 3) * (1 / 2) := by ring
      _ ≤ 2 * (|c| ^ 3 * d ^ 3) * (1 - |c| * d) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring

/-- The Taylor expansion `1 / (1 + y) = 1 - y + O(y^2)` for `y = c d` and `d → 0`. -/
theorem isBigO_one_div_one_add_mul (c : ℝ) :
    (fun d : ℝ ↦ 1 / (1 + c * d) - (1 - c * d)) =O[𝓝[>] 0] fun d ↦ d ^ 2 := by
  refine IsBigO.of_bound (2 * c ^ 2) ?_
  filter_upwards [eventually_abs_mul_le c one_half_pos, self_mem_nhdsWithin] with d hd (hd0 : 0 < d)
  have h1 := half_le_one_add_mul hd0 hd
  have h2 : 1 / (1 + c * d) - (1 - c * d) = c ^ 2 * d ^ 2 / (1 + c * d) := by
    have : 1 + c * d ≠ 0 := by linarith
    field_simp
    ring
  rw [h2, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ c ^ 2 * d ^ 2 := by positivity
  nlinarith

/-- The error terms in Stirling's approximation are `O(d^3)`. -/
theorem isBigO_stirlingError (c : ℝ) :
    (fun d : ℝ ↦ stirlingError ((1 + c * d) / (2 * d))) =O[𝓝[>] 0] fun d ↦ d ^ 3 := by
  refine IsBigO.of_bound 192 ?_
  filter_upwards [eventually_abs_mul_le c one_half_pos, eventually_abs_mul_le 1 (by norm_num : (0 : ℝ) < 1 / 8),
    self_mem_nhdsWithin] with d hd hd1 (hd0 : 0 < d)
  rw [abs_one, one_mul] at hd1
  have h1 := half_le_one_add_mul hd0 hd
  have h2 : 1 / (4 * d) ≤ (1 + c * d) / (2 * d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 2 ≤ 1 / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (abs_stirlingError_le (h3.trans h2)).trans ?_
  calc 3 / ((1 + c * d) / (2 * d)) ^ 3 ≤ 3 / (1 / (4 * d)) ^ 3 := by gcongr
    _ = 192 * d ^ 3 := by
      field_simp
      norm_num

/-- `log E[A_e^x] = S_1 + S_2 + O(δ(v)^3)`, by Stirling's approximation. -/
theorem isBigO_errwLog_sub (x : ℝ) :
    (fun d ↦ errwLog x d - (errwS₁ x d + errwS₂ x d)) =O[𝓝[>] 0] fun d ↦ d ^ 3 := by
  have h1 := (((isBigO_stirlingError (1 - 2 * x)).add (isBigO_stirlingError (2 * x))).sub
    (isBigO_stirlingError 1)).sub (isBigO_stirlingError 0)
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_abs_mul_le (1 - 2 * x) one_half_pos, eventually_abs_mul_le (2 * x) one_half_pos,
    self_mem_nhdsWithin] with d hd1 hd2 (hd : 0 < d)
  have h2 := half_le_one_add_mul hd hd1
  have h3 := half_le_one_add_mul hd hd2
  have h2' : 1 + (1 - 2 * x) * d ≠ 0 := by linarith
  have h3' : 1 + 2 * x * d ≠ 0 := by linarith
  -- the arguments of the Gamma function
  have e1 : (1 + (1 - 2 * x) * d) / (2 * d) = (1 + d) / (2 * d) - x := by
    field_simp
    ring
  have e2 : (1 + 2 * x * d) / (2 * d) = 1 / (2 * d) + x := by field_simp
  have e3 : (1 + 1 * d) / (2 * d) = (1 + d) / (2 * d) := by rw [one_mul]
  have e4 : (1 + 0 * d) / (2 * d) = 1 / (2 * d) := by rw [zero_mul, add_zero]
  -- the coefficients of the logarithms
  have f1 : (1 + d) / (2 * d) - x - 1 / 2 = 1 / (2 * d) - x := by
    field_simp
    ring
  have f2 : 1 / (2 * d) + x - 1 / 2 = (1 - d) / (2 * d) + x := by
    field_simp
    ring
  have f3 : (1 + d) / (2 * d) - 1 / 2 = 1 / (2 * d) := by
    field_simp
    ring
  have f4 : 1 / (2 * d) - 1 / 2 = (1 - d) / (2 * d) := by field_simp
  -- the terms of `S_2`
  have g1 : 1 / (12 * ((1 + d) / (2 * d) - x)) = 1 / 6 * (d / (1 + (1 - 2 * x) * d)) := by
    rw [← e1]
    field_simp
    norm_num
  have g2 : 1 / (12 * (1 / (2 * d) + x)) = 1 / 6 * (d / (1 + 2 * x * d)) := by
    rw [← e2]
    field_simp
    norm_num
  have g3 : 1 / (12 * ((1 + d) / (2 * d))) = 1 / 6 * (d / (1 + d)) := by
    field_simp
    norm_num
  have g4 : 1 / (12 * (1 / (2 * d))) = 1 / 6 * d := by
    field_simp
    norm_num
  rw [e1, e2, e3, e4]
  simp only [stirlingError, errwLog, errwS₁, errwS₂]
  rw [f1, f2, f3, f4, g1, g2, g3, g4]
  ring

/-- The terms in `S_1` as single fractions. -/
theorem errwS₁_eq {x d : ℝ} (hd : 0 < d) (h1 : 0 < 1 + (1 - 2 * x) * d) (h2 : 0 < 1 + 2 * x * d) :
    errwS₁ x d = (1 - 2 * x * d) / (2 * d) * Real.log (1 + (1 - 2 * x) * d) +
      (1 + (2 * x - 1) * d) / (2 * d) * Real.log (1 + 2 * x * d) - 1 / (2 * d) * Real.log (1 + d) := by
  have e1 : (1 + d) / (2 * d) - x = (1 + (1 - 2 * x) * d) / (2 * d) := by
    field_simp
    ring
  have e2 : 1 / (2 * d) + x = (1 + 2 * x * d) / (2 * d) := by field_simp
  have h3 : 2 * d ≠ 0 := by positivity
  have h4 : 1 + d ≠ 0 := by positivity
  rw [errwS₁, e1, e2, Real.log_div h1.ne' h3, Real.log_div h2.ne' h3, Real.log_div h4 h3,
    Real.log_div one_ne_zero h3, Real.log_one]
  field_simp
  ring

/-- `S_1 = x (2x - 1) δ(v) + O(δ(v)^2)`. -/
theorem isBigO_errwS₁_sub (x : ℝ) :
    (fun d ↦ errwS₁ x d - x * (2 * x - 1) * d) =O[𝓝[>] 0] fun d ↦ d ^ 2 := by
  have hbdd : ∀ c : ℝ, (fun d : ℝ ↦ 1 + c * d) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := fun c ↦ by
    have h1 : Tendsto (fun d : ℝ ↦ 1 + c * d) (𝓝[>] 0) (𝓝 (1 + c * 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact h1.isBigO_one ℝ
  -- the error terms of the three logarithms
  have h1 := (((hbdd (-(2 * x))).mul (isBigO_log_one_add_mul (1 - 2 * x))).add
    ((hbdd (2 * x - 1)).mul (isBigO_log_one_add_mul (2 * x)))).sub
      ((hbdd 0).mul (isBigO_log_one_add_mul 1))
  have h2 : (fun d : ℝ ↦ 1 / 2 * d⁻¹) =O[𝓝[>] 0] fun d ↦ d⁻¹ := isBigO_const_mul_self _ _ _
  have h3 : (fun d : ℝ ↦ x * (1 - 2 * x) / 2 * d ^ 2) =O[𝓝[>] 0] fun d ↦ d ^ 2 :=
    isBigO_const_mul_self _ _ _
  have h4 := (h2.mul h1).congr' (g₂ := fun d ↦ d ^ 2) EventuallyEq.rfl (by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    field_simp)
  refine (h3.add h4).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_abs_mul_le (1 - 2 * x) one_half_pos, eventually_abs_mul_le (2 * x) one_half_pos,
    self_mem_nhdsWithin] with d hd1 hd2 (hd : 0 < d)
  have h5 := half_le_one_add_mul hd hd1
  have h6 := half_le_one_add_mul hd hd2
  rw [errwS₁_eq hd (by linarith) (by linarith), one_mul]
  field_simp
  ring

/-- `S_2 = O(δ(v)^3)`. -/
theorem isBigO_errwS₂ (x : ℝ) : errwS₂ x =O[𝓝[>] 0] fun d ↦ d ^ 3 := by
  have h1 := ((isBigO_one_div_one_add_mul (1 - 2 * x)).add (isBigO_one_div_one_add_mul (2 * x))).sub
    (isBigO_one_div_one_add_mul 1)
  have h2 : (fun d : ℝ ↦ 1 / 6 * d) =O[𝓝[>] 0] fun d ↦ d := isBigO_const_mul_self _ _ _
  refine (h2.mul h1).congr (fun d ↦ ?_) fun d ↦ by ring
  rw [errwS₂]
  ring

/-- **The expansion of the moments**: `log E[A_e^x] = x (2x - 1) δ(v) + O(δ(v)^2)` as `δ(v) → 0`. -/
theorem isBigO_errwLog (x : ℝ) :
    (fun d ↦ errwLog x d - x * (2 * x - 1) * d) =O[𝓝[>] 0] fun d ↦ d ^ 2 := by
  have h1 : (fun d : ℝ ↦ d ^ 3) =O[𝓝[>] 0] fun d ↦ d ^ 2 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_abs_mul_le 1 one_pos, self_mem_nhdsWithin] with d hd (hd0 : 0 < d)
    rw [abs_one, one_mul] at hd
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_of_le_one hd0.le hd (by norm_num)
  have h2 := (((isBigO_errwLog_sub x).trans h1).add (isBigO_errwS₁_sub x)).add ((isBigO_errwS₂ x).trans h1)
  exact h2.congr_left fun d ↦ by ring

theorem tendsto_errwLog_div (x : ℝ) :
    Tendsto (fun d ↦ errwLog x d / d) (𝓝[>] 0) (𝓝 (x * (2 * x - 1))) := by
  have h1 : (fun d : ℝ ↦ d⁻¹) =O[𝓝[>] 0] fun d ↦ d⁻¹ := isBigO_refl _ _
  have h2 : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 := ((isBigO_errwLog x).mul h1).trans_tendsto (h2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    field_simp))
  have h4 := h3.const_add (x * (2 * x - 1))
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  field_simp
  ring

/-! ### The threshold -/

/-- The number `q_β`: `1 - β` if `β ≤ 1/3`, and `(1 + β)^2 / (8 β)` if `β > 1/3`. -/
noncomputable def errwThreshold (β : ℝ) : ℝ := if β ≤ 1 / 3 then 1 - β else (1 + β) ^ 2 / (8 * β)

theorem errwThreshold_pos {β : ℝ} (hβ : 0 < β) : 0 < errwThreshold β := by
  rw [errwThreshold]
  split_ifs with h
  · linarith
  · positivity

/-- `sup_{x ∈ [0, 1]} (x - β x (2x - 1)) = q_β`. -/
theorem iSup_sub_eq_errwThreshold {β : ℝ} (hβ : 0 < β) :
    ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - ((β * (x * (2 * x - 1)) : ℝ) : EReal)) =
      (errwThreshold β : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff, errwThreshold]
    split_ifs with h
    · have h1 : 0 ≤ (1 - x) * (1 - β - 2 * β * x) := by
        refine mul_nonneg (by linarith [hx.2]) ?_
        nlinarith [hx.1, hx.2]
      linarith
    · have h1 : (1 + β) ^ 2 / (8 * β) - (x - β * (x * (2 * x - 1))) =
          2 * β * (x - (1 + β) / (4 * β)) ^ 2 := by
        field_simp
        ring
      have h2 : 0 ≤ 2 * β * (x - (1 + β) / (4 * β)) ^ 2 := by positivity
      linarith
  · rw [errwThreshold]
    split_ifs with h
    · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) ↦
        ((x : EReal) - ((β * (x * (2 * x - 1)) : ℝ) : EReal))) 1 ⟨zero_le_one, le_rfl⟩)
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    · push Not at h
      have h1 : (1 + β) / (4 * β) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]
        linarith
      refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) ↦
        ((x : EReal) - ((β * (x * (2 * x - 1)) : ℝ) : EReal))) _ h1)
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
      field_simp
      ring

/-! ### Theorem 1.5 -/

variable {V : Type*} {T : RootedTree V} {δ : V → ℝ} {β : ℝ}

/-- Under the assumption of Theorem 1.5, `δ(v) → 0` as `|v| → ∞`. -/
theorem tendsto_delta_zero (hδ : ∀ v, 0 < δ v)
    (hlim : Tendsto (fun v ↦ T.level v * δ v) (comap T.level atTop) (𝓝 β)) :
    Tendsto δ (comap T.level atTop) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδ⟩
  have h1 := hlim.mul (tendsto_inv_atTop_zero.comp (tendsto_level_atTop (T := T)))
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [(tendsto_level_atTop (T := T)).eventually (eventually_gt_atTop 0)] with v hv
  simp only [Function.comp_apply]
  field_simp

/-- Under the assumption of Theorem 1.5, `|e| log E[A_e^x] → β x (2x - 1)` as `|e| → ∞`. -/
theorem tendsto_edgeLog_errw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {env : Ω → Env T}
    (hδ : ∀ v, 0 < δ v) (hlim : Tendsto (fun v ↦ T.level v * δ v) (comap T.level atTop) (𝓝 β))
    (henv : IsDirichletEnv P env (errwParam T δ)) (x : ℝ) :
    Tendsto (edgeLog P env x) (comap T.level atTop) (𝓝 ((β * (x * (2 * x - 1)) : ℝ) : EReal)) := by
  have h0 := tendsto_delta_zero hδ hlim
  have h1 : Tendsto (fun v ↦ T.level v * δ v + δ v) (comap T.level atTop) (𝓝 β) := by
    have h2 := hlim.add (tendsto_nhdsWithin_iff.1 h0).1
    rwa [add_zero] at h2
  have h2 : Tendsto (fun e ↦ (T.level (T.parent e) * δ (T.parent e) + δ (T.parent e)) *
      (errwLog x (δ (T.parent e)) / δ (T.parent e))) (comap T.level atTop)
      (𝓝 (β * (x * (2 * x - 1)))) :=
    (h1.mul ((tendsto_errwLog_div x).comp h0)).comp tendsto_parent
  refine ((continuous_coe_real_ereal.tendsto _).comp h2).congr' ?_
  -- the condition `-1 / (2 δ) < x < (1 + δ) / (2 δ)` holds far from the root
  have h3 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / (2 * (|x| + 1)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  filter_upwards [tendsto_parent.eventually (h0.eventually h3), eventually_parent_ne_root,
    tendsto_comap.eventually (eventually_ge_atTop 1)] with e hd hp hl
  have hd0 := hδ (T.parent e)
  set d := δ (T.parent e) with hddef
  have he0 : e ≠ T.root := fun h ↦ hp (by rw [h, T.parent_root])
  have h4 : |x| < 1 / (2 * d) := by
    rw [lt_div_iff₀ (by positivity)] at hd ⊢
    nlinarith [abs_nonneg x]
  have h5 := abs_lt.1 h4
  have h6 : 1 / (2 * d) < (1 + d) / (2 * d) := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hc := errwParam_child (δ := δ) (T.mem_children_parent he0)
  have hp' := errwParam_parent (T := T) (δ := δ) (T.parent e)
  rw [← hddef] at hc hp'
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < 1 / (2 * d) + x)
  have hG2 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 / (2 * d))
  have hG3 := Real.Gamma_pos_of_pos (by linarith : 0 < (1 + d) / (2 * d) - x)
  have hG4 := Real.Gamma_pos_of_pos (by positivity : 0 < (1 + d) / (2 * d))
  have h7 : edgeMoment P env x e = ENNReal.ofReal (Real.Gamma (1 / (2 * d) + x) /
      Real.Gamma (1 / (2 * d)) * (Real.Gamma ((1 + d) / (2 * d) - x) /
        Real.Gamma ((1 + d) / (2 * d)))) := by
    rw [henv.edgeMoment_eq (fun v u _ ↦ errwParam_pos hδ v u) hp (by rw [hc]; linarith)
      (by rw [hp']; linarith), hc, hp']
  have h8 : (T.level (T.parent e) : ℝ) + 1 = T.level e := by
    exact_mod_cast T.level_parent_add_one he0
  rw [Function.comp_apply, edgeLog, h7, ENNReal.log_ofReal_of_pos (by positivity),
    ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
    Real.log_mul (by positivity) (by positivity), Real.log_div hG1.ne' hG2.ne',
    Real.log_div hG3.ne' hG4.ne', ← h8]
  have h9 : ((T.level (T.parent e) : ℝ) * d + d) * (errwLog x d / d) =
      (T.level (T.parent e) + 1) * errwLog x d := by
    field_simp
  refine h9.trans ?_
  rw [errwLog]
  ring

variable [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → V}

/-- **Theorem 1.5.** Assume that `max_{|v| = n} |n δ(v) - β| → 0` for some `β > 0`. Then the
edge-reinforced random walk `Y` is almost surely recurrent if `br_r(𝒯) < q_β`, and it is almost surely
transient if `br_r(𝒯) > q_β`. -/
theorem IsERRW.recurrence_transience (hY : IsERRW T δ μ Y) (hδ : ∀ v, 0 < δ v) (hβ : 0 < β)
    (hlim : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n → |n * δ v - β| ≤ ε) :
    (T.brr < ENNReal.ofReal (errwThreshold β) → ∀ᵐ x ∂μ, ∀ u, ∃ᶠ n in atTop, Y n x = u) ∧
    (ENNReal.ofReal (errwThreshold β) < T.brr → ∀ᵐ x ∂μ, ∀ u, ∀ᶠ n in atTop, Y n x ≠ u) := by
  have := T.countable
  have hlim' : Tendsto (fun v ↦ T.level v * δ v) (comap T.level atTop) (𝓝 β) := by
    refine tendsto_level_iff.2 fun ε hε ↦ (hlim ε hε).mono fun n hn v hv ↦ ?_
    rw [hv]
    exact hn v hv
  -- the walk is a random walk in a Dirichlet environment
  obtain ⟨P, hP, henv⟩ := exists_isDirichletEnv T (a := errwParam T δ) fun v u _ ↦
    errwParam_pos hδ v u
  have h1 := henv.toIsRandomEnv.sharp_criterion
    (φ := fun x ↦ ((β * (x * (2 * x - 1)) : ℝ) : EReal)) (fun x _ ↦ EReal.coe_lt_top _) fun x _ ↦
      ⟨lowerPhi_eq_of_tendsto (tendsto_edgeLog_errw hδ hlim' henv x),
        upperPhi_eq_of_tendsto (tendsto_edgeLog_errw hδ hlim' henv x)⟩
  have h2 : (errwThreshold β : EReal) = ((ENNReal.ofReal (errwThreshold β) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (errwThreshold_pos hβ).le]
  rw [iSup_sub_eq_errwThreshold hβ, h2, EReal.coe_ennreal_lt_coe_ennreal_iff,
    EReal.coe_ennreal_lt_coe_ennreal_iff] at h1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact hY.ae_of_ae_env hδ henv measurableSet_forall_frequently
      ((h1.2 h).mono fun x hx ↦ hx T.root)
  · exact hY.ae_of_ae_env hδ henv measurableSet_forall_eventually
      ((h1.1 h).mono fun x hx ↦ hx T.root)

end RWRETrees
