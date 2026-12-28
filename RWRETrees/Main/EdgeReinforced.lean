module

public import RWRETrees.Appendix.Stirling
public import RWRETrees.Main.Criterion
public import RWRETrees.RandomEnv.Limits
public import RWRETrees.Reinforced.EdgeReinforced

/-! # The phase transition of the edge-reinforced random walk

* `errwLog x d`: the logarithm of `E[A_e^x]` for an edge `e = {v, u}` with `v = u⁻¹` and `δ(v) = d`.
* `tendsto_errwLog_div`: the expansion `log E[A_e^x] = x (2x - 1) δ(v) + o(δ(v))`.
* `errwThreshold β`: the number `q_β`.
* `IsERRW.recurrence_transience`: Theorem 1.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

/-! ### The expansion of the moments -/

/-- The logarithm of `E[A_e^x]` for an edge `e = {v, u}` with `v = u⁻¹` and `δ(v) = d`. -/
noncomputable def errwLog (x d : ℝ) : ℝ :=
  Real.log (Real.Gamma ((1 + d) / (2 * d) - x)) + Real.log (Real.Gamma (1 / (2 * d) + x)) -
    Real.log (Real.Gamma ((1 + d) / (2 * d))) - Real.log (Real.Gamma (1 / (2 * d)))

/-- The Taylor expansion `log (1 + y) = y - y^2 / 2 + O(y^3)` for `y = c d` and `d → 0`. -/
theorem tendsto_log_one_add_mul (c : ℝ) :
    Tendsto (fun d : ℝ ↦ (Real.log (1 + c * d) - (c * d - c ^ 2 * d ^ 2 / 2)) / d ^ 2) (𝓝[>] 0)
      (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ ↦ |c| ^ 3 * d / (1 - |c| * d)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun d : ℝ ↦ |c| ^ 3 * d / (1 - |c| * d)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have h3 : Tendsto (fun d : ℝ ↦ |c| ^ 3 * d / (1 - |c| * d)) (𝓝[>] 0)
        (𝓝 (|c| ^ 3 * 0 / (1 - |c| * 0))) := h2.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h3
  have h4 : ∀ᶠ d : ℝ in 𝓝[>] 0, |c| * d < 1 := by
    have h5 : Tendsto (fun d : ℝ ↦ |c| * d) (𝓝[>] 0) (𝓝 (|c| * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h5
    exact h5.eventually (gt_mem_nhds zero_lt_one)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h4, self_mem_nhdsWithin] with d hd (hd0 : 0 < d)
  have h6 : |-(c * d)| = |c| * d := by rw [abs_neg, abs_mul, abs_of_pos hd0]
  have h7 := Real.abs_log_sub_add_sum_range_le (x := -(c * d)) (by rwa [h6]) 2
  rw [h6, sub_neg_eq_add] at h7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h7
  have h8 : 0 < 1 - |c| * d := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < d ^ 2), div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (h7.trans (le_of_eq ?_))
  · congr 1
    push_cast
    ring
  · field_simp
    ring

/-- The error terms in Stirling's approximation are `O(d^3)`. -/
theorem tendsto_stirlingError_div (c c' : ℝ) :
    Tendsto (fun d : ℝ ↦ stirlingError ((1 + c * d) / (2 * d) + c') / d) (𝓝[>] 0) (𝓝 0) := by
  set w : ℝ → ℝ := fun d ↦ (1 + c * d) / 2 + c' * d with hw
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h1 : Continuous w := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hw] using h2
  have hz : ∀ d : ℝ, 0 < d → (1 + c * d) / (2 * d) + c' = w d / d := fun d hd ↦ by
    simp only [hw]
    field_simp
  have hd0 : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun d ↦ 3 * d ^ 2 / w d ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun d ↦ 3 * d ^ 2 / w d ^ 3) (𝓝[>] 0) (𝓝 (3 * 0 ^ 2 / (1 / 2) ^ 3)) :=
      ((hd0.pow 2).const_mul 3).div (hw0.pow 3) (by norm_num)
    rwa [show (3 * 0 ^ 2 / (1 / 2) ^ 3 : ℝ) = 0 by norm_num] at h2
  have h3 : ∀ᶠ d in 𝓝[>] 0, 1 / 4 < w d := hw0.eventually (lt_mem_nhds (by norm_num))
  have h4 : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 8 := hd0.eventually (gt_mem_nhds (by norm_num))
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h3, h4, self_mem_nhdsWithin] with d hd1 hd2 (hd3 : 0 < d)
  have hw1 : 0 < w d := by linarith
  have h5 : 2 ≤ w d / d := by
    rw [le_div_iff₀ hd3]
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hd3, hz d hd3, div_le_iff₀ hd3]
  refine (abs_stirlingError_le h5).trans (le_of_eq ?_)
  field_simp

/-- **The expansion of the moments**: `log E[A_e^x] = x (2x - 1) δ(v) + o(δ(v))` as `δ(v) → 0`. -/
theorem tendsto_errwLog_div (x : ℝ) :
    Tendsto (fun d ↦ errwLog x d / d) (𝓝[>] 0) (𝓝 (x * (2 * x - 1))) := by
  have hd0 : Tendsto (fun d : ℝ ↦ d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlin : ∀ c : ℝ, Tendsto (fun d : ℝ ↦ 1 + c * d) (𝓝[>] 0) (𝓝 1) := fun c ↦ by
    have h1 := (hd0.const_mul c).const_add 1
    simpa using h1
  -- the terms of `S_1 / d`
  set r : ℝ → ℝ → ℝ := fun c d ↦ (Real.log (1 + c * d) - (c * d - c ^ 2 * d ^ 2 / 2)) / d ^ 2 with hr
  have hS1 : Tendsto (fun d : ℝ ↦ x * (2 * x - 1) + x * (1 - 2 * x) / 2 * d +
      ((1 + -(2 * x) * d) * r (1 - 2 * x) d + (1 + (2 * x - 1) * d) * r (2 * x) d - r 1 d) / 2)
      (𝓝[>] 0) (𝓝 (x * (2 * x - 1))) := by
    have h1 : Tendsto (fun d : ℝ ↦ x * (2 * x - 1) + x * (1 - 2 * x) / 2 * d +
        ((1 + -(2 * x) * d) * r (1 - 2 * x) d + (1 + (2 * x - 1) * d) * r (2 * x) d - r 1 d) / 2)
        (𝓝[>] 0) (𝓝 (x * (2 * x - 1) + x * (1 - 2 * x) / 2 * 0 + (1 * 0 + 1 * 0 - 0) / 2)) :=
      ((hd0.const_mul (x * (1 - 2 * x) / 2)).const_add (x * (2 * x - 1))).add
        (((((hlin (-(2 * x))).mul (tendsto_log_one_add_mul (1 - 2 * x))).add
          ((hlin (2 * x - 1)).mul (tendsto_log_one_add_mul (2 * x)))).sub
            (tendsto_log_one_add_mul 1)).div_const 2)
    rwa [show x * (2 * x - 1) + x * (1 - 2 * x) / 2 * 0 + (1 * 0 + 1 * 0 - 0) / 2 =
      x * (2 * x - 1) by ring] at h1
  -- the terms of `S_2 / d`
  have hS2 : Tendsto (fun d : ℝ ↦ (1 / (1 + (1 - 2 * x) * d) + 1 / (1 + 2 * x * d) -
      1 / (1 + 1 * d) - 1) / 6) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ∀ c : ℝ, Tendsto (fun d : ℝ ↦ 1 / (1 + c * d)) (𝓝[>] 0) (𝓝 1) := fun c ↦ by
      have h2 : Tendsto (fun d : ℝ ↦ 1 / (1 + c * d)) (𝓝[>] 0) (𝓝 (1 / 1)) :=
        tendsto_const_nhds.div (hlin c) one_ne_zero
      rwa [div_one] at h2
    have h3 : Tendsto (fun d : ℝ ↦ (1 / (1 + (1 - 2 * x) * d) + 1 / (1 + 2 * x * d) -
        1 / (1 + 1 * d) - 1) / 6) (𝓝[>] 0) (𝓝 ((1 + 1 - 1 - 1) / 6)) :=
      ((((h1 (1 - 2 * x)).add (h1 (2 * x))).sub (h1 1)).sub_const 1).div_const 6
    rwa [show ((1 + 1 - 1 - 1) / 6 : ℝ) = 0 by norm_num] at h3
  -- the error terms in Stirling's approximation
  have hE := ((((tendsto_stirlingError_div 1 (-x)).add (tendsto_stirlingError_div 0 x)).sub
    (tendsto_stirlingError_div 1 0)).sub (tendsto_stirlingError_div 0 0))
  have h1 := (hS1.add hS2).add hE
  rw [show x * (2 * x - 1) + 0 + (0 + 0 - 0 - 0) = x * (2 * x - 1) by ring] at h1
  refine h1.congr' ?_
  have hpos : ∀ c : ℝ, ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < 1 + c * d := fun c ↦
    (hlin c).eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos (1 - 2 * x), hpos (2 * x), hpos 1, self_mem_nhdsWithin] with d h2 h3 h4
    (hd : 0 < d)
  -- the logarithms of the arguments of the Gamma function
  have hz1 : (1 + d) / (2 * d) - x = (1 + (1 - 2 * x) * d) / (2 * d) := by
    field_simp
    ring
  have hz2 : 1 / (2 * d) + x = (1 + 2 * x * d) / (2 * d) := by
    field_simp
  have hz3 : (1 + d) / (2 * d) = (1 + 1 * d) / (2 * d) := by rw [one_mul]
  have hz4 : 1 / (2 * d) = (1 + 0 * d) / (2 * d) := by rw [zero_mul, add_zero]
  have hlog : ∀ c : ℝ, 0 < 1 + c * d → Real.log ((1 + c * d) / (2 * d)) =
      r c d * d ^ 2 + (c * d - c ^ 2 * d ^ 2 / 2) - Real.log (2 * d) := fun c hc ↦ by
    rw [Real.log_div hc.ne' (by positivity), hr]
    field_simp
    ring
  have hG : ∀ z : ℝ, Real.log (Real.Gamma z) = stirlingError z + ((z - 1 / 2) * Real.log z - z +
      Real.log (2 * Real.pi) / 2 + 1 / (12 * z)) := fun z ↦ by
    rw [stirlingError]
    ring
  have hr0 : r 0 d = 0 := by simp [hr]
  have he1 : (1 + 1 * d) / (2 * d) + -x = (1 + (1 - 2 * x) * d) / (2 * d) := by
    rw [← hz1, one_mul]
    ring
  have he2 : (1 + 0 * d) / (2 * d) + x = (1 + 2 * x * d) / (2 * d) := by
    rw [← hz2, zero_mul, add_zero]
  rw [errwLog, hz1, hz2, hz3, hz4, hG, hG, hG ((1 + 1 * d) / (2 * d)), hG ((1 + 0 * d) / (2 * d)),
    hlog _ h2, hlog _ h3, hlog _ h4, hlog 0 (by linarith), hr0, he1, he2, add_zero, add_zero]
  have h2' := h2.ne'
  have h3' := h3.ne'
  have h4' := h4.ne'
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
