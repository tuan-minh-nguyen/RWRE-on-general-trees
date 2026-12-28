module

public import RWRETrees.Main.Criterion
public import RWRETrees.Reinforced.ComparisonWalks
public import RWRETrees.Reinforced.NonExplosion
public import RWRETrees.Reinforced.VertexExistence

/-! # The phase transition of the vertex-reinforced jump process

* `tendsto_weight_div_level`: the limit (62), `ℓ_v ℓ_{v⁻¹} / |v| → γ^2`.
* `isBigO_log_edgeMoment_truncEnv`: `log E[A_e^x] = x / |e| + x (2 x - 1) / (ℓ_v ℓ_{v⁻¹}) + O(1 / |e|^2)`
  for the comparison walks.
* `tendsto_edgeLog_truncEnv`: `|e| log E[A_e^x] → x + x (2 x - 1) / γ^2` for the comparison walks.
* `IsVRJP.recurrence_transience`: Theorem 1.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {ℓ : V → ℝ} {γ : ℝ}

/-! ### Limits over the levels -/

/-- The Taylor expansion `log (1 + y) = y + O(y^2)` as `y → 0`. -/
theorem isBigO_log_one_add_sub : (fun y : ℝ ↦ Real.log (1 + y) - y) =O[𝓝 0] fun y ↦ y ^ 2 := by
  refine IsBigO.of_bound 2 ?_
  have h1 : ∀ᶠ y : ℝ in 𝓝 0, |y| < 1 / 2 := by
    have h2 : Tendsto (fun y : ℝ ↦ |y|) (𝓝 0) (𝓝 |0|) := continuous_abs.tendsto 0
    rw [abs_zero] at h2
    exact h2.eventually (gt_mem_nhds one_half_pos)
  filter_upwards [h1] with y hy
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 1
  rw [abs_neg, sub_neg_eq_add] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg y)]
  refine le_trans (le_of_eq ?_) (h2.trans ?_)
  · congr 1
    push_cast
    ring
  · rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg y]

theorem tendsto_level_parent_div :
    Tendsto (fun v ↦ (T.level (T.parent v) : ℝ) / T.level v) (comap T.level atTop) (𝓝 1) := by
  have h1 : Tendsto (fun v ↦ 1 - ((T.level v : ℝ))⁻¹) (comap T.level atTop) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_level_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 1)] with v hv
  have h2 := T.level_parent_add_one (T.level_pos_iff.1 hv)
  have h3 : (T.level v : ℝ) = T.level (T.parent v) + 1 := by exact_mod_cast h2.symm
  have h4 : (T.level v : ℝ) ≠ 0 := by
    have : (0 : ℝ) < T.level v := by exact_mod_cast hv
    exact this.ne'
  field_simp
  linarith

/-- **The limit (62)**: `ℓ_v ℓ_{v⁻¹} / |v| → γ^2`. -/
theorem tendsto_weight_div_level
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) :
    Tendsto (fun v ↦ ℓ v * ℓ (T.parent v) / T.level v) (comap T.level atTop) (𝓝 (γ ^ 2)) := by
  have h1 := (hlim.mul (hlim.comp tendsto_parent)).mul
    ((Real.continuous_sqrt.tendsto 1).comp (tendsto_level_parent_div (T := T)))
  rw [Real.sqrt_one, mul_one, ← sq] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_parent_ne_root (T := T)] with v hv
  have hv0 : v ≠ T.root := fun h ↦ hv (by rw [h, T.parent_root])
  have h2 : (0 : ℝ) < T.level v := by exact_mod_cast T.level_pos_iff.2 hv0
  have h3 : (0 : ℝ) < T.level (T.parent v) := by exact_mod_cast T.level_pos_iff.2 hv
  have h4 := (Real.sqrt_pos.2 h2).ne'
  have h5 := (Real.sqrt_pos.2 h3).ne'
  simp only [Function.comp_apply]
  rw [Real.sqrt_div h3.le]
  have h6 : √(T.level v : ℝ) * √(T.level v : ℝ) = T.level v := Real.mul_self_sqrt h2.le
  have key : ∀ a b s t L : ℝ, s ≠ 0 → t ≠ 0 → s * s = L → a / s * (b / t) * (t / s) * L = a * b := by
    intro a b s t L hs ht hL
    rw [← hL]
    field_simp
  rw [eq_div_iff h2.ne']
  exact key _ _ _ _ _ h4 h5 h6

/-- A positive function on the edges with a positive limit is bounded from above and from below. -/
theorem exists_bounds_of_tendsto {f : V → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ v, v ≠ T.root → 0 < f v)
    (h : Tendsto f (comap T.level atTop) (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, v ≠ T.root → f v ≤ C ∧ 1 ≤ C * f v := by
  classical
  have h1 := (h.eventually (gt_mem_nhds (by linarith : c < 2 * c))).and
    (h.eventually (lt_mem_nhds (half_lt_self hc)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_level_iff.1 h1)
  set s := (T.finite_level_lt N).toFinset with hs
  refine ⟨2 * c + 2 / c + ∑ v ∈ s, (|f v| + |f v|⁻¹), by positivity, fun v hv ↦ ?_⟩
  have hfv := hf v hv
  have hsum : 0 ≤ ∑ v ∈ s, (|f v| + |f v|⁻¹) := by positivity
  by_cases hvN : T.level v < N
  · have h2 : |f v| + |f v|⁻¹ ≤ ∑ v ∈ s, (|f v| + |f v|⁻¹) :=
      Finset.single_le_sum (f := fun v ↦ |f v| + |f v|⁻¹) (fun v _ ↦ by positivity)
        ((T.finite_level_lt N).mem_toFinset.2 hvN)
    rw [abs_of_pos hfv] at h2
    have h3 : 0 < (f v)⁻¹ := inv_pos.2 hfv
    have h4 : 0 < 2 * c + 2 / c := by positivity
    refine ⟨by linarith, ?_⟩
    calc 1 = (f v)⁻¹ * f v := (inv_mul_cancel₀ hfv.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hfv.le
  · obtain ⟨h2, h3⟩ := hN (T.level v) (not_lt.1 hvN) v rfl
    have h4 : 0 < 2 / c := by positivity
    refine ⟨by linarith, ?_⟩
    calc 1 = 2 / c * (c / 2) := by field_simp
      _ ≤ 2 / c * f v := mul_le_mul_of_nonneg_left h3.le h4.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hfv.le

/-! ### The exponents of the comparison walks -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : Ω → V → ℝ} {m : ℝ → ℝ}
  {hT : ∀ v, (T.nbrs v).Nonempty} {hm : IsTruncation m}

/-- The parameters `ℓ_v ℓ_{v⁻¹}` tend to infinity, and `1 / (ℓ_v ℓ_{v⁻¹}) = O(1 / |v|)`, by (62). -/
theorem tendsto_weight_atTop (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) :
    Tendsto (fun v ↦ ℓ v * ℓ (T.parent v)) (comap T.level atTop) atTop ∧
      (fun v ↦ (ℓ v * ℓ (T.parent v))⁻¹) =O[comap T.level atTop] fun v ↦ ((T.level v : ℝ))⁻¹ := by
  have hlev : Tendsto (fun v ↦ (T.level v : ℝ)) (comap T.level atTop) atTop := tendsto_level_atTop
  have hq := tendsto_weight_div_level hlim
  have hγ2 : 0 < γ ^ 2 := by positivity
  constructor
  · refine (hq.pos_mul_atTop hγ2 hlev).congr' ?_
    filter_upwards [hlev.eventually (eventually_gt_atTop 0)] with v hv
    field_simp
  · have h1 := ((hq.inv₀ hγ2.ne').isBigO_one ℝ).mul
      (isBigO_refl (fun v ↦ ((T.level v : ℝ))⁻¹) (comap T.level atTop))
    refine h1.congr' ?_ (Eventually.of_forall fun v ↦ one_mul _)
    filter_upwards [hlev.eventually (eventually_gt_atTop 0)] with v hv
    rw [inv_div]
    field_simp

/-- **The expansion of the moments** for the comparison walks:
`log E[A_e^x] = x / |e| + x (2 x - 1) / (ℓ_v ℓ_{v⁻¹}) + O(1 / |e|^2)` for `e = {v⁻¹, v}`. -/
theorem isBigO_log_edgeMoment_truncEnv (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) (hΛm : Measurable Λ)
    (hlaw : ∀ v, v ≠ T.root → P.map (fun ω ↦ Λ ω v) = invGaussian 1 (ℓ v * ℓ (T.parent v)))
    (hpos : ∀ᵐ ω ∂P, ∀ v, 0 < Λ ω v) (x : ℝ) :
    (∀ᶠ e in comap T.level atTop, 0 < edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e ∧
      edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e < ∞) ∧
    (fun e ↦ Real.log (edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e).toReal -
      (x / T.level e + x * (2 * x - 1) / (ℓ e * ℓ (T.parent e)))) =O[comap T.level atTop]
        fun e ↦ ((T.level e : ℝ))⁻¹ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := hm.exists_integral x
  have hlev : Tendsto (fun v ↦ (T.level v : ℝ)) (comap T.level atTop) atTop := tendsto_level_atTop
  have hinv := tendsto_inv_atTop_zero.comp hlev
  obtain ⟨hlam, hlamO⟩ := tendsto_weight_atTop hγ hlim
  set lam₀ : V → ℝ := fun v ↦ ℓ v * ℓ (T.parent v) with hlam₀
  set N : V → ℝ := fun v ↦ T.level v with hN
  set I : V → ℝ := fun v ↦ ∫ y, m y ^ (2 * x) ∂invGaussian 1 (lam₀ v) with hI
  -- `I_v = 1 + x (2 x - 1) / λ_v + O(1 / λ_v^2)`
  have h1 : (fun v ↦ I v - 1 - x * (2 * x - 1) / lam₀ v) =O[comap T.level atTop] fun v ↦ (N v)⁻¹ ^ 2 := by
    refine IsBigO.trans (g := fun v ↦ (lam₀ v)⁻¹ ^ 2) (IsBigO.of_bound C ?_) (hlamO.pow 2)
    filter_upwards [hlam.eventually (eventually_ge_atTop 1)] with v hv
    have h4 := (hC (lam₀ v) hv).2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), inv_pow, ← div_eq_mul_inv, sub_sub]
    exact h4
  have h2 : (fun v ↦ I v - 1) =O[comap T.level atTop] fun v ↦ (N v)⁻¹ := by
    have h3 : (fun v ↦ (N v)⁻¹ ^ 2) =O[comap T.level atTop] fun v ↦ (N v)⁻¹ := by
      have h4 := (hinv.isBigO_one ℝ).mul (isBigO_refl (fun v ↦ (N v)⁻¹) (comap T.level atTop))
      exact h4.congr (fun v ↦ (sq _).symm) fun v ↦ one_mul _
    have h5 : (fun v ↦ x * (2 * x - 1) / lam₀ v) =O[comap T.level atTop] fun v ↦ (N v)⁻¹ := by
      simp only [div_eq_mul_inv]
      exact (isBigO_const_mul_self _ _ _).trans hlamO
    exact ((h1.trans h3).add h5).congr_left fun v ↦ by ring
  have hI1 : Tendsto (fun v ↦ I v - 1) (comap T.level atTop) (𝓝 0) := h2.trans_tendsto hinv
  have h3 : (fun v ↦ Real.log (1 + (I v - 1)) - (I v - 1)) =O[comap T.level atTop]
      fun v ↦ (N v)⁻¹ ^ 2 := (isBigO_log_one_add_sub.comp_tendsto hI1).trans (h2.pow 2)
  -- `|e| / (|e| - 1) = 1 + 1 / |e| + O(1 / |e|^2)`
  set u : V → ℝ := fun v ↦ N v / N (T.parent v) - 1 with hu
  have hNpar : ∀ᶠ v in comap T.level atTop, 2 ≤ N v ∧ N (T.parent v) = N v - 1 ∧ T.parent v ≠ T.root := by
    filter_upwards [hlev.eventually (eventually_ge_atTop 2), eventually_parent_ne_root (T := T)] with v hv hv'
    have hv0 : v ≠ T.root := fun h ↦ hv' (by rw [h, T.parent_root])
    have h6 : (T.level v : ℝ) = T.level (T.parent v) + 1 := by
      exact_mod_cast (T.level_parent_add_one hv0).symm
    exact ⟨hv, by simp only [hN]; linarith, hv'⟩
  have h4 : (fun v ↦ u v - (N v)⁻¹) =O[comap T.level atTop] fun v ↦ (N v)⁻¹ ^ 2 := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hNpar] with v ⟨hv, hv', _⟩
    have h6 : u v - (N v)⁻¹ = (N v)⁻¹ / (N v - 1) := by
      have h7 : N v - 1 ≠ 0 := by linarith
      have h8 : N v ≠ 0 := by linarith
      simp only [hu, hv']
      field_simp
      ring
    have h9 : 0 < N v := by linarith
    have h10 : 0 < N v - 1 := by linarith
    rw [h6, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_le_iff₀ h10]
    have h11 : 2 * (N v)⁻¹ ^ 2 * (N v - 1) = (N v)⁻¹ * (2 * (N v - 1) / N v) := by
      field_simp
    rw [h11]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div h9]
    linarith
  have h5 : u =O[comap T.level atTop] fun v ↦ (N v)⁻¹ := by
    have h6 : (fun v ↦ (N v)⁻¹ ^ 2) =O[comap T.level atTop] fun v ↦ (N v)⁻¹ := by
      have h7 := (hinv.isBigO_one ℝ).mul (isBigO_refl (fun v ↦ (N v)⁻¹) (comap T.level atTop))
      exact h7.congr (fun v ↦ (sq _).symm) fun v ↦ one_mul _
    exact ((h4.trans h6).add (isBigO_refl _ _)).congr_left fun v ↦ by ring
  have hu0 : Tendsto u (comap T.level atTop) (𝓝 0) := h5.trans_tendsto hinv
  have h6 : (fun v ↦ Real.log (1 + u v) - u v) =O[comap T.level atTop] fun v ↦ (N v)⁻¹ ^ 2 :=
    (isBigO_log_one_add_sub.comp_tendsto hu0).trans (h5.pow 2)
  -- the moments
  have hmom : ∀ᶠ e in comap T.level atTop, edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e =
      ENNReal.ofReal ((1 + u e) ^ x * (1 + (I e - 1))) ∧ 0 < 1 + u e ∧ 0 < 1 + (I e - 1) := by
    filter_upwards [hlam.eventually (eventually_ge_atTop 1), hNpar,
      hI1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with e he1 ⟨h7, h8, he⟩ hIe
    have he0 : e ≠ T.root := fun h ↦ he (by rw [h, T.parent_root])
    have h9 : 0 < N e / N (T.parent e) := div_pos (by linarith) (by rw [h8]; linarith)
    refine ⟨?_, by simp only [hu]; linarith, by linarith⟩
    rw [edgeMoment_truncEnv hΛm he1 he (hlaw e he0) hpos x, hu, add_sub_cancel, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · filter_upwards [hmom] with e ⟨h7, h8, h9⟩
    rw [h7]
    exact ⟨ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos h8 x) h9), ENNReal.ofReal_lt_top⟩
  · have h7 := (((h6.add h4).const_mul_left x).add h3).add h1
    refine h7.congr' ?_ EventuallyEq.rfl
    filter_upwards [hmom] with e ⟨h8, h9, h10⟩
    rw [h8, ENNReal.toReal_ofReal (mul_pos (Real.rpow_pos_of_pos h9 x) h10).le,
      Real.log_mul (Real.rpow_pos_of_pos h9 x).ne' h10.ne', Real.log_rpow h9]
    ring

/-- For the comparison walks, `|e| log E[A_e^x] → x + x (2 x - 1) / γ^2` as `|e| → ∞`. -/
theorem tendsto_edgeLog_truncEnv (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) (hΛm : Measurable Λ)
    (hlaw : ∀ v, v ≠ T.root → P.map (fun ω ↦ Λ ω v) = invGaussian 1 (ℓ v * ℓ (T.parent v)))
    (hpos : ∀ᵐ ω ∂P, ∀ v, 0 < Λ ω v) (x : ℝ) :
    Tendsto (edgeLog P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x) (comap T.level atTop)
      (𝓝 ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal)) := by
  obtain ⟨hmom, hexp⟩ := isBigO_log_edgeMoment_truncEnv (hT := hT) (hm := hm) hγ hlim hΛm hlaw hpos x
  have hlev : Tendsto (fun v ↦ (T.level v : ℝ)) (comap T.level atTop) atTop := tendsto_level_atTop
  have hinv := tendsto_inv_atTop_zero.comp hlev
  have hγ2 : 0 < γ ^ 2 := by positivity
  -- the error term multiplied by `|e|`
  have h1 := ((isBigO_refl (fun v ↦ (T.level v : ℝ)) (comap T.level atTop)).mul hexp).trans_tendsto
    (hinv.congr' (by
      filter_upwards [hlev.eventually (eventually_gt_atTop 0)] with v hv
      simp only [Function.comp_apply]
      field_simp))
  -- `|e| / (ℓ_v ℓ_{v⁻¹}) → 1 / γ^2`
  have h2 := (((tendsto_weight_div_level hlim).inv₀ hγ2.ne').const_mul (x * (2 * x - 1))).const_add x
  have h3 := h1.add h2
  rw [zero_add, ← div_eq_mul_inv] at h3
  refine ((continuous_coe_real_ereal.tendsto _).comp h3).congr' ?_
  filter_upwards [hmom, hlev.eventually (eventually_gt_atTop 0)] with e ⟨he1, he2⟩ he3
  have h4 : ENNReal.log (edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e) =
      ((Real.log (edgeMoment P (fun ω ↦ truncEnv T hT m hm (Λ ω)) x e).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal he2.ne]
    exact ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos he1.ne' he2.ne)
  rw [Function.comp_apply, edgeLog, h4, ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff, inv_div]
  field_simp
  ring

/-- `sup_{x ∈ [0, 1]} (x - φ(x)) = 1 / (8 γ^2)` for `φ(x) = x + x (2 x - 1) / γ^2`. -/
theorem iSup_sub_eq_vrjp (hγ : 0 < γ) :
    ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal)) =
      ((1 / (8 * γ ^ 2) : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x _ ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h1 : 1 / (8 * γ ^ 2) - (x - (x + x * (2 * x - 1) / γ ^ 2)) = 2 * (x - 1 / 4) ^ 2 / γ ^ 2 := by
      field_simp
      ring
    have h2 : 0 ≤ 2 * (x - 1 / 4) ^ 2 / γ ^ 2 := by positivity
    linarith
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) ↦
      ((x : EReal) - ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal))) (1 / 4) ⟨by norm_num, by norm_num⟩)
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
    field_simp
    ring

/-! ### The comparison of the conductances -/

/-- **The bounds (63)**: `C⁻¹ c_1(e) ≤ c(e) ≤ C c_2(e)`. -/
theorem exists_cond_bounds (hℓ : ∀ v, 0 < ℓ v) (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) :
    ∃ C : ℝ, ∀ lam : V → ℝ, (∀ v, 0 < lam v) → ∀ v, v ≠ T.root →
      truncCond T (fun y ↦ min y 2) lam v ≤ C * vrjpCond T ℓ lam v ∧
        vrjpCond T ℓ lam v ≤ C * truncCond T (fun y ↦ max y (1 / 2)) lam v := by
  have hf : ∀ v, v ≠ T.root → 0 < ℓ v * ℓ (T.parent v) / T.level v := fun v hv ↦
    div_pos (mul_pos (hℓ v) (hℓ _)) (by exact_mod_cast T.level_pos_iff.2 hv)
  obtain ⟨C, hC0, hC⟩ := exists_bounds_of_tendsto (T := T) (by positivity : 0 < γ ^ 2) hf
    (tendsto_weight_div_level hlim)
  refine ⟨2 * C, fun lam hlam v hv ↦ ?_⟩
  have hv0 : (0 : ℝ) < T.level v := by exact_mod_cast T.level_pos_iff.2 hv
  obtain ⟨h1, h2⟩ := hC v hv
  have h3 : (T.level v : ℝ) ≤ C * (ℓ v * ℓ (T.parent v)) := by
    rw [← mul_div_assoc, le_div_iff₀ hv0, one_mul] at h2
    exact h2
  have h4 : ℓ v * ℓ (T.parent v) ≤ C * T.level v := (div_le_iff₀ hv0).1 h1
  have hl := hlam v
  have hℓℓ : 0 < ℓ v * ℓ (T.parent v) := mul_pos (hℓ v) (hℓ _)
  rw [truncCond, truncCond, vrjpCond, T.prod_path_of_ne_root hv, T.prod_path_of_ne_root hv]
  constructor
  · -- `min(y, 2)^2 ≤ 2 y`
    have h5 : min (lam v) 2 ^ 2 ≤ 2 * lam v := by
      rcases le_total (lam v) 2 with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        linarith
    have h6 : ∏ u ∈ T.path (T.parent v), min (lam u) 2 ^ 2 ≤ ∏ u ∈ T.path (T.parent v), lam u ^ 2 :=
      Finset.prod_le_prod (fun u _ ↦ sq_nonneg _) fun u _ ↦
        pow_le_pow_left₀ (lt_min (hlam u) two_pos).le (min_le_left _ _) 2
    calc (T.level v : ℝ) * ((∏ u ∈ T.path (T.parent v), min (lam u) 2 ^ 2) * min (lam v) 2 ^ 2)
        ≤ C * (ℓ v * ℓ (T.parent v)) * ((∏ u ∈ T.path (T.parent v), lam u ^ 2) * (2 * lam v)) := by
          gcongr
      _ = _ := by ring
  · -- `y ≤ 2 max(y, 1/2)^2`
    have h5 : lam v ≤ 2 * max (lam v) (1 / 2) ^ 2 := by
      rcases le_total (1 / 2) (lam v) with h | h
      · rw [max_eq_left h]
        nlinarith
      · rw [max_eq_right h]
        linarith
    have h6 : ∏ u ∈ T.path (T.parent v), lam u ^ 2 ≤
        ∏ u ∈ T.path (T.parent v), max (lam u) (1 / 2) ^ 2 :=
      Finset.prod_le_prod (fun u _ ↦ sq_nonneg _) fun u _ ↦
        pow_le_pow_left₀ (hlam u).le (le_max_left _ _) 2
    calc ℓ v * ℓ (T.parent v) * lam v * ∏ u ∈ T.path (T.parent v), lam u ^ 2
        ≤ C * T.level v * (2 * max (lam v) (1 / 2) ^ 2) *
            ∏ u ∈ T.path (T.parent v), max (lam u) (1 / 2) ^ 2 := by
          gcongr
      _ = _ := by ring

/-! ### Theorem 1.6 -/

variable [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] {Ω' : Type*}
  [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {Z : ℝ → Ω' → V} {X : ℕ → Ω' → V}
  {S : ℕ → Ω' → ℝ}

/-- The phase transition for the sequence of the positions of the vertex-reinforced jump process. By Lemma 7.2 this
sequence is a random walk with the random conductances (61). -/
theorem IsVRJP.recurrence_transience_pos (h : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v) (hγ : 0 < γ)
    (hlim : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ)) :
    (T.brr < ENNReal.ofReal (1 / (8 * γ ^ 2)) → ∀ᵐ y ∂μ, ∀ v, ∃ᶠ n in atTop, X n y = v) ∧
    (ENNReal.ofReal (1 / (8 * γ ^ 2)) < T.brr → ∀ᵐ y ∂μ, ∀ v, ∀ᶠ n in atTop, X n y ≠ v) := by
  have := T.countable
  have hT := T.nbrs_nonempty
  -- the mixture of Markov jump processes in Lemma 7.2
  obtain ⟨P, Λ, X', S', hP, hmix⟩ := exists_isMixedJumpProcess T hℓ
  have hΛ := hmix.family
  -- the walk with the conductances (61)
  set env := condEnv T hT (randomCond T ℓ Λ) (randomCond_pos hℓ _) with henv
  have henvm : ∀ v u, Measurable fun ω ↦ (env ω).prob v u :=
    measurable_condEnv (measurable_randomCond hΛ)
  have hlaw := h.map_pos_eq_annealedLaw hℓ hT hmix
  have hXm : Measurable fun y n ↦ X n y := measurable_pi_iff.2 h.measurable_pos
  have htransfer : ∀ {p : (ℕ → V) → Prop}, MeasurableSet {y | p y} →
      (∀ᵐ ω ∂P, ∀ᵐ y ∂(env ω).law T.root, p y) → ∀ᵐ y ∂μ, p fun n ↦ X n y := by
    intro p hp hp'
    have h1 := ae_annealedLaw henvm hp hp'
    rw [← hlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  obtain ⟨C, hC⟩ := exists_cond_bounds (T := T) hℓ hγ hlim
  have hthr : ((1 / (8 * γ ^ 2) : ℝ) : EReal) = ((ENNReal.ofReal (1 / (8 * γ ^ 2)) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  -- the criterion for the comparison walks
  have hcrit : ∀ (m : ℝ → ℝ) (hm : IsTruncation m),
      (ENNReal.ofReal (1 / (8 * γ ^ 2)) < T.brr →
        ∀ᵐ ω ∂P, (truncEnv T hT m hm (extendEdge T fun e ↦ Λ e ω)).IsTransient) ∧
      (T.brr < ENNReal.ofReal (1 / (8 * γ ^ 2)) →
        ∀ᵐ ω ∂P, (truncEnv T hT m hm (extendEdge T fun e ↦ Λ e ω)).IsRecurrent) := by
    intro m hm
    have hR : IsRandomEnv P fun ω ↦ truncEnv T hT m hm (extendEdge T fun e ↦ Λ e ω) :=
      isRandomEnv_truncEnv hΛ.measurable_extend hΛ.indep_extend
    have hφ := fun x ↦ tendsto_edgeLog_truncEnv (hT := hT) (hm := hm) hγ hlim hΛ.measurable_extend
      hΛ.law_extend hΛ.ae_pos x
    have h1 := hR.sharp_criterion (φ := fun x ↦ ((x + x * (2 * x - 1) / γ ^ 2 : ℝ) : EReal))
      (fun x _ ↦ EReal.coe_lt_top _) fun x _ ↦
        ⟨lowerPhi_eq_of_tendsto (hφ x), upperPhi_eq_of_tendsto (hφ x)⟩
    rw [iSup_sub_eq_vrjp hγ, hthr, EReal.coe_ennreal_lt_coe_ennreal_iff,
      EReal.coe_ennreal_lt_coe_ennreal_iff] at h1
    exact h1
  refine ⟨fun hbr ↦ ?_, fun hbr ↦ ?_⟩
  · -- the walk with the larger conductances `c_2` is recurrent
    refine htransfer measurableSet_forall_frequently ?_
    filter_upwards [(hcrit _ isTruncation_max).2 hbr, hΛ.ae_pos] with ω hω hω'
    have h1 : ¬(env ω).IsTransient := fun hT' ↦ by
      refine Env.IsTransient.not_isRecurrent (hT'.of_le (condEnv_hasConductance ω)
        (randomCond_pos hℓ _ ω) (truncEnv_hasConductance (extendEdge T fun e ↦ Λ e ω))
        (truncCond_pos isTruncation_max (posValue_pos _)) (K := C) fun v hv ↦ ?_) hω
      exact (hC _ (posValue_pos _) v hv).2
    exact ((env ω).not_isTransient_iff (condEnv_pos ω)).1 h1 T.root
  · -- the walk with the smaller conductances `c_1` is transient
    refine htransfer measurableSet_forall_eventually ?_
    filter_upwards [(hcrit _ isTruncation_min).1 hbr] with ω hω
    have h1 : (env ω).IsTransient := hω.of_le (truncEnv_hasConductance (extendEdge T fun e ↦ Λ e ω))
      (truncCond_pos isTruncation_min (posValue_pos _)) (condEnv_hasConductance ω)
      (randomCond_pos hℓ _ ω) (K := C) fun v hv ↦ (hC _ (posValue_pos _) v hv).1
    exact h1 T.root

/-- **Theorem 1.6.** Assume that `br(𝒯) < ∞` and that `max_{|v| = n} |ℓ_v / √n - γ| → 0` for some `γ > 0`.
Then the vertex-reinforced jump process `Z` is almost surely recurrent if `br_r(𝒯) < 1 / (8 γ^2)`, i.e. it
visits every vertex at arbitrarily large times, and it is almost surely transient if
`br_r(𝒯) > 1 / (8 γ^2)`, i.e. it does not visit any given vertex after some time. -/
theorem IsVRJP.recurrence_transience (h : IsVRJP T ℓ μ Z X S) (hℓ : ∀ v, 0 < ℓ v) (hbr : T.br < ∞)
    (hγ : 0 < γ)
    (hlim : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n → |ℓ v / √n - γ| ≤ ε) :
    (T.brr < ENNReal.ofReal (1 / (8 * γ ^ 2)) → ∀ᵐ y ∂μ, ∀ v, ∀ t, ∃ s ≥ t, Z s y = v) ∧
    (ENNReal.ofReal (1 / (8 * γ ^ 2)) < T.brr → ∀ᵐ y ∂μ, ∀ v, ∃ t, ∀ s ≥ t, Z s y ≠ v) := by
  have hlim' : Tendsto (fun v ↦ ℓ v / √(T.level v)) (comap T.level atTop) (𝓝 γ) := by
    refine tendsto_level_iff.2 fun ε hε ↦ (hlim ε hε).mono fun n hn v hv ↦ ?_
    rw [hv]
    exact hn v hv
  -- the process is non-explosive
  have hexp : ∀ᵐ y ∂μ, Tendsto (fun n ↦ jumpTime (fun k ↦ S k y) n) atTop atTop := by
    refine h.nonexplosive hℓ hbr fun ε hε ↦ ?_
    have h1 : ∀ᶠ n : ℕ in atTop, (γ + 1) / ε ≤ √(n : ℝ) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
    filter_upwards [hlim 1 one_pos, h1, eventually_gt_atTop 0] with n hn hn1 hn0 v hv
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h2
    have h4 := (abs_le.1 (hn v hv)).2
    have h5 : ℓ v ≤ (γ + 1) * √(n : ℝ) := by
      rw [← div_le_iff₀ h3]
      linarith
    have h6 : γ + 1 ≤ ε * √(n : ℝ) := by
      rw [div_le_iff₀ hε] at hn1
      linarith
    calc ℓ v ≤ (γ + 1) * √(n : ℝ) := h5
      _ ≤ ε * √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right h6 h3.le
      _ = ε * n := by rw [mul_assoc, Real.mul_self_sqrt h2.le]
  obtain ⟨h1, h2⟩ := h.recurrence_transience_pos hℓ hγ hlim'
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · filter_upwards [h1 hb, hexp, h.time_pos, h.path] with y hy hyτ hyS hyZ v t
    obtain ⟨n, hn, hnv⟩ := ((hy v).and_eventually (hyτ.eventually (eventually_ge_atTop t))).exists
    refine ⟨jumpTime (fun k ↦ S k y) n, hnv, ?_⟩
    rw [hyZ n _ le_rfl (jumpTime_strictMono (s := fun k ↦ S k y) hyS (Nat.lt_succ_self n))]
    exact hn
  · filter_upwards [h2 hb, hexp, h.time_pos, h.path] with y hy hyτ hyS hyZ v
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hy v)
    refine ⟨jumpTime (fun k ↦ S k y) N, fun s hs ↦ ?_⟩
    -- the number of jumps up to time `s`
    have hmono := jumpTime_strictMono (s := fun k ↦ S k y) hyS
    have hex : ∃ n, s < jumpTime (fun k ↦ S k y) (n + 1) := by
      obtain ⟨n, hn⟩ := (hyτ.eventually (eventually_gt_atTop s)).exists
      exact ⟨n, hn.trans (hmono (Nat.lt_succ_self n))⟩
    classical
    have h3 := Nat.find_spec hex
    have h4 : N ≤ Nat.find hex := by
      by_contra! h5
      exact absurd (hs.trans_lt h3) (not_lt.2 (hmono.monotone h5))
    have h5 : jumpTime (fun k ↦ S k y) (Nat.find hex) ≤ s := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h6 | h6
      · have h7 : N = 0 := by omega
        rw [h6, ← h7]
        exact hs
      · have h7 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
        have h8 : Nat.find hex - 1 + 1 = Nat.find hex := by omega
        rw [h8] at h7
        exact not_lt.1 h7
    rw [hyZ _ s h5 h3]
    exact hN _ h4

end RWRETrees
