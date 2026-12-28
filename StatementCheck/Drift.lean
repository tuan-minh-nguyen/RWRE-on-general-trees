module

public import StatementCheck.Walks

/-! # The dictionary for Assumption 1.3

Assumption 1.3 in `Definitions.lean` implies the hypotheses `AsymptoticDrift` and `HasSmallCoreVariance`
of the library.

* `asymptoticDrift`: Assumption 1.3(a)-(c). By (c) the random variables `B_e` have finite variances for
  all edges far from the root, so that the expectations in (a) are finite.
* `hasSmallCoreVariance`: Assumption 1.3(d). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology Nat

namespace StatementCheck

/-! ### Preliminaries on moments -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If the moments of `X - c` of all orders `j ≥ 3` are finite, then all moments of `X` are finite. -/
theorem integrable_pow_of_centred {X : Ω → ℝ} (hX : Measurable X) {c : ℝ}
    (h : ∀ j : ℕ, 3 ≤ j → Integrable (fun x ↦ (X x - c) ^ j) P) (j : ℕ) :
    Integrable (fun x ↦ X x ^ j) P := by
  have h1 : ∀ i : ℕ, Integrable (fun x ↦ (X x - c) ^ i) P := fun i ↦ by
    have h2 := integrable_norm_pow_of_le (p := i) (hX.sub_const c).aestronglyMeasurable
      (by omega : i ≤ i + 3) (by simpa only [norm_pow] using (h (i + 3) (by omega)).norm)
    refine h2.mono' ((hX.sub_const c).pow_const i).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_pow]
  have h2 : (fun x ↦ X x ^ j) = fun x ↦
      ∑ i ∈ range (j + 1), (X x - c) ^ i * (c ^ (j - i) * (j.choose i)) := by
    funext x
    rw [← sub_add_cancel (X x) c, add_pow]
    simp only [add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2]
  exact integrable_finsetSum _ fun i _ ↦ (h1 i).mul_const _

theorem integrable_of_evariance_lt_top {X : Ω → ℝ} (hX : Measurable X) (h : eVar[X; P] < ∞) :
    Integrable X P :=
  ((evariance_lt_top_iff_memLp hX.aestronglyMeasurable).1 h).integrable (by norm_num)

end Moments

/-- A bound for a quotient in `[0, ∞]` that tends to zero. -/
theorem eventually_le_mul_log {f : ℕ → ℝ≥0∞}
    (h : Tendsto (fun n : ℕ ↦ f n / ENNReal.ofReal (Real.log n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, f n ≤ ENNReal.ofReal (ε * Real.log n) := by
  have h1 := h.eventually_lt_const (ENNReal.ofReal_pos.2 hε)
  filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hlog).ne') (Or.inl ENNReal.ofReal_ne_top)] at hn
  rw [ENNReal.ofReal_mul hε.le]
  exact hn.le

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V}

namespace Represents

variable [G.LocallyFinite] (h : Represents T G) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {env : Ω → V → V → ℝ} (henv : IsRandomEnvironment G P env)

theorem logRatio_eq {v : V} (hv : v ≠ T.root) :
    logRatio G T.root env v = RWRETrees.logRatio (h.toEnvs henv) v := by
  funext x
  rw [logRatio, RWRETrees.logRatio, h.ratio_eq (henv.isEnvironment x) hv]
  rfl

include h in
omit [G.LocallyFinite] in
theorem finite_level (n : ℕ) : Finite {v // G.dist T.root v = n} := by
  have h1 : {v | G.dist T.root v = n}.Finite := by
    rw [h.setOf_dist_eq]
    exact Finset.finite_toSet _
  exact h1.to_subtype

include henv in
/-- The sum of the variances over the edges in `𝒫_e`, for all edges far from the root. -/
theorem eventually_sum_evariance_le (hc : VarianceCondition G T.root P env) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n → ∑ σ ∈ T.path v,
      eVar[RWRETrees.logRatio (h.toEnvs henv) σ; P] ≤ ENNReal.ofReal (ε * Real.log n) := by
  filter_upwards [eventually_le_mul_log hc hε] with n hn v hv
  refine le_trans (le_of_eq ?_) ((le_iSup₂ (f := fun (v : V) (_ : G.dist T.root v = n) ↦
    ∑ k ∈ Finset.range n, eVar[logRatio G T.root env ((parent G T.root)^[k] v); P]) v
      (by rw [h.dist_root, hv])).trans hn)
  have h1 := h.sum_path (fun u ↦ eVar[logRatio G T.root env u; P]) v
  rw [h.dist_root, hv] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun σ hσ ↦ by rw [h.logRatio_eq henv (T.mem_path.1 hσ).1]

variable [IsProbabilityMeasure P]

/-- **Assumption 1.3(a)-(c)** implies the hypothesis `AsymptoticDrift` of the library. -/
theorem asymptoticDrift {α : ℝ} (ha : MeanCondition G T.root P env α)
    (hb : MomentCondition G T.root P env) (hc : VarianceCondition G T.root P env) :
    AsymptoticDrift P (h.toEnvs henv) α := by
  have hmeas : ∀ v, Measurable (RWRETrees.logRatio (h.toEnvs henv) v) :=
    measurable_logRatio (h.isRandomEnv henv).measurable
  refine ⟨fun ε hε ↦ ?_, fun δ hδ ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [ha.eventually_lt_const hε, h.eventually_sum_evariance_le henv hc one_pos,
      eventually_ne_atTop 0] with n hn hn' hn0 v hv
    have hv0 : v ≠ T.root := T.level_pos_iff.1 (by omega)
    constructor
    · refine integrable_of_evariance_lt_top (hmeas v) (lt_of_le_of_lt ?_
        ((hn' v hv).trans_lt ENNReal.ofReal_lt_top))
      exact Finset.single_le_sum (f := fun σ ↦ eVar[RWRETrees.logRatio (h.toEnvs henv) σ; P])
        (fun _ _ ↦ zero_le) (T.self_mem_path hv0)
    · have := h.finite_level n
      have h1 := le_ciSup (f := fun v : {v // G.dist T.root v = n} ↦
        |n * ∫ x, logRatio G T.root env v x ∂P + α|) (Set.finite_range _).bddAbove
          ⟨v, by rw [h.dist_root, hv]⟩
      rw [← h.logRatio_eq henv hv0]
      exact h1.trans hn.le
  · obtain ⟨m, K, hK, hm⟩ := hb δ hδ
    refine ⟨max m 1, K, hK, fun v hv ↦ ?_⟩
    have hv0 : v ≠ T.root := T.level_pos_iff.1 (by omega)
    have h1 := hm v (by rw [h.dist_root]; omega)
    rw [h.logRatio_eq henv hv0] at h1
    exact ⟨integrable_pow_of_centred (hmeas v) fun j hj ↦ (h1 j hj).1, fun j hj ↦ (h1 j hj).2⟩
  · filter_upwards [h.eventually_sum_evariance_le henv hc hε, eventually_ge_atTop 1] with n hn hn1 v hv
    have h1 := hn v hv
    have h2 : ∑ σ ∈ T.path v, Var[RWRETrees.logRatio (h.toEnvs henv) σ; P] =
        (∑ σ ∈ T.path v, eVar[RWRETrees.logRatio (h.toEnvs henv) σ; P]).toReal := by
      rw [ENNReal.toReal_sum fun σ hσ ↦ ?_]
      · rfl
      · exact ((Finset.single_le_sum (f := fun σ ↦ eVar[RWRETrees.logRatio (h.toEnvs henv) σ; P])
          (fun _ _ ↦ zero_le) hσ).trans_lt (h1.trans_lt ENNReal.ofReal_lt_top)).ne
    rw [h2]
    refine ENNReal.toReal_le_of_le_ofReal ?_ h1
    exact mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast hn1))

omit [IsProbabilityMeasure P] in
/-- **Assumption 1.3(d)** implies the hypothesis `HasSmallCoreVariance` of the library. -/
theorem hasSmallCoreVariance [Infinite V] (hd : CoreVarianceCondition G T.root P env) :
    HasSmallCoreVariance P (h.toEnvs henv) := by
  intro ε hε
  filter_upwards [eventually_le_mul_log hd hε, eventually_ge_atTop 1] with n hn hn1
  have hsup : ∀ k ∈ Icc 1 n, (⨆ (v : V) (_ : v ∈ coreVertices G T.root ∧ G.dist T.root v = k),
      eVar[logRatio G T.root env v; P]) ≠ ∞ := fun k hk ↦
    ((Finset.single_le_sum (f := fun k ↦ ⨆ (v : V)
      (_ : v ∈ coreVertices G T.root ∧ G.dist T.root v = k), eVar[logRatio G T.root env v; P])
        (fun _ _ ↦ zero_le) hk).trans_lt (hn.trans_lt ENNReal.ofReal_lt_top)).ne
  refine le_trans ?_ (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast hn1))) hn)
  rw [ENNReal.toReal_sum hsup]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hne := T.coreLevel_nonempty k
  have : Nonempty (T.coreLevel k) := hne.to_subtype
  refine ciSup_le fun e ↦ ?_
  have he := RootedTree.mem_coreLevel.1 e.2
  have he0 : (e : V) ≠ T.root := T.level_pos_iff.1 (by have := (mem_Icc.1 hk).1; omega)
  have h1 : Var[RWRETrees.logRatio (h.toEnvs henv) (e : V); P] =
      (eVar[logRatio G T.root env e; P]).toReal := by
    rw [h.logRatio_eq henv he0]
    rfl
  rw [h1]
  refine ENNReal.toReal_mono (hsup k hk) ?_
  exact le_iSup₂ (f := fun (v : V) (_ : v ∈ coreVertices G T.root ∧ G.dist T.root v = k) ↦
    eVar[logRatio G T.root env v; P]) (e : V) ⟨by rw [h.coreVertices_eq]; exact he.2,
      by rw [h.dist_root, he.1]⟩

end Represents

end StatementCheck
