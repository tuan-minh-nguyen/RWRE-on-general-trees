module

public import RWRETrees.AsymptoticDrift.Concentration
public import RWRETrees.AsymptoticDrift.Criteria
public import RWRETrees.AsymptoticDrift.HittingOrder

/-! # Phase transitions under Assumption 1.3

This file contains Theorem 1.4.

* `AsymptoticDrift.ae_isTransient`, `AsymptoticDrift.ae_isRecurrent`: the phase transition between
  transience and recurrence at `α = br_r(𝒯) - 1`.
* `AsymptoticDrift.ae_isNullRecurrent`, `AsymptoticDrift.ae_isPositiveRecurrent`: the phase transition
  between null recurrence and positive recurrence at `α = gr_p(𝒯) + 1`.
* `HasRegularCore T`: the conditions (6) and (7) of Theorem 1.4(b).
* `AsymptoticDrift.ae_tendsto_hitRoot`: Lemma 5.2 in the form (46).
* `AsymptoticDrift.ae_isStronglyTransient`, `AsymptoticDrift.ae_isWeaklyTransient`: the phase
  transition between strong transience and weak transience at `α = 2 br_r(𝒯) - gr_p(𝒯) - 3`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : RootedTree V}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {env : Ω → Env T}
  {α : ℝ}

namespace AsymptoticDrift

variable (h : AsymptoticDrift P env α) (henv : IsRandomEnv P env) (hgr : T.grp < ⊤)

include h henv hgr

/-- **Theorem 1.4(a)**, transience: if `α < br_r(𝒯) - 1`, then the walk is almost surely transient. -/
theorem ae_isTransient (hα : ((α + 1 : ℝ) : EReal) < (T.brr : EReal)) :
    ∀ᵐ x ∂P, (env x).IsTransient := by
  obtain ⟨s', hs'1, hs'2⟩ := EReal.lt_iff_exists_real_btwn.1 hα
  have h1 : α + 1 < s' := by exact_mod_cast hs'1
  filter_upwards [h.ae_cond_bounds henv hgr (ε := (s' - (α + 1)) / 2) (by linarith), henv.pos]
    with x ⟨n, hn⟩ hx
  refine Env.isTransient_of_le_cond hx (a := α + (s' - (α + 1)) / 2) hs'2 (by linarith) (n := n)
    fun e he ↦ ?_
  rw [neg_add]
  exact (hn e he).1

/-- **Theorem 1.4(a)**, recurrence: if `α > br_r(𝒯) - 1`, then the walk is almost surely recurrent. -/
theorem ae_isRecurrent (hα : (T.brr : EReal) < ((α + 1 : ℝ) : EReal)) :
    ∀ᵐ x ∂P, (env x).IsRecurrent := by
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hα
  have h1 : s < α + 1 := by exact_mod_cast hs2
  filter_upwards [h.ae_cond_bounds henv hgr (ε := α + 1 - s) (by linarith), henv.pos]
    with x ⟨n, hn⟩ hx
  refine Env.isRecurrent_of_cond_le hx (a := s - 1) (by rwa [sub_add_cancel]) (n := n) fun e he ↦ ?_
  refine (hn e he).2.trans_eq ?_
  congr 1
  ring

/-- **Theorem 1.4(a)**, positive recurrence: if `α > gr_p(𝒯) + 1`, then the walk is almost surely
positive recurrent. -/
theorem ae_isPositiveRecurrent (hα : T.grp + 1 < (α : EReal)) :
    ∀ᵐ x ∂P, (env x).IsPositiveRecurrent := by
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hα
  have h1 : s < α := by exact_mod_cast hs2
  filter_upwards [h.ae_cond_bounds henv hgr (ε := α - s) (by linarith), henv.pos] with x ⟨n, hn⟩ hx
  rw [(Env.hasConductance_cond hx).isPositiveRecurrent_iff fun v _ ↦ Env.cond_pos hx v]
  refine RootedTree.summable_edge_of_le (fun e _ ↦ (Env.cond_pos hx e).le) hs1 (n := n)
    fun e _ he ↦ ?_
  refine (hn e he).2.trans_eq ?_
  congr 1
  ring

/-- **Theorem 1.4(a)**, null recurrence: if `br_r(𝒯) - 1 < α < gr_p(𝒯) + 1`, then the walk is almost
surely null recurrent. -/
theorem ae_isNullRecurrent (hα1 : (T.brr : EReal) < ((α + 1 : ℝ) : EReal))
    (hα2 : (α : EReal) < T.grp + 1) : ∀ᵐ x ∂P, (env x).IsNullRecurrent := by
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hα2
  have h1 : α < s := by exact_mod_cast hs1
  filter_upwards [h.ae_cond_bounds henv hgr (ε := s - α) (by linarith), henv.pos,
    h.ae_isRecurrent henv hgr hα1] with x ⟨n, hn⟩ hx hR
  rw [(Env.hasConductance_cond hx).isNullRecurrent_iff fun v _ ↦ Env.cond_pos hx v]
  refine ⟨hR, RootedTree.not_summable_edge_of_le hs2 (n := n) fun e _ he ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hn e he).1
  congr 1
  ring

end AsymptoticDrift

/-! ### Strong and weak transience -/

omit [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The conditions (6) and (7) of Theorem 1.4(b): the sums of `log d_k^-` and of `log d_k^+` for
`k ≤ n`, divided by `log n`, converge to the same finite limit, and
`min_{|v| = n} log (1 + |v_*|) / log (1 + n) → 1`. -/
structure HasRegularCore (T : RootedTree V) : Prop where
  /-- (6) -/
  growth : ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop (𝓝 L) ∧
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop (𝓝 L)
  /-- (7) -/
  depth : Tendsto (fun n : ℕ ↦ ⨅ v : T.levelSet n,
    Real.log (1 + T.level (T.coreAnc (v : V))) / Real.log (1 + n)) atTop (𝓝 1)

omit [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem HasRegularCore.eventually_le (h : HasRegularCore T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n →
      1 - η ≤ Real.log (1 + T.level (T.coreAnc v)) / Real.log (1 + n) := by
  filter_upwards [h.depth.eventually_const_lt (show 1 - η < 1 by linarith)] with n hn v hv
  exact hn.le.trans (ciInf_le (f := fun v : T.levelSet n ↦
    Real.log (1 + T.level (T.coreAnc (v : V))) / Real.log (1 + n))
    (Set.finite_range _).bddBelow ⟨v, T.mem_levelSet.2 hv⟩)

omit [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] [IsProbabilityMeasure P] in
theorem ae_logRatio_congr {env' : Ω → Env T} (h : ∀ᵐ x ∂P, env x = env' x) (e : V) :
    logRatio env e =ᵐ[P] logRatio env' e :=
  h.mono fun x hx ↦ by simp only [logRatio, hx]

omit [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] [IsProbabilityMeasure P] in
/-- Assumption 1.3(a)-(c) does not change if the environment is changed on a null set. -/
theorem AsymptoticDrift.congr {env' : Ω → Env T} (h : AsymptoticDrift P env α)
    (heq : ∀ᵐ x ∂P, env x = env' x) : AsymptoticDrift P env' α := by
  have h1 := fun e ↦ ae_logRatio_congr (P := P) heq e
  have h2 : ∀ e, ∫ x, logRatio env e x ∂P = ∫ x, logRatio env' e x ∂P := fun e ↦
    integral_congr_ae (h1 e)
  have h3 : ∀ e, Var[logRatio env e; P] = Var[logRatio env' e; P] := fun e ↦ variance_congr (h1 e)
  refine ⟨fun ε hε ↦ ?_, fun δ hδ ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [h.mean ε hε] with n hn e he
    rw [← h2]
    exact ⟨(hn e he).1.congr (h1 e), (hn e he).2⟩
  · obtain ⟨m, K, hK, hm⟩ := h.moment δ hδ
    refine ⟨m, K, hK, fun e he ↦ ⟨fun j ↦ ((hm e he).1 j).congr ?_, fun j hj ↦ ?_⟩⟩
    · filter_upwards [h1 e] with x hx
      rw [hx]
    · rw [← h2, ← h3]
      refine le_trans (le_of_eq ?_) ((hm e he).2 j hj)
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h1 e] with x hx
      rw [hx]
  · filter_upwards [h.variance ε hε] with n hn e he
    simp only [← h3]
    exact hn e he

omit [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] [IsProbabilityMeasure P] in
theorem HasSmallCoreVariance.congr {env' : Ω → Env T} (h : HasSmallCoreVariance P env)
    (heq : ∀ᵐ x ∂P, env x = env' x) : HasSmallCoreVariance P env' := by
  have h3 : ∀ e, Var[logRatio env e; P] = Var[logRatio env' e; P] := fun e ↦
    variance_congr (ae_logRatio_congr heq e)
  intro ε hε
  filter_upwards [h ε hε] with n hn
  simp only [maxCoreVariance, h3] at hn ⊢
  exact hn

namespace AsymptoticDrift

variable (h : AsymptoticDrift P env α) (henv : IsRandomEnv P env) (hgr : T.grp < ⊤)
  (hV : HasSmallCoreVariance P env) (hT : HasRegularCore T)

include h henv hgr hV hT

/-- **Lemma 5.2** in the form (46): if `α < br_r(𝒯) - 1`, then almost surely
`max_{|v| = n} |log h_ω(v) / log n - (α - br_r(𝒯) + 1)| → 0`. -/
theorem ae_tendsto_hitRoot (hα : α < T.brr.toReal - 1) : ∀ᵐ x ∂P,
    Tendsto (fun n : ℕ ↦ ⨆ v : T.levelSet n,
      |Real.log ((env x).hitRoot (v : V)) / Real.log n - (α - T.brr.toReal + 1)|) atTop (𝓝 0) := by
  obtain ⟨L, h1, h2⟩ := hT.growth
  rw [RootedTree.brr_toReal_eq_of_tendsto h1 h2] at hα ⊢
  have heq := henv.ae_positivePart_eq
  have heq' : ∀ᵐ x ∂P, env x = (env x).positivePart := heq.mono fun _ hx ↦ hx.symm
  have hhit : ∀ᵐ x ∂P, ∀ k : ℕ, ∃ n : ℕ, ∀ v, n ≤ T.level v →
      |Real.log ((env x).positivePart.hitRoot v) - (α - L + 1) * Real.log (T.level v)| ≤
        1 / ((k : ℝ) + 1) * Real.log (T.level v) :=
    ae_all_iff.2 fun k ↦ (h.congr heq').ae_hitRoot henv.positivePart
      (fun x ↦ (env x).positivePart_pos) hgr (hV.congr heq') h1 h2 (fun η hη ↦ hT.eventually_le hη) hα
        (by positivity)
  filter_upwards [hhit, heq] with x hx hx'
  rw [hx'] at hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := hx k
  refine ⟨max n 2, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm2)
  have hne : Nonempty (T.levelSet m) := (T.levelSet_nonempty m).to_subtype
  have h3 : ∀ v : T.levelSet m,
      |Real.log ((env x).hitRoot (v : V)) / Real.log m - (α - L + 1)| ≤ 1 / ((k : ℝ) + 1) := by
    intro v
    have hv := T.mem_levelSet.1 v.2
    have h4 := hn v (by rw [hv]; exact (le_max_left _ _).trans hm)
    rw [hv] at h4
    have h5 : Real.log ((env x).hitRoot (v : V)) / Real.log m - (α - L + 1) =
        (Real.log ((env x).hitRoot (v : V)) - (α - L + 1) * Real.log m) / Real.log m := by
      field_simp
    rw [h5, abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
    exact h4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  exact (ciSup_le h3).trans_lt hk

/-- The bounds (58) for the terms of the series in Proposition 2.7: almost surely
`|v|^(α - 2 L + 2 - 4 ε) ≤ c(v⁻¹, v) h(v) h(v⁻¹) ≤ |v|^(α - 2 L + 2 + 4 ε)` for all `v` far from the
root, where `L = br_r(𝒯)` is the common limit in (6). -/
theorem ae_series_bounds {L : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.minChildren k)) / Real.log n) atTop
      (𝓝 L))
    (h2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, Real.log (T.maxChildren k)) / Real.log n) atTop
      (𝓝 L)) (hα : α < L - 1) {ε : ℝ} (hε : 0 < ε) (hεκ : α - L + 1 + ε < 0) :
    ∀ᵐ x ∂P, ∃ n : ℕ, ∀ v, v ≠ T.root → n ≤ T.level v →
      (T.level v : ℝ) ^ (α - 2 * L + 2 - 4 * ε) ≤
        (env x).cond v * (env x).hitRoot v * (env x).hitRoot (T.parent v) ∧
      (env x).cond v * (env x).hitRoot v * (env x).hitRoot (T.parent v) ≤
        (T.level v : ℝ) ^ (α - 2 * L + 2 + 4 * ε) := by
  have heq := henv.ae_positivePart_eq
  have heq' : ∀ᵐ x ∂P, env x = (env x).positivePart := heq.mono fun _ hx ↦ hx.symm
  have hhit := (h.congr heq').ae_hitRoot henv.positivePart (fun x ↦ (env x).positivePart_pos) hgr
    (hV.congr heq') h1 h2 (fun η hη ↦ hT.eventually_le hη) hα hε
  filter_upwards [h.ae_cond_bounds henv hgr hε, hhit, henv.pos, heq] with x ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hx hx'
  rw [hx'] at hn₂
  set κ := α - L + 1 with hκ
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 (tendsto_log_natCast.eventually_ge_atTop
    (-(κ + ε) * Real.log 2 / ε))
  refine ⟨max (max n₁ (n₂ + 1)) (max n₃ 2), fun v hv hle ↦ ?_⟩
  simp only [max_le_iff] at hle
  obtain ⟨⟨hv1, hv2⟩, hv3, hv4⟩ := hle
  have hhpos := (env x).hitRoot_pos hx
  have hc := Env.cond_pos hx v
  have h3 := hn₂ v (by omega)
  have h4 := hn₂ (T.parent v) (by rw [T.level_parent]; omega)
  have h5 := hn₁ v hv1
  have h6 := (env x).hitRoot_le_hitRoot_parent v
  have h7 := hn₃ (T.level v) hv3
  rw [T.level_parent, Nat.cast_sub (by omega : 1 ≤ T.level v), Nat.cast_one] at h4
  set n := T.level v with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hv4
  have hLn : 0 < Real.log n := Real.log_pos (by linarith)
  rw [div_le_iff₀ hε] at h7
  -- `log (|v| - 1) ≥ log |v| - log 2`
  have h8 : Real.log n - Real.log 2 ≤ Real.log ((n : ℝ) - 1) := by
    rw [← Real.log_div hn0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have h9 := Real.log_le_log (hhpos v) h6
  rw [abs_le] at h3 h4
  rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.le_log_iff_exp_le hc,
    ← Real.log_le_iff_le_exp hc] at h5
  rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0,
    ← Real.le_log_iff_exp_le (mul_pos (mul_pos hc (hhpos v)) (hhpos _)),
    ← Real.log_le_iff_le_exp (mul_pos (mul_pos hc (hhpos v)) (hhpos _)),
    Real.log_mul (mul_pos hc (hhpos v)).ne' (hhpos _).ne', Real.log_mul hc.ne' (hhpos v).ne']
  constructor
  · nlinarith [h3.1, h5.1]
  · have h10 : (κ + ε) * Real.log ((n : ℝ) - 1) ≤ (κ + ε) * (Real.log n - Real.log 2) :=
      mul_le_mul_of_nonpos_left h8 (by linarith)
    nlinarith [h3.2, h4.2, h5.2]

/-- **Theorem 1.4(b)**, strong transience: if `α < 2 br_r(𝒯) - gr_p(𝒯) - 3`, then the walk is almost
surely strongly transient. -/
theorem ae_isStronglyTransient (hα : α < 2 * T.brr.toReal - T.grp.toReal - 3) :
    ∀ᵐ x ∂P, (env x).IsStronglyTransient := by
  obtain ⟨L, h1, h2⟩ := hT.growth
  have hg := T.coe_grp_toReal hgr
  have hb := T.coe_brr_toReal hgr
  have hbg := T.brr_toReal_le_grp_toReal hgr
  have hL := RootedTree.brr_toReal_eq_of_tendsto h1 h2
  rw [hL] at hα hbg hb
  have hα1 : α < L - 1 := by linarith
  -- choose `ε` with `2 L - α - 2 - 4 ε > gr_p(𝒯) + 1`
  set ε := min ((2 * L - T.grp.toReal - 3 - α) / 8) ((L - 1 - α) / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (2 * L - T.grp.toReal - 3 - α) / 8 := min_le_left _ _
  have hε2 : ε ≤ (L - 1 - α) / 2 := min_le_right _ _
  have htrans := h.ae_isTransient henv hgr (by rw [← hb]; exact_mod_cast (by linarith : α + 1 < L))
  filter_upwards [h.ae_series_bounds henv hgr hV hT h1 h2 hα1 hε0 (by linarith), htrans, henv.pos]
    with x ⟨n, hn⟩ hx hpos
  rw [Env.isStronglyTransient_iff hpos]
  have hhpos := (env x).hitRoot_pos hpos
  refine ⟨hx, RootedTree.summable_edge_of_le (f := fun v ↦ (env x).cond v * (env x).hitRoot v *
    (env x).hitRoot (T.parent v)) (fun v _ ↦ (mul_pos (mul_pos (Env.cond_pos hpos v) (hhpos v))
      (hhpos _)).le) (s := -(α - 2 * L + 2 + 4 * ε)) ?_ (n := n) fun v hv hle ↦ ?_⟩
  · rw [← hg]
    exact_mod_cast (by linarith : T.grp.toReal + 1 < -(α - 2 * L + 2 + 4 * ε))
  · rw [neg_neg]
    exact (hn v hv hle).2

/-- **Theorem 1.4(b)**, weak transience: if `2 br_r(𝒯) - gr_p(𝒯) - 3 < α < br_r(𝒯) - 1`, then the walk
is almost surely weakly transient. -/
theorem ae_isWeaklyTransient (hα1 : 2 * T.brr.toReal - T.grp.toReal - 3 < α)
    (hα2 : α < T.brr.toReal - 1) : ∀ᵐ x ∂P, (env x).IsWeaklyTransient := by
  obtain ⟨L, h1, h2⟩ := hT.growth
  have hg := T.coe_grp_toReal hgr
  have hb := T.coe_brr_toReal hgr
  have hL := RootedTree.brr_toReal_eq_of_tendsto h1 h2
  rw [hL] at hα1 hα2 hb
  set ε := min ((α - (2 * L - T.grp.toReal - 3)) / 8) ((L - 1 - α) / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (α - (2 * L - T.grp.toReal - 3)) / 8 := min_le_left _ _
  have hε2 : ε ≤ (L - 1 - α) / 2 := min_le_right _ _
  have htrans := h.ae_isTransient henv hgr (by rw [← hb]; exact_mod_cast (by linarith : α + 1 < L))
  filter_upwards [h.ae_series_bounds henv hgr hV hT h1 h2 hα2 hε0 (by linarith), htrans, henv.pos]
    with x ⟨n, hn⟩ hx hpos
  refine ⟨hx, fun hs ↦ ?_⟩
  rw [Env.isStronglyTransient_iff hpos] at hs
  refine RootedTree.not_summable_edge_of_le (f := fun v ↦ (env x).cond v * (env x).hitRoot v *
    (env x).hitRoot (T.parent v)) (s := -(α - 2 * L + 2 - 4 * ε)) ?_ (n := n)
    (fun v hv hle ↦ ?_) hs.2
  · rw [← hg]
    exact_mod_cast (by linarith : -(α - 2 * L + 2 - 4 * ε) < T.grp.toReal + 1)
  · rw [neg_neg]
    exact (hn v hv hle).1

end AsymptoticDrift

/-! ### Theorem 1.4 -/

/-- **Theorem 1.4(a).** Assume that `gr_p(𝒯) < ∞` and that Assumption 1.3(a)-(c) holds. The walk is
almost surely transient if `α < br_r(𝒯) - 1` and almost surely recurrent if `α > br_r(𝒯) - 1`. It is
almost surely null recurrent if `br_r(𝒯) - 1 < α < gr_p(𝒯) + 1` and almost surely positive recurrent if
`α > gr_p(𝒯) + 1`. -/
theorem AsymptoticDrift.recurrence_transience (h : AsymptoticDrift P env α)
    (henv : IsRandomEnv P env) (hgr : T.grp < ⊤) :
    (α < T.brr.toReal - 1 → ∀ᵐ x ∂P, (env x).IsTransient) ∧
    (T.brr.toReal - 1 < α → ∀ᵐ x ∂P, (env x).IsRecurrent) ∧
    (T.brr.toReal - 1 < α → α < T.grp.toReal + 1 → ∀ᵐ x ∂P, (env x).IsNullRecurrent) ∧
    (T.grp.toReal + 1 < α → ∀ᵐ x ∂P, (env x).IsPositiveRecurrent) := by
  have hg := T.coe_grp_toReal hgr
  have hb := T.coe_brr_toReal hgr
  refine ⟨fun hα ↦ h.ae_isTransient henv hgr ?_, fun hα ↦ h.ae_isRecurrent henv hgr ?_,
    fun hα1 hα2 ↦ h.ae_isNullRecurrent henv hgr ?_ ?_,
    fun hα ↦ h.ae_isPositiveRecurrent henv hgr ?_⟩
  · rw [← hb]
    exact_mod_cast (by linarith : α + 1 < T.brr.toReal)
  · rw [← hb]
    exact_mod_cast (by linarith : T.brr.toReal < α + 1)
  · rw [← hb]
    exact_mod_cast (by linarith : T.brr.toReal < α + 1)
  · rw [← hg]
    exact_mod_cast hα2
  · rw [← hg]
    exact_mod_cast hα

/-- **Theorem 1.4(b).** Assume in addition that Assumption 1.3(d) and the conditions (6) and (7) hold.
The walk is almost surely strongly transient if `α < 2 br_r(𝒯) - gr_p(𝒯) - 3` and almost surely weakly
transient if `2 br_r(𝒯) - gr_p(𝒯) - 3 < α < br_r(𝒯) - 1`. -/
theorem AsymptoticDrift.strong_weak_transience (h : AsymptoticDrift P env α)
    (henv : IsRandomEnv P env) (hgr : T.grp < ⊤) (hV : HasSmallCoreVariance P env)
    (hT : HasRegularCore T) :
    (α < 2 * T.brr.toReal - T.grp.toReal - 3 → ∀ᵐ x ∂P, (env x).IsStronglyTransient) ∧
    (2 * T.brr.toReal - T.grp.toReal - 3 < α → α < T.brr.toReal - 1 →
      ∀ᵐ x ∂P, (env x).IsWeaklyTransient) :=
  ⟨h.ae_isStronglyTransient henv hgr hV hT, h.ae_isWeaklyTransient henv hgr hV hT⟩

end RWRETrees
