module

public import RWRETrees.Tree.BoundaryMeasure
public import RWRETrees.Walk.DoobTransform

/-! # Criteria for conductances of polynomial order

Deterministic criteria for the random walk in a fixed environment whose conductances are bounded from
below or from above by powers of `|e|`.

* `Env.isTransient_of_le_cond`: transience if `c(e) ≥ |e|^(-a)` for large `|e|` and
  `a < br_r(𝒯) - 1`.
* `Env.isRecurrent_of_cond_le`: recurrence if `c(e) ≤ |e|^(-a)` for large `|e|` and
  `a > br_r(𝒯) - 1`.
* `RootedTree.summable_edge_of_le`, `RootedTree.not_summable_edge_of_le`: comparison of the sum of a
  function over the edges with the Dirichlet series `∑ M_n n^(-s)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

namespace RootedTree

/-- For `s < br_r(𝒯)` there is a unit flow `θ` with `θ(e) ≤ K |e|^(-s)`. For `s ≤ 0` one may take the
unit flow along a ray. -/
theorem exists_isUnit_flow_le [Infinite V] {s : ℝ} (hs : (s : EReal) < (T.brr : EReal)) :
    ∃ θ : T.Flow, θ.IsUnit ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ e, e ≠ T.root → θ e ≤ K * (T.level e : ℝ) ^ (-s) := by
  rcases le_or_gt s 0 with h0 | h0
  · obtain ⟨ξ⟩ : Nonempty T.Ray := inferInstance
    refine ⟨Flow.ofRay ξ, Flow.isUnit_ofRay ξ, 1, zero_le_one, fun e he ↦ ?_⟩
    rw [one_mul]
    exact ((Flow.isUnit_ofRay ξ).le_one e).trans
      (Real.one_le_rpow (one_le_level he) (neg_nonneg.2 h0))
  · have h1 : ENNReal.ofReal s < T.brr := by
      rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left h0.le]
    rw [T.brr_eq_iSup_flow] at h1
    simp only [lt_iSup_iff] at h1
    obtain ⟨lam, hlam0, ⟨θ, hθ1, hθ2⟩, hlam⟩ := h1
    have hle : s < lam := (ENNReal.ofReal_lt_ofReal_iff hlam0).1 hlam
    have hstr : 0 < θ.strength := θ.strength_pos_iff.2 hθ1
    refine ⟨θ.normalize, θ.isUnit_normalize hstr, θ.strength⁻¹, (inv_pos.2 hstr).le, fun e he ↦ ?_⟩
    rw [Flow.normalize_apply]
    refine mul_le_mul_of_nonneg_left ((hθ2 e he).trans ?_) (inv_pos.2 hstr).le
    exact Real.rpow_le_rpow_of_exponent_le (one_le_level he) (by linarith)

/-- A sum over a path is at most the sum over the finitely many edges close to the root plus the sum
over the edges far from the root. -/
theorem sum_path_le {f g : V → ℝ} (hg : ∀ e, 0 ≤ g e) {n : ℕ}
    (h : ∀ e, e ≠ T.root → n ≤ T.level e → f e ≤ g e) (v : V) : ∑ e ∈ T.path v, f e ≤
      ∑ e ∈ (T.finite_level_lt n).toFinset, |f e| + ∑ e ∈ T.path v, g e := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (T.path v) (fun e ↦ T.level e < n)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun e _ ↦ le_abs_self (f e)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ abs_nonneg _)
    simpa using (Finset.mem_filter.1 he).2
  · refine (Finset.sum_le_sum fun e he ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦ hg e)
    rw [Finset.mem_filter] at he
    exact h e (T.mem_path.1 he.1).1 (not_lt.1 he.2)

/-- The sum of `|e|^(-s)` over the edges is the Dirichlet series `∑ M_n n^(-s)`. -/
theorem summable_level_rpow_iff (s : ℝ) :
    (Summable fun e : T.Edge ↦ (T.level (e : V) : ℝ) ^ (-s)) ↔
      Summable fun n : ℕ ↦ (T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  rw [T.summable_edge_iff (f := fun e ↦ (T.level e : ℝ) ^ (-s)) fun v _ ↦ by positivity,
    T.tsum_edge_eq_tsum_levelSet fun e ↦ ENNReal.ofReal ((T.level e : ℝ) ^ (-s))]
  have h1 : ∀ n : ℕ, ∑ v ∈ T.levelSet (n + 1), ENNReal.ofReal ((T.level v : ℝ) ^ (-s)) =
      ENNReal.ofReal ((T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
    intro n
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [T.mem_levelSet.1 hv], Finset.sum_const,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      RootedTree.levelCard]
  simp only [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ h.tsum_ofReal_ne_top⟩
  refine (ENNReal.summable_toReal h).congr fun n ↦ ?_
  exact ENNReal.toReal_ofReal (by positivity)

theorem finite_edge_level_lt (n : ℕ) : {e : T.Edge | T.level (e : V) < n}.Finite :=
  (T.finite_level_lt n).preimage Subtype.val_injective.injOn

/-- If `0 ≤ f(e) ≤ K |e|^(-s)` for large `|e|` and `s > gr_p(𝒯) + 1`, then `∑_e f(e) < ∞`. -/
theorem summable_edge_of_le [Infinite V] {f : V → ℝ} (hf : ∀ e, e ≠ T.root → 0 ≤ f e) {s : ℝ}
    (hs : T.grp + 1 < s) {n : ℕ} (h : ∀ e, e ≠ T.root → n ≤ T.level e →
      f e ≤ (T.level e : ℝ) ^ (-s)) : Summable fun e : T.Edge ↦ f e := by
  refine Summable.of_norm_bounded_eventually
    ((summable_level_rpow_iff s).2 (T.summable_levelCard_of_lt hs)) ?_
  rw [Filter.eventually_cofinite]
  refine (finite_edge_level_lt (T := T) n).subset fun e he ↦ ?_
  by_contra hlt
  refine he ?_
  rw [Real.norm_of_nonneg (hf e e.2)]
  exact h e e.2 (not_lt.1 hlt)

/-- If `f(e) ≥ |e|^(-s)` for large `|e|` and `s < gr_p(𝒯) + 1`, then `∑_e f(e) = ∞`. -/
theorem not_summable_edge_of_le [Infinite V] {f : V → ℝ} {s : ℝ}
    (hs : (s : EReal) < T.grp + 1) {n : ℕ} (h : ∀ e, e ≠ T.root → n ≤ T.level e →
      (T.level e : ℝ) ^ (-s) ≤ f e) : ¬Summable fun e : T.Edge ↦ f e := by
  intro hsum
  refine T.not_summable_levelCard_of_lt hs ((summable_level_rpow_iff s).1 ?_)
  refine Summable.of_norm_bounded_eventually hsum ?_
  rw [Filter.eventually_cofinite]
  refine (finite_edge_level_lt (T := T) n).subset fun e he ↦ ?_
  by_contra hlt
  refine he ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact h e e.2 (not_lt.1 hlt)

end RootedTree

namespace Env

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] {ω : Env T}

/-- Transience for conductances with `c(e) ≥ |e|^(-a)`, where `a + 1 < s < br_r(𝒯)`. -/
theorem isTransient_of_le_cond [Infinite V] (hω : ω.Pos) {a s : ℝ} (hs : (s : EReal) < (T.brr : EReal))
    (has : a + 1 < s) {n : ℕ}
    (hn : ∀ e, n ≤ T.level e → (T.level e : ℝ) ^ (-a) ≤ ω.cond e) : ω.IsTransient := by
  obtain ⟨θ, hθ, K, hK, hle⟩ := RootedTree.exists_isUnit_flow_le hs
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ (a - s) :=
    Real.summable_nat_rpow.2 (by linarith)
  refine (isTransient_iff_exists_flow hω).2 ⟨θ, hθ,
    ⟨∑ e ∈ (T.finite_level_lt n).toFinset, |θ e / ω.cond e| + K * ∑' k : ℕ, (k : ℝ) ^ (a - s), ?_⟩⟩
  rintro _ ⟨v, rfl⟩
  refine (RootedTree.sum_path_le (g := fun e ↦ K * (T.level e : ℝ) ^ (a - s)) (n := n)
    (fun e ↦ by positivity) (fun e he hne ↦ ?_) v).trans (add_le_add le_rfl ?_)
  · have hlev : (0 : ℝ) < T.level e := by exact_mod_cast T.level_pos_iff.2 he
    rw [div_le_iff₀ (cond_pos hω e)]
    calc θ e ≤ K * (T.level e : ℝ) ^ (-s) := hle e he
      _ = K * (T.level e : ℝ) ^ (a - s) * (T.level e : ℝ) ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add hlev]
          congr 2
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hn e hne) (by positivity)
  · rw [← Finset.mul_sum, T.sum_path_eq_sum_Icc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [T.level_anc (Finset.mem_Icc.1 hk).2]]
    exact hsum.sum_le_tsum _ fun k _ ↦ by positivity

/-- Recurrence for conductances with `c(e) ≤ |e|^(-a)`, where `br_r(𝒯) < a + 1`. -/
theorem isRecurrent_of_cond_le (hω : ω.Pos) {a : ℝ}
    (ha : (T.brr : EReal) < ((a + 1 : ℝ) : EReal)) {n : ℕ}
    (hn : ∀ e, n ≤ T.level e → ω.cond e ≤ (T.level e : ℝ) ^ (-a)) : ω.IsRecurrent := by
  rw [← ω.not_isTransient_iff hω]
  intro hT
  obtain ⟨θ, hθ, B, hB⟩ := (isTransient_iff_exists_flow hω).1 hT
  -- apply Proposition 2.4 with `λ = a + 1`
  have h1 : ENNReal.ofReal (a + 1) ≤ T.brr := by
    refine RootedTree.le_brr_of_bddAbove hθ
      ⟨∑ e ∈ (T.finite_level_lt n).toFinset, |θ e * (T.level e : ℝ) ^ (a + 1 - 1)| + B, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (RootedTree.sum_path_le (g := fun e ↦ θ e / ω.cond e) (n := n)
      (fun e ↦ div_nonneg (θ.nonneg e) (cond_pos hω e).le) (fun e he hne ↦ ?_) v).trans
      (add_le_add le_rfl (hB ⟨v, rfl⟩))
    have hlev : (0 : ℝ) < T.level e := by exact_mod_cast T.level_pos_iff.2 he
    rw [div_eq_mul_inv, add_sub_cancel_right]
    refine mul_le_mul_of_nonneg_left ?_ (θ.nonneg e)
    rw [← inv_inv ((T.level e : ℝ) ^ a), ← Real.rpow_neg hlev.le]
    exact inv_anti₀ (cond_pos hω e) (hn e hne)
  have h2 : 0 < a + 1 := by
    have h3 : (0 : EReal) < ((a + 1 : ℝ) : EReal) := (EReal.coe_ennreal_nonneg _).trans_lt ha
    exact_mod_cast h3
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left h2.le] at h1
  exact absurd ha (not_lt.2 h1)

end Env

end RWRETrees
