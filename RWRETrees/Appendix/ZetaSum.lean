module

public import Mathlib

/-! # Tails of the zeta series (Appendix C)

* `isEquivalent_tsum_add_rpow_neg`: Lemma C.1, `∑_{n ≥ 1} (x + n)^(-s) ∼ (s - 1)⁻¹ x^(1 - s)` as
  `x → ∞`, for `s > 1`. -/

@[expose] public section

open Filter Finset Asymptotics
open scoped Topology

namespace RWRETrees

/-- The integral `∫_0^a (x + t)^(-s) dt` in terms of powers. -/
theorem integral_rpow_neg {s x : ℝ} (hs : 1 < s) (hx : 0 < x) (a : ℕ) :
    ∫ t in x..x + a, t ^ (-s) = (s - 1)⁻¹ * (x ^ (1 - s) - (x + a) ^ (1 - s)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + a) := by
    rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) a])]
    exact fun h ↦ absurd h.1 (not_le.2 hx)
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -s + 1 = -(s - 1) by ring,
    show 1 - s = -(s - 1) by ring]
  have : s - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem antitoneOn_rpow_neg {s x : ℝ} (hs : 1 < s) (hx : 0 < x) (a : ℕ) :
    AntitoneOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc x (x + a)) := fun t ht u _ htu ↦
  Real.rpow_le_rpow_of_nonpos (hx.trans_le ht.1) htu (by linarith)

theorem summable_add_rpow_neg {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    Summable fun n : ℕ ↦ (x + (n + 1 : ℕ)) ^ (-s) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s < -1)))
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- The upper bound `∑_{n ≥ 1} (x + n)^(-s) ≤ ∫_0^∞ (x + t)^(-s) dt = (s - 1)⁻¹ x^(1 - s)`. -/
theorem tsum_add_rpow_neg_le {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    ∑' n : ℕ, (x + (n + 1 : ℕ)) ^ (-s) ≤ (s - 1)⁻¹ * x ^ (1 - s) := by
  refine (summable_add_rpow_neg hs hx).tsum_le_of_sum_range_le fun a ↦ ?_
  refine ((antitoneOn_rpow_neg hs hx a).sum_le_integral).trans ?_
  rw [integral_rpow_neg hs hx]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
  have : 0 ≤ (x + a) ^ (1 - s) := by positivity
  linarith

/-- The lower bound `(s - 1)⁻¹ x^(1 - s) ≤ ∑_{n ≥ 0} (x + n)^(-s)`. -/
theorem le_tsum_add_rpow_neg {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    (s - 1)⁻¹ * x ^ (1 - s) ≤ x ^ (-s) + ∑' n : ℕ, (x + (n + 1 : ℕ)) ^ (-s) := by
  have hsum := summable_add_rpow_neg hs hx
  have hsum' : Summable fun n : ℕ ↦ (x + n) ^ (-s) := (summable_nat_add_iff 1).1 hsum
  have h1 : Tendsto (fun a : ℕ ↦ (s - 1)⁻¹ * (x ^ (1 - s) - (x + a) ^ (1 - s))) atTop
      (𝓝 ((s - 1)⁻¹ * (x ^ (1 - s) - 0))) := by
    refine (tendsto_const_nhds.sub ?_).const_mul _
    have h2 : Tendsto (fun a : ℕ ↦ x + (a : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h3 := (tendsto_rpow_neg_atTop (y := s - 1) (by linarith)).comp h2
    simpa [Function.comp_def, neg_sub] using h3
  rw [sub_zero] at h1
  refine le_of_tendsto h1 (Eventually.of_forall fun a ↦ ?_)
  rw [← integral_rpow_neg hs hx]
  refine ((antitoneOn_rpow_neg hs hx a).integral_le_sum).trans ?_
  refine (hsum'.sum_le_tsum _ fun n _ ↦ by positivity).trans_eq ?_
  rw [hsum'.tsum_eq_zero_add]
  simp

/-- **Lemma C.1.** For `s > 1` we have `∑_{n ≥ 1} (x + n)^(-s) ∼ (s - 1)⁻¹ x^(-s + 1)` as
`x → ∞`. -/
theorem isEquivalent_tsum_add_rpow_neg {s : ℝ} (hs : 1 < s) :
    (fun x : ℝ ↦ ∑' n : ℕ, (x + (n + 1 : ℕ)) ^ (-s)) ~[atTop]
      fun x ↦ (s - 1)⁻¹ * x ^ (-s + 1) := by
  have hs1 : 0 < s - 1 := by linarith
  have hexp : -s + 1 = 1 - s := by ring
  rw [hexp]
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖∑' n : ℕ, (x + (n + 1 : ℕ)) ^ (-s) - (s - 1)⁻¹ * x ^ (1 - s)‖ ≤ 1 * ‖x ^ (-s)‖ := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h1 := tsum_add_rpow_neg_le hs hx
    have h2 := le_tsum_add_rpow_neg hs hx
    rw [one_mul, Real.norm_of_nonneg (by positivity : 0 ≤ x ^ (-s)), Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(by positivity : 0 ≤ x ^ (-s))]
  refine (IsBigO.of_bound 1 hbound).trans_isLittleO ?_
  refine IsLittleO.const_mul_right (inv_ne_zero hs1.ne') ?_
  have h3 : (fun x : ℝ ↦ x ^ (-s)) =ᶠ[atTop] fun x ↦ x ^ (-1 : ℝ) * x ^ (1 - s) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx]
    ring_nf
  refine h3.trans_isLittleO ?_
  have h4 : (fun x : ℝ ↦ x ^ (-1 : ℝ)) =o[atTop] fun _ ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]
    exact tendsto_rpow_neg_atTop zero_lt_one
  simpa using h4.mul_isBigO (isBigO_refl (fun x : ℝ ↦ x ^ (1 - s)) atTop)

end RWRETrees
