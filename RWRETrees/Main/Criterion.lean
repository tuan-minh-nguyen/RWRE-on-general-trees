module

public import RWRETrees.Main.Transience

/-! # Criteria for recurrence and transience

This file contains the first main result and its corollary.

* `IsRandomEnv.ae_isTransient`: the second part of Theorem 1.1.
* `IsRandomEnv.criterion`: Theorem 1.1.
* `IsRandomEnv.sharp_criterion`: Corollary 1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : RootedTree V}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {env : Ω → Env T}

/-- **Theorem 1.1**, second part: the walk is almost surely transient if `br_r(𝒯) > q̲` and
`φ̄(x) < ∞` for every `x ∈ [0, 1)`. -/
theorem IsRandomEnv.ae_isTransient (h : IsRandomEnv P env) (hq : lowerQ P env < (T.brr : EReal))
    (hφ : ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi P env x < ⊤) : ∀ᵐ x ∂P, (env x).IsTransient := by
  have h1 : ∀ x e, edgeMoment P env x e = edgeMoment P (fun x ↦ (env x).positivePart) x e :=
    edgeMoment_congr_ae (h.ae_positivePart_eq.mono fun _ hx ↦ hx.symm)
  have h2 := h.positivePart.ae_isTransient_of_pos (fun x ↦ (env x).positivePart_pos)
    (by rwa [← lowerQ_congr h1]) fun x hx ↦ by
      rw [← upperPhi_congr (h1 x)]
      exact hφ x hx
  filter_upwards [h2, h.ae_positivePart_eq] with x hx hx'
  rwa [hx'] at hx

/-- **Theorem 1.1.** (Criteria for recurrence and transience.) The random walk in the random
environment is almost surely recurrent if `br_r(𝒯) < q̄`, and it is almost surely transient if
`br_r(𝒯) > q̲` and `φ̄(x) < ∞` for every `x ∈ [0, 1)`. -/
theorem IsRandomEnv.criterion (h : IsRandomEnv P env) :
    ((T.brr : EReal) < upperQ P env → ∀ᵐ x ∂P, (env x).IsRecurrent) ∧
    (lowerQ P env < (T.brr : EReal) → (∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi P env x < ⊤) →
      ∀ᵐ x ∂P, (env x).IsTransient) :=
  ⟨h.ae_isRecurrent, h.ae_isTransient⟩

/-- **Corollary 1.2.** (Sharp phase transition.) Assume that `φ̲(x) = φ̄(x) = φ(x) < ∞` for
`x ∈ [0, 1]`, and let `q = sup_{x ∈ [0, 1]} (x - φ(x))`. Then the walk is almost surely transient if
`br_r(𝒯) > q` and almost surely recurrent if `br_r(𝒯) < q`. The convexity and the lower
semicontinuity of `φ` are not needed. -/
theorem IsRandomEnv.sharp_criterion (h : IsRandomEnv P env) {φ : ℝ → EReal}
    (hfin : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x < ⊤)
    (hφ : ∀ x, φ x < ⊤ → lowerPhi P env x = φ x ∧ upperPhi P env x = φ x) :
    ((⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - φ x)) < (T.brr : EReal) →
      ∀ᵐ x ∂P, (env x).IsTransient) ∧
    ((T.brr : EReal) < (⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - φ x)) →
      ∀ᵐ x ∂P, (env x).IsRecurrent) := by
  have h1 : lowerQ P env = ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - φ x) :=
    biSup_congr fun x hx ↦ by rw [(hφ x (hfin x hx)).1]
  have h2 : upperQ P env = ⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - φ x) :=
    biSup_congr fun x hx ↦ by rw [(hφ x (hfin x hx)).2]
  refine ⟨fun hq ↦ h.ae_isTransient (h1 ▸ hq) fun x hx ↦ ?_, fun hq ↦ h.ae_isRecurrent (h2 ▸ hq)⟩
  have h3 := hfin x (Set.Ico_subset_Icc_self hx)
  rw [(hφ x h3).2]
  exact h3

end RWRETrees
