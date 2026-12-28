module

public import RWRETrees.RandomEnv.Independence
public import RWRETrees.AsymptoticDrift.ExpMoment
public import RWRETrees.LargeDeviation.PathBound

/-! # Assumption 1.3 on the random environment

* `logRatio env e`: the random variable `B_e = log A_e`.
* `AsymptoticDrift P env α`: Assumption 1.3(a)-(c).
* `AsymptoticDrift.exists_exp_moment_bounds`: the bound (41) for `B_e - E[B_e]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology Nat

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω]

/-- The random variable `B_e = log A_e`. -/
noncomputable def logRatio (env : Ω → Env T) (e : V) (x : Ω) : ℝ := Real.log ((env x).ratio e)

/-- Assumption 1.3(a)-(c). The statement includes that the moments of `B_e` in (a) and (b) are finite
for all edges far from the root. -/
structure AsymptoticDrift (P : Measure Ω) (env : Ω → Env T) (α : ℝ) : Prop where
  /-- (a) `max_{|e| = n} |n E[B_e] + α| → 0`. -/
  mean : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ e, T.level e = n →
    Integrable (logRatio env e) P ∧ |n * ∫ x, logRatio env e x ∂P + α| ≤ ε
  /-- (b) For each `δ > 0` there are `m` and `K > 0` with
  `|E[(B_e - E[B_e])^j]| ≤ K Var(B_e) j! δ^(-j)` for `|e| ≥ m` and `j ≥ 3`. -/
  moment : ∀ δ > 0, ∃ m : ℕ, ∃ K > 0, ∀ e, m ≤ T.level e →
    (∀ j : ℕ, Integrable (fun x ↦ logRatio env e x ^ j) P) ∧ ∀ j ≥ 3,
      |∫ x, (logRatio env e x - ∫ y, logRatio env e y ∂P) ^ j ∂P| ≤
        K * Var[logRatio env e; P] * j ! * δ⁻¹ ^ j
  /-- (c) `max_{|e| = n} ∑_{σ ∈ 𝒫_e} Var(B_σ) = o(log n)`. -/
  variance : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ e, T.level e = n →
    ∑ σ ∈ T.path e, Var[logRatio env σ; P] ≤ ε * Real.log n

variable {P : Measure Ω} {env : Ω → Env T} {α : ℝ}

theorem measurable_logRatio (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (e : V) :
    Measurable (logRatio env e) := (measurable_ratio h e).log

theorem log_cond_eq_sum {ω : Env T} (hω : ω.Pos) (e : V) :
    Real.log (ω.cond e) = ∑ σ ∈ T.path e, Real.log (ω.ratio σ) :=
  Real.log_prod fun _ hσ ↦ (Env.ratio_pos hω (T.mem_path.1 hσ).1).ne'

theorem integrable_sub_const_pow {X : Ω → ℝ} [IsFiniteMeasure P]
    (h : ∀ j : ℕ, Integrable (fun x ↦ X x ^ j) P) (c : ℝ) (j : ℕ) :
    Integrable (fun x ↦ (X x - c) ^ j) P := by
  have h1 : (fun x ↦ (X x - c) ^ j) = fun x ↦
      ∑ i ∈ range (j + 1), X x ^ i * ((-c) ^ (j - i) * (j.choose i)) := by
    funext x
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  exact integrable_finsetSum _ fun i _ ↦ (h i).mul_const _

/-- **The bound (41)** for the centred random variables `B_e - E[B_e]`. -/
theorem AsymptoticDrift.exists_exp_moment_bounds [IsProbabilityMeasure P]
    (h : AsymptoticDrift P env α) (henv : IsRandomEnv P env) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ K > 0, ∀ e, m ≤ T.level e → Integrable (logRatio env e) P ∧ ∀ t : ℝ, |t| ≤ δ →
      Integrable (fun x ↦ Real.exp (t * (logRatio env e x - ∫ y, logRatio env e y ∂P))) P ∧
      1 ≤ ∫ x, Real.exp (t * (logRatio env e x - ∫ y, logRatio env e y ∂P)) ∂P ∧
      ∫ x, Real.exp (t * (logRatio env e x - ∫ y, logRatio env e y ∂P)) ∂P ≤
        Real.exp (K / 2 * Var[logRatio env e; P]) := by
  obtain ⟨m, K, hK, hm⟩ := h.moment (2 * δ) (by positivity)
  refine ⟨m, max K ((2 * δ) ^ 2 / 2), lt_max_of_lt_left hK, fun e he ↦ ?_⟩
  obtain ⟨hint, hmom⟩ := hm e he
  have hB : Integrable (logRatio env e) P := by simpa using hint 1
  refine ⟨hB, fun t ht ↦ ?_⟩
  set c := ∫ y, logRatio env e y ∂P with hc
  have hBm := measurable_logRatio henv.measurable e
  have hvar : 0 ≤ Var[logRatio env e; P] := variance_nonneg _ _
  refine exp_moment_bounds (X := fun x ↦ logRatio env e x - c) (hBm.sub_const c)
    (integrable_sub_const_pow hint c) ?_ hδ (hK.le.trans (le_max_left _ _)) hvar
    (fun j hj ↦ ?_) ht
  · rw [integral_sub hB (integrable_const _), integral_const, probReal_univ, one_smul, ← hc, sub_self]
  · rcases hj.eq_or_lt with rfl | hj'
    · -- the second moment is the variance
      have h1 : ∫ x, (logRatio env e x - c) ^ 2 ∂P = Var[logRatio env e; P] :=
        (variance_eq_integral hBm.aemeasurable).symm
      rw [h1, abs_of_nonneg hvar]
      have h2 : (2 * δ) ^ 2 / 2 ≤ max K ((2 * δ) ^ 2 / 2) := le_max_right _ _
      calc Var[logRatio env e; P]
          = (2 * δ) ^ 2 / 2 * Var[logRatio env e; P] * (2 ! : ℕ) * (2 * δ)⁻¹ ^ 2 := by
            rw [Nat.factorial_two]
            field_simp
            norm_num
        _ ≤ _ := by gcongr
    · refine (hmom j hj').trans ?_
      have h2 : K ≤ max K ((2 * δ) ^ 2 / 2) := le_max_left _ _
      gcongr

end RWRETrees
