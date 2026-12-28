module

public import Mathlib

/-! # Laws on path space

* `cyl a n`: the set of paths which agree with `a` up to time `n`.
* `ext_of_cyl`: a finite measure on the path space of a countable set is determined by its values on
  these cylinders.
* `chainLaw κ v`: the law of the Markov chain with transition kernel `κ` started from `v`.
* `chainLaw_cyl_succ`: the transition law, in the form
  `P_v(X_0 = a_0, …, X_{n+1} = a_{n+1}) = P_v(X_0 = a_0, …, X_n = a_n) κ(a_n, a_{n+1})`.
* `chainLaw_eq_bind`: conditioning on the first step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace RWRETrees

variable {V : Type*}

/-- The set of paths which agree with `a` up to time `n`. -/
def cyl (a : ℕ → V) (n : ℕ) : Set (ℕ → V) := {x | ∀ i ≤ n, x i = a i}

theorem mem_cyl {a x : ℕ → V} {n : ℕ} : x ∈ cyl a n ↔ ∀ i ≤ n, x i = a i := Iff.rfl

theorem cyl_succ (a : ℕ → V) (n : ℕ) : cyl a (n + 1) = cyl a n ∩ {x | x (n + 1) = a (n + 1)} := by
  ext x
  simp only [mem_cyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.le_succ_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), h _ (Or.inr rfl)⟩, by
    rintro ⟨h1, h2⟩ i (hi | rfl)
    exacts [h1 i hi, h2]⟩

theorem cyl_congr {a b : ℕ → V} {n : ℕ} (h : ∀ i ≤ n, a i = b i) : cyl a n = cyl b n := by
  ext x
  exact ⟨fun hx i hi ↦ (hx i hi).trans (h i hi), fun hx i hi ↦ (hx i hi).trans (h i hi).symm⟩

theorem self_mem_cyl (a : ℕ → V) (n : ℕ) : a ∈ cyl a n := fun _ _ ↦ rfl

theorem cyl_eq_preimage (a : ℕ → V) (n : ℕ) :
    cyl a n = frestrictLe (π := fun _ ↦ V) n ⁻¹' {fun i : Iic n ↦ a i} := by
  ext x
  simp only [mem_cyl, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, frestrictLe_apply,
    Subtype.forall, mem_Iic]

/-- The path which starts with `v` and then follows `x`. -/
def consPath (v : V) (x : ℕ → V) : ℕ → V := fun n ↦ Nat.casesOn n v x

@[simp] theorem consPath_zero (v : V) (x : ℕ → V) : consPath v x 0 = v := rfl

@[simp] theorem consPath_succ (v : V) (x : ℕ → V) (n : ℕ) : consPath v x (n + 1) = x n := rfl

theorem preimage_consPath_cyl_succ (v : V) (a : ℕ → V) (n : ℕ) (h : a 0 = v) :
    consPath v ⁻¹' cyl a (n + 1) = cyl (fun i ↦ a (i + 1)) n := by
  ext x
  simp only [Set.mem_preimage, mem_cyl]
  constructor
  · intro hx i hi
    exact hx (i + 1) (by omega)
  · intro hx i hi
    cases i with
    | zero => exact h.symm
    | succ i => exact hx i (by omega)

theorem preimage_consPath_cyl_of_ne (v : V) (a : ℕ → V) (n : ℕ) (h : a 0 ≠ v) :
    consPath v ⁻¹' cyl a n = ∅ := by
  ext x
  simp only [Set.mem_preimage, mem_cyl, Set.mem_empty_iff_false, iff_false]
  exact fun hx ↦ h (hx 0 (Nat.zero_le n)).symm

variable [MeasurableSpace V]

theorem measurable_consPath (v : V) : Measurable (consPath v) := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

/-- The transition kernels of the chain, as functions of the past. -/
noncomputable def pastKernel (κ : Kernel V V) (n : ℕ) : Kernel ((i : Iic n) → V) V :=
  κ.comap (fun x ↦ x ⟨n, by simp⟩) (measurable_pi_apply _)

instance (κ : Kernel V V) [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (pastKernel κ n) := by
  unfold pastKernel
  infer_instance

theorem pastKernel_apply (κ : Kernel V V) (n : ℕ) (x : (i : Iic n) → V) :
    pastKernel κ n x = κ (x ⟨n, by simp⟩) := rfl

variable [DiscreteMeasurableSpace V]

theorem measurableSet_cyl (a : ℕ → V) (n : ℕ) : MeasurableSet (cyl a n) := by
  rw [cyl_eq_preimage]
  exact measurable_frestrictLe n (measurableSet_singleton _)

/-- A finite measure on the path space of a countable set is determined by the cylinders. -/
theorem ext_of_cyl [Countable V] {μ ν : Measure (ℕ → V)} [IsFiniteMeasure μ]
    (h : ∀ a n, μ (cyl a n) = ν (cyl a n)) : μ = ν := by
  have hmap : ∀ n, μ.map (frestrictLe (π := fun _ ↦ V) n) = ν.map (frestrictLe n) := by
    intro n
    refine Measure.ext_of_singleton fun s ↦ ?_
    rw [Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _)]
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · exact (hV.false (s ⟨0, by simp⟩)).elim
    · classical
      have : (frestrictLe (π := fun _ ↦ V) n ⁻¹' {s}) =
          cyl (fun i ↦ if hi : i ≤ n then s ⟨i, by simpa using hi⟩ else v) n := by
        rw [cyl_eq_preimage]
        congr 2
        funext i
        have hi : (i : ℕ) ≤ n := mem_Iic.1 i.2
        simp only [hi, dite_true]
      rw [this, h]
  have h1 : IsProjectiveLimit μ fun I ↦ μ.map (I.restrict) := fun I ↦ rfl
  have h2 : IsProjectiveLimit ν fun I ↦ μ.map (I.restrict) := by
    refine (isProjectiveLimit_nat_iff (X := fun _ ↦ V) ?_ ν).2 fun n ↦ (hmap n).symm
    intro I J hJ
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  exact h1.unique h2

/-! ### The law of a Markov chain -/

/-- The law of the Markov chain with transition kernel `κ` started from `v`. -/
noncomputable def chainLaw (κ : Kernel V V) [IsMarkovKernel κ] (v : V) : Measure (ℕ → V) :=
  Kernel.traj (X := fun _ ↦ V) (pastKernel κ) 0 fun _ ↦ v

variable (κ : Kernel V V) [IsMarkovKernel κ]

instance (v : V) : IsProbabilityMeasure (chainLaw κ v) := by
  unfold chainLaw
  infer_instance

theorem chainLaw_cyl_zero_self (v : V) (a : ℕ → V) (h : a 0 = v) : chainLaw κ v (cyl a 0) = 1 := by
  rw [cyl_eq_preimage, chainLaw, ← Measure.map_apply (measurable_frestrictLe 0)
    (measurableSet_singleton _), Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self,
    Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem,
    Pi.one_apply]
  rw [Set.mem_singleton_iff]
  funext i
  have : (i : ℕ) = 0 := Nat.le_zero.1 (mem_Iic.1 i.2)
  rw [this, h]

theorem chainLaw_ae_zero (v : V) : ∀ᵐ x ∂chainLaw κ v, x 0 = v := by
  have h := chainLaw_cyl_zero_self κ v (fun _ ↦ v) rfl
  rw [← prob_compl_eq_zero_iff (measurableSet_cyl _ _)] at h
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) h
  exact fun hx' ↦ hx (hx' 0 le_rfl)

theorem chainLaw_cyl_zero (v : V) (a : ℕ → V) (h : a 0 ≠ v) : chainLaw κ v (cyl a 0) = 0 := by
  have h1 := chainLaw_ae_zero κ v
  rw [ae_iff] at h1
  exact measure_mono_null (fun x hx hx' ↦ h ((hx 0 le_rfl).symm.trans hx')) h1

/-- The transition law of the chain. -/
theorem chainLaw_cyl_succ (v : V) (a : ℕ → V) (n : ℕ) :
    chainLaw κ v (cyl a (n + 1)) = chainLaw κ v (cyl a n) * κ (a n) {a (n + 1)} := by
  have h := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ ↦ V) (κ := pastKernel κ)
    (Nat.zero_le n) (x₀ := fun _ ↦ v)
  have h1 := congrArg (fun μ ↦ μ ({fun i : Iic n ↦ a i} ×ˢ {a (n + 1)})) h
  beta_reduce at h1
  rw [Measure.map_apply (by fun_prop)
    ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    ← Kernel.traj_map_frestrictLe_apply, Measure.map_apply (measurable_frestrictLe n)
      (measurableSet_singleton _), ← cyl_eq_preimage] at h1
  have h2 : cyl a (n + 1) = (fun x : ℕ → V ↦ (frestrictLe (π := fun _ ↦ V) n x, x (n + 1))) ⁻¹'
      ({fun i : Iic n ↦ a i} ×ˢ {a (n + 1)}) := by
    rw [cyl_succ, cyl_eq_preimage]
    rfl
  rw [h2]
  exact h1.symm

/-- The joint law of two consecutive states. -/
theorem chainLaw_pair [Countable V] (v : V) (n : ℕ) (S : Set (V × V)) :
    chainLaw κ v {x | (x n, x (n + 1)) ∈ S} =
      ∫⁻ x, κ (x n) {w | (x n, w) ∈ S} ∂chainLaw κ v := by
  have h := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ ↦ V) (κ := pastKernel κ)
    (Nat.zero_le n) (x₀ := fun _ ↦ v)
  have hS : MeasurableSet {q : ((i : Iic n) → V) × V | (q.1 ⟨n, by simp⟩, q.2) ∈ S} := by
    have hm : Measurable fun q : ((i : Iic n) → V) × V ↦ (q.1 ⟨n, by simp⟩, q.2) := by fun_prop
    exact hm (.of_discrete (s := S))
  have h1 := congrArg (fun μ ↦ μ {q : ((i : Iic n) → V) × V | (q.1 ⟨n, by simp⟩, q.2) ∈ S}) h
  beta_reduce at h1
  rw [Measure.map_apply (by fun_prop) hS, Measure.compProd_apply hS,
    ← Kernel.traj_map_frestrictLe_apply, lintegral_map (Measurable.of_discrete)
      (measurable_frestrictLe n)] at h1
  exact h1.symm

/-- Conditioning on the first step: `P_v(E) = ∫ P_w((v, X_0, X_1, …) ∈ E) κ(v, dw)`. -/
theorem chainLaw_apply [Countable V] (v : V) {E : Set (ℕ → V)} (hE : MeasurableSet E) :
    chainLaw κ v E = ∫⁻ w, chainLaw κ w (consPath v ⁻¹' E) ∂κ v := by
  have hmeas : Measurable fun w ↦ (chainLaw κ w).map (consPath v) := Measurable.of_discrete
  have key : chainLaw κ v = (κ v).bind fun w ↦ (chainLaw κ w).map (consPath v) := by
    refine ext_of_cyl fun a n ↦ ?_
    rw [Measure.bind_apply (measurableSet_cyl _ _) hmeas.aemeasurable]
    simp_rw [Measure.map_apply (measurable_consPath v) (measurableSet_cyl _ _)]
    by_cases h0 : a 0 = v
    · have h1 : ∀ n, ∫⁻ w, chainLaw κ w (consPath v ⁻¹' cyl a (n + 1)) ∂κ v =
          κ v {a 1} * chainLaw κ (a 1) (cyl (fun i ↦ a (i + 1)) n) := by
        intro n
        rw [preimage_consPath_cyl_succ v a n h0]
        have h2 : ∀ w, chainLaw κ w (cyl (fun i ↦ a (i + 1)) n) =
            ({a 1} : Set V).indicator (fun w ↦ chainLaw κ w (cyl (fun i ↦ a (i + 1)) n)) w := by
          intro w
          by_cases hw : w = a 1
          · rw [Set.indicator_of_mem (by simpa using hw)]
          · rw [Set.indicator_of_notMem (by simpa using hw)]
            refine measure_mono_null (fun x hx ↦ ?_)
              (chainLaw_cyl_zero κ w (fun i ↦ a (i + 1)) (Ne.symm hw))
            exact fun i hi ↦ hx i (hi.trans (Nat.zero_le n))
        rw [lintegral_congr h2, lintegral_indicator (measurableSet_singleton _),
          Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      induction n with
      | zero =>
        rw [chainLaw_cyl_zero_self κ v a h0]
        have : consPath v ⁻¹' cyl a 0 = Set.univ := by
          ext x
          simp only [Set.mem_preimage, mem_cyl, Set.mem_univ, iff_true]
          intro i hi
          obtain rfl : i = 0 := by omega
          exact h0.symm
        simp [this]
      | succ n ih =>
        rw [chainLaw_cyl_succ, ih, h1]
        cases n with
        | zero =>
          have : consPath v ⁻¹' cyl a 0 = Set.univ := by
            ext x
            simp only [Set.mem_preimage, mem_cyl, Set.mem_univ, iff_true]
            intro i hi
            obtain rfl : i = 0 := by omega
            exact h0.symm
          rw [this, chainLaw_cyl_zero_self κ (a 1) _ rfl, h0]
          simp
        | succ n => rw [h1, chainLaw_cyl_succ, mul_assoc]
    · simp only [preimage_consPath_cyl_of_ne v a n h0, measure_empty, lintegral_zero]
      refine measure_mono_null (fun x hx ↦ ?_) (chainLaw_cyl_zero κ v a h0)
      exact fun i hi ↦ hx i (hi.trans (Nat.zero_le n))
  calc chainLaw κ v E = (κ v).bind (fun w ↦ (chainLaw κ w).map (consPath v)) E := by rw [← key]
    _ = _ := by
      rw [Measure.bind_apply hE hmeas.aemeasurable]
      simp_rw [Measure.map_apply (measurable_consPath v) hE]

end RWRETrees
