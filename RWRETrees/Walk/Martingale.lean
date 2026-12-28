module

public import Mathlib.Probability.Martingale.Convergence
public import RWRETrees.Walk.Environment

/-! # The martingale of a function which is harmonic outside the root

Let `τ = inf {n ≥ 0 : X_n = ρ}`, and let `g` be a bounded nonnegative function on the vertices with
`g(v) = ∑_w ω_{v,w} g(w)` for each `v ≠ ρ`.

* `Env.martingale_stoppedProcess`: the process `Y_n = g(X_{n ∧ τ})` is a martingale under `P_{ω,v}`.
* `Env.hitRoot_mul_le_of_harmonic`: `P_{ω,v}(τ < ∞) g(ρ) ≤ g(v)`, by the martingale convergence theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Preorder
open scoped ENNReal Topology

namespace RWRETrees.Env

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : RootedTree V} (ω : Env T)

/-- The transition law of the walk, given its path up to time `n`. -/
theorem law_cyl_inter (v : V) (a : ℕ → V) (n : ℕ) (w : V) :
    ω.law v (cyl a n ∩ {x | x (n + 1) = w}) = ω.law v (cyl a n) * ENNReal.ofReal (ω.prob (a n) w) := by
  classical
  set a' : ℕ → V := fun i ↦ if i ≤ n then a i else w with ha'
  have h1 : cyl a' n = cyl a n := cyl_congr fun i hi ↦ if_pos hi
  have h2 : a' (n + 1) = w := if_neg (by omega)
  have h3 : a' n = a n := if_pos le_rfl
  have h4 := ω.law_cyl_succ v a' n
  rwa [cyl_succ, h1, h2, h3] at h4

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
open scoped Classical in
/-- `g(X_{n ∧ τ})` is `g(ρ)` if the walk visits the root up to time `n`, and `g(X_n)` otherwise. -/
theorem stoppedProcess_hitTime_eq (T : RootedTree V) (g : V → ℝ) (n : ℕ) (x : ℕ → V) :
    stoppedProcess (fun n (x : ℕ → V) ↦ g (x n)) (hitTime {T.root}) n x =
      if ∃ i ≤ n, x i ∈ ({T.root} : Set V) then g T.root else g (x n) := by
  split_ifs with h
  · have h1 := hitTime_le_iff.2 h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h1)
    have h2 := (hitTime_eq_coe_iff.1 hm.symm).1
    rw [Set.mem_singleton_iff] at h2
    rw [stoppedProcess_eq_of_ge h1]
    change g (x (hitTime {T.root} x).untopA) = g T.root
    rw [← hm, ← h2]
    rfl
  · have h1 : (n : ℕ∞) ≤ hitTime {T.root} x := (not_le.1 fun h' ↦ h (hitTime_le_iff.1 h')).le
    exact stoppedProcess_eq_of_le h1

variable {g : V → ℝ} {S : ℝ}

/-- **The martingale** `Y_n = g(X_{n ∧ τ})` for a bounded function `g` which is harmonic outside the root. -/
theorem martingale_stoppedProcess (hS : ∀ v, |g v| ≤ S)
    (hg : ∀ v, v ≠ T.root → g v = ∑ w ∈ T.nbrs v, ω.prob v w * g w) (v : V) :
    Martingale (stoppedProcess (fun n (x : ℕ → V) ↦ g (x n)) (hitTime {T.root})) Filtration.piLE
      (ω.law v) := by
  classical
  have := T.countable
  set Y := stoppedProcess (fun n (x : ℕ → V) ↦ g (x n)) (hitTime {T.root}) with hY
  have hYeq : ∀ n x, Y n x = if ∃ i ≤ n, x i ∈ ({T.root} : Set V) then g T.root else g (x n) :=
    fun n x ↦ stoppedProcess_hitTime_eq T g n x
  -- `Y_n` is a function of `X_0, …, X_n`
  have hadapted : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ V)) Y := by
    intro n
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have h1 : Y n = (fun a : Iic n → V ↦ if ∃ i, a i ∈ ({T.root} : Set V) then g T.root else
        g (a ⟨n, by simp⟩)) ∘ frestrictLe n := by
      funext x
      rw [hYeq]
      simp only [Function.comp_apply, frestrictLe_apply, Subtype.exists, mem_Iic, exists_prop]
    rw [h1]
    exact (Measurable.comp .of_discrete (comap_measurable _)).stronglyMeasurable
  have hYm : ∀ n, Measurable (Y n) := fun n ↦
    ((hadapted n).mono (Filtration.piLE.le n)).measurable
  have hYS : ∀ n x, |Y n x| ≤ S := fun n x ↦ by
    rw [hYeq]
    split_ifs
    exacts [hS _, hS _]
  have hint : ∀ n, Integrable (Y n) (ω.law v) := fun n ↦
    Integrable.of_bound (hYm n).aestronglyMeasurable S (Eventually.of_forall fun x ↦ hYS n x)
  -- the increments on a cylinder
  have hcyl : ∀ (a : ℕ → V) (n : ℕ), ∫ x in cyl a n, Y n x ∂ω.law v = ∫ x in cyl a n, Y (n + 1) x ∂ω.law v := by
    intro a n
    by_cases ha : ∃ i ≤ n, a i ∈ ({T.root} : Set V)
    · -- the root has been visited
      refine setIntegral_congr_fun (measurableSet_cyl a n) fun x hx ↦ ?_
      obtain ⟨i, hi, hia⟩ := ha
      have h1 : x i ∈ ({T.root} : Set V) := by rwa [mem_cyl.1 hx i hi]
      rw [hYeq, hYeq, if_pos ⟨i, hi, h1⟩, if_pos ⟨i, by omega, h1⟩]
    · have han : a n ≠ T.root := fun h ↦ ha ⟨n, le_rfl, h⟩
      have h1 : ∀ x ∈ cyl a n, Y n x = g (a n) := fun x hx ↦ by
        have h2 : ¬∃ i ≤ n, x i ∈ ({T.root} : Set V) := fun ⟨i, hi, h3⟩ ↦
          ha ⟨i, hi, by rwa [← mem_cyl.1 hx i hi]⟩
        rw [hYeq, if_neg h2, mem_cyl.1 hx n le_rfl]
      have h2 : ∀ x ∈ cyl a n, Y (n + 1) x = g (x (n + 1)) := fun x hx ↦ by
        rw [hYeq]
        split_ifs with h3
        · obtain ⟨i, hi, h4⟩ := h3
          rcases Nat.lt_or_ge n i with h5 | h5
          · have h6 : i = n + 1 := by omega
            rw [← h6, Set.mem_singleton_iff.1 h4]
          · exact absurd ⟨i, h5, by rwa [← mem_cyl.1 hx i h5]⟩ ha
        · rfl
      rw [setIntegral_congr_fun (measurableSet_cyl a n) h1,
        setIntegral_congr_fun (measurableSet_cyl a n) h2, setIntegral_const, smul_eq_mul]
      -- the next vertex is a neighbour `w` of `a_n` with probability `ω_{a_n, w}`
      have hm : ∀ w, MeasurableSet {x : ℕ → V | x (n + 1) = w} := fun w ↦ by
        have h3 : Measurable fun x : ℕ → V ↦ x (n + 1) := measurable_pi_apply (n + 1)
        exact h3 (measurableSet_singleton w)
      have h3 : ∀ᵐ x ∂(ω.law v).restrict (cyl a n), g (x (n + 1)) =
          ∑ w ∈ T.nbrs (a n), {x : ℕ → V | x (n + 1) = w}.indicator (fun _ ↦ g w) x := by
        rw [ae_restrict_iff' (measurableSet_cyl a n)]
        filter_upwards [ω.law_ae_mem_nbrs v] with x hx hxa
        have h4 : x (n + 1) ∈ T.nbrs (a n) := by
          rw [← mem_cyl.1 hxa n le_rfl]
          exact hx n
        have h5 := Finset.sum_eq_single_of_mem (s := T.nbrs (a n))
          (f := fun w ↦ {x : ℕ → V | x (n + 1) = w}.indicator (fun _ ↦ g w) x) _ h4 fun w _ hw ↦
            Set.indicator_of_notMem (s := {x : ℕ → V | x (n + 1) = w}) (fun h ↦ hw (Eq.symm h)) _
        rw [h5]
        exact (Set.indicator_of_mem (s := {y : ℕ → V | y (n + 1) = x (n + 1)}) rfl
          fun _ ↦ g (x (n + 1))).symm
      rw [integral_congr_ae h3, integral_finsetSum _ fun w _ ↦ (integrable_const _).indicator (hm w),
        hg _ han, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [integral_indicator_const _ (hm w), Measure.real, Measure.real, Measure.restrict_apply (hm w),
        Set.inter_comm, law_cyl_inter, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ω.nonneg _ _),
        smul_eq_mul, mul_assoc]
  refine martingale_nat hadapted hint fun n ↦ ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le n) (hint (n + 1))
    (fun s _ _ ↦ (hint n).integrableOn) (fun s hs _ ↦ ?_) (hadapted n).aestronglyMeasurable
  -- an event in `σ(X_0, …, X_n)` is a countable union of cylinders
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨A, -, rfl⟩ := hs
  set c : A → ℕ → V := fun a i ↦ if hi : i ≤ n then (a : Iic n → V) ⟨i, mem_Iic.2 hi⟩ else T.root
    with hc
  have hca : ∀ (a : A) (x : ℕ → V), x ∈ cyl (c a) n ↔ frestrictLe n x = a := by
    intro a x
    rw [mem_cyl, funext_iff, Subtype.forall]
    refine forall_congr' fun i ↦ ⟨fun h hi ↦ ?_, fun h hi ↦ ?_⟩
    · rw [frestrictLe_apply, h (mem_Iic.1 hi)]
      exact dif_pos (mem_Iic.1 hi)
    · have h1 := h (mem_Iic.2 hi)
      rw [frestrictLe_apply] at h1
      simp only [hc, dif_pos hi]
      exact h1
  have hunion : frestrictLe (π := fun _ ↦ V) n ⁻¹' A = ⋃ a : A, cyl (c a) n := by
    ext x
    rw [Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨⟨_, h⟩, (hca _ x).2 rfl⟩, fun ⟨a, ha⟩ ↦ by
      rw [(hca a x).1 ha]
      exact a.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun a : A ↦ cyl (c a) n) := fun a b hab ↦
    Set.disjoint_left.2 fun x hxa hxb ↦ hab (Subtype.ext (((hca a x).1 hxa).symm.trans ((hca b x).1 hxb)))
  rw [hunion, integral_iUnion (fun a ↦ measurableSet_cyl _ n) hdisj (hint n).integrableOn,
    integral_iUnion (fun a ↦ measurableSet_cyl _ n) hdisj (hint (n + 1)).integrableOn]
  exact tsum_congr fun a ↦ hcyl _ n

/-- **The martingale convergence theorem** for `Y_n = g(X_{n ∧ τ})` gives
`g(v) = E_{ω,v}[Y] ≥ E_{ω,v}[Y 1_{τ < ∞}] = P_{ω,v}(τ < ∞) g(ρ)`, where `Y = lim_n Y_n`. -/
theorem hitRoot_mul_le_of_harmonic (h0 : ∀ v, 0 ≤ g v) (hS : ∀ v, g v ≤ S)
    (hg : ∀ v, v ≠ T.root → g v = ∑ w ∈ T.nbrs v, ω.prob v w * g w) (v : V) :
    ω.hitRoot v * g T.root ≤ g v := by
  classical
  have hS' : ∀ v, |g v| ≤ S := fun v ↦ by
    rw [abs_of_nonneg (h0 v)]
    exact hS v
  have hM := ω.martingale_stoppedProcess hS' hg v
  set Y := stoppedProcess (fun n (x : ℕ → V) ↦ g (x n)) (hitTime {T.root}) with hY
  have hYeq : ∀ n x, Y n x = if ∃ i ≤ n, x i ∈ ({T.root} : Set V) then g T.root else g (x n) :=
    fun n x ↦ stoppedProcess_hitTime_eq T g n x
  have hY0 : ∀ n x, 0 ≤ Y n x := fun n x ↦ by
    rw [hYeq]
    split_ifs
    exacts [h0 _, h0 _]
  have hYS : ∀ n x, ‖Y n x‖ ≤ S := fun n x ↦ by
    rw [hYeq]
    split_ifs
    exacts [hS' _, hS' _]
  -- the limit `Y`
  obtain ⟨Z, hZ⟩ : ∃ Z : (ℕ → V) → ℝ, ∀ᵐ x ∂ω.law v, Tendsto (fun n ↦ Y n x) atTop (𝓝 (Z x)) := by
    refine ⟨_, hM.submartingale.ae_tendsto_limitProcess (R := S.toNNReal) fun n ↦ ?_⟩
    refine (eLpNorm_le_of_ae_bound (Eventually.of_forall (hYS n))).trans (le_of_eq ?_)
    rw [measure_univ, ENNReal.one_rpow, one_mul]
    rfl
  -- `E[Y] = g(v)`
  have hYint : ∀ n, ∫ x, Y n x ∂ω.law v = g v := fun n ↦ by
    have h1 := hM.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h1
    have h2 : Y 0 =ᵐ[ω.law v] fun _ ↦ g v := by
      filter_upwards [ω.law_ae_zero v] with x hx
      rw [hYeq]
      split_ifs with h
      · obtain ⟨i, hi, h3⟩ := h
        obtain rfl : i = 0 := by omega
        rw [← hx, Set.mem_singleton_iff.1 h3]
      · rw [hx]
    rw [← h1, integral_congr_ae h2, integral_const, probReal_univ, one_smul]
  have h1 : ∫ x, Z x ∂ω.law v = g v := by
    have h2 := tendsto_integral_of_dominated_convergence (fun _ ↦ S)
      (fun n ↦ (hM.integrable n).aestronglyMeasurable) (integrable_const S)
      (fun n ↦ Eventually.of_forall (hYS n)) hZ
    simp only [hYint] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have hZ0 : 0 ≤ᵐ[ω.law v] Z := hZ.mono fun x hx ↦ ge_of_tendsto' hx fun n ↦ hY0 n x
  have hZint : Integrable Z (ω.law v) :=
    Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hM.integrable n).aestronglyMeasurable) hZ) S
        (hZ.mono fun x hx ↦ le_of_tendsto' hx.norm fun n ↦ hYS n x)
  -- `Y = g(ρ)` on the event `{τ < ∞}`
  have h2 : ∀ᵐ x ∂ω.law v, x ∈ hitSet {T.root} ∅ → Z x = g T.root := by
    filter_upwards [hZ] with x hx ⟨i, hi, _⟩
    refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [hYeq, if_pos ⟨i, hn, hi⟩]
  have hE := measurableSet_hitSet {T.root} (∅ : Set V)
  calc ω.hitRoot v * g T.root = ∫ x in hitSet {T.root} ∅, g T.root ∂ω.law v := by
        rw [setIntegral_const, smul_eq_mul]
        rfl
    _ = ∫ x in hitSet {T.root} ∅, Z x ∂ω.law v := (setIntegral_congr_ae hE h2).symm
    _ ≤ ∫ x, Z x ∂ω.law v := setIntegral_le_integral hZint hZ0
    _ = g v := h1

end RWRETrees.Env
