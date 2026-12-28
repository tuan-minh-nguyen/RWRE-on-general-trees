module

public import RWRETrees.Tree.Edge
public import RWRETrees.Tree.Growth
public import RWRETrees.Markov.PathLaw

/-! # The measure on the boundary defined by a unit flow

For a unit flow `θ` there is a probability measure `μ_θ` on the boundary `∂𝒯` with
`μ_θ(U_e) = θ(e)`, where `U_e` is the set of all rays through the edge `e`. It is the law of the
Markov chain which moves from `v` to its child `w` with probability `θ(w) / θ(v)`.

* `RootedTree.exists_boundaryMeasure`: the measure `μ_θ`.
* `RootedTree.Flow.le_energy`: Proposition 2.3, the lower bound for the energy of a unit flow.
* `RootedTree.le_brr_of_bddAbove`: Proposition 2.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees.RootedTree

variable {V : Type*} {T : RootedTree V}

/-- The set `U_e` of all rays through the edge `e = {v⁻¹, v}`. -/
def through (T : RootedTree V) (e : V) : Set T.Ray := {ξ | ξ (T.level e) = e}

theorem mem_through {e : V} {ξ : T.Ray} : ξ ∈ T.through e ↔ ξ (T.level e) = e := Iff.rfl

theorem through_anti {u v : V} (h : T.IsAnc u v) : T.through v ⊆ T.through u :=
  fun ξ hξ ↦ ξ.apply_level_of_isAnc h hξ

/-- The cylinder `σ`-field on the boundary. -/
@[reducible] def rayField (T : RootedTree V) : MeasurableSpace T.Ray :=
  MeasurableSpace.comap (fun (ξ : T.Ray) (n : ℕ) ↦ ξ n) (@MeasurableSpace.pi ℕ (fun _ ↦ V) fun _ ↦ ⊤)

theorem measurableSet_through (e : V) : MeasurableSet[T.rayField] (T.through e) := by
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  refine ⟨(fun x : ℕ → V ↦ x (T.level e)) ⁻¹' {e}, ?_, rfl⟩
  exact (measurable_pi_apply (T.level e)) (.of_discrete (s := {e}))

section Chain

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

open scoped Classical in
/-- The transition kernel `p(v, w) = θ(w) / θ(v)`, for the children `w` of `v`. -/
noncomputable def Flow.stepKernel (θ : T.Flow) : Kernel V V where
  toFun v := if θ v = 0 then Measure.dirac v
    else ∑ w ∈ T.children v, ENNReal.ofReal (θ w / θ v) • Measure.dirac w
  measurable' := Measurable.of_discrete

theorem Flow.stepKernel_apply (θ : T.Flow) {v : V} (hv : θ v ≠ 0) :
    θ.stepKernel v = ∑ w ∈ T.children v, ENNReal.ofReal (θ w / θ v) • Measure.dirac w := by
  classical
  exact if_neg hv

instance (θ : T.Flow) : IsMarkovKernel θ.stepKernel := by
  classical
  refine ⟨fun v ↦ ?_⟩
  by_cases hv : θ v = 0
  · rw [show θ.stepKernel v = Measure.dirac v from if_pos hv]
    infer_instance
  · refine ⟨?_⟩
    rw [θ.stepKernel_apply hv, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ div_nonneg (θ.nonneg w) (θ.nonneg v),
      ← Finset.sum_div, θ.node_law, div_self hv, ENNReal.ofReal_one]

theorem Flow.stepKernel_singleton (θ : T.Flow) {v w : V} (hv : θ v ≠ 0) (hw : w ∈ T.children v) :
    θ.stepKernel v {w} = ENNReal.ofReal (θ w / θ v) := by
  classical
  rw [θ.stepKernel_apply hv, Measure.finsetSum_apply, Finset.sum_eq_single_of_mem w hw]
  · simp
  · intro u _ huw
    simp [huw]

/-- From a vertex with positive flow, the chain moves to a child with positive flow. -/
theorem Flow.stepKernel_bad (θ : T.Flow) {v : V} (hv : θ v ≠ 0) :
    θ.stepKernel v {w | ¬(w ∈ T.children v ∧ θ w ≠ 0)} = 0 := by
  rw [θ.stepKernel_apply hv, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  by_cases h : θ u = 0
  · rw [h, zero_div, ENNReal.ofReal_zero, zero_smul, Measure.coe_zero, Pi.zero_apply]
  · rw [Measure.smul_apply, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem, smul_zero]
    simp only [Set.mem_ofPred_eq, not_not]
    exact ⟨hu, h⟩

theorem Flow.ae_step (θ : T.Flow) {n : ℕ}
    (h : ∀ᵐ x ∂chainLaw θ.stepKernel T.root, θ (x n) ≠ 0) :
    ∀ᵐ x ∂chainLaw θ.stepKernel T.root, x (n + 1) ∈ T.children (x n) ∧ θ (x (n + 1)) ≠ 0 := by
  have := T.countable
  rw [ae_iff]
  refine (chainLaw_pair θ.stepKernel T.root n
    {q | ¬(q.2 ∈ T.children q.1 ∧ θ q.2 ≠ 0)}).trans ?_
  refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans lintegral_zero
  filter_upwards [h] with x hx
  exact θ.stepKernel_bad hx

theorem Flow.ae_ne_zero (θ : T.Flow) (hθ : θ.IsUnit) (n : ℕ) :
    ∀ᵐ x ∂chainLaw θ.stepKernel T.root, θ (x n) ≠ 0 := by
  induction n with
  | zero =>
    filter_upwards [chainLaw_ae_zero θ.stepKernel T.root] with x hx
    rw [hx, show θ T.root = 1 from hθ]
    exact one_ne_zero
  | succ n ih => exact (θ.ae_step ih).mono fun x hx ↦ hx.2

/-- Almost every path of the chain is a ray. -/
theorem Flow.ae_ray (θ : T.Flow) (hθ : θ.IsUnit) :
    ∀ᵐ x ∂chainLaw θ.stepKernel T.root, x 0 = T.root ∧ ∀ n, x (n + 1) ∈ T.children (x n) :=
  (chainLaw_ae_zero _ _).and
    (ae_all_iff.2 fun n ↦ (θ.ae_step (θ.ae_ne_zero hθ n)).mono fun _ hx ↦ hx.1)

/-- The chain is at `v` at time `|v|` with probability `θ(v)`. -/
theorem Flow.chainLaw_apply_eq (θ : T.Flow) (hθ : θ.IsUnit) (n : ℕ) (v : V)
    (hv : T.level v = n) :
    chainLaw θ.stepKernel T.root {x | x n = v} = ENNReal.ofReal (θ v) := by
  have := T.countable
  have hmeas : ∀ (n : ℕ) (u : V), MeasurableSet {x : ℕ → V | x n = u} := fun n u ↦ by
    have hm : Measurable fun x : ℕ → V ↦ x n := measurable_pi_apply n
    exact hm (.of_discrete (s := {w | w = u}))
  induction n generalizing v with
  | zero =>
    rw [T.level_eq_zero_iff.1 hv, show θ T.root = 1 from hθ, ENNReal.ofReal_one]
    refine (prob_compl_eq_zero_iff (hmeas _ _)).1 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [chainLaw_ae_zero θ.stepKernel T.root] with x hx hx'
    exact hx' hx
  | succ n ih =>
    have hv0 : v ≠ T.root := T.level_pos_iff.1 (by omega)
    have hp : T.level (T.parent v) = n := by rw [T.level_parent, hv, Nat.add_sub_cancel]
    refine (chainLaw_pair θ.stepKernel T.root n {q | q.2 = v}).trans ?_
    have h2 : ∀ᵐ x ∂chainLaw θ.stepKernel T.root,
        θ.stepKernel (x n) {w | (x n, w) ∈ {q : V × V | q.2 = v}} =
        {x : ℕ → V | x n = T.parent v}.indicator (fun _ ↦ θ.stepKernel (T.parent v) {v}) x := by
      filter_upwards [θ.ae_ne_zero hθ n] with x hx
      by_cases hxp : x n = T.parent v
      · rw [Set.indicator_of_mem (by exact hxp), hxp]
        rfl
      · rw [Set.indicator_of_notMem (by exact hxp)]
        refine measure_mono_null (fun w (hw : w = v) ↦ ?_) (θ.stepKernel_bad hx)
        rw [Set.mem_ofPred_eq, hw]
        exact fun h ↦ hxp (T.parent_of_mem_children h.1).symm
    rw [lintegral_congr_ae h2, lintegral_indicator (hmeas _ _), setLIntegral_const, ih _ hp]
    by_cases hzero : θ (T.parent v) = 0
    · have h3 : θ v = 0 := le_antisymm ((θ.le_parent v).trans_eq hzero) (θ.nonneg v)
      rw [hzero, h3, ENNReal.ofReal_zero, mul_zero]
    · rw [θ.stepKernel_singleton hzero (T.mem_children_parent hv0),
        ← ENNReal.ofReal_mul (div_nonneg (θ.nonneg _) (θ.nonneg _)), div_mul_cancel₀ _ hzero]

end Chain

/-- For each unit flow `θ` there is a probability measure `μ_θ` on the boundary with
`μ_θ(U_e) = θ(e)` for each edge `e`. -/
theorem exists_boundaryMeasure {θ : T.Flow} (hθ : θ.IsUnit) :
    ∃ μ : @Measure T.Ray T.rayField, @IsProbabilityMeasure _ T.rayField μ ∧
      ∀ e, μ (T.through e) = ENNReal.ofReal (θ e) := by
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace T.Ray := T.rayField
  have := T.countable
  have hrange : Set.range (fun (ξ : T.Ray) (n : ℕ) ↦ ξ n) =
      {x | x 0 = T.root ∧ ∀ n, x (n + 1) ∈ T.children (x n)} := by
    ext x
    constructor
    · rintro ⟨ξ, rfl⟩
      exact ⟨ξ.apply_zero, ξ.succ_mem⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨x, h0, h1⟩, rfl⟩
  have hmeas : MeasurableSet {x : ℕ → V | x 0 = T.root ∧ ∀ n, x (n + 1) ∈ T.children (x n)} := by
    have h1 : {x : ℕ → V | x 0 = T.root ∧ ∀ n, x (n + 1) ∈ T.children (x n)} =
        {x | x 0 = T.root} ∩ ⋂ n, {x | x (n + 1) ∈ T.children (x n)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [h1]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun n ↦ ?_)
    · have hm : Measurable fun x : ℕ → V ↦ x 0 := measurable_pi_apply 0
      exact hm (.of_discrete (s := {w | w = T.root}))
    · have hm : Measurable fun x : ℕ → V ↦ (x n, x (n + 1)) := by fun_prop
      exact hm (.of_discrete (s := {q : V × V | q.2 ∈ T.children q.1}))
  have hemb : MeasurableEmbedding fun (ξ : T.Ray) (n : ℕ) ↦ ξ n := by
    refine ⟨fun ξ η h ↦ Ray.ext fun n ↦ congrFun h n, comap_measurable _, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    rw [Set.image_preimage_eq_inter_range, hrange]
    exact hS.inter hmeas
  set P := chainLaw θ.stepKernel T.root with hP
  have hray : P (Set.range fun (ξ : T.Ray) (n : ℕ) ↦ ξ n)ᶜ = 0 := by
    rw [hrange, measure_eq_zero_iff_ae_notMem]
    filter_upwards [θ.ae_ray hθ] with x hx hx'
    exact hx' hx
  have key : ∀ S : Set (ℕ → V), (P.comap fun (ξ : T.Ray) (n : ℕ) ↦ ξ n)
      ((fun (ξ : T.Ray) (n : ℕ) ↦ ξ n) ⁻¹' S) = P S := by
    intro S
    rw [hemb.comap_apply, Set.image_preimage_eq_inter_range]
    exact measure_inter_conull hray
  refine ⟨P.comap fun ξ n ↦ ξ n, ⟨?_⟩, fun e ↦ ?_⟩
  · have h1 := key Set.univ
    rw [Set.preimage_univ] at h1
    exact h1.trans measure_univ
  · exact (key {x | x (T.level e) = e}).trans (θ.chainLaw_apply_eq hθ _ e rfl)

/-! ### Energy -/

namespace Flow

/-- The integral of `∑_{e ∈ η} g(e)` over the boundary is `∑_e g(e) θ(e)`. -/
theorem lintegral_tsum_through {θ : T.Flow} {μ : @Measure T.Ray T.rayField}
    (hμ : ∀ e, μ (T.through e) = ENNReal.ofReal (θ e)) (g : T.Edge → ℝ≥0∞) :
    @lintegral _ T.rayField μ (fun η ↦ ∑' e : T.Edge, (T.through e).indicator (fun _ ↦ g e) η) =
      ∑' e : T.Edge, g e * ENNReal.ofReal (θ e) := by
  let _ : MeasurableSpace T.Ray := T.rayField
  have := T.countable
  rw [lintegral_tsum fun e : T.Edge ↦
    (measurable_const.indicator (measurableSet_through (e : V))).aemeasurable]
  exact tsum_congr fun e ↦ by
    rw [lintegral_indicator (measurableSet_through _), setLIntegral_const, hμ]

open scoped Classical in
/-- **Proposition 2.3**, as an inequality in `[0, ∞]`: for each unit flow `θ`, all conductances `c`
and each cutset `π` we have
`∑_e θ(e)² / c(e) ≥ (∑_{e ∈ π} (∑_{σ ≤ e} c(σ)⁻¹)⁻¹)⁻¹`. -/
theorem inv_le_energy {θ : T.Flow} (hθ : θ.IsUnit) {c : V → ℝ} (hc : ∀ v, v ≠ T.root → 0 < c v)
    {π : Set V} (hπ : T.IsCutset π) :
    (∑' e : π, ENNReal.ofReal (∑ σ ∈ T.path e, (c σ)⁻¹)⁻¹)⁻¹ ≤
      ∑' e : T.Edge, ENNReal.ofReal (θ e ^ 2 / c e) := by
  let _ : MeasurableSpace T.Ray := T.rayField
  have := T.countable
  obtain ⟨μ, hprob, hμ⟩ := exists_boundaryMeasure hθ
  lift π to Finset V using hπ.finite
  -- the resistance `R(e) = ∑_{σ ≤ e} c(σ)⁻¹`
  set R : V → ℝ := fun e ↦ ∑ σ ∈ T.path e, (c σ)⁻¹ with hR
  have hRpos : ∀ e ∈ π, 0 < R e := fun e he ↦ by
    have he0 := hπ.ne_root (Finset.mem_coe.2 he)
    exact Finset.sum_pos (fun σ hσ ↦ inv_pos.2 (hc σ (T.mem_path.1 hσ).1))
      ⟨e, T.self_mem_path he0⟩
  -- the sum `∑_{σ ∈ ξ ∩ η} c(σ)⁻¹`
  set F : T.Ray × T.Ray → ℝ≥0∞ := fun q ↦ ∑' e : T.Edge,
    (T.through e ×ˢ T.through e).indicator (fun _ ↦ ENNReal.ofReal (c e)⁻¹) q with hF
  have hmeas : ∀ e : V, MeasurableSet (T.through e ×ˢ T.through e) := fun e ↦
    (measurableSet_through e).prod (measurableSet_through e)
  -- the first identity in (13), by Fubini's theorem
  have h1 : ∑' e : T.Edge, ENNReal.ofReal (θ e ^ 2 / c e) = ∫⁻ q, F q ∂μ.prod μ := by
    rw [hF, lintegral_tsum fun e : T.Edge ↦
      (measurable_const.indicator (hmeas e)).aemeasurable]
    refine tsum_congr fun e ↦ ?_
    rw [lintegral_indicator (hmeas _), setLIntegral_const, Measure.prod_prod, hμ, div_eq_mul_inv,
      mul_comm, ENNReal.ofReal_mul (inv_nonneg.2 (hc e e.2).le), sq,
      ENNReal.ofReal_mul (θ.nonneg _)]
  -- the inequalities in (13): the sets `U_e × U_e`, `e ∈ π`, are disjoint
  have h2 : ∑ e ∈ π, ENNReal.ofReal (R e * θ e ^ 2) ≤ ∫⁻ q, F q ∂μ.prod μ := by
    have hdisj : Set.PairwiseDisjoint (π : Set V) fun e ↦ T.through e ×ˢ T.through e := by
      intro e he f hf hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨ξ, η⟩ ⟨h3, -⟩ ⟨h4, -⟩
      rw [mem_through] at h3 h4
      rcases le_total (T.level e) (T.level f) with hle | hle
      · exact hne (hπ.eq_of_isAnc he hf (by
          rw [← h4, ξ.isAnc_apply_iff hle]
          exact h3))
      · exact hne (hπ.eq_of_isAnc hf he (by
          rw [← h3, ξ.isAnc_apply_iff hle]
          exact h4)).symm
    calc ∑ e ∈ π, ENNReal.ofReal (R e * θ e ^ 2)
        ≤ ∑ e ∈ π, ∫⁻ q in T.through e ×ˢ T.through e, F q ∂μ.prod μ := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have h3 : ∀ q ∈ T.through e ×ˢ T.through e, ENNReal.ofReal (R e) ≤ F q := by
            rintro ⟨ξ, η⟩ ⟨h4, h5⟩
            rw [hR, ENNReal.ofReal_sum_of_nonneg fun σ hσ ↦
              inv_nonneg.2 (hc σ (T.mem_path.1 hσ).1).le]
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ hσ ↦ ?_))
              (T.sum_path_le_tsum_edge (fun σ ↦ (T.through σ ×ˢ T.through σ).indicator
                (fun _ ↦ ENNReal.ofReal (c σ)⁻¹) (ξ, η)) e)
            have h6 := (T.mem_path.1 hσ).2
            exact (Set.indicator_of_mem (s := T.through σ ×ˢ T.through σ) (a := (ξ, η))
              ⟨through_anti h6 h4, through_anti h6 h5⟩ fun _ ↦ ENNReal.ofReal (c σ)⁻¹).symm
          calc ENNReal.ofReal (R e * θ e ^ 2)
              = ENNReal.ofReal (R e) * (μ.prod μ) (T.through e ×ˢ T.through e) := by
                rw [Measure.prod_prod, hμ, ENNReal.ofReal_mul (hRpos e he).le, sq,
                  ENNReal.ofReal_mul (θ.nonneg _)]
            _ = ∫⁻ _ in T.through e ×ˢ T.through e, ENNReal.ofReal (R e) ∂μ.prod μ := by
                rw [setLIntegral_const]
            _ ≤ _ := setLIntegral_mono' (hmeas e) h3
      _ = ∫⁻ q in ⋃ e ∈ π, T.through e ×ˢ T.through e, F q ∂μ.prod μ :=
          (lintegral_biUnion_finset hdisj (fun e _ ↦ hmeas e) _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  -- the inequality (14), by the Cauchy-Schwarz inequality
  have h3 : 1 ≤ (∑ e ∈ π, (R e)⁻¹) * ∑ e ∈ π, R e * θ e ^ 2 := by
    have h4 : (1 : ℝ) = (∑ e ∈ π, θ e) ^ 2 := by rw [θ.sum_cutset hπ, hθ, one_pow]
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq π (fun e ↦ √(R e)⁻¹) fun e ↦ √(R e) * θ e
    have h6 : ∀ e ∈ π, √(R e)⁻¹ * (√(R e) * θ e) = θ e := fun e he ↦ by
      rw [← mul_assoc, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.2 (hRpos e he)).ne', one_mul]
    rw [Finset.sum_congr rfl h6, ← h4] at h5
    refine h5.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun e he ↦ Real.sq_sqrt (inv_nonneg.2 (hRpos e he).le)
    · exact Finset.sum_congr rfl fun e he ↦ by rw [mul_pow, Real.sq_sqrt (hRpos e he).le]
  have hsum : ∑' e : (π : Set V), ENNReal.ofReal (R e)⁻¹ =
      ENNReal.ofReal (∑ e ∈ π, (R e)⁻¹) := by
    rw [Finset.tsum_subtype' π fun e ↦ ENNReal.ofReal (R e)⁻¹,
      ENNReal.ofReal_sum_of_nonneg fun e he ↦ inv_nonneg.2 (hRpos e he).le]
  rw [h1]
  refine le_trans ?_ h2
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun e he ↦
    mul_nonneg (hRpos e he).le (sq_nonneg _)]
  have h7 : 0 < ∑ e ∈ π, (R e)⁻¹ := by
    by_contra! hle
    have h8 : 0 ≤ ∑ e ∈ π, R e * θ e ^ 2 :=
      Finset.sum_nonneg fun e he ↦ mul_nonneg (hRpos e he).le (sq_nonneg _)
    linarith [mul_nonpos_of_nonpos_of_nonneg hle h8]
  rw [← ENNReal.ofReal_inv_of_pos h7]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_le_iff_one_le_mul₀' h7]
  exact h3

/-- **Proposition 2.3.** Let `θ` be a unit flow and let `c` be conductances with
`∑_e θ(e)² / c(e) < ∞`. Then for each cutset `π`
`∑_e θ(e)² / c(e) ≥ (∑_{e ∈ π} (∑_{σ ≤ e} c(σ)⁻¹)⁻¹)⁻¹`. -/
theorem le_energy {θ : T.Flow} (hθ : θ.IsUnit) {c : V → ℝ} (hc : ∀ v, v ≠ T.root → 0 < c v)
    (hfin : Summable fun e : T.Edge ↦ θ e ^ 2 / c e) {π : Set V} (hπ : T.IsCutset π) :
    (∑' e : π, (∑ σ ∈ T.path e, (c σ)⁻¹)⁻¹)⁻¹ ≤ ∑' e : T.Edge, θ e ^ 2 / c e := by
  have h1 := inv_le_energy hθ hc hπ
  have h0 : ∀ e : T.Edge, 0 ≤ θ e ^ 2 / c e := fun e ↦ div_nonneg (sq_nonneg _) (hc e e.2).le
  have hR : ∀ e : V, 0 ≤ (∑ σ ∈ T.path e, (c σ)⁻¹)⁻¹ := fun e ↦
    inv_nonneg.2 (Finset.sum_nonneg fun σ hσ ↦ inv_nonneg.2 (hc σ (T.mem_path.1 hσ).1).le)
  have := hπ.finite.to_subtype
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hfin,
    ← ENNReal.ofReal_tsum_of_nonneg (fun e : π ↦ hR e) (Summable.of_finite)] at h1
  rcases (tsum_nonneg fun e : π ↦ hR e).eq_or_lt with h2 | h2
  · rw [← h2, inv_zero]
    exact tsum_nonneg h0
  · rw [← ENNReal.ofReal_inv_of_pos h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg h0)).1 h1

end Flow

/-! ### Proposition 2.4 -/

theorem Ray.sum_path (η : T.Ray) (g : V → ℝ≥0∞) (N : ℕ) :
    ∑ n ∈ Finset.range N, g (η (n + 1)) = ∑ e ∈ T.path (η N), g e := by
  rw [T.sum_path_eq_sum_Icc, η.level_apply, sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [η.anc_apply (Finset.mem_range.1 hn)]

theorem tsum_through (η : T.Ray) (g : V → ℝ≥0∞) :
    ∑' e : T.Edge, (T.through e).indicator (fun _ ↦ g e) η = ∑' n : ℕ, g (η (n + 1)) := by
  rw [T.tsum_edge_eq_tsum_levelSet fun e ↦ (T.through e).indicator (fun _ ↦ g e) η]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_eq_single_of_mem (η (n + 1)) (T.mem_levelSet.2 (η.level_apply _))]
  · exact Set.indicator_of_mem (by rw [mem_through, η.level_apply]) _
  · intro v hv hne
    refine Set.indicator_of_notMem (fun h ↦ hne ?_) _
    rw [mem_through, T.mem_levelSet.1 hv] at h
    exact h.symm

theorem rpow_le_sum_rpow {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    (2 : ℝ) ^ (-lam) * (n : ℝ) ^ lam ≤ ∑ k ∈ Icc 1 n, (k : ℝ) ^ (lam - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow h.ne']
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total lam 1 with h1 | h1
  · -- each term is at least `n^(λ - 1)`
    have h2 : ∀ k ∈ Icc 1 n, (n : ℝ) ^ (lam - 1) ≤ (k : ℝ) ^ (lam - 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
        (by linarith)
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ h2)
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h3 : (n : ℝ) * (n : ℝ) ^ (lam - 1) = (n : ℝ) ^ lam := by
      rw [Real.rpow_sub_one hn0.ne']
      field_simp
    rw [h3]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
  · -- each of the terms with `k > n / 2` is at least `(n / 2)^(λ - 1)`
    have h2 : ∀ k ∈ Icc (n / 2 + 1) n, ((n : ℝ) / 2) ^ (lam - 1) ≤ (k : ℝ) ^ (lam - 1) :=
      fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have : (n : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : n ≤ 2 * k)
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h3 : Icc (n / 2 + 1) n ⊆ Icc 1 n := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢
      omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ ↦ by positivity)
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ h2)
    rw [Nat.card_Icc, nsmul_eq_mul]
    have h4 : (n : ℝ) / 2 ≤ ((n + 1 - (n / 2 + 1) : ℕ) : ℝ) := by
      have h6 : n ≤ 2 * (n + 1 - (n / 2 + 1)) := by omega
      have h5 : (n : ℝ) ≤ 2 * ((n + 1 - (n / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast h6
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h4 (by positivity))
    have h5 : (n : ℝ) / 2 * ((n : ℝ) / 2) ^ (lam - 1) = ((n : ℝ) / 2) ^ lam := by
      rw [Real.rpow_sub_one (by positivity)]
      field_simp
    rw [h5, Real.div_rpow hn0.le two_pos.le, Real.rpow_neg two_pos.le]
    field_simp

/-- **Proposition 2.4.** If `sup_v ∑_{e ∈ 𝒫_v} θ(e) |e|^(λ - 1) < ∞` for some unit flow `θ`, then
`br_r(𝒯) ≥ λ`. -/
theorem le_brr_of_bddAbove {lam : ℝ} {θ : T.Flow} (hθ : θ.IsUnit)
    (hb : BddAbove (Set.range fun v ↦ ∑ e ∈ T.path v, θ e * (T.level e : ℝ) ^ (lam - 1))) :
    ENNReal.ofReal lam ≤ T.brr := by
  rcases le_or_gt lam 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0]
    exact zero_le
  by_contra! hlt
  obtain ⟨S, hS⟩ := hb
  -- the conductances `c(e) = |e|^(-λ + 1)`
  set c : V → ℝ := fun e ↦ (T.level e : ℝ) ^ (-lam + 1) with hc
  have hlev : ∀ v, v ≠ T.root → (0 : ℝ) < T.level v := fun v hv ↦ by
    exact_mod_cast T.level_pos_iff.2 hv
  have hcpos : ∀ v, v ≠ T.root → 0 < c v := fun v hv ↦ Real.rpow_pos_of_pos (hlev v hv) _
  have hcinv : ∀ v, v ≠ T.root → (c v)⁻¹ = (T.level v : ℝ) ^ (lam - 1) := fun v hv ↦ by
    rw [hc, ← Real.rpow_neg (hlev v hv).le]
    ring_nf
  -- the energy is finite, by Fubini's theorem
  have hfin : ∑' e : T.Edge, ENNReal.ofReal (θ e ^ 2 / c e) ≤ ENNReal.ofReal S := by
    let _ : MeasurableSpace T.Ray := T.rayField
    obtain ⟨μ, hprob, hμ⟩ := exists_boundaryMeasure hθ
    have h1 := Flow.lintegral_tsum_through hμ fun e ↦ ENNReal.ofReal (θ e / c e)
    have h2 : ∑' e : T.Edge, ENNReal.ofReal (θ e ^ 2 / c e) =
        ∑' e : T.Edge, ENNReal.ofReal (θ e / c e) * ENNReal.ofReal (θ e) :=
      tsum_congr fun e ↦ by
        rw [← ENNReal.ofReal_mul (div_nonneg (θ.nonneg _) (hcpos e e.2).le)]
        congr 1
        ring
    rw [h2, ← h1]
    calc _ ≤ ∫⁻ _ : T.Ray, ENNReal.ofReal S ∂μ := by
          refine lintegral_mono fun η ↦ ?_
          rw [tsum_through η fun e ↦ ENNReal.ofReal (θ e / c e), ENNReal.tsum_eq_iSup_nat]
          refine iSup_le fun N ↦ ?_
          rw [η.sum_path fun e ↦ ENNReal.ofReal (θ e / c e), ← ENNReal.ofReal_sum_of_nonneg
            fun e he ↦ div_nonneg (θ.nonneg e) (hcpos e (T.mem_path.1 he).1).le]
          refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hS ⟨η N, rfl⟩))
          exact Finset.sum_congr rfl fun e he ↦ by
            rw [div_eq_mul_inv, hcinv e (T.mem_path.1 he).1]
      _ = ENNReal.ofReal S := by rw [lintegral_const, measure_univ, mul_one]
  -- there are cutsets along which `∑ |e|^(-λ)` tends to zero
  have hzero := minCut_powWeight_eq_zero hlt
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ lam) with hK
  have hKtop : K ≠ ∞ := ENNReal.ofReal_ne_top
  have hK0 : K ≠ 0 := by
    rw [hK, Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h3 : ∀ π, T.IsCutset π → (K * ∑' e : π, T.powWeight lam e)⁻¹ ≤ ENNReal.ofReal S := by
    intro π hπ
    refine le_trans ?_ ((Flow.inv_le_energy hθ hcpos hπ).trans hfin)
    rw [ENNReal.inv_le_inv, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e ↦ ?_
    have he := hπ.ne_root e.2
    have hle := hlev e he
    rw [hK, powWeight, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (2 : ℝ) ^ (-lam) * (T.level (e : V) : ℝ) ^ lam ≤ ∑ σ ∈ T.path e, (c σ)⁻¹ := by
      refine (rpow_le_sum_rpow h0 _).trans_eq ?_
      rw [T.sum_path_eq_sum_Icc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [hcinv _ (T.anc_ne_root hk.1 hk.2), T.level_anc hk.2]
    refine (inv_anti₀ (by positivity) h4).trans_eq ?_
    rw [mul_inv, Real.rpow_neg two_pos.le, inv_inv, Real.rpow_neg hle.le]
  have h5 : (ENNReal.ofReal S)⁻¹ ≤ K * T.minCut (T.powWeight lam) := by
    rw [minCut, ENNReal.mul_iInf_of_ne hK0 hKtop]
    refine le_iInf fun π ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hK0 hKtop]
    refine le_iInf fun hπ ↦ ?_
    exact ENNReal.inv_le_iff_inv_le.1 (h3 π hπ)
  rw [hzero, mul_zero, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h5
  exact ENNReal.ofReal_ne_top h5

end RWRETrees.RootedTree
