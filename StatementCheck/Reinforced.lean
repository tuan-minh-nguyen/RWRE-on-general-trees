module

public import StatementCheck.Walks

/-! # The dictionary for reinforced processes

* `isERRW`: the edge-reinforced random walks in `Definitions.lean` are those of the library.
* `isVRJP`: the vertex-reinforced jump processes in `Definitions.lean` are those of the library.
* `isMixedJumpProcess`: the mixture of Markov jump processes in Lemma 7.2.
* `clock_eq_integral`: the formula `∑_v (L(v, t)² - ℓ_v²) = 2 ∫_0^t L(z_s, s) ds` for the clock. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V}

/-- If `max_{|v| = n} |f_n(v)|` tends to zero, then `|f_n(v)| ≤ ε` for all vertices far from the root. -/
theorem Represents.eventually_abs_le (h : Represents T G) {f : ℕ → V → ℝ}
    (hf : Tendsto (fun n : ℕ ↦ ⨆ v : {v // G.dist T.root v = n}, |f n v|) atTop (𝓝 0)) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ v, T.level v = n → |f n v| ≤ ε := by
  filter_upwards [hf.eventually_lt_const hε] with n hn v hv
  have h1 : {v | G.dist T.root v = n}.Finite := by
    rw [h.setOf_dist_eq]
    exact Finset.finite_toSet _
  have : Finite {v // G.dist T.root v = n} := h1.to_subtype
  exact (le_ciSup (f := fun v : {v // G.dist T.root v = n} ↦ |f n v|) (Set.finite_range _).bddAbove
    ⟨v, by rw [h.dist_root, hv]⟩).trans hn.le

theorem traversals_eq (y : ℕ → V) (n : ℕ) (u v : V) :
    StatementCheck.traversals y n s(u, v) = RWRETrees.traversals y n u v := by
  classical
  rw [StatementCheck.traversals, RWRETrees.traversals, Finset.card_filter]

theorem localTime_eq (ℓ : V → ℝ) (z : ℝ → V) (v : V) (t : ℝ) :
    localTime ℓ z v t = occupation ℓ z v t := rfl

theorem jumpTime_eq (s : ℕ → ℝ) (n : ℕ) : StatementCheck.jumpTime s n = RWRETrees.jumpTime s n := rfl

theorem clock_eq (ℓ : V → ℝ) (z : ℝ → V) (t : ℝ) :
    StatementCheck.clock ℓ z t = RWRETrees.clock ℓ z t := rfl

theorem dirichletLaw_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) : dirichletLaw a = dirichlet a := rfl

theorem inverseGaussianLaw_eq (μ lam : ℝ) : inverseGaussianLaw μ lam = invGaussian μ lam := rfl

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω}

namespace Represents

variable [G.LocallyFinite] (h : Represents T G)

include h

omit [DiscreteMeasurableSpace V] in
/-- The edge-reinforced random walks are those of the library. -/
theorem isERRW {δ : V → ℝ} {Y : ℕ → Ω → V} (hY : IsEdgeReinforcedWalk G T.root P δ Y) :
    IsERRW T δ P Y := by
  classical
  refine ⟨hY.measurable, hY.start, fun n y ↦ ?_⟩
  filter_upwards [hY.step n y] with ω hω
  refine hω.trans ?_
  simp only [errwProb, traversals_eq, h.neighborFinset, G.adj_comm (Y n ω), h y (Y n ω)]

omit [DiscreteMeasurableSpace V] in
/-- The vertex-reinforced jump processes are those of the library. -/
theorem isVRJP {ℓ : V → ℝ} {Z : ℝ → Ω → V} {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}
    (hZ : IsVertexReinforcedJumpProcess G T.root P ℓ Z X S) : IsVRJP T ℓ P Z X S := by
  classical
  refine ⟨hZ.measurable_position, hZ.measurable_time, hZ.start, hZ.time_pos, fun n u t ht ↦ ?_, hZ.path⟩
  have h1 := hZ.step n u t ht
  rw [bot_sup_eq] at h1
  filter_upwards [h1, hZ.time_pos, hZ.path] with ω hω hpos hpath
  refine hω.trans ?_
  have h2 : IsJumpPath (fun s ↦ Z s ω) (fun k ↦ X k ω) fun k ↦ S k ω := ⟨hpos, hpath⟩
  simp only [localTime_eq, jumpTime_eq, h2.occupation_jumpTime, jumpTail, h.neighborFinset,
    G.adj_comm (X n ω), h u (X n ω)]

omit [DiscreteMeasurableSpace V] in
/-- The mixtures of Markov jump processes in Lemma 7.2 are those of the library. -/
theorem isMixedJumpProcess {ℓ : V → ℝ} {Λ : V → Ω → ℝ} {Z : ℝ → Ω → V} {X : ℕ → Ω → V}
    {S : ℕ → Ω → ℝ} (hZ : IsMixture G T.root P ℓ Λ Z X S) :
    IsMixedJumpProcess T ℓ P (fun e : T.Edge ↦ Λ e) X S := by
  classical
  refine ⟨⟨fun e ↦ hZ.measurable e e.2, hZ.indep, fun e ↦ ?_⟩, ?_, hZ.process.measurable_position,
    hZ.process.measurable_time, hZ.process.start, hZ.process.time_pos, fun n u t ht ↦ ?_⟩
  · rw [hZ.law e e.2, h.parent_eq e.2, inverseGaussianLaw_eq]
  · exact measurable_pi_iff.2 fun e ↦ hZ.measurable e e.2
  · have h1 := hZ.process.step n u t ht
    have h2 : MeasurableSpace.comap (fun ω (e : T.Edge) ↦ Λ e ω) inferInstance =
        ⨆ v : {v // v ≠ T.root}, MeasurableSpace.comap (Λ v) inferInstance := by
      simp only [inferInstance, MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    rw [← h2] at h1
    refine h1.trans (Eventually.of_forall fun ω ↦ ?_)
    have h3 : ∀ w ∈ T.nbrs (X n ω), mixtureRate G T.root ℓ (fun v ↦ Λ v ω) (X n ω) w =
        mixRates T ℓ (extendEdge T fun e ↦ Λ e ω) (fun k ↦ X k ω) (fun k ↦ S k ω) n w := by
      intro w hw
      rw [mixtureRate, mixRates, mixRate]
      by_cases hw' : w ∈ T.children (X n ω)
      · rw [if_pos (h.isParent_iff.2 hw'), if_pos hw', extendEdge,
          dif_pos (RootedTree.ne_root_of_mem_children hw')]
        ring
      · have hX : X n ω ≠ T.root := by
          rcases T.mem_nbrs.1 hw with ⟨h4, _⟩ | h4
          · exact h4
          · exact absurd h4 hw'
        rw [if_neg (fun h4 ↦ hw' (h.isParent_iff.1 h4)), if_neg hw', extendEdge, dif_pos hX]
        rw [one_div, ← div_eq_inv_mul, div_div]
        ring
    have h4 : ∑ w ∈ T.nbrs (X n ω), mixtureRate G T.root ℓ (fun v ↦ Λ v ω) (X n ω) w =
        ∑ w ∈ T.nbrs (X n ω), mixRates T ℓ (extendEdge T fun e ↦ Λ e ω) (fun k ↦ X k ω)
          (fun k ↦ S k ω) n w := Finset.sum_congr rfl h3
    simp only [h.neighborFinset, G.adj_comm (X n ω), h u (X n ω), jumpTail, h4]
    split_ifs with hu
    · rw [h3 u hu]
    · rfl

/-- **Lemma 7.2** in terms of the finite-dimensional distributions of the time-changed process
`Z_{D^{-1}(t)}` and of the mixture. -/
theorem finiteDim_eq [Infinite V] [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ℓ : V → ℝ} (hℓ : ∀ v, 0 < ℓ v) {Z : ℝ → Ω → V}
    {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ} (hZ : IsVertexReinforcedJumpProcess G T.root P ℓ Z X S)
    {Λ : V → Ω' → ℝ} {Υ : ℝ → Ω' → V} {X' : ℕ → Ω' → V} {S' : ℕ → Ω' → ℝ}
    (hΥ : IsMixture G T.root P' ℓ Λ Υ X' S') {ι : Type*} [Finite ι] (t : ι → ℝ) (v : ι → V) :
    P {ω | ∀ i, ∃ r, BeforeExplosion (fun k ↦ S k ω) r ∧
      StatementCheck.clock ℓ (fun s ↦ Z s ω) r = t i ∧ Z r ω = v i} =
      P' {ω | ∀ i, BeforeExplosion (fun k ↦ S' k ω) (t i) ∧ Υ (t i) ω = v i} := by
  have h1 := (h.isVRJP hZ).finiteDim_eq (h.isMixedJumpProcess hΥ) hℓ t fun i ↦ some (v i)
  refine Eq.trans (measure_congr ?_) (h1.trans (measure_congr ?_))
  · filter_upwards [hZ.time_pos, hZ.path] with ω hpos hpath
    have h2 : IsJumpPath (fun s ↦ Z s ω) (fun k ↦ X k ω) fun k ↦ S k ω := ⟨hpos, hpath⟩
    refine propext (forall_congr' fun i ↦ ?_)
    rw [h2.jumpPath_timeChange_eq_some_iff hℓ]
    rfl
  · filter_upwards [hΥ.process.time_pos, hΥ.process.path] with ω hpos hpath
    have h2 : IsJumpPath (fun s ↦ Υ s ω) (fun k ↦ X' k ω) fun k ↦ S' k ω := ⟨hpos, hpath⟩
    refine propext (forall_congr' fun i ↦ ?_)
    rw [h2.jumpPath_eq_some_iff]
    rfl

end Represents

end StatementCheck
