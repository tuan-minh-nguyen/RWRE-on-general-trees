module

public import RWRETrees.Reinforced.TransitionLaw
public import StatementCheck.Walks

/-! # The dictionary for reinforced processes

* `isERRW_iff`: the edge-reinforced random walks in `Definitions.lean` are those of the library.
* `isVRJP_iff`: the vertex-reinforced jump processes in `Definitions.lean` are those of the library.
* `isMixedJumpProcess`, `isMixture`: the mixture of Markov jump processes in Lemma 7.2.
* `clock_eq_integral_of_path`: the formula `D(t) = 2 ∫_0^t L(Z_s, s) ds` in Section 7, for a path.
* `transition_law`: a vertex-reinforced jump process in the sense of `Definitions.lean` has the transition
  law in Section 1.1, `P(Z_{t+h} = v ∣ ℋ_t) = L(v, t) h + o(h)` on the event `Z_t ∼ v`. -/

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

/-- The formula `∑_v (L(v, t)² - ℓ_v²) = 2 ∫_0^t L(z_r, r) dr` in Section 7 for the times before the
explosion. The path `z` has the positions `x_n` and the holding times `s_n > 0`. -/
theorem clock_eq_integral_of_path {ℓ : V → ℝ} {z : ℝ → V} {x : ℕ → V} {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hz : ∀ n t, StatementCheck.jumpTime s n ≤ t → t < StatementCheck.jumpTime s (n + 1) → z t = x n)
    {t : ℝ} (ht : BeforeExplosion s t) :
    StatementCheck.clock ℓ z t = 2 * ∫ r in (0 : ℝ)..t, localTime ℓ z (z r) r := by
  have h : IsJumpPath z x s := ⟨hs, hz⟩
  obtain ⟨ht0, n, hn⟩ := ht
  obtain ⟨k, _, h1, h2⟩ := h.exists_jump ht0 hn
  exact h.clock_eq_integral k h1 h2.le

theorem dirichletLaw_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) : dirichletLaw a = dirichlet a := rfl

theorem inverseGaussianLaw_eq (μ lam : ℝ) : inverseGaussianLaw μ lam = invGaussian μ lam := rfl

variable [MeasurableSpace V] [DiscreteMeasurableSpace V] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω}

namespace Represents

variable [G.LocallyFinite] (h : Represents T G)

include h

omit [DiscreteMeasurableSpace V] in
/-- The edge-reinforced random walks are those of the library. -/
theorem isERRW_iff {δ : V → ℝ} {Y : ℕ → Ω → V} :
    IsEdgeReinforcedWalk G T.root P δ Y ↔ IsERRW T δ P Y := by
  classical
  constructor
  · intro hY
    refine ⟨hY.measurable, hY.start, fun n y ↦ ?_⟩
    filter_upwards [hY.step n y] with ω hω
    refine hω.trans ?_
    simp only [errwProb, traversals_eq, h.neighborFinset, G.adj_comm (Y n ω), h y (Y n ω)]
  · intro hY
    refine ⟨hY.measurable, hY.start, fun n y ↦ ?_⟩
    filter_upwards [hY.step n y] with ω hω
    refine hω.trans ?_
    simp only [errwProb, traversals_eq, h.neighborFinset, G.adj_comm (Y n ω), h y (Y n ω)]

omit [DiscreteMeasurableSpace V] in
theorem isERRW {δ : V → ℝ} {Y : ℕ → Ω → V} (hY : IsEdgeReinforcedWalk G T.root P δ Y) :
    IsERRW T δ P Y := h.isERRW_iff.1 hY

omit [DiscreteMeasurableSpace V] in
/-- The vertex-reinforced jump processes are those of the library. -/
theorem isVRJP_iff {ℓ : V → ℝ} {Z : ℝ → Ω → V} {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ} :
    IsVertexReinforcedJumpProcess G T.root P ℓ Z X S ↔ IsVRJP T ℓ P Z X S := by
  classical
  -- the two expressions for the conditional probabilities agree for all paths with positive holding times
  have key : ∀ (n : ℕ) (u : V) (t : ℝ) (ω : Ω), (∀ n, 0 < S n ω) →
      (∀ n t, StatementCheck.jumpTime (fun k ↦ S k ω) n ≤ t →
        t < StatementCheck.jumpTime (fun k ↦ S k ω) (n + 1) → Z t ω = X n ω) →
      (if G.Adj (X n ω) u then
        localTime ℓ (fun s ↦ Z s ω) u (StatementCheck.jumpTime (fun k ↦ S k ω) n) /
          (∑ w ∈ G.neighborFinset (X n ω),
            localTime ℓ (fun s ↦ Z s ω) w (StatementCheck.jumpTime (fun k ↦ S k ω) n)) *
          Real.exp (-((∑ w ∈ G.neighborFinset (X n ω),
            localTime ℓ (fun s ↦ Z s ω) w (StatementCheck.jumpTime (fun k ↦ S k ω) n)) * t)) else 0) =
      jumpTail T (X n ω) (vrjpWeight ℓ (fun k ↦ X k ω) (fun k ↦ S k ω) n) u t := by
    intro n u t ω hpos hpath
    have h2 : IsJumpPath (fun s ↦ Z s ω) (fun k ↦ X k ω) fun k ↦ S k ω := ⟨hpos, hpath⟩
    simp only [localTime_eq, jumpTime_eq, h2.occupation_jumpTime, jumpTail, h.neighborFinset,
      G.adj_comm (X n ω), h u (X n ω)]
  constructor
  · intro hZ
    refine ⟨hZ.measurable_position, hZ.measurable_time, hZ.start, hZ.time_pos, fun n u t ht ↦ ?_,
      hZ.path⟩
    have h1 := hZ.step n u t ht
    rw [bot_sup_eq] at h1
    filter_upwards [h1, hZ.time_pos, hZ.path] with ω hω hpos hpath
    exact hω.trans (key n u t ω hpos hpath)
  · intro hZ
    refine ⟨hZ.measurable_pos, hZ.measurable_time, hZ.start, hZ.time_pos, fun n u t ht ↦ ?_, hZ.path⟩
    rw [bot_sup_eq]
    filter_upwards [hZ.step n u t ht, hZ.time_pos, hZ.path] with ω hω hpos hpath
    exact hω.trans (key n u t ω hpos hpath).symm

omit [DiscreteMeasurableSpace V] in
theorem isVRJP {ℓ : V → ℝ} {Z : ℝ → Ω → V} {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}
    (hZ : IsVertexReinforcedJumpProcess G T.root P ℓ Z X S) : IsVRJP T ℓ P Z X S := h.isVRJP_iff.1 hZ

/-- **The transition law of the vertex-reinforced jump process.** If the process does not explode, then
`P(Z_{t+η} = v ∣ ℋ_t) = L(v, t) η + o(η)` almost surely on the event `Z_t ∼ v`, along each sequence of
positive numbers `η` with the limit `0`. Here `ℋ_t = σ(Z_s : s ∈ [0, t])`. -/
theorem transition_law [Infinite V] [IsProbabilityMeasure P] {ℓ : V → ℝ} (hℓ : ∀ v, 0 < ℓ v)
    {Z : ℝ → Ω → V} {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}
    (hZ : IsVertexReinforcedJumpProcess G T.root P ℓ Z X S) (hZm : ∀ t, Measurable (Z t))
    (hne : ∀ᵐ ω ∂P, Tendsto (fun n ↦ StatementCheck.jumpTime (fun k ↦ S k ω) n) atTop atTop) {t : ℝ}
    (ht : 0 ≤ t) (v : V) {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, G.Adj (Z t ω) v →
      Tendsto (fun k ↦ (P⟦{ω | Z (t + η k) ω = v} | ⨆ s ∈ Set.Icc (0 : ℝ) t,
        MeasurableSpace.comap (Z s) inferInstance⟧) ω / η k) atTop
          (𝓝 (localTime ℓ (fun s ↦ Z s ω) v t)) := by
  filter_upwards [(h.isVRJP hZ).tendsto_condProb_div hℓ T.nbrs_nonempty hZm hne ht v hη hη0] with ω hω h1
  rw [G.adj_comm, h] at h1
  exact hω h1

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] [G.LocallyFinite] in
theorem mixtureRate_eq (ℓ : V → ℝ) (Λ : T.Edge → ℝ) {lam : V → ℝ}
    (hlam : ∀ v, v ≠ T.root → lam v = extendEdge T Λ v) (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ) {w : V}
    (hw : w ∈ T.nbrs (x n)) :
    mixtureRate G T.root ℓ lam (x n) w = mixRates T ℓ (extendEdge T Λ) x s n w := by
  classical
  rw [mixtureRate, mixRates, mixRate]
  by_cases hw' : w ∈ T.children (x n)
  · rw [if_pos (h.isParent_iff.2 hw'), if_pos hw', hlam w (RootedTree.ne_root_of_mem_children hw')]
    ring
  · have hX : x n ≠ T.root := by
      rcases T.mem_nbrs.1 hw with ⟨h4, _⟩ | h4
      · exact h4
      · exact absurd h4 hw'
    rw [if_neg (fun h4 ↦ hw' (h.isParent_iff.1 h4)), if_neg hw', hlam _ hX]
    rw [one_div, ← div_eq_inv_mul, div_div]
    ring

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] in
theorem mixture_step_eq (ℓ : V → ℝ) (Λ : T.Edge → ℝ) {lam : V → ℝ}
    (hlam : ∀ v, v ≠ T.root → lam v = extendEdge T Λ v) (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ) (u : V)
    (t : ℝ) [Decidable (G.Adj (x n) u)] :
    (if G.Adj (x n) u then
      mixtureRate G T.root ℓ lam (x n) u /
        (∑ w ∈ G.neighborFinset (x n), mixtureRate G T.root ℓ lam (x n) w) *
        Real.exp (-((∑ w ∈ G.neighborFinset (x n), mixtureRate G T.root ℓ lam (x n) w) * t)) else 0) =
      jumpTail T (x n) (mixRates T ℓ (extendEdge T Λ) x s n) u t := by
  classical
  have h4 : ∑ w ∈ T.nbrs (x n), mixtureRate G T.root ℓ lam (x n) w =
      ∑ w ∈ T.nbrs (x n), mixRates T ℓ (extendEdge T Λ) x s n w :=
    Finset.sum_congr rfl fun w hw ↦ h.mixtureRate_eq ℓ Λ hlam x s n hw
  simp only [h.neighborFinset, G.adj_comm (x n), h u (x n), jumpTail, h4]
  split_ifs with hu
  · rw [h.mixtureRate_eq ℓ Λ hlam x s n hu]
  · rfl

omit h [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace Ω] [G.LocallyFinite] in
theorem comap_edge_eq (Λ : T.Edge → Ω → ℝ) :
    MeasurableSpace.comap (fun ω (e : T.Edge) ↦ Λ e ω) inferInstance =
      ⨆ e : T.Edge, MeasurableSpace.comap (Λ e) inferInstance := by
  simp only [inferInstance, MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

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
    rw [← comap_edge_eq (T := T) fun e ↦ Λ e] at h1
    refine h1.trans (Eventually.of_forall fun ω ↦ ?_)
    exact h.mixture_step_eq ℓ (fun e ↦ Λ e ω)
      (fun v hv ↦ (extendEdge_of_ne (fun e : T.Edge ↦ Λ e ω) hv).symm) (fun k ↦ X k ω) (fun k ↦ S k ω) n u t

omit [DiscreteMeasurableSpace V] in
/-- Conversely, the mixtures of Markov jump processes in the library are those of Lemma 7.2. -/
theorem isMixture {ℓ : V → ℝ} {Λ : T.Edge → Ω → ℝ} {Z : ℝ → Ω → V} {X : ℕ → Ω → V} {S : ℕ → Ω → ℝ}
    (hX : IsMixedJumpProcess T ℓ P Λ X S)
    (hpath : ∀ᵐ ω ∂P, ∀ n t, StatementCheck.jumpTime (fun k ↦ S k ω) n ≤ t →
      t < StatementCheck.jumpTime (fun k ↦ S k ω) (n + 1) → Z t ω = X n ω) :
    IsMixture G T.root P ℓ (fun v ω ↦ extendEdge T (fun e ↦ Λ e ω) v) Z X S := by
  classical
  have hΛ : ∀ e : T.Edge, (fun ω ↦ extendEdge T (fun e ↦ Λ e ω) e) = Λ e := fun e ↦ by
    funext ω
    exact extendEdge_of_ne _ e.2
  have hΛ' : (fun (e : T.Edge) ω ↦ extendEdge T (fun e ↦ Λ e ω) e) = Λ := funext hΛ
  refine ⟨fun v hv ↦ ?_, ?_, fun v hv ↦ ?_, hX.process.measurable_pos, hX.process.measurable_time,
    hX.process.start, hX.process.time_pos, fun n u t ht ↦ ?_, hpath⟩
  · rw [hΛ ⟨v, hv⟩]
    exact hX.family.measurable _
  · have h1 := hX.family.indep
    rw [← hΛ'] at h1
    exact h1
  · rw [hΛ ⟨v, hv⟩, hX.family.law ⟨v, hv⟩, h.parent_eq hv, inverseGaussianLaw_eq]
  · have h1 := hX.process.step n u t ht
    have h2 : (⨆ v : {v // v ≠ T.root}, MeasurableSpace.comap
        (fun ω ↦ extendEdge T (fun e ↦ Λ e ω) v) inferInstance) =
          MeasurableSpace.comap (fun ω (e : T.Edge) ↦ Λ e ω) inferInstance := by
      rw [comap_edge_eq]
      exact iSup_congr fun e ↦ by rw [hΛ e]
    rw [h2]
    refine h1.trans (Eventually.of_forall fun ω ↦ ?_)
    exact (h.mixture_step_eq ℓ (fun e ↦ Λ e ω) (fun v _ ↦ rfl) (fun k ↦ X k ω) (fun k ↦ S k ω) n u t).symm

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
