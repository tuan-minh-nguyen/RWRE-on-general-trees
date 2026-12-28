module

public import StatementCheck.Walks

/-! # The simple random walk

The simple random walk on a tree is the random walk in the deterministic environment with
`ω_{v,u} = 1 / deg(v)`. We have `A_e = 1` for the edges with `|e| ≥ 2`, and hence `φ̄ = φ̲ = 0`. This is used
in `Examples.lean`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

/-- The transition probabilities of the simple random walk. -/
noncomputable def simpleWalk {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (v _u : V) : ℝ :=
  1 / (G.degree v : ℝ)

namespace Represents

variable {V : Type*} {G : SimpleGraph V} {T : RootedTree V} [Infinite V] [G.LocallyFinite]
  (h : Represents T G)

include h

theorem degree_pos (v : V) : (0 : ℝ) < G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h.neighborFinset]
  exact_mod_cast Finset.card_pos.2 (T.nbrs_nonempty v)

theorem isRandomEnvironment_simpleWalk :
    IsRandomEnvironment G (Measure.dirac ()) fun _ ↦ simpleWalk G := by
  refine ⟨fun _ ↦ ⟨fun v u _ ↦ (one_div_pos.2 (h.degree_pos v)).le, fun v ↦ ?_⟩,
    fun v u _ ↦ measurable_const, ?_, Eventually.of_forall fun _ v u _ ↦ one_div_pos.2 (h.degree_pos v)⟩
  · simp only [simpleWalk, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    exact mul_one_div_cancel (h.degree_pos v).ne'
  · -- constant random variables are independent
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hall : ∀ v ∈ S, (fun u : G.neighborFinset v ↦ simpleWalk G v u) ∈ sets v
    · have h1 : ∀ v ∈ S, (fun (_ : Unit) (u : G.neighborFinset v) ↦ simpleWalk G v u) ⁻¹' sets v =
          Set.univ := fun v hv ↦ Set.eq_univ_of_forall fun _ ↦ hall v hv
      rw [Set.iInter₂_congr h1, Finset.prod_congr rfl fun v hv ↦ by rw [h1 v hv]]
      simp
    · push Not at hall
      obtain ⟨v, hv, hv'⟩ := hall
      have h1 : (fun (_ : Unit) (u : G.neighborFinset v) ↦ simpleWalk G v u) ⁻¹' sets v = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hx ↦ hv' hx
      rw [Finset.prod_eq_zero hv (by rw [h1, measure_empty])]
      exact measure_mono_null (Set.iInter₂_subset v hv) (by rw [h1, measure_empty])

theorem logMoment_simpleWalk (x : ℝ) {v : V} (hv : 2 ≤ G.dist T.root v) :
    logMoment G T.root (Measure.dirac ()) (fun _ ↦ simpleWalk G) x v = 0 := by
  have h1 : ratio G T.root (simpleWalk G) v = 1 := by
    rw [ratio, if_pos hv, simpleWalk, simpleWalk]
    exact div_self (one_div_pos.2 (h.degree_pos _)).ne'
  rw [logMoment, lintegral_dirac, h1]
  simp

theorem upperPhi_simpleWalk (x : ℝ) :
    upperPhi G T.root (Measure.dirac ()) (fun _ ↦ simpleWalk G) x = 0 := by
  rw [upperPhi]
  refine (limsup_congr ?_).trans (limsup_const (0 : EReal))
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨v, hv⟩ := T.levelSet_nonempty n
  rw [T.mem_levelSet, ← h.dist_root] at hv
  refine le_antisymm (iSup₂_le fun v hv ↦ (h.logMoment_simpleWalk x (by omega)).le) ?_
  rw [← h.logMoment_simpleWalk x (v := v) (by omega)]
  exact le_iSup₂ (f := fun (v : V) (_ : G.dist T.root v = n) ↦
    logMoment G T.root (Measure.dirac ()) (fun _ ↦ simpleWalk G) x v) v hv

theorem lowerPhi_simpleWalk (x : ℝ) :
    lowerPhi G T.root (Measure.dirac ()) (fun _ ↦ simpleWalk G) x = 0 := by
  rw [lowerPhi]
  refine (liminf_congr ?_).trans (liminf_const (0 : EReal))
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨v, hv⟩ := T.levelSet_nonempty n
  rw [T.mem_levelSet, ← h.dist_root] at hv
  refine le_antisymm ?_ (le_iInf₂ fun v hv ↦ (h.logMoment_simpleWalk x (by omega)).ge)
  rw [← h.logMoment_simpleWalk x (v := v) (by omega)]
  exact iInf₂_le (f := fun (v : V) (_ : G.dist T.root v = n) ↦
    logMoment G T.root (Measure.dirac ()) (fun _ ↦ simpleWalk G) x v) v hv

end Represents

/-- The number `q = sup_{x ∈ [0, 1]} (x - φ(x))` for `φ = 0`. -/
theorem iSup_sub_zero : (⨆ x ∈ Set.Icc (0 : ℝ) 1, ((x : EReal) - (0 : EReal))) = 1 := by
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
  · rw [sub_zero]
    exact_mod_cast hx.2
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) ↦
      (x : EReal) - (0 : EReal)) 1 ⟨zero_le_one, le_rfl⟩)
    rw [sub_zero]
    rfl

end StatementCheck
