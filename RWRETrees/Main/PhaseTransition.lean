module

public import RWRETrees.AsymptoticDrift.Concentration
public import RWRETrees.AsymptoticDrift.Criteria

/-! # Phase transitions under Assumption 1.3

This file contains Theorem 1.4(a).

* `AsymptoticDrift.ae_isTransient`, `AsymptoticDrift.ae_isRecurrent`: the phase transition between
  transience and recurrence at `α = br_r(𝒯) - 1`.
* `AsymptoticDrift.ae_isNullRecurrent`, `AsymptoticDrift.ae_isPositiveRecurrent`: the phase transition
  between null recurrence and positive recurrence at `α = gr_p(𝒯) + 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} [Infinite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] {T : RootedTree V}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {env : Ω → Env T}
  {α : ℝ}

namespace AsymptoticDrift

variable (h : AsymptoticDrift P env α) (henv : IsRandomEnv P env) (hgr : T.grp < ⊤)

include h henv hgr

/-- **Theorem 1.4(a)**, transience: if `α < br_r(𝒯) - 1`, then the walk is almost surely transient. -/
theorem ae_isTransient (hα : ((α + 1 : ℝ) : EReal) < (T.brr : EReal)) :
    ∀ᵐ x ∂P, (env x).IsTransient := by
  obtain ⟨s', hs'1, hs'2⟩ := EReal.lt_iff_exists_real_btwn.1 hα
  have h1 : α + 1 < s' := by exact_mod_cast hs'1
  filter_upwards [h.ae_cond_bounds henv hgr (ε := (s' - (α + 1)) / 2) (by linarith), henv.pos]
    with x ⟨n, hn⟩ hx
  refine Env.isTransient_of_le_cond hx (a := α + (s' - (α + 1)) / 2) hs'2 (by linarith) (n := n)
    fun e he ↦ ?_
  rw [neg_add]
  exact (hn e he).1

/-- **Theorem 1.4(a)**, recurrence: if `α > br_r(𝒯) - 1`, then the walk is almost surely recurrent. -/
theorem ae_isRecurrent (hα : (T.brr : EReal) < ((α + 1 : ℝ) : EReal)) :
    ∀ᵐ x ∂P, (env x).IsRecurrent := by
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hα
  have h1 : s < α + 1 := by exact_mod_cast hs2
  filter_upwards [h.ae_cond_bounds henv hgr (ε := α + 1 - s) (by linarith), henv.pos]
    with x ⟨n, hn⟩ hx
  refine Env.isRecurrent_of_cond_le hx (a := s - 1) (by rwa [sub_add_cancel]) (n := n) fun e he ↦ ?_
  refine (hn e he).2.trans_eq ?_
  congr 1
  ring

/-- **Theorem 1.4(a)**, positive recurrence: if `α > gr_p(𝒯) + 1`, then the walk is almost surely
positive recurrent. -/
theorem ae_isPositiveRecurrent (hα : T.grp + 1 < (α : EReal)) :
    ∀ᵐ x ∂P, (env x).IsPositiveRecurrent := by
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hα
  have h1 : s < α := by exact_mod_cast hs2
  filter_upwards [h.ae_cond_bounds henv hgr (ε := α - s) (by linarith), henv.pos] with x ⟨n, hn⟩ hx
  rw [(Env.hasConductance_cond hx).isPositiveRecurrent_iff fun v _ ↦ Env.cond_pos hx v]
  refine RootedTree.summable_edge_of_le (fun e _ ↦ (Env.cond_pos hx e).le) hs1 (n := n)
    fun e _ he ↦ ?_
  refine (hn e he).2.trans_eq ?_
  congr 1
  ring

/-- **Theorem 1.4(a)**, null recurrence: if `br_r(𝒯) - 1 < α < gr_p(𝒯) + 1`, then the walk is almost
surely null recurrent. -/
theorem ae_isNullRecurrent (hα1 : (T.brr : EReal) < ((α + 1 : ℝ) : EReal))
    (hα2 : (α : EReal) < T.grp + 1) : ∀ᵐ x ∂P, (env x).IsNullRecurrent := by
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hα2
  have h1 : α < s := by exact_mod_cast hs1
  filter_upwards [h.ae_cond_bounds henv hgr (ε := s - α) (by linarith), henv.pos,
    h.ae_isRecurrent henv hgr hα1] with x ⟨n, hn⟩ hx hR
  rw [(Env.hasConductance_cond hx).isNullRecurrent_iff fun v _ ↦ Env.cond_pos hx v]
  refine ⟨hR, RootedTree.not_summable_edge_of_le hs2 (n := n) fun e _ he ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hn e he).1
  congr 1
  ring

end AsymptoticDrift

end RWRETrees
