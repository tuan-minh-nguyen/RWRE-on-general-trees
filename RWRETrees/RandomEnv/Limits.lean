module

public import RWRETrees.RandomEnv.Exponents

/-! # Limits over the levels of the tree

The filter `comap T.level atTop` on the vertices describes the limit `|v| → ∞`.

* `tendsto_level_iff`: `f(v) → c` as `|v| → ∞` in the sense of `max_{|v| = n} |f(v) - c| → 0`.
* `upperPhi_eq_of_tendsto`, `lowerPhi_eq_of_tendsto`: if `|e| log E[A_e^x] → c` as `|e| → ∞`, then
  `φ̄(x) = φ̲(x) = c`.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

theorem eventually_level_iff {p : V → Prop} :
    (∀ᶠ v in comap T.level atTop, p v) ↔ ∀ᶠ n in atTop, ∀ v, T.level v = n → p v := by
  rw [eventually_comap]

/-- Convergence as `|v| → ∞`, uniformly over the vertices of a level. -/
theorem tendsto_level_iff {f : V → ℝ} {c : ℝ} : Tendsto f (comap T.level atTop) (𝓝 c) ↔
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ v, T.level v = n → |f v - c| ≤ ε := by
  simp only [Metric.tendsto_nhds, eventually_level_iff, Real.dist_eq]
  constructor
  · exact fun h ε hε ↦ (h ε hε).mono fun n hn v hv ↦ (hn v hv).le
  · exact fun h ε hε ↦ (h (ε / 2) (half_pos hε)).mono fun n hn v hv ↦
      (hn v hv).trans_lt (half_lt_self hε)

theorem tendsto_level_atTop : Tendsto (fun v ↦ (T.level v : ℝ)) (comap T.level atTop) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_comap

theorem tendsto_parent : Tendsto T.parent (comap T.level atTop) (comap T.level atTop) := by
  rw [tendsto_comap_iff]
  have h1 : T.level ∘ T.parent = (fun n ↦ n - 1) ∘ T.level := funext fun v ↦ T.level_parent v
  rw [h1]
  exact (tendsto_sub_atTop_nat 1).comp tendsto_comap

theorem eventually_parent_ne_root : ∀ᶠ e in comap T.level atTop, T.parent e ≠ T.root := by
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 2)] with e he h
  have h1 := T.level_parent e
  rw [h, T.level_root] at h1
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {env : Ω → Env T}

theorem upperPhi_eq_of_tendsto [Infinite V] {x : ℝ} {c : EReal}
    (h : Tendsto (edgeLog P env x) (comap T.level atTop) (𝓝 c)) : upperPhi P env x = c := by
  refine Tendsto.limsup_eq (tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩)
  · filter_upwards [eventually_level_iff.1 (h.eventually (lt_mem_nhds hb))] with n hn
    obtain ⟨e, he⟩ := T.levelSet_nonempty n
    exact (hn e (T.mem_levelSet.1 he)).trans_le
      (le_iSup₂ (f := fun e (_ : e ∈ T.levelSet n) ↦ edgeLog P env x e) e he)
  · obtain ⟨b', hb1, hb2⟩ := exists_between hb
    filter_upwards [eventually_level_iff.1 (h.eventually (gt_mem_nhds hb1))] with n hn
    exact (iSup₂_le fun e he ↦ (hn e (T.mem_levelSet.1 he)).le).trans_lt hb2

theorem lowerPhi_eq_of_tendsto [Infinite V] {x : ℝ} {c : EReal}
    (h : Tendsto (edgeLog P env x) (comap T.level atTop) (𝓝 c)) : lowerPhi P env x = c := by
  refine Tendsto.liminf_eq (tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩)
  · obtain ⟨b', hb1, hb2⟩ := exists_between hb
    filter_upwards [eventually_level_iff.1 (h.eventually (lt_mem_nhds hb2))] with n hn
    exact hb1.trans_le (le_iInf₂ fun e he ↦ (hn e (T.mem_levelSet.1 he)).le)
  · filter_upwards [eventually_level_iff.1 (h.eventually (gt_mem_nhds hb))] with n hn
    obtain ⟨e, he⟩ := T.levelSet_nonempty n
    exact (iInf₂_le (f := fun e (_ : e ∈ T.levelSet n) ↦ edgeLog P env x e) e he).trans_lt
      (hn e (T.mem_levelSet.1 he))

end RWRETrees
