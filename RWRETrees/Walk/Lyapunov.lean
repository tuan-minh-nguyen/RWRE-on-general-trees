module

public import RWRETrees.Walk.Conductance
public import RWRETrees.Walk.Martingale

/-! # Lyapunov functions

* `RootedTree.lyapunov c θ`: the Lyapunov function `f_{ω,θ}` in (10), for the conductances `c`.
* `Env.lyapunov_eq_sum`: the function is harmonic outside the root, equation (11).
* `Env.isTransient_iff_exists_flow`: Proposition 2.2. The walk is transient if and only if there is a
  unit flow with bounded Lyapunov function.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

/-- The Lyapunov function `f(v) = ∑_{e ∈ 𝒫_v} θ(e) / c(e)` in (10). -/
noncomputable def RootedTree.lyapunov (T : RootedTree V) (c : V → ℝ) (θ : T.Flow) (v : V) : ℝ :=
  ∑ e ∈ T.path v, θ e / c e

namespace RootedTree

theorem lyapunov_root (c : V → ℝ) (θ : T.Flow) : T.lyapunov c θ T.root = 0 := by
  rw [lyapunov, T.path_root, Finset.sum_empty]

theorem lyapunov_of_mem_children (c : V → ℝ) (θ : T.Flow) {v w : V} (h : w ∈ T.children v) :
    T.lyapunov c θ w = T.lyapunov c θ v + θ w / c w := T.sum_path_of_mem_children h _

theorem lyapunov_of_ne_root (c : V → ℝ) (θ : T.Flow) {v : V} (h : v ≠ T.root) :
    T.lyapunov c θ v = T.lyapunov c θ (T.parent v) + θ v / c v := T.sum_path_of_ne_root h _

theorem lyapunov_nonneg {c : V → ℝ} (hc : ∀ v, v ≠ T.root → 0 < c v) (θ : T.Flow) (v : V) :
    0 ≤ T.lyapunov c θ v :=
  Finset.sum_nonneg fun e he ↦ div_nonneg (θ.nonneg e) (hc e (T.mem_path.1 he).1).le

end RootedTree

namespace Env

variable {ω : Env T} {c : V → ℝ}

/-- The Lyapunov function is harmonic outside the root, equation (11). -/
theorem lyapunov_eq_sum (h : ω.HasConductance c) (hc : ∀ v, v ≠ T.root → 0 < c v) (θ : T.Flow)
    {v : V} (hv : v ≠ T.root) :
    T.lyapunov c θ v = ∑ w ∈ T.nbrs v, ω.prob v w * T.lyapunov c θ w := by
  have hm := T.mass_pos hc (ω.nbrs_nonempty v)
  have h1 : ∑ w ∈ T.nbrs v, ω.prob v w * (T.lyapunov c θ w - T.lyapunov c θ v) = 0 := by
    rw [T.sum_nbrs_of_ne_root hv]
    have h2 : ω.prob v (T.parent v) * (T.lyapunov c θ (T.parent v) - T.lyapunov c θ v) =
        -(θ v / T.mass c v) := by
      rw [T.lyapunov_of_ne_root c θ hv, eq_div_of_mul_eq hm.ne'
        (h.prob_mul_mass hc (T.parent_mem_nbrs hv)), T.edgeCond_parent]
      have := (hc v hv).ne'
      field_simp
      ring
    have h3 : ∀ w ∈ T.children v, ω.prob v w * (T.lyapunov c θ w - T.lyapunov c θ v) =
        θ w / T.mass c v := by
      intro w hw
      rw [T.lyapunov_of_mem_children c θ hw, eq_div_of_mul_eq hm.ne'
        (h.prob_mul_mass hc (T.mem_nbrs_of_mem_children hw)), T.edgeCond_of_mem_children _ hw]
      have := (hc w (T.ne_root_of_mem_children hw)).ne'
      field_simp
      ring
    rw [h2, Finset.sum_congr rfl h3, ← Finset.sum_div, θ.node_law]
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  rw [← Finset.sum_mul, ω.sum_eq_one, one_mul] at h1
  linarith

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- A unit flow with bounded Lyapunov function gives transience. The function
`φ = sup f - f` is nonnegative and harmonic outside the root, so `φ(X_{n ∧ τ})` is a nonnegative
martingale and `P_{ω,v}(τ < ∞) ≤ φ(v) / φ(ρ)` by the martingale convergence theorem. -/
theorem isTransient_of_bddAbove_lyapunov (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) {θ : T.Flow} (hθ : θ.IsUnit)
    (hb : BddAbove (Set.range (T.lyapunov c θ))) : ω.IsTransient := by
  set f := T.lyapunov c θ with hf
  set S := ⨆ v, f v with hS
  have hle : ∀ v, f v ≤ S := fun v ↦ le_ciSup hb v
  -- as `θ` is a unit flow, there is `u₀ ∼ ρ` with `θ(ρ, u₀) > 0`
  obtain ⟨u₀, hu₀, hpos⟩ : ∃ u ∈ T.children T.root, 0 < θ u := by
    by_contra! h'
    have h1 : θ.strength = 0 := by
      rw [θ.strength_eq_sum]
      exact Finset.sum_eq_zero fun w hw ↦ le_antisymm (h' w hw) (θ.nonneg w)
    rw [hθ] at h1
    exact one_ne_zero h1
  have hfu : 0 < f u₀ := by
    rw [hf, T.lyapunov_of_mem_children c θ hu₀, T.lyapunov_root, zero_add]
    exact div_pos hpos (hc _ (T.ne_root_of_mem_children hu₀))
  have hSpos : 0 < S := hfu.trans_le (hle u₀)
  -- the function `φ = sup f - f`, with `φ(ρ) = sup f`
  have key : ω.hitRoot u₀ ≤ (S - f u₀) / S := by
    have h1 := ω.hitRoot_mul_le_of_harmonic (g := fun v ↦ S - f v) (S := S)
      (fun v ↦ sub_nonneg.2 (hle v))
      (fun v ↦ sub_le_self _ (RootedTree.lyapunov_nonneg hc θ v)) (fun v hv ↦ by
        have h2 : f v = ∑ w ∈ T.nbrs v, ω.prob v w * f w := lyapunov_eq_sum h hc θ hv
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, ω.sum_eq_one, one_mul, ← h2]) u₀
    rw [hf, T.lyapunov_root, sub_zero, ← hf] at h1
    exact (le_div_iff₀ hSpos).2 h1
  refine ω.isTransient_of_hitRoot_lt_one (h.pos hc) (key.trans_lt ?_)
  rw [div_lt_one hSpos]
  linarith

/-- The strong Markov property at the first visit to `u`: a walk started from a descendant `v` of
`u` can reach `W` only through `u`, if `W` has no elements among the strict descendants of `u`. -/
theorem hit_eq_mul (ω : Env T) {W B : Set V} {u v : V} (huv : T.IsAnc u v)
    (hW : ∀ w ∈ W, T.IsAnc u w → w = u) :
    ω.hit W B v = ω.hit {u} B v * ω.hit W B u := by
  refine le_antisymm ?_ (ω.hit_mul_hit_le u v)
  refine le_of_tendsto (ω.tendsto_hitLe v) (Eventually.of_forall fun n ↦ ?_)
  induction n generalizing v with
  | zero =>
    by_cases hB : v ∈ B
    · rw [ω.hitLe_eq_zero hB]
      exact mul_nonneg (ω.hit_nonneg _) (ω.hit_nonneg _)
    · by_cases hv : v = u
      · subst hv
        rw [ω.hit_eq_one (Set.mem_singleton v) hB, one_mul]
        exact ω.hitLe_le_hit _ _
      · rw [ω.hitLe_zero fun h ↦ hv (hW v h huv)]
        exact mul_nonneg (ω.hit_nonneg _) (ω.hit_nonneg _)
  | succ n ih =>
    by_cases hB : v ∈ B
    · rw [ω.hitLe_eq_zero hB]
      exact mul_nonneg (ω.hit_nonneg _) (ω.hit_nonneg _)
    · by_cases hv : v = u
      · subst hv
        rw [ω.hit_eq_one (Set.mem_singleton v) hB, one_mul]
        exact ω.hitLe_le_hit _ _
      · rw [ω.hitLe_succ (fun h ↦ hv (hW v h huv)) hB,
          ω.hit_eq_sum (W := {u}) (by simpa using hv) hB, Finset.sum_mul]
        refine Finset.sum_le_sum fun w hw ↦ ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (ih ?_) (ω.nonneg v w)
        rcases T.mem_nbrs.1 hw with ⟨-, rfl⟩ | h1
        · exact huv.isAnc_parent (Ne.symm hv)
        · exact huv.trans (T.isAnc_of_mem_children h1)

/-- The function `h_ω` is nonincreasing along rays. -/
theorem hitRoot_le_hitRoot_parent (ω : Env T) (v : V) : ω.hitRoot v ≤ ω.hitRoot (T.parent v) := by
  have h1 : ω.hitRoot v = ω.hit {T.parent v} ∅ v * ω.hitRoot (T.parent v) := by
    refine ω.hit_eq_mul (T.parent_isAnc v) fun w hw h ↦ ?_
    rw [Set.mem_singleton_iff] at hw
    rw [hw, T.isAnc_root_iff] at h
    rw [hw, h]
  rw [h1]
  exact mul_le_of_le_one_left (ω.hitRoot_nonneg _) (ω.hit_le_one _)

/-- If the walk is transient, then the flow `θ(u, v) = (h_ω(u) - h_ω(v)) c(u, v)`, normalised, is a
unit flow with bounded Lyapunov function. -/
theorem IsTransient.exists_flow (hT : ω.IsTransient) (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) :
    ∃ θ : T.Flow, θ.IsUnit ∧ BddAbove (Set.range (T.lyapunov c θ)) := by
  classical
  have hω := h.pos hc
  set φ := ω.hitRoot with hφ
  set K := ∑ w ∈ T.children T.root, (1 - φ w) * c w with hK
  have hKpos : 0 < K := by
    obtain ⟨v, hv, hlt⟩ := (ω.isTransient_iff_exists_child hω).1 hT
    exact Finset.sum_pos' (fun w hw ↦ mul_nonneg (sub_nonneg.2 (ω.hitRoot_le_one w))
      (hc w (T.ne_root_of_mem_children hw)).le) ⟨v, hv, mul_pos (sub_pos.2 hlt)
        (hc v (T.ne_root_of_mem_children hv))⟩
  let θ : T.Flow :=
    { toFun := fun v ↦ if v = T.root then 1 else (φ (T.parent v) - φ v) * c v / K
      nonneg' := by
        intro v
        split_ifs with hv
        · exact zero_le_one
        · exact div_nonneg (mul_nonneg (sub_nonneg.2 (ω.hitRoot_le_hitRoot_parent v)) (hc v hv).le)
            hKpos.le
      node_law' := by
        intro v
        have h1 : ∀ w ∈ T.children v, (if w = T.root then (1 : ℝ) else
            (φ (T.parent w) - φ w) * c w / K) = (φ v - φ w) * c w / K := by
          intro w hw
          rw [if_neg (T.ne_root_of_mem_children hw), T.parent_of_mem_children hw]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
        split_ifs with hv
        · subst hv
          rw [show φ T.root = 1 from ω.hitRoot_root]
          exact div_self hKpos.ne'
        · congr 1
          have hm := (T.mass_pos hc (ω.nbrs_nonempty v)).ne'
          -- the node law is the harmonicity of `h_ω`
          have h2 : ∑ w ∈ T.nbrs v, T.edgeCond c v w * (φ w - φ v) = 0 := by
            have h3 : ∑ w ∈ T.nbrs v, ω.prob v w * (φ w - φ v) = 0 := by
              simp only [mul_sub, Finset.sum_sub_distrib]
              rw [← Finset.sum_mul, ω.sum_eq_one, one_mul, ← ω.hitRoot_eq_sum hv, sub_self]
            have h4 : ∑ w ∈ T.nbrs v, T.edgeCond c v w * (φ w - φ v) =
                T.mass c v * ∑ w ∈ T.nbrs v, ω.prob v w * (φ w - φ v) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [← h.prob_mul_mass hc hw]
              ring
            rw [h4, h3, mul_zero]
          rw [T.sum_nbrs_of_ne_root hv, T.edgeCond_parent, Finset.sum_congr rfl fun w hw ↦ by
            rw [T.edgeCond_of_mem_children c hw]] at h2
          have h5 : ∑ w ∈ T.children v, (φ v - φ w) * c w =
              -∑ w ∈ T.children v, c w * (φ w - φ v) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun w _ ↦ by ring
          rw [h5]
          linarith }
  have hθ : ∀ v, v ≠ T.root → θ v = (φ (T.parent v) - φ v) * c v / K := fun v hv ↦ if_neg hv
  refine ⟨θ, if_pos rfl, K⁻¹, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h1 : T.lyapunov c θ v = (1 - φ v) / K := by
    induction v using T.induction with
    | root => rw [T.lyapunov_root, show φ T.root = 1 from ω.hitRoot_root, sub_self, zero_div]
    | step v hv ih =>
      rw [T.lyapunov_of_ne_root c θ hv, ih, hθ v hv]
      have := (hc v hv).ne'
      field_simp
      ring
  rw [h1, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [ω.hitRoot_nonneg v]) hKpos.le

/-- **Proposition 2.2**, for the random walk with conductances `c`. -/
theorem HasConductance.isTransient_iff_exists_flow (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) :
    ω.IsTransient ↔ ∃ θ : T.Flow, θ.IsUnit ∧ BddAbove (Set.range (T.lyapunov c θ)) :=
  ⟨fun hT ↦ hT.exists_flow h hc, fun ⟨_, hθ, hb⟩ ↦ isTransient_of_bddAbove_lyapunov h hc hθ hb⟩

/-- **Proposition 2.2.** The walk in the environment `ω` is transient if and only if there is a unit
flow `θ` with `sup_v f_{ω,θ}(v) < ∞`. -/
theorem isTransient_iff_exists_flow (hω : ω.Pos) :
    ω.IsTransient ↔ ∃ θ : T.Flow, θ.IsUnit ∧ BddAbove (Set.range (T.lyapunov ω.cond θ)) :=
  (hasConductance_cond hω).isTransient_iff_exists_flow fun v _ ↦ cond_pos hω v

/-- If the conductances of a transient walk are increased, up to a constant factor, then the walk
stays transient. -/
theorem IsTransient.of_le (hT : ω.IsTransient) (h : ω.HasConductance c)
    (hc : ∀ v, v ≠ T.root → 0 < c v) {ω' : Env T} {c' : V → ℝ} (h' : ω'.HasConductance c')
    (hc' : ∀ v, v ≠ T.root → 0 < c' v) {K : ℝ} (hK : ∀ v, v ≠ T.root → c v ≤ K * c' v) :
    ω'.IsTransient := by
  obtain ⟨θ, hθ, S, hS⟩ := hT.exists_flow h hc
  refine isTransient_of_bddAbove_lyapunov h' hc' hθ ⟨K * S, ?_⟩
  rintro _ ⟨v, rfl⟩
  by_cases hv : v = T.root
  · rw [hv, T.lyapunov_root]
    have h0 : 0 ≤ S := by simpa [T.lyapunov_root] using hS ⟨T.root, rfl⟩
    obtain ⟨u, hu⟩ := ω.nbrs_nonempty T.root
    rw [T.nbrs_root] at hu
    have hu0 := T.ne_root_of_mem_children hu
    have : 0 < K := pos_of_mul_pos_left ((hc u hu0).trans_le (hK u hu0)) (hc' u hu0).le
    positivity
  · obtain ⟨u, hu⟩ := ω.nbrs_nonempty T.root
    rw [T.nbrs_root] at hu
    have hu0 := T.ne_root_of_mem_children hu
    have hKpos : 0 < K := pos_of_mul_pos_left ((hc u hu0).trans_le (hK u hu0)) (hc' u hu0).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hS ⟨v, rfl⟩) hKpos.le)
    rw [RootedTree.lyapunov, RootedTree.lyapunov, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have he0 := (T.mem_path.1 he).1
    rw [← mul_div_assoc, div_le_div_iff₀ (hc' e he0) (hc e he0)]
    nlinarith [mul_le_mul_of_nonneg_left (hK e he0) (θ.nonneg e)]

end Env

end RWRETrees
