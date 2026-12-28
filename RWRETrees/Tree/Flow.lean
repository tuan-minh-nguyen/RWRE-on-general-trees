module

public import RWRETrees.Tree.Ray

/-! # Flows and the max-flow min-cut theorem on trees

* `RootedTree.Flow`: flows from the root to infinity (Definition 1 of the paper). A flow is given by
  the nonnegative numbers `θ(e) = θ(v⁻¹, v)` for the edges `e = {v⁻¹, v}`. The value at the root is
  the strength `‖θ‖` of the flow, so that the node law holds at every vertex.
* `RootedTree.Flow.tsum_cutset`: the amount of flow through a cutset is the strength.
* `RootedTree.exists_flow_eq_minCut`, `RootedTree.Flow.strength_le_minCut`: the max-flow min-cut
  theorem, Theorem 3.1 in Lyons and Peres, *Probability on trees and networks*. -/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

namespace RootedTree

variable {V : Type*} (T : RootedTree V)

/-- A flow from the root to infinity, given by the amounts `θ(e) ≥ 0` for the edges `e = {v⁻¹, v}`.
The value at the root is the strength of the flow. -/
structure Flow where
  /-- The amount of flow `θ(v⁻¹, v)`. -/
  toFun : V → ℝ
  nonneg' : ∀ v, 0 ≤ toFun v
  node_law' : ∀ v, ∑ w ∈ T.children v, toFun w = toFun v

variable {T}

namespace Flow

instance : FunLike T.Flow V ℝ where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    congr

variable (θ : T.Flow)

theorem nonneg (v : V) : 0 ≤ θ v := θ.nonneg' v

theorem node_law (v : V) : ∑ w ∈ T.children v, θ w = θ v := θ.node_law' v

/-- The strength `‖θ‖` of a flow: the total amount that leaves the root. -/
def strength : ℝ := θ T.root

theorem strength_eq_sum : θ.strength = ∑ w ∈ T.children T.root, θ w := (θ.node_law _).symm

theorem strength_nonneg : 0 ≤ θ.strength := θ.nonneg _

/-- A unit flow has strength one. -/
def IsUnit : Prop := θ.strength = 1

theorem le_parent (v : V) : θ v ≤ θ (T.parent v) := by
  by_cases hv : v = T.root
  · rw [hv, T.parent_root]
  · rw [← θ.node_law (T.parent v)]
    exact Finset.single_le_sum (fun w _ ↦ θ.nonneg w) (T.mem_children_parent hv)

theorem le_of_isAnc {u v : V} (h : T.IsAnc u v) : θ v ≤ θ u := by
  rw [← h.2, anc]
  generalize T.level v - T.level u = k
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (θ.le_parent _)

theorem le_strength (v : V) : θ v ≤ θ.strength := θ.le_of_isAnc (T.root_isAnc v)

theorem eq_zero_of_strength_eq_zero (h : θ.strength = 0) (v : V) : θ v = 0 :=
  le_antisymm ((θ.le_strength v).trans_eq h) (θ.nonneg v)

theorem strength_pos_iff : 0 < θ.strength ↔ ∃ v, θ v ≠ 0 := by
  constructor
  · intro h
    exact ⟨T.root, h.ne'⟩
  · rintro ⟨v, hv⟩
    exact ((θ.nonneg v).lt_of_ne' hv).trans_le (θ.le_strength v)

end Flow

/-- If `f` satisfies the node law, then `f(e)` is the sum of `f` over the descendants of `e` at a
given level. -/
theorem sum_levelSet_filter_isAnc {M : Type*} [AddCommMonoid M] [DecidableRel T.IsAnc] {f : V → M}
    (hf : ∀ v, ∑ w ∈ T.children v, f w = f v) (e : V) {n : ℕ} (hn : T.level e ≤ n) :
    ∑ v ∈ T.levelSet n with T.IsAnc e v, f v = f e := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_single_of_mem e]
    · simp [T.isAnc_refl]
    · intro v hv hne
      rw [mem_filter, mem_levelSet] at hv
      exact absurd (hv.2.eq_of_level_eq hv.1.symm).symm hne
  | succ n hn ih =>
    rw [sum_filter, T.sum_levelSet_succ, ← ih, sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mem_levelSet] at hv
    have h1 : ∀ w ∈ T.children v, (if T.IsAnc e w then f w else 0) =
        if T.IsAnc e v then f w else 0 := by
      intro w hw
      have hlw := level_of_mem_children hw
      have : T.IsAnc e w ↔ T.IsAnc e v := by
        constructor
        · intro h
          have hne : e ≠ w := by
            rintro rfl
            omega
          have := h.isAnc_parent hne
          rwa [parent_of_mem_children hw] at this
        · intro h
          exact h.trans (isAnc_of_mem_children hw)
      simp only [this]
    rw [Finset.sum_congr rfl h1]
    split_ifs
    · exact hf v
    · simp

namespace Flow

variable (θ : T.Flow)

theorem sum_levelSet (n : ℕ) : ∑ v ∈ T.levelSet n, θ v = θ.strength := by
  classical
  have h := sum_levelSet_filter_isAnc θ.node_law T.root (n := n) (by simp)
  rwa [Finset.filter_true_of_mem fun v _ ↦ T.root_isAnc v] at h

/-- An edge with a positive amount of flow lies on a ray along which the flow is positive. -/
theorem exists_ray {v : V} (hv : 0 < θ v) : ∃ ξ : T.Ray, ξ (T.level v) = v ∧ ∀ n, 0 < θ (ξ n) := by
  classical
  refine T.exists_ray (S := {w | 0 < θ w}) (fun w hw ↦ lt_of_lt_of_le hw (θ.le_parent w)) ?_
  refine Set.Infinite.of_image T.level (Set.infinite_of_forall_exists_gt fun n ↦ ?_)
  have h := sum_levelSet_filter_isAnc θ.node_law v (Nat.le_add_right (T.level v) (n + 1))
  rw [← h] at hv
  obtain ⟨w, hw1, hw2⟩ := Finset.exists_lt_of_sum_lt (f := fun _ ↦ (0 : ℝ)) (by simpa using hv)
  rw [mem_filter, mem_levelSet] at hw1
  exact ⟨T.level w, ⟨w, ⟨hw2, hw1.2⟩, rfl⟩, by omega⟩

/-- The amount of flow through a cutset is the strength of the flow. -/
theorem sum_cutset {π : Finset V} (hπ : T.IsCutset π) : ∑ e ∈ π, θ e = θ.strength := by
  classical
  set N := π.sup T.level
  have hN : ∀ e ∈ π, T.level e ≤ N := fun e he ↦ Finset.le_sup (f := T.level) he
  calc ∑ e ∈ π, θ e = ∑ e ∈ π, ∑ v ∈ T.levelSet N, if T.IsAnc e v then θ v else 0 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [← sum_filter]
        exact (sum_levelSet_filter_isAnc θ.node_law e (hN e he)).symm
    _ = ∑ v ∈ T.levelSet N, ∑ e ∈ π, if T.IsAnc e v then θ v else 0 := Finset.sum_comm
    _ = ∑ v ∈ T.levelSet N, θ v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [mem_levelSet] at hv
        rcases (θ.nonneg v).eq_or_lt' with h0 | hpos
        · simp [h0]
        obtain ⟨ξ, hξ, -⟩ := θ.exists_ray hpos
        obtain ⟨n, hn, -⟩ := hπ.existsUnique ξ
        have h1 : n + 1 ≤ N := by simpa using hN _ hn
        have h2 : T.IsAnc (ξ (n + 1)) v := by
          rw [← hξ, hv]
          exact ξ.isAnc h1
        rw [Finset.sum_eq_single_of_mem _ hn, if_pos h2]
        intro e he hne
        rw [if_neg]
        intro h3
        refine hne ?_
        rcases le_total (T.level e) (T.level (ξ (n + 1))) with hle | hle
        · exact hπ.eq_of_isAnc he hn (h3.of_level_le h2 hle)
        · exact (hπ.eq_of_isAnc hn he (h2.of_level_le h3 hle)).symm
    _ = θ.strength := θ.sum_levelSet N

theorem tsum_cutset {π : Set V} (hπ : T.IsCutset π) :
    ∑' e : π, ENNReal.ofReal (θ e) = ENNReal.ofReal θ.strength := by
  lift π to Finset V using hπ.finite
  rw [Finset.tsum_subtype' π fun e ↦ ENNReal.ofReal (θ e),
    ← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ θ.nonneg e, θ.sum_cutset hπ]

/-- The easy half of the max-flow min-cut theorem. -/
theorem strength_le_minCut {w : V → ℝ≥0∞} (h : ∀ e, e ≠ T.root → ENNReal.ofReal (θ e) ≤ w e) :
    ENNReal.ofReal θ.strength ≤ T.minCut w := by
  refine le_iInf₂ fun π hπ ↦ ?_
  rw [← θ.tsum_cutset hπ]
  exact ENNReal.tsum_le_tsum fun e ↦ h e (hπ.ne_root e.2)

/-! ### Constructions of flows -/

variable (T) in
/-- The flow of strength `c` that splits at every vertex according to the proportions `p`. -/
noncomputable def ofSplit (c : ℝ) (hc : 0 ≤ c) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (h : ∀ v, c * ∏ u ∈ T.path v, p u ≠ 0 → ∑ w ∈ T.children v, p w = 1) : T.Flow where
  toFun v := c * ∏ u ∈ T.path v, p u
  nonneg' v := mul_nonneg hc (Finset.prod_nonneg fun u _ ↦ hp u)
  node_law' v := by
    have h1 : ∀ w ∈ T.children v, c * ∏ u ∈ T.path w, p u = (c * ∏ u ∈ T.path v, p u) * p w := by
      intro w hw
      rw [T.prod_path_of_mem_children hw, mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    by_cases h0 : c * ∏ u ∈ T.path v, p u = 0
    · rw [h0, zero_mul]
    · rw [h v h0, mul_one]

theorem ofSplit_apply (c : ℝ) (hc : 0 ≤ c) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (h : ∀ v, c * ∏ u ∈ T.path v, p u ≠ 0 → ∑ w ∈ T.children v, p w = 1) (v : V) :
    ofSplit T c hc p hp h v = c * ∏ u ∈ T.path v, p u := rfl

@[simp]
theorem strength_ofSplit (c : ℝ) (hc : 0 ≤ c) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (h : ∀ v, c * ∏ u ∈ T.path v, p u ≠ 0 → ∑ w ∈ T.children v, p w = 1) :
    (ofSplit T c hc p hp h).strength = c := by
  simp [strength, ofSplit_apply]

/-- The multiple `c θ` of a flow. -/
def smul (c : ℝ) (hc : 0 ≤ c) : T.Flow where
  toFun v := c * θ v
  nonneg' v := mul_nonneg hc (θ.nonneg v)
  node_law' v := by rw [← Finset.mul_sum, θ.node_law]

theorem smul_apply (c : ℝ) (hc : 0 ≤ c) (v : V) : θ.smul c hc v = c * θ v := rfl

/-- The unit flow `θ / ‖θ‖`. -/
noncomputable def normalize : T.Flow := θ.smul θ.strength⁻¹ (inv_nonneg.2 θ.strength_nonneg)

theorem normalize_apply (v : V) : θ.normalize v = θ.strength⁻¹ * θ v := rfl

theorem isUnit_normalize (h : 0 < θ.strength) : θ.normalize.IsUnit :=
  inv_mul_cancel₀ h.ne'

open scoped Classical in
/-- The unit flow along a ray. -/
noncomputable def ofRay (ξ : T.Ray) : T.Flow where
  toFun v := if ξ (T.level v) = v then 1 else 0
  nonneg' v := by split_ifs <;> norm_num
  node_law' v := by
    by_cases hv : ξ (T.level v) = v
    · rw [if_pos hv]
      have hmem : ξ (T.level v + 1) ∈ T.children v := by
        have := ξ.succ_mem (T.level v)
        rwa [hv] at this
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · rw [if_pos (by rw [ξ.level_apply])]
      · intro w hw hne
        rw [if_neg]
        intro h
        rw [level_of_mem_children hw] at h
        exact hne h.symm
    · rw [if_neg hv]
      refine Finset.sum_eq_zero fun w hw ↦ if_neg fun h ↦ hv ?_
      exact ξ.apply_level_of_isAnc (isAnc_of_mem_children hw) h

theorem isUnit_ofRay (ξ : T.Ray) : (ofRay ξ).IsUnit := by
  classical
  change (if ξ (T.level T.root) = T.root then (1 : ℝ) else 0) = 1
  rw [if_pos (by simp)]

theorem IsUnit.le_one {θ : T.Flow} (h : θ.IsUnit) (v : V) : θ v ≤ 1 :=
  (θ.le_strength v).trans_eq h

end Flow

/-! ### The max-flow min-cut theorem -/

variable (T)

/-- The smallest total weight of a set of edges that separates the edge `v` from the vertices `k`
levels below; the edge `v` itself may be used. -/
noncomputable def cutVal (w : V → ℝ≥0∞) : ℕ → V → ℝ≥0∞
  | 0, v => w v
  | k + 1, v => min (w v) (∑ x ∈ T.children v, cutVal w k x)

theorem cutVal_succ_le (w : V → ℝ≥0∞) (k : ℕ) (v : V) :
    T.cutVal w (k + 1) v ≤ T.cutVal w k v := by
  induction k generalizing v with
  | zero => exact min_le_left _ _
  | succ k ih => exact min_le_min_left _ (Finset.sum_le_sum fun x _ ↦ ih x)

theorem antitone_cutVal (w : V → ℝ≥0∞) (v : V) : Antitone fun k ↦ T.cutVal w k v :=
  antitone_nat_of_succ_le fun k ↦ T.cutVal_succ_le w k v

/-- The limit of `cutVal` as the depth tends to infinity. -/
noncomputable def cutLim (w : V → ℝ≥0∞) (v : V) : ℝ≥0∞ := ⨅ k, T.cutVal w k v

theorem tendsto_cutVal (w : V → ℝ≥0∞) (v : V) :
    Tendsto (fun k ↦ T.cutVal w k v) atTop (𝓝 (T.cutLim w v)) :=
  tendsto_atTop_iInf (T.antitone_cutVal w v)

theorem cutLim_eq (w : V → ℝ≥0∞) (v : V) :
    T.cutLim w v = min (w v) (∑ x ∈ T.children v, T.cutLim w x) := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (T.tendsto_cutVal w v)) ?_
  exact tendsto_const_nhds.min (tendsto_finsetSum _ fun x _ ↦ T.tendsto_cutVal w x)

theorem exists_separating_le_cutVal (w : V → ℝ≥0∞) (k : ℕ) (v : V) :
    ∃ π : Set V, (∀ ξ : T.Ray, ξ (T.level v) = v → ∃ n, T.level v ≤ n ∧ ξ n ∈ π) ∧
      ∑' e : π, w e ≤ T.cutVal w k v := by
  induction k generalizing v with
  | zero => exact ⟨{v}, fun ξ hξ ↦ ⟨_, le_rfl, hξ⟩, by simp [cutVal]⟩
  | succ k ih =>
    rcases le_total (w v) (∑ x ∈ T.children v, T.cutVal w k x) with h | h
    · exact ⟨{v}, fun ξ hξ ↦ ⟨_, le_rfl, hξ⟩, by simp [cutVal, h]⟩
    · choose π hπ1 hπ2 using ih
      refine ⟨⋃ x ∈ T.children v, π x, fun ξ hξ ↦ ?_, ?_⟩
      · have hmem : ξ (T.level v + 1) ∈ T.children v := by
          have := ξ.succ_mem (T.level v)
          rwa [hξ] at this
        obtain ⟨n, hn1, hn2⟩ := hπ1 (ξ (T.level v + 1)) ξ (by rw [ξ.level_apply])
        rw [ξ.level_apply] at hn1
        exact ⟨n, by omega, Set.mem_biUnion hmem hn2⟩
      · rw [cutVal, min_eq_right h]
        exact (ENNReal.tsum_biUnion_le w _ π).trans (Finset.sum_le_sum fun x _ ↦ hπ2 x)

theorem minCut_le_sum_cutLim (w : V → ℝ≥0∞) :
    T.minCut w ≤ ∑ x ∈ T.children T.root, T.cutLim w x := by
  refine ge_of_tendsto' (tendsto_finsetSum _ fun x _ ↦ T.tendsto_cutVal w x) fun k ↦ ?_
  choose π hπ1 hπ2 using T.exists_separating_le_cutVal w k
  have hsep : T.Separates (⋃ x ∈ T.children T.root, π x) := by
    intro ξ
    have hmem : ξ 1 ∈ T.children T.root := by
      have := ξ.succ_mem 0
      rwa [ξ.apply_zero] at this
    obtain ⟨n, hn1, hn2⟩ := hπ1 (ξ 1) ξ (by rw [ξ.level_apply])
    rw [ξ.level_apply] at hn1
    refine ⟨n - 1, Set.mem_biUnion hmem ?_⟩
    rwa [Nat.sub_add_cancel hn1]
  refine (minCut_le_of_separates hsep w).trans ?_
  exact (ENNReal.tsum_biUnion_le w _ π).trans (Finset.sum_le_sum fun x _ ↦ hπ2 x)

/-- **The max-flow min-cut theorem on trees.** If the capacities `w(e)` are finite, then there is a
flow `θ` with `θ(e) ≤ w(e)` for all edges `e`, whose strength is the infimum over all cutsets `π` of
`∑_{e ∈ π} w(e)`. -/
theorem exists_flow_eq_minCut {w : V → ℝ≥0∞} (hw : ∀ e, e ≠ T.root → w e ≠ ∞) :
    ∃ θ : T.Flow, (∀ e, e ≠ T.root → ENNReal.ofReal (θ e) ≤ w e) ∧
      ENNReal.ofReal θ.strength = T.minCut w := by
  have hfin : ∀ v, v ≠ T.root → T.cutLim w v ≠ ∞ := fun v hv ↦
    ne_top_of_le_ne_top (hw v hv) (by rw [T.cutLim_eq]; exact min_le_left _ _)
  have hfinsum : ∀ v, ∑ x ∈ T.children v, T.cutLim w x ≠ ∞ := fun v ↦
    ENNReal.sum_ne_top.2 fun x hx ↦ hfin x (ne_root_of_mem_children hx)
  set f : V → ℝ := fun v ↦ (T.cutLim w v).toReal with hf
  set a : V → ℝ := fun v ↦ ∑ x ∈ T.children v, f x with ha
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ ENNReal.toReal_nonneg
  have ha0 : ∀ v, 0 ≤ a v := fun v ↦ Finset.sum_nonneg fun x _ ↦ hf0 x
  have haeq : ∀ v, ENNReal.ofReal (a v) = ∑ x ∈ T.children v, T.cutLim w x := by
    intro v
    rw [ha, ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf0 x]
    exact Finset.sum_congr rfl fun x hx ↦
      ENNReal.ofReal_toReal (hfin x (ne_root_of_mem_children hx))
  have hfa : ∀ v, v ≠ T.root → f v ≤ a v := by
    intro v hv
    rw [← ENNReal.ofReal_le_ofReal_iff (ha0 v), haeq, hf, ENNReal.ofReal_toReal (hfin v hv),
      T.cutLim_eq]
    exact min_le_right _ _
  set p : V → ℝ := fun x ↦ f x / a (T.parent x) with hp
  have hp0 : ∀ v, 0 ≤ p v := fun v ↦ div_nonneg (hf0 v) (ha0 _)
  have hsplit : ∀ v, a T.root * ∏ u ∈ T.path v, p u ≠ 0 → ∑ x ∈ T.children v, p x = 1 := by
    intro v hv
    have hav : a v ≠ 0 := by
      intro h0
      by_cases hroot : v = T.root
      · rw [hroot] at h0
        exact hv (by rw [h0, zero_mul])
      · have h1 : f v = 0 := le_antisymm ((hfa v hroot).trans_eq h0) (hf0 v)
        refine hv ?_
        rw [Finset.prod_eq_zero (T.self_mem_path hroot) (by simp [hp, h1]), mul_zero]
    have h1 : ∀ x ∈ T.children v, p x = f x / a v := fun x hx ↦ by
      simp only [hp, parent_of_mem_children hx]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    exact div_self hav
  set θ := Flow.ofSplit T (a T.root) (ha0 _) p hp0 hsplit with hθ
  have hθa : ∀ v, θ v ≤ a v ∧ (v ≠ T.root → θ v ≤ f v) := by
    intro v
    induction v using T.induction with
    | root => exact ⟨by simp [hθ, Flow.ofSplit_apply], fun h ↦ absurd rfl h⟩
    | step v hv ih =>
      have h1 : θ v = θ (T.parent v) * p v := by
        rw [hθ, Flow.ofSplit_apply, Flow.ofSplit_apply, T.prod_path_of_ne_root hv, mul_assoc]
      have h2 : θ v ≤ f v := by
        rw [h1, hp]
        rcases (ha0 (T.parent v)).eq_or_lt' with h0 | hpos
        · simp [h0, hf0 v]
        · calc θ (T.parent v) * (f v / a (T.parent v))
              ≤ a (T.parent v) * (f v / a (T.parent v)) :=
                mul_le_mul_of_nonneg_right ih.1 (div_nonneg (hf0 v) hpos.le)
            _ = f v := mul_div_cancel₀ _ hpos.ne'
      exact ⟨h2.trans (hfa v hv), fun _ ↦ h2⟩
  have hle : ∀ e, e ≠ T.root → ENNReal.ofReal (θ e) ≤ w e := by
    intro e he
    refine (ENNReal.ofReal_le_ofReal ((hθa e).2 he)).trans ?_
    rw [hf, ENNReal.ofReal_toReal (hfin e he), T.cutLim_eq]
    exact min_le_left _ _
  refine ⟨θ, hle, le_antisymm (θ.strength_le_minCut hle) ?_⟩
  rw [hθ, Flow.strength_ofSplit, haeq]
  exact T.minCut_le_sum_cutLim w

end RootedTree

end RWRETrees
