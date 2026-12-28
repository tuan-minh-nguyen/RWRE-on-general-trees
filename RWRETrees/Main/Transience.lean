module

public import RWRETrees.RandomEnv.Block
public import RWRETrees.Tree.Power
public import RWRETrees.Percolation.BranchingNumber
public import RWRETrees.Main.Recurrence

/-! # The proof of transience

This file contains the second part of Theorem 1.1: if `br_r(𝒯) > q̲` and `φ̄(x) < ∞` for `x ∈ [0, 1)`,
then the walk is almost surely transient.

* `Env.openEdges hn ω a`: the open edges of the power tree `𝒯^{n₀}`.
* `RootedTree.spanned S`: the vertices of `𝒯` on the paths to the vertices in `S ⊆ V^{n₀}`.
* `Env.measure_mem_spanned_le`: the bound `P(e ∈ E* | ω) ≤ C_ω c_ω(e) / |e|`.
* `Env.isTransient_of_measure_ne_zero`: transience by the max-flow min-cut theorem.
* `IsRandomEnv.ae_isTransient`: the second part of Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {n₀ : ℕ}

/-! ### The subtree of `𝒯` spanned by a subtree of the power tree -/

namespace RootedTree

/-- The vertices of `𝒯` on the paths from the root to the vertices in `S`. -/
def spanned (S : Set (T.PowerVertex n₀)) : Set V := {v | ∃ s ∈ S, T.IsAnc v (s : V)}

theorem subset_powerSet_spanned (S : Set (T.PowerVertex n₀)) : S ⊆ powerSet n₀ (spanned S) :=
  fun s hs ↦ ⟨s, hs, T.isAnc_refl _⟩

theorem isSubtree_spanned {S : Set (T.PowerVertex n₀)} (hS : S.Nonempty) :
    T.IsSubtree (spanned S) := by
  obtain ⟨s, hs⟩ := hS
  exact ⟨⟨s, hs, T.root_isAnc _⟩, fun v ⟨s, hs, h⟩ ↦ ⟨s, hs, (T.parent_isAnc v).trans h⟩⟩

/-- The tree `(𝒯*)^{n₀}` for the tree `𝒯*` spanned by a subtree `S` of `𝒯^{n₀}` is the tree `S`. -/
theorem powerSet_spanned {hn : 2 ≤ n₀} {S : Set (T.PowerVertex n₀)}
    (hS : (T.power n₀ hn).IsSubtree S) : powerSet n₀ (spanned S) = S :=
  Set.Subset.antisymm (fun _ ⟨_, hs, h⟩ ↦ hS.mem_of_isAnc h.power hs) (subset_powerSet_spanned S)

/-- By Lemma 4.5, the tree `𝒯*` spanned by an infinite subtree `S` of `𝒯^{n₀}` satisfies
`br_r(𝒯*) = log br(S) / log n₀`. Hence `br_r(𝒯*) > ε` if `br(S) > n₀^ε`. -/
theorem lt_brr_spanned {hn : 2 ≤ n₀} {S : Set (T.PowerVertex n₀)} (hS : (T.power n₀ hn).IsSubtree S)
    (hinf : S.Infinite) {ε : ℝ} (hε : 0 ≤ ε)
    (hbr : ENNReal.ofReal ((n₀ : ℝ) ^ ε) < ((T.power n₀ hn).restrict S hS).br) :
    ENNReal.ofReal ε < (T.restrict (spanned S) (isSubtree_spanned ⟨_, hS.root_mem⟩)).brr := by
  have hS' : T.IsSubtree (spanned S) := isSubtree_spanned ⟨_, hS.root_mem⟩
  have hinf' : (spanned S).Infinite :=
    (hinf.image Subtype.val_injective.injOn).mono (Set.image_subset_iff.2 (subset_powerSet_spanned S))
  have hn0 : (0 : ℝ) < n₀ := by
    have : 0 < n₀ := by omega
    exact_mod_cast this
  have hL : 0 < Real.log n₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < n₀))
  have h1 := br_power_restrict hn hS' hinf'
  have h2 : ((T.power n₀ hn).restrict (powerSet n₀ (spanned S)) hS'.powerSet).br =
      ((T.power n₀ hn).restrict S hS).br := by
    rw [br_restrict, br_restrict, powerSet_spanned hS]
  rw [← h2, h1, Real.rpow_def_of_pos hn0, ← EReal.exp_coe, EReal.exp_lt_exp_iff] at hbr
  generalize (T.restrict (spanned S) (isSubtree_spanned ⟨_, hS.root_mem⟩)).brr = y at hbr ⊢
  induction y with
  | top => exact ENNReal.ofReal_lt_top
  | coe y =>
    rw [EReal.coe_nnreal_eq_coe_real] at hbr
    have h3 : Real.log n₀ * ε < y * Real.log n₀ := by exact_mod_cast hbr
    rw [ENNReal.ofReal_lt_coe_iff hε]
    rw [mul_comm] at h3
    exact lt_of_mul_lt_mul_right h3 hL.le

/-- Let `S'` be an infinite subtree of the power tree. If `S'` contains a subtree with branching number larger than
`n₀^ε`, then `inf_π ∑_{e ∈ π ∩ E*} |e|^(-ε) > 0` for the tree `𝒯* = (V*, E*)` spanned by `S'`. This is (39) in the
proof of Theorem 1.1. -/
theorem minCut_spanned_pos {hn : 2 ≤ n₀} {S S' : Set (T.PowerVertex n₀)} (hSS' : S ⊆ S')
    (hS' : (T.power n₀ hn).IsSubtree S') (hinf : S'.Infinite)
    (hS : (T.power n₀ hn).IsSubtree S) {ε : ℝ} (hε : 0 ≤ ε)
    (hbr : ENNReal.ofReal ((n₀ : ℝ) ^ ε) < ((T.power n₀ hn).restrict S hS).br) :
    0 < T.minCut ((spanned S').indicator (T.powWeight ε)) := by
  have h1 := minCut_powWeight_pos (lt_brr_spanned hS' hinf hε (hbr.trans_le (br_restrict_mono hS hS' hSS')))
  -- `π ∩ E*` contains a cutset of `𝒯*` for each cutset `π` of `𝒯`
  exact h1.trans_eq (minCut_restrict _ (T.powWeight ε))

end RootedTree

/-! ### The percolation on the power tree -/

namespace Env

/-- The open edges of the power tree. All edges at the root are open. An edge from `u ≠ ρ` to `v` is
open if the condition in (36) holds with `a = a_u`. -/
def openEdges (hn : 2 ≤ n₀) (ω : Env T) (a : V → ℝ) : Set (T.PowerVertex n₀) :=
  {v | (T.power n₀ hn).parent v = (T.power n₀ hn).root ∨
    ω.BlockCond (a ((T.power n₀ hn).parent v)) ((T.power n₀ hn).parent v) v}

/-- The number `F(k) = c(e_k) exp(-∑_{j = 2}^k 1 / j)`, where `e_k` is the edge at level `k` on the
path to `e`. -/
noncomputable def telescope (ω : Env T) (e : V) (k : ℕ) : ℝ :=
  ω.cond (T.anc e k) * Real.exp (-∑ j ∈ Ioc 1 k, (1 / j : ℝ))

theorem telescope_pos {ω : Env T} (hω : ω.Pos) (e : V) (k : ℕ) : 0 < ω.telescope e k :=
  mul_pos (cond_pos hω _) (Real.exp_pos _)

/-- If `e ∈ E*`, then `U_u ≤ F(min (n₀ |u|) |e|) / F(|u|)` for each `u ≤ e` with `|u| = n₀^k < |e|`. -/
theorem le_of_mem_spanned {hn : 2 ≤ n₀} {ω : Env T} (hω : ω.Pos) {a : V → ℝ}
    (ha : ∀ u, 0 < a u) {e : V}
    (he : e ∈ RootedTree.spanned ((T.power n₀ hn).cluster (ω.openEdges hn a))) {k : ℕ}
    (hk : n₀ ^ k < T.level e) :
    a (T.anc e (n₀ ^ k)) ≤ ω.telescope e (min (n₀ ^ (k + 1)) (T.level e)) /
      ω.telescope e (n₀ ^ k) := by
  obtain ⟨s, hs, hes⟩ := he
  have hpos : 0 < n₀ ^ k := pow_pos (by omega) k
  have hkk : n₀ ^ k ≤ n₀ ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  -- the level of `s` is at least `n₀^(k + 1)`
  have hs0 : (s : V) ≠ T.root := by
    rw [← T.level_pos_iff]
    exact (hpos.trans hk).trans_le hes.level_le
  obtain ⟨m, hm⟩ := RootedTree.PowerVertex.exists_level s hs0
  have hkm : k + 1 ≤ m := by
    by_contra! hlt
    have h1 : n₀ ^ m ≤ n₀ ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hes.level_le
    omega
  have hks : n₀ ^ (k + 1) ≤ T.level (s : V) := by
    rw [hm]
    exact Nat.pow_le_pow_right (by omega) hkm
  -- the vertex of the power tree on the path to `s` at level `n₀^(k + 1)`
  set v := (T.power n₀ hn).anc s (k + 2) with hv
  have hvl : (T.power n₀ hn).level v = k + 1 + 1 := by
    refine (T.power n₀ hn).level_anc ?_
    rw [RootedTree.power_level_eq hm]
    omega
  have hvl' : T.level (v : V) = n₀ ^ (k + 1) := RootedTree.level_of_power_level hvl
  have hvs : T.IsAnc (v : V) s := RootedTree.IsAnc.of_power ((T.power n₀ hn).anc_isAnc _ _)
  have hve : (v : V) = T.anc s (n₀ ^ (k + 1)) := by rw [← hvl', hvs.anc_eq]
  have hv0 : v ≠ (T.power n₀ hn).root := by
    rw [← (T.power n₀ hn).level_pos_iff, hvl]
    omega
  -- its parent is the vertex on the path to `e` at level `n₀^k`
  have hpar : ((T.power n₀ hn).parent v : V) = T.anc e (n₀ ^ k) := by
    have h1 : ((T.power n₀ hn).parent v : V) = T.anc v (n₀ ^ k) :=
      RootedTree.powerParent_of_level_succ hn hvl'
    rw [h1, hve, T.anc_anc hkk hks, hes.anc_eq_anc hk.le]
  -- the edge to `v` is open
  have hopen : v ∈ ω.openEdges hn a := hs v ((T.power n₀ hn).mem_path.2
    ⟨hv0, (T.power n₀ hn).anc_isAnc _ _⟩)
  have hcond : ω.BlockCond (a (T.anc e (n₀ ^ k))) (T.anc e (n₀ ^ k)) v := by
    rcases hopen with h1 | h1
    · exfalso
      have h2 := congrArg (Subtype.val : T.PowerVertex n₀ → V) h1
      rw [hpar] at h2
      exact T.anc_ne_root hpos hk.le h2
    · rwa [hpar] at h1
  -- the edge `f` at level `min (n₀^(k + 1)) |e|`
  set l := min (n₀ ^ (k + 1)) (T.level e) with hl
  have hle : l ≤ T.level e := min_le_right _ _
  have hlk : n₀ ^ k < l := lt_min (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)) hk
  have hfv : T.IsAnc (T.anc e l) v := by
    have h1 : T.anc e l = T.anc (v : V) l := by
      rw [hve, T.anc_anc (min_le_left _ _) hks, hes.anc_eq_anc hle]
    rw [h1]
    exact T.anc_isAnc _ _
  have h3 := hcond (T.anc e l) (T.mem_path.2 ⟨T.anc_ne_root (hpos.trans hlk) hle, hfv⟩) fun h4 ↦ by
    have h5 := (T.mem_path.1 h4).2.level_le
    rw [T.level_anc hle, T.level_anc hk.le] at h5
    omega
  rw [T.level_anc hle, T.level_anc hk.le] at h3
  have hc1 := cond_pos hω (T.anc e l)
  have hc2 := cond_pos hω (T.anc e (n₀ ^ k))
  have h6 : ω.telescope e l / ω.telescope e (n₀ ^ k) =
      ω.cond (T.anc e l) / ω.cond (T.anc e (n₀ ^ k)) *
        Real.exp (-∑ j ∈ Ioc (n₀ ^ k) l, (1 / j : ℝ)) := by
    rw [telescope, telescope, mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    rw [← Finset.sum_Ioc_consecutive (fun j : ℕ ↦ (1 / j : ℝ)) hpos hlk.le]
    ring
  rw [h6, ← Real.log_le_log_iff (ha _) (by positivity),
    Real.log_mul (div_pos hc1 hc2).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-! ### The conditional probability of `e ∈ E*` -/

end Env

/-- The uniform distribution on `(0, 1)`. -/
noncomputable def uniformLaw : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure uniformLaw := ⟨by simp [uniformLaw]⟩

/-- The joint law of independent uniform random variables `U_u`, `u ∈ V`. -/
noncomputable def uniformsLaw (V : Type*) : Measure (V → ℝ) := Measure.infinitePi fun _ ↦ uniformLaw

instance : IsProbabilityMeasure (uniformsLaw V) := by
  unfold uniformsLaw
  infer_instance

theorem uniformLaw_Iic_le (r : ℝ) : uniformLaw (Set.Iic r) ≤ ENNReal.ofReal r := by
  rw [uniformLaw, Measure.restrict_apply measurableSet_Iic]
  have h1 : Set.Iic r ∩ Set.Ioo 0 1 ⊆ Set.Ioc 0 r := fun x hx ↦ ⟨hx.2.1, hx.1⟩
  refine (measure_mono h1).trans_eq ?_
  rw [Real.volume_Ioc, sub_zero]

theorem ae_uniformsLaw_mem [Countable V] : ∀ᵐ a ∂uniformsLaw V, ∀ u, a u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro u
  have h1 : (uniformsLaw V).map (fun a ↦ a u) = uniformLaw := Measure.infinitePi_map_eval _ u
  have h2 : ∀ᵐ x ∂uniformLaw, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  rw [← h1] at h2
  exact ae_of_ae_map (measurable_pi_apply u).aemeasurable h2

/-- The probability that `U_{w_k} ≤ r_k` for finitely many distinct vertices `w_k`. -/
theorem uniformsLaw_forall_le {K : ℕ} {w : ℕ → V} (hw : Set.InjOn w (range K)) (r : ℕ → ℝ) :
    uniformsLaw V {a | ∀ k < K, a (w k) ≤ r k} ≤ ∏ k ∈ range K, ENNReal.ofReal (r k) := by
  classical
  -- the bound for the vertex `u`
  set R : V → ℝ := fun u ↦ if h : ∃ k ∈ range K, w k = u then r h.choose else 0 with hR
  have hRw : ∀ k ∈ range K, R (w k) = r k := fun k hk ↦ by
    have h : ∃ j ∈ range K, w j = w k := ⟨k, hk, rfl⟩
    simp only [hR, dif_pos h]
    rw [hw h.choose_spec.1 hk h.choose_spec.2]
  have h1 : {a : V → ℝ | ∀ k < K, a (w k) ≤ r k} =
      Set.pi ((range K).image w) fun u ↦ Set.Iic (R u) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Set.mem_image, Finset.coe_range,
      Set.mem_Iio, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_Iic]
    refine forall₂_congr fun k hk ↦ ?_
    rw [hRw k (Finset.mem_range.2 hk)]
  rw [h1, uniformsLaw, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Iic, Finset.prod_image hw]
  refine Finset.prod_le_prod' fun k hk ↦ ?_
  rw [hRw k hk]
  exact uniformLaw_Iic_le _

namespace Env

/-- The constant `C_ω = 2 / min_{|g| = 1} c_ω(g)`. -/
noncomputable def rootConst (ω : Env T) : ℝ := 2 / ⨅ g : T.levelSet 1, ω.cond g

theorem rootConst_nonneg {ω : Env T} (hω : ω.Pos) : 0 ≤ ω.rootConst :=
  div_nonneg zero_le_two (Real.iInf_nonneg fun g ↦ (cond_pos hω g).le)

theorem two_div_cond_le_rootConst {ω : Env T} (hω : ω.Pos) {g : V} (hg : T.level g = 1) :
    2 / ω.cond g ≤ ω.rootConst := by
  have hg' := T.mem_levelSet.2 hg
  have : Nonempty (T.levelSet 1) := ⟨⟨g, hg'⟩⟩
  obtain ⟨g₀, hg₀⟩ := exists_eq_ciInf_of_finite (f := fun g : T.levelSet 1 ↦ ω.cond g)
  refine div_le_div_of_nonneg_left zero_le_two ?_
    (ciInf_le (Set.finite_range fun g : T.levelSet 1 ↦ ω.cond g).bddBelow ⟨g, hg'⟩)
  rw [← hg₀]
  exact cond_pos hω g₀

/-- The bound for the conditional probability: `P(e ∈ E* | ω) ≤ C_ω c_ω(e) / |e|`. -/
theorem measure_mem_spanned_le (hn : 2 ≤ n₀) {ω : Env T} (hω : ω.Pos) {e : V} (he : e ≠ T.root) :
    uniformsLaw V {a | e ∈ RootedTree.spanned ((T.power n₀ hn).cluster (ω.openEdges hn a))} ≤
      ENNReal.ofReal (ω.rootConst * (ω.cond e / T.level e)) := by
  have := T.countable
  have hlev : 1 ≤ T.level e := T.level_pos_iff.2 he
  have hlev0 : (0 : ℝ) < T.level e := by exact_mod_cast hlev
  set K := Nat.clog n₀ (T.level e) with hK
  have hKlt : ∀ k, k < K ↔ n₀ ^ k < T.level e := fun k ↦ Nat.lt_clog_iff_pow_lt (by omega)
  -- the levels `min (n₀^k) |e|`
  set l : ℕ → ℕ := fun k ↦ min (n₀ ^ k) (T.level e) with hl
  have hl0 : l 0 = 1 := by simp [hl, hlev]
  have hlK : l K = T.level e := min_eq_right (Nat.le_pow_clog (by omega) _)
  have hlk : ∀ k < K, l k = n₀ ^ k := fun k hk ↦ min_eq_left ((hKlt k).1 hk).le
  set r : ℕ → ℝ := fun k ↦ ω.telescope e (l (k + 1)) / ω.telescope e (l k) with hr
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦
    div_nonneg (telescope_pos hω _ _).le (telescope_pos hω _ _).le
  have hsub : {a | e ∈ RootedTree.spanned ((T.power n₀ hn).cluster (ω.openEdges hn a))}
      ≤ᵐ[uniformsLaw V] {a | ∀ k < K, a (T.anc e (n₀ ^ k)) ≤ r k} := by
    filter_upwards [ae_uniformsLaw_mem] with a ha h1 k hk
    have h2 := le_of_mem_spanned hω (fun u ↦ (ha u).1) h1 ((hKlt k).1 hk)
    simp only [hr]
    rwa [hlk k hk]
  have hinj : Set.InjOn (fun k ↦ T.anc e (n₀ ^ k)) (range K) := by
    intro i hi j hj hij
    have h1 := congrArg T.level hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only at h1
    rw [T.level_anc ((hKlt i).1 hi).le, T.level_anc ((hKlt j).1 hj).le] at h1
    exact Nat.pow_right_injective hn h1
  refine (measure_mono_ae hsub).trans ((uniformsLaw_forall_le hinj r).trans ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hr0 k]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hr]
  have h1 : ∀ k, ω.telescope e (l k) ≠ 0 := fun k ↦ (telescope_pos hω _ _).ne'
  have h2 : ∏ k ∈ range K, ω.telescope e (l (k + 1)) / ω.telescope e (l k) =
      ω.telescope e (l K) / ω.telescope e (l 0) := by
    clear_value K
    clear hsub hinj hlK hKlt hlk hK
    induction K with
    | zero => rw [Finset.prod_range_zero, div_self (h1 0)]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, div_mul_div_comm, mul_comm (ω.telescope e (l k)),
        mul_div_mul_right _ _ (h1 k)]
  rw [h2, hl0, hlK, telescope, telescope, Finset.Ioc_self, Finset.sum_empty, neg_zero, Real.exp_zero,
    mul_one, T.anc_level]
  -- `exp(-∑_{j = 2}^{|e|} 1 / j) ≤ 2 / |e|`
  have h3 : Real.exp (-∑ j ∈ Ioc 1 (T.level e), (1 / j : ℝ)) ≤ 2 / T.level e := by
    have h4 := log_le_sum_inv hlev
    calc Real.exp (-∑ j ∈ Ioc 1 (T.level e), (1 / j : ℝ))
        ≤ Real.exp (Real.log (2 / T.level e)) := by
          refine Real.exp_le_exp.2 ?_
          rw [Real.log_div two_ne_zero hlev0.ne']
          have h5 : Real.log (T.level e) ≤ Real.log (T.level e + 1) :=
            Real.log_le_log hlev0 (by linarith)
          norm_num at h4 ⊢
          linarith
      _ = 2 / T.level e := Real.exp_log (by positivity)
  set g := T.anc e 1 with hg
  have hc := cond_pos hω g
  have hce := cond_pos hω e
  have h5 : 2 / ω.cond g ≤ ω.rootConst := two_div_cond_le_rootConst hω (T.level_anc hlev)
  calc ω.cond e * Real.exp (-∑ j ∈ Ioc 1 (T.level e), (1 / j : ℝ)) / ω.cond g
      ≤ ω.cond e * (2 / T.level e) / ω.cond g := by gcongr
    _ = 2 / ω.cond g * (ω.cond e / T.level e) := by ring
    _ ≤ _ := by gcongr

/-! ### Transience for a fixed environment -/

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- If `inf_π ∑_{e ∈ π} c(e) |e|^(-1 - ε) > 0`, then the walk is transient, by the max-flow min-cut
theorem and Proposition 2.2. -/
theorem isTransient_of_minCut_pos {ω : Env T} (hω : ω.Pos) {ε : ℝ} (hε : 0 < ε)
    (h : 0 < T.minCut fun e ↦ ENNReal.ofReal (ω.cond e * (T.level e : ℝ) ^ (-(1 + ε)))) :
    ω.IsTransient := by
  obtain ⟨θ, hθ1, hθ2⟩ := T.exists_flow_eq_minCut
    (w := fun e ↦ ENNReal.ofReal (ω.cond e * (T.level e : ℝ) ^ (-(1 + ε))))
    fun e _ ↦ ENNReal.ofReal_ne_top
  have hstr : 0 < θ.strength := by
    rw [← hθ2, ENNReal.ofReal_pos] at h
    exact h
  have hθ : ∀ e, e ≠ T.root → θ e / ω.cond e ≤ (T.level e : ℝ) ^ (-(1 + ε)) := by
    intro e he
    have hc := cond_pos hω e
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hθ1 e he)
    rw [div_le_iff₀ hc]
    linarith
  have hsum : Summable fun n : ℕ ↦ ((n : ℕ) : ℝ) ^ (-(1 + ε)) :=
    Real.summable_nat_rpow.2 (by linarith)
  refine (hasConductance_cond hω).isTransient_iff_exists_flow (fun v _ ↦ cond_pos hω v) |>.2
    ⟨θ.normalize, θ.isUnit_normalize hstr, ⟨θ.strength⁻¹ * ∑' n : ℕ, (n : ℝ) ^ (-(1 + ε)), ?_⟩⟩
  rintro _ ⟨v, rfl⟩
  rw [RootedTree.lyapunov]
  calc ∑ e ∈ T.path v, θ.normalize e / ω.cond e
      = θ.strength⁻¹ * ∑ e ∈ T.path v, θ e / ω.cond e := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [RootedTree.Flow.normalize_apply, mul_div_assoc]
    _ ≤ θ.strength⁻¹ * ∑ e ∈ T.path v, (T.level e : ℝ) ^ (-(1 + ε)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ hθ e (T.mem_path.1 he).1)
          (inv_nonneg.2 hstr.le)
    _ = θ.strength⁻¹ * ∑ k ∈ Icc 1 (T.level v), (k : ℝ) ^ (-(1 + ε)) := by
        rw [T.sum_path_eq_sum_Icc]
        congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by rw [T.level_anc (Finset.mem_Icc.1 hk).2]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun k _ ↦ by positivity)
          (inv_nonneg.2 hstr.le)

end Env

/-! ### The percolation on the product space -/

section Percolation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {env : Ω → Env T}

/-- The environment on the product space that carries also the uniform random variables. -/
theorem IsRandomEnv.comp_fst (h : IsRandomEnv P env) :
    IsRandomEnv (P.prod (uniformsLaw V)) fun x ↦ env x.1 := by
  refine ⟨fun v u ↦ (h.measurable v u).comp measurable_fst, ?_, ?_⟩
  · have h1 := iIndepFun_sumElim_prod h.indep (ν := uniformsLaw V) (κ := Empty)
      (Y := fun j _ ↦ j.elim) iIndepFun.of_subsingleton
    exact h1.precomp (g := Sum.inl) Sum.inl_injective
  · exact measurePreserving_fst.quasiMeasurePreserving.ae h.pos

/-- The vectors `ω_v` and the random variables `U_u` are independent. -/
theorem IsRandomEnv.iIndepFun_uniforms (h : IsRandomEnv P env) :
    iIndepFun (fun (i : V ⊕ V) (x : Ω × (V → ℝ)) ↦
      Sum.elim (fun v ↦ (env x.1).prob v) (fun u _ ↦ x.2 u) i) (P.prod (uniformsLaw V)) := by
  have h1 : iIndepFun (fun (u : V) (a : V → ℝ) ↦ (fun _ ↦ a u : V → ℝ)) (uniformsLaw V) :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ (fun _ ↦ x : V → ℝ)) fun _ ↦
      measurable_pi_iff.2 fun _ ↦ measurable_id
  exact iIndepFun_sumElim_prod h.indep h1

variable (hn : 2 ≤ n₀)

theorem measurableSet_mem_openEdges (h : ∀ v u, Measurable fun x ↦ (env x).prob v u)
    (v : T.PowerVertex n₀) :
    MeasurableSet {x : Ω × (V → ℝ) | v ∈ (env x.1).openEdges hn x.2} := by
  by_cases hv : (T.power n₀ hn).parent v = (T.power n₀ hn).root
  · convert! MeasurableSet.univ using 1
    ext x
    simp [Env.openEdges, hv]
  · have h1 : {x : Ω × (V → ℝ) | v ∈ (env x.1).openEdges hn x.2} =
        blockEvent (fun x : Ω × (V → ℝ) ↦ env x.1)
          (fun x ↦ x.2 ((T.power n₀ hn).parent v : V)) ((T.power n₀ hn).parent v) v := by
      ext x
      simp only [Env.openEdges, Set.mem_ofPred_eq, hv, false_or, blockEvent]
    rw [h1]
    exact measurableSet_blockEvent (fun v u ↦ (h v u).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_snd) _ _

/-- The opening events for edges with distinct parents are independent, since they depend on
disjoint collections of the vectors `ω_v` and the random variables `U_u`. -/
theorem IsRandomEnv.hasIndependentOpenings (h : IsRandomEnv P env) (hpos : ∀ x, (env x).Pos) :
    Percolation.HasIndependentOpenings (T.power n₀ hn) (P.prod (uniformsLaw V))
      fun x ↦ (env x.1).openEdges hn x.2 := by
  classical
  intro v hv0 hvne
  set p : ℕ → T.PowerVertex n₀ := fun n ↦ (T.power n₀ hn).parent (v n) with hp
  -- the vectors and uniform variables on which the opening of the edge `v_n` depends
  set D : ℕ → Set (V ⊕ V) := fun n ↦ {i | p n ≠ (T.power n₀ hn).root ∧ (i = Sum.inr (p n : V) ∨
    ∃ f ∈ T.path (v n : V), f ∉ T.path (p n : V) ∧ i = Sum.inl (T.parent f))} with hD
  -- the levels of `v_n` and of its parent
  have hlevel : ∀ n, p n ≠ (T.power n₀ hn).root → ∃ k : ℕ, T.level (p n : V) = n₀ ^ k ∧
      T.level (v n : V) = n₀ ^ (k + 1) := by
    intro n hn'
    obtain ⟨k, hk⟩ : ∃ k, (T.power n₀ hn).level (v n) = k + 2 := by
      have h1 := (T.power n₀ hn).level_pos_iff.2 hn'
      rw [hp] at h1
      simp only [RootedTree.level_parent] at h1
      exact ⟨(T.power n₀ hn).level (v n) - 2, by omega⟩
    refine ⟨k, RootedTree.level_of_power_level (hn := hn) ?_,
      RootedTree.level_of_power_level (hn := hn) hk⟩
    rw [hp]
    simp only [RootedTree.level_parent, hk]
    omega
  have hanc : ∀ n, T.IsAnc (p n : V) (v n) := fun n ↦ RootedTree.power_parent_isAnc _
  have hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro w ⟨hi0, hi⟩ ⟨hj0, hj⟩
    have hne : (p i : V) ≠ p j := fun h1 ↦ hvne i j hij (Subtype.ext h1)
    rcases hi with rfl | ⟨f, hf1, hf2, rfl⟩
    · rcases hj with h1 | ⟨f', -, -, h1⟩
      · exact hne (Sum.inr_injective h1)
      · exact Sum.inr_ne_inl h1
    · rcases hj with h1 | ⟨f', hf1', hf2', h1⟩
      · exact Sum.inl_ne_inr h1
      · have hff : T.parent f = T.parent f' := Sum.inl_injective h1
        -- the vertex `f⁻¹` determines the parent of the edge
        have key : ∀ n g, p n ≠ (T.power n₀ hn).root → g ∈ T.path (v n : V) →
            g ∉ T.path (p n : V) → (p n : V) =
              T.anc (T.parent g) (n₀ ^ Nat.log n₀ (T.level (T.parent g))) := by
          intro n g hn0 hg1 hg2
          obtain ⟨k, hk1, hk2⟩ := hlevel n hn0
          have hgv := (T.mem_path.1 hg1).2
          have hg0 := (T.mem_path.1 hg1).1
          have hpg : T.IsAnc (p n : V) g := by
            rcases le_total (T.level (p n : V)) (T.level g) with h2 | h2
            · exact (hanc n).of_level_le hgv h2
            · exact absurd (T.mem_path.2 ⟨hg0, hgv.of_level_le (hanc n) h2⟩) hg2
          have hpne : (p n : V) ≠ g := fun h2 ↦ hg2 (by rw [h2]; exact T.self_mem_path hg0)
          have hpg' := hpg.isAnc_parent hpne
          have h3 : Nat.log n₀ (T.level (T.parent g)) = k := by
            refine Nat.log_eq_of_pow_le_of_lt_pow (by rw [← hk1]; exact hpg'.level_le) ?_
            rw [← hk2, T.level_parent]
            have := T.level_pos_iff.2 hg0
            have := hgv.level_le
            omega
          rw [h3, ← hk1]
          exact hpg'.anc_eq.symm
        refine hne ?_
        rw [key i f hi0 hf1 hf2, key j f' hj0 hf1' hf2', hff]
  set Z : V ⊕ V → Ω × (V → ℝ) → V → ℝ := fun i x ↦
    Sum.elim (fun v ↦ (env x.1).prob v) (fun u _ ↦ x.2 u) i with hZ
  have hZm : ∀ i, Measurable (Z i) := by
    rintro (w | w)
    · exact (h.measurable_vector w).comp measurable_fst
    · exact measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply w).comp measurable_snd
  refine iIndepSet_of_disjoint (fun i ↦ (hZm i).comap_le) h.iIndepFun_uniforms.iIndep hdisj
    fun n ↦ ?_
  by_cases hpn : p n = (T.power n₀ hn).root
  · convert! MeasurableSet.univ using 1
    ext x
    simp only [Env.openEdges, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Or.inl hpn
  · have h1 : {x : Ω × (V → ℝ) | v n ∈ (env x.1).openEdges hn x.2} =
        {x | ∀ e ∈ T.path (v n : V), e ∉ T.path (p n : V) →
          ∑ j ∈ Ioc (T.level (p n : V)) (T.level e), (1 / j : ℝ) + Real.log (x.2 (p n)) ≤
            Real.log (∏ f ∈ T.path e \ T.path (p n : V), (env x.1).ratio f)} := by
      ext x
      simp only [Env.openEdges, Set.mem_ofPred_eq]
      rw [← Env.blockCond_iff (hpos x.1) (hanc n)]
      exact or_iff_right hpn
    rw [h1]
    have hmono : ∀ i ∈ D n, MeasurableSpace.comap (Z i) inferInstance ≤
        ⨆ i ∈ D n, MeasurableSpace.comap (Z i) inferInstance := fun i hi ↦
      le_iSup₂ (f := fun i (_ : i ∈ D n) ↦ MeasurableSpace.comap (Z i) inferInstance) i hi
    refine @measurableSet_forall_le_log_prod V T _ (Ω × (V → ℝ))
      (⨆ i ∈ D n, MeasurableSpace.comap (Z i) inferInstance) (p n) (v n)
      (fun f x ↦ (env x.1).ratio f) (fun x ↦ x.2 (p n)) ?_ fun f hf1 hf2 ↦ ?_
    · have h2 : Measurable[MeasurableSpace.comap (Z (Sum.inr (p n))) inferInstance]
          (Z (Sum.inr (p n))) := comap_measurable _
      exact ((measurable_pi_apply (p n : V)).comp h2).mono (hmono _ ⟨hpn, Or.inl rfl⟩) le_rfl
    · have h2 : Measurable[MeasurableSpace.comap (Z (Sum.inl (T.parent f))) inferInstance]
          (Z (Sum.inl (T.parent f))) := comap_measurable _
      have h3 : (fun x : Ω × (V → ℝ) ↦ (env x.1).ratio f) =
          fun x ↦ vecRatio T f (Z (Sum.inl (T.parent f)) x) :=
        funext fun x ↦ ratio_eq_vecRatio _ _
      rw [h3]
      exact ((measurable_vecRatio f).comp h2).mono (hmono _ ⟨hpn, Or.inr ⟨f, hf1, hf2, rfl⟩⟩) le_rfl

theorem uniformsLaw_Ioc_pos (u : V) {r : ℝ} (hr : 0 < r) :
    0 < uniformsLaw V {a | a u ∈ Set.Ioc 0 r} := by
  have h1 : (uniformsLaw V).map (fun a ↦ a u) = uniformLaw := Measure.infinitePi_map_eval _ u
  have h2 : {a : V → ℝ | a u ∈ Set.Ioc 0 r} = (fun a ↦ a u) ⁻¹' Set.Ioc 0 r := rfl
  rw [h2, ← Measure.map_apply (measurable_pi_apply u) measurableSet_Ioc, h1, uniformLaw,
    Measure.restrict_apply measurableSet_Ioc]
  have h3 : Set.Ioo 0 (min r 1) ⊆ Set.Ioc 0 r ∩ Set.Ioo 0 1 := fun x hx ↦
    ⟨⟨hx.1, (hx.2.trans_le (min_le_left _ _)).le⟩, hx.1, hx.2.trans_le (min_le_right _ _)⟩
  refine lt_of_lt_of_le ?_ (measure_mono h3)
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
  exact lt_min hr one_pos

/-- Each edge is open with positive probability, since the conductances are positive and the
`U_u` are independent of the environment. -/
theorem openProb_pos (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (v : T.PowerVertex n₀) :
    0 < Percolation.openProb (P.prod (uniformsLaw V)) (fun x ↦ (env x.1).openEdges hn x.2) v := by
  classical
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [Ne, Measure.measure_prod_null (measurableSet_mem_openEdges hn h v)]
  intro h0
  obtain ⟨x, hx⟩ := h0.exists
  set u := (T.power n₀ hn).parent v with hu
  -- the condition holds if `U_u` is small
  obtain ⟨R, hR⟩ := ((T.path (v : V)).image fun e ↦ Real.log ((env x).cond e / (env x).cond u) -
    ∑ j ∈ Ioc (T.level (u : V)) (T.level e), (1 / j : ℝ)).finite_toSet.bddBelow
  have h1 : {a : V → ℝ | a u ∈ Set.Ioc 0 (Real.exp R)} ⊆
      Prod.mk x ⁻¹' {x : Ω × (V → ℝ) | v ∈ (env x.1).openEdges hn x.2} := by
    intro a ha
    refine Or.inr fun e he _ ↦ ?_
    have h2 : R ≤ Real.log ((env x).cond e / (env x).cond u) -
        ∑ j ∈ Ioc (T.level (u : V)) (T.level e), (1 / j : ℝ) :=
      hR (Finset.mem_coe.2 (Finset.mem_image_of_mem _ he))
    have h3 : Real.log (a u) ≤ R := (Real.log_le_iff_le_exp ha.1).2 ha.2
    have h4 : ∑ j ∈ Ioc (T.level (u : V)) (T.level e), (1 / j : ℝ) + Real.log (a u) ≤
        Real.log ((env x).cond e / (env x).cond u) := by linarith
    exact h4
  exact (uniformsLaw_Ioc_pos (u : V) (Real.exp_pos R)).ne' (measure_mono_null h1 hx)

/-- The set `V*` is a measurable function of the environment and the uniform random variables. -/
theorem measurableSet_mem_spanned (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (e : V) :
    MeasurableSet {x : Ω × (V → ℝ) | e ∈ RootedTree.spanned
      ((T.power n₀ hn).cluster ((env x.1).openEdges hn x.2))} := by
  have := T.countable
  have h1 : {x : Ω × (V → ℝ) | e ∈ RootedTree.spanned
      ((T.power n₀ hn).cluster ((env x.1).openEdges hn x.2))} =
      ⋃ s ∈ {s : T.PowerVertex n₀ | T.IsAnc e s},
        Percolation.conn (T.power n₀ hn) (fun x ↦ (env x.1).openEdges hn x.2) s := by
    ext x
    simp only [RootedTree.spanned, Set.mem_ofPred_eq, Set.mem_iUnion, Percolation.conn]
    exact exists_congr fun s ↦ by rw [and_comm, exists_prop]
  rw [h1]
  exact MeasurableSet.biUnion (Set.to_countable _) fun s _ ↦
    Percolation.measurableSet_conn (measurableSet_mem_openEdges hn h) s

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- If (39) holds with positive conditional probability given the environment `ω`, then the walk in
the environment `ω` is transient. -/
theorem Env.isTransient_of_measure_ne_zero {ω : Env T} (hω : ω.Pos) {ε : ℝ} (hε : 0 < ε)
    (h : uniformsLaw V {a | 0 < T.minCut ((RootedTree.spanned
      ((T.power n₀ hn).cluster (ω.openEdges hn a))).indicator (T.powWeight ε))} ≠ 0) :
    ω.IsTransient := by
  have := T.countable
  set S : (V → ℝ) → Set V := fun a ↦
    RootedTree.spanned ((T.power n₀ hn).cluster (ω.openEdges hn a)) with hS
  have hSm : ∀ e, MeasurableSet {a | e ∈ S a} := fun e ↦ by
    have h1 := measurableSet_mem_spanned (T := T) (env := fun _ : Unit ↦ ω) hn
      (fun v u ↦ measurable_const) e
    exact measurable_prodMk_left (x := ()) h1
  have hwm : ∀ e, Measurable fun a ↦ (S a).indicator (T.powWeight ε) e := fun e ↦ by
    have h1 : (fun a ↦ (S a).indicator (T.powWeight ε) e) =
        {a | e ∈ S a}.indicator fun _ ↦ T.powWeight ε e := by
      ext a
      by_cases ha : e ∈ S a
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (by exact ha)]
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (by exact ha)]
    rw [h1]
    exact measurable_const.indicator (hSm e)
  -- the expectation of the infimum is positive
  have h1 : 0 < ∫⁻ a, T.minCut ((S a).indicator (T.powWeight ε)) ∂uniformsLaw V := by
    rw [lintegral_pos_iff_support (measurable_minCut hwm), pos_iff_ne_zero]
    refine fun h2 ↦ h (measure_mono_null (fun a ha ↦ ?_) h2)
    exact (ne_of_gt ha : T.minCut ((S a).indicator (T.powWeight ε)) ≠ 0)
  refine Env.isTransient_of_minCut_pos hω hε ?_
  -- compare with the infimum of the expectations
  have h2 : ∫⁻ a, T.minCut ((S a).indicator (T.powWeight ε)) ∂uniformsLaw V ≤
      ENNReal.ofReal ω.rootConst *
        T.minCut fun e ↦ ENNReal.ofReal (ω.cond e * (T.level e : ℝ) ^ (-(1 + ε))) := by
    rw [← RootedTree.minCut_const_mul _ ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun π hπ ↦ ?_
    have := hπ.finite.countable.to_subtype
    calc ∫⁻ a, T.minCut ((S a).indicator (T.powWeight ε)) ∂uniformsLaw V
        ≤ ∫⁻ a, ∑' e : π, (S a).indicator (T.powWeight ε) e ∂uniformsLaw V :=
          lintegral_mono fun a ↦ RootedTree.minCut_le hπ _
      _ = ∑' e : π, ∫⁻ a, (S a).indicator (T.powWeight ε) e ∂uniformsLaw V :=
          lintegral_tsum fun e ↦ (hwm e).aemeasurable
      _ ≤ _ := ENNReal.tsum_le_tsum fun e ↦ by
          have he : (e : V) ≠ T.root := hπ.ne_root e.2
          have hlev : (0 : ℝ) < T.level (e : V) := by exact_mod_cast T.level_pos_iff.2 he
          have h3 : ∀ a, (S a).indicator (T.powWeight ε) e =
              {a | (e : V) ∈ S a}.indicator (fun _ ↦ T.powWeight ε e) a := fun a ↦ by
            by_cases ha : (e : V) ∈ S a
            · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (by exact ha)]
            · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (by exact ha)]
          simp only [h3]
          rw [lintegral_indicator_const (hSm e)]
          refine (mul_le_mul_right (Env.measure_mem_spanned_le hn hω he) _).trans_eq ?_
          have hC := Env.rootConst_nonneg hω
          have hc := (Env.cond_pos hω (e : V)).le
          simp only [RootedTree.powWeight]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
          congr 1
          rw [neg_add, Real.rpow_add hlev, Real.rpow_neg_one]
          ring
  refine pos_iff_ne_zero.2 fun h3 ↦ ?_
  rw [h3, mul_zero] at h2
  exact absurd h1 (not_lt.2 h2)

/-- Transience for a random environment which is positive everywhere. -/
theorem IsRandomEnv.ae_isTransient_of_pos [Infinite V] (h : IsRandomEnv P env)
    (hpos : ∀ x, (env x).Pos) (hq : lowerQ P env < (T.brr : EReal))
    (hφ : ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi P env x < ⊤) : ∀ᵐ x ∂P, (env x).IsTransient := by
  -- choose `q` and `ε` with `q̲ ≤ q` and `q + 2 ε < br_r(𝒯)`
  obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.1 hq
  obtain ⟨q', hq'1, hq'2⟩ := EReal.lt_iff_exists_real_btwn.1 hq2
  have hqq' : q < q' := by exact_mod_cast hq'1
  set ε := (q' - q) / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    linarith
  -- the product space
  set Q := P.prod (uniformsLaw V) with hQ
  have h' : IsRandomEnv Q fun x ↦ env x.1 := h.comp_fst
  have hmom : ∀ x e, edgeMoment P env x e = edgeMoment Q (fun x ↦ env x.1) x e := fun x e ↦
    (edgeMoment_comp measurePreserving_fst h.measurable x e).symm
  have hq' : lowerQ Q (fun x ↦ env x.1) ≤ q := by
    rw [← lowerQ_congr hmom]
    exact hq1.le
  have hφ' : ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi Q (fun x ↦ env x.1) x < ⊤ := fun x hx ↦ by
    rw [← upperPhi_congr (hmom x)]
    exact hφ x hx
  have hU : ∀ u : V, Measurable fun x : Ω × (V → ℝ) ↦ x.2 u := fun u ↦
    (measurable_pi_apply u).comp measurable_snd
  have hUlaw : ∀ u : V, Q.map (fun x ↦ x.2 u) = volume.restrict (Set.Ioo 0 1) := fun u ↦ by
    have h1 : (fun x : Ω × (V → ℝ) ↦ x.2 u) = (fun a : V → ℝ ↦ a u) ∘ Prod.snd := rfl
    rw [h1, ← Measure.map_map (measurable_pi_apply u) measurable_snd,
      measurePreserving_snd.map_eq]
    exact Measure.infinitePi_map_eval _ u
  have hUenv : ∀ u : V, IndepFun (fun x : Ω × (V → ℝ) ↦ x.2 u)
      (fun x v ↦ (env x.1).prob v) Q := fun u ↦
    (indepFun_prod (X := fun x v ↦ (env x).prob v) (Y := fun a : V → ℝ ↦ a u)
      (measurable_pi_iff.2 h.measurable_vector) (measurable_pi_apply u)).symm
  -- choose `n₀` by Lemma 4.6
  obtain ⟨n₀, hblock, hn⟩ := ((h'.block_lower hq' hφ' hU hUlaw hUenv hε0).and
    (eventually_ge_atTop 2)).exists
  have hn0 : (0 : ℝ) < n₀ := by
    have : 0 < n₀ := by omega
    exact_mod_cast this
  have hn1 : (1 : ℝ) < n₀ := by exact_mod_cast (by omega : 1 < n₀)
  have := RootedTree.infinite_powerVertex (T := T) hn
  -- apply Proposition 3.2(b)
  have hperc := Percolation.measure_exists_subtree_pos (T := T.power n₀ hn) (Q := Q)
    (O := fun x ↦ (env x.1).openEdges hn x.2) (p := (n₀ : ℝ) ^ (-q - ε)) (b := (n₀ : ℝ) ^ ε)
    (Real.rpow_pos_of_pos hn0 _) (fun δ hδ ↦ ⟨3, fun v hv hlev ↦ ?_⟩)
    (measurableSet_mem_openEdges hn h.measurable) (h.hasIndependentOpenings hn hpos)
    (fun v _ ↦ openProb_pos hn h.measurable v) (Real.one_lt_rpow hn1 hε0) ?_
  · -- positive probability of transience
    set E := {x : Ω × (V → ℝ) | 0 < T.minCut ((RootedTree.spanned
      ((T.power n₀ hn).cluster ((env x.1).openEdges hn x.2))).indicator (T.powWeight ε))} with hE
    have hEpos : Q E ≠ 0 := by
      refine (hperc.trans_le (measure_mono ?_)).ne'
      rintro x ⟨hinf, S, hS1, hS2, -, hS3⟩
      exact RootedTree.minCut_spanned_pos hS1 (RootedTree.isSubtree_cluster _) hinf hS2 hε0.le hS3
    have hEm : MeasurableSet E := by
      refine measurableSet_lt measurable_const (measurable_minCut fun e ↦ ?_)
      have h1 : (fun x : Ω × (V → ℝ) ↦ (RootedTree.spanned
          ((T.power n₀ hn).cluster ((env x.1).openEdges hn x.2))).indicator (T.powWeight ε) e) =
          {x : Ω × (V → ℝ) | e ∈ RootedTree.spanned
            ((T.power n₀ hn).cluster ((env x.1).openEdges hn x.2))}.indicator
              fun _ ↦ T.powWeight ε e := by
        ext x
        by_cases hx : e ∈ RootedTree.spanned
          ((T.power n₀ hn).cluster ((env x.1).openEdges hn x.2))
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by exact hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by exact hx)]
      rw [h1]
      exact measurable_const.indicator (measurableSet_mem_spanned hn h.measurable e)
    rcases h.ae_isTransient_or with hT | hR
    · exact hT
    · exfalso
      refine hEpos ((Measure.measure_prod_null hEm).2 ?_)
      filter_upwards [hR] with x hx
      by_contra hne
      exact ((env x).not_isTransient_iff (hpos x)).2 hx
        (Env.isTransient_of_measure_ne_zero hn (hpos x) hε0 hne)
  · -- the lower bound for the opening probabilities
    obtain ⟨k, hk⟩ : ∃ k, (T.power n₀ hn).level v = k + 3 :=
      ⟨(T.power n₀ hn).level v - 3, by omega⟩
    set u := (T.power n₀ hn).parent v with hu
    have hul : (T.power n₀ hn).level u = k + 1 + 1 := by
      rw [hu, RootedTree.level_parent, hk]
      omega
    have hu0 : u ≠ (T.power n₀ hn).root := by
      rw [← (T.power n₀ hn).level_pos_iff, hul]
      omega
    have hvl' : T.level (v : V) = n₀ ^ (k + 2) := RootedTree.level_of_power_level hk
    have hul' : T.level (u : V) = n₀ ^ (k + 1) := RootedTree.level_of_power_level hul
    have h1 := hblock (u : V) v (RootedTree.power_parent_isAnc v)
      (by
        rw [hul']
        exact Nat.le_self_pow (by omega) n₀)
      (by rw [hvl', hul', ← pow_succ])
    have h2 : (n₀ : ℝ) ^ (-q - ε) ≤ Percolation.openProb Q
        (fun x ↦ (env x.1).openEdges hn x.2) v := by
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (h1.trans (measure_mono ?_))
      exact fun x hx ↦ Or.inr hx
    linarith
  · -- `n₀^ε < n₀^(-q - ε) br(𝒯^{n₀})`
    have hL0 : 0 < Real.log n₀ := Real.log_pos hn1
    have h1 : ENNReal.ofReal ((n₀ : ℝ) ^ q') < (T.power n₀ hn).br := by
      rw [RootedTree.br_power hn, Real.rpow_def_of_pos hn0, ← EReal.exp_coe, EReal.exp_lt_exp_iff,
        mul_comm, EReal.coe_mul]
      generalize T.brr = y at hq'2
      induction y with
      | top =>
        rw [EReal.coe_ennreal_top, EReal.top_mul_coe_of_pos hL0, ← EReal.coe_mul]
        exact EReal.coe_lt_top _
      | coe y =>
        rw [EReal.coe_nnreal_eq_coe_real] at hq'2 ⊢
        have h3 : q' < y := by exact_mod_cast hq'2
        exact_mod_cast mul_lt_mul_of_pos_right h3 hL0
    have h2 : ENNReal.ofReal ((n₀ : ℝ) ^ ε) =
        ENNReal.ofReal ((n₀ : ℝ) ^ (-q - ε)) * ENNReal.ofReal ((n₀ : ℝ) ^ q') := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hn0]
      congr 2
      rw [hε]
      ring
    rw [h2]
    refine ENNReal.mul_lt_mul_right ?_ ENNReal.ofReal_ne_top h1
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity

end Percolation

end RWRETrees
