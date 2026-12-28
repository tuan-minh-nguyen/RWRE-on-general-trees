module

public import RWRETrees.Tree.Subtree

/-! # The power tree

For an integer `n₀ ≥ 2` let `𝒯^{n₀}` be the tree whose vertices are the root and the vertices of `𝒯`
at the levels `n₀^k`, `k ≥ 0`.

* `RootedTree.power T n₀ h`: the tree `𝒯^{n₀}`.
* `RootedTree.minCut_power_le`, `RootedTree.minCut_le_power`: comparison of the cutsets of `𝒯` and of
  `𝒯^{n₀}`, also for subtrees.
* `RootedTree.br_power`: Lemma 4.5, `br(𝒯^{n₀}) = n₀^{br_r(𝒯)}`, and `RootedTree.br_power_restrict` for subtrees.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace RWRETrees.RootedTree

variable {V : Type*} (T : RootedTree V)

/-- The vertex set of the power tree: the root and the vertices at the levels `n₀^k`. -/
abbrev PowerVertex (n₀ : ℕ) : Type _ := {v : V // v = T.root ∨ ∃ k : ℕ, T.level v = n₀ ^ k}

variable {T} {n₀ : ℕ}

theorem PowerVertex.exists_level (v : T.PowerVertex n₀) (h : (v : V) ≠ T.root) :
    ∃ k : ℕ, T.level (v : V) = n₀ ^ k := v.2.resolve_left h

theorem powerLevel_div (hn : 2 ≤ n₀) (k : ℕ) :
    n₀ ^ k / n₀ = if k = 0 then 0 else n₀ ^ (k - 1) := by
  cases k with
  | zero => simp [Nat.div_eq_of_lt (show 1 < n₀ by omega)]
  | succ k => simp [pow_succ, Nat.mul_div_cancel _ (show 0 < n₀ by omega)]

/-- The parent of a vertex `v` of the power tree at level `n₀^k` is the ancestor of `v` at level
`n₀^(k - 1)` if `k ≥ 1`, and the root if `k = 0`. -/
def powerParent (hn : 2 ≤ n₀) (v : T.PowerVertex n₀) : T.PowerVertex n₀ :=
  ⟨T.anc v (T.level (v : V) / n₀), by
    by_cases hv : (v : V) = T.root
    · left
      rw [hv]
      simp
    · obtain ⟨k, hk⟩ := v.exists_level hv
      rw [hk, powerLevel_div hn]
      split_ifs with h0
      · left
        exact T.anc_zero _
      · right
        exact ⟨k - 1, T.level_anc (by
          rw [hk]
          exact Nat.pow_le_pow_right (by omega) (by omega))⟩⟩

theorem coe_powerParent (hn : 2 ≤ n₀) (v : T.PowerVertex n₀) :
    (powerParent hn v : V) = T.anc v (T.level (v : V) / n₀) := rfl

theorem powerParent_of_level_one (hn : 2 ≤ n₀) {v : T.PowerVertex n₀}
    (h : T.level (v : V) = 1) : (powerParent hn v : V) = T.root := by
  rw [coe_powerParent, h, Nat.div_eq_of_lt (by omega), T.anc_zero]

theorem powerParent_of_level_succ (hn : 2 ≤ n₀) {v : T.PowerVertex n₀} {k : ℕ}
    (h : T.level (v : V) = n₀ ^ (k + 1)) : (powerParent hn v : V) = T.anc v (n₀ ^ k) := by
  rw [coe_powerParent, h, powerLevel_div hn, if_neg (by omega), Nat.add_sub_cancel]

theorem finite_powerChildren (hn : 2 ≤ n₀) (v : T.PowerVertex n₀) :
    {w : T.PowerVertex n₀ | w ≠ ⟨T.root, Or.inl rfl⟩ ∧ powerParent hn w = v}.Finite := by
  refine ((T.finite_level_le (n₀ * T.level (v : V) + 1)).preimage
    Subtype.val_injective.injOn).subset ?_
  rintro w ⟨hw, hwv⟩
  have hw' : (w : V) ≠ T.root := fun h ↦ hw (Subtype.ext h)
  obtain ⟨k, hk⟩ := PowerVertex.exists_level w hw'
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  cases k with
  | zero =>
    rw [hk, pow_zero]
    omega
  | succ k =>
    have h1 := powerParent_of_level_succ hn hk
    rw [hwv] at h1
    have h2 : T.level (v : V) = n₀ ^ k := by
      rw [h1]
      exact T.level_anc (by rw [hk]; exact Nat.pow_le_pow_right (by omega) (by omega))
    rw [hk, h2, pow_succ, mul_comm]
    omega

variable (T n₀) in
open scoped Classical in
/-- The tree `𝒯^{n₀}`. A vertex at level `n₀^k` of `𝒯` is at distance `k + 1` from the root. -/
noncomputable def power (hn : 2 ≤ n₀) : RootedTree (T.PowerVertex n₀) where
  root := ⟨T.root, Or.inl rfl⟩
  parent := powerParent hn
  level v := if (v : V) = T.root then 0 else Nat.log n₀ (T.level (v : V)) + 1
  children v := (finite_powerChildren hn v).toFinset
  parent_root := by
    refine Subtype.ext ?_
    rw [coe_powerParent]
    simp
  level_root := if_pos rfl
  level_parent_add_one := fun {v} hv ↦ by
    have hv' : (v : V) ≠ T.root := fun h ↦ hv (Subtype.ext h)
    obtain ⟨k, hk⟩ := v.exists_level hv'
    rw [if_neg hv', hk, Nat.log_pow (by omega)]
    cases k with
    | zero => rw [if_pos (powerParent_of_level_one hn (by rw [hk, pow_zero]))]
    | succ k =>
      have h1 := powerParent_of_level_succ hn hk
      have h2 : n₀ ^ k ≤ T.level (v : V) := by
        rw [hk]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 0 < n₀ ^ k := pow_pos (by omega) k
      rw [h1, if_neg (T.anc_ne_root h3 h2), T.level_anc h2, Nat.log_pow (by omega)]
  mem_children := fun {v w} ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- A ray of the tree defines a ray of the power tree. -/
noncomputable def Ray.toPower (hn : 2 ≤ n₀) (ξ : T.Ray) : (T.power n₀ hn).Ray where
  toFun n := Nat.casesOn n (T.power n₀ hn).root fun k ↦ ⟨ξ (n₀ ^ k), Or.inr ⟨k, by simp⟩⟩
  zero' := rfl
  succ_mem' n := by
    rw [(T.power n₀ hn).mem_children]
    have hpos : ∀ k, 0 < n₀ ^ k := fun k ↦ pow_pos (by omega) k
    refine ⟨fun h ↦ ξ.ne_root (hpos n) (congrArg Subtype.val h), Subtype.ext ?_⟩
    cases n with
    | zero => exact powerParent_of_level_one hn (by simp)
    | succ k =>
      refine (powerParent_of_level_succ hn (k := k) (by simp)).trans ?_
      exact ξ.anc_apply (Nat.pow_le_pow_right (by omega) (by omega))

open scoped Classical in
/-- For `e ∈ E` with `|e| ≥ 1`, the vertex of the power tree on the path to `e` with the largest
level. -/
noncomputable def powerProj (_hn : 2 ≤ n₀) (e : V) : T.PowerVertex n₀ :=
  if h : e = T.root then ⟨T.root, Or.inl rfl⟩ else ⟨T.anc e (n₀ ^ Nat.log n₀ (T.level e)),
    Or.inr ⟨Nat.log n₀ (T.level e), T.level_anc (Nat.pow_log_le_self n₀
      (Nat.pos_iff_ne_zero.1 (T.level_pos_iff.2 h)))⟩⟩

theorem coe_powerProj (hn : 2 ≤ n₀) {e : V} (h : e ≠ T.root) :
    ((powerProj hn e : T.PowerVertex n₀) : V) = T.anc e (n₀ ^ Nat.log n₀ (T.level e)) := by
  rw [powerProj, dif_neg h]

variable {hn : 2 ≤ n₀}

theorem coe_power_root : ((T.power n₀ hn).root : V) = T.root := rfl

theorem power_ne_root_iff {v : T.PowerVertex n₀} :
    v ≠ (T.power n₀ hn).root ↔ (v : V) ≠ T.root :=
  not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

theorem power_level {v : T.PowerVertex n₀} (hv : (v : V) ≠ T.root) :
    (T.power n₀ hn).level v = Nat.log n₀ (T.level (v : V)) + 1 := by
  classical
  exact if_neg hv

theorem level_of_power_level {v : T.PowerVertex n₀} {k : ℕ}
    (h : (T.power n₀ hn).level v = k + 1) : T.level (v : V) = n₀ ^ k := by
  have hv : (v : V) ≠ T.root := by
    intro h0
    have h1 : v = (T.power n₀ hn).root := Subtype.ext h0
    rw [h1, (T.power n₀ hn).level_root] at h
    omega
  obtain ⟨j, hj⟩ := v.exists_level hv
  rw [power_level hv, hj, Nat.log_pow (by omega)] at h
  rw [hj, show j = k by omega]

theorem power_level_eq {v : T.PowerVertex n₀} {k : ℕ} (h : T.level (v : V) = n₀ ^ k) :
    (T.power n₀ hn).level v = k + 1 := by
  have hv : (v : V) ≠ T.root := by
    rw [← T.level_pos_iff, h]
    exact pow_pos (by omega) k
  rw [power_level hv, h, Nat.log_pow (by omega)]

theorem power_parent_isAnc (v : T.PowerVertex n₀) :
    T.IsAnc ((T.power n₀ hn).parent v : V) v := T.anc_isAnc _ _

/-- Ancestors in the power tree are ancestors in the tree. -/
theorem IsAnc.of_power {u v : T.PowerVertex n₀} (h : (T.power n₀ hn).IsAnc u v) :
    T.IsAnc (u : V) v := by
  have key : ∀ k, T.IsAnc (((T.power n₀ hn).parent^[k] v : T.PowerVertex n₀) : V) v := by
    intro k
    induction k with
    | zero => exact T.isAnc_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (power_parent_isAnc _).trans ih
  rw [← h.2]
  exact key _

/-- For vertices of the power tree the two notions of an ancestor agree. -/
theorem IsAnc.power {u v : T.PowerVertex n₀} (h : T.IsAnc (u : V) v) : (T.power n₀ hn).IsAnc u v := by
  by_cases hu : (u : V) = T.root
  · have h1 : u = (T.power n₀ hn).root := Subtype.ext hu
    rw [h1]
    exact (T.power n₀ hn).root_isAnc v
  · obtain ⟨j, hj⟩ := u.exists_level hu
    have hv : (v : V) ≠ T.root := fun h0 ↦ hu (by
      rw [h0] at h
      exact T.isAnc_root_iff.1 h)
    obtain ⟨m, hm⟩ := v.exists_level hv
    have hjm : j ≤ m := by
      have h1 := h.level_le
      rw [hj, hm] at h1
      exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
    -- the ancestor of `v` in the power tree at the level of `u`
    have h1 : (T.power n₀ hn).level ((T.power n₀ hn).anc v (j + 1)) = j + 1 :=
      (T.power n₀ hn).level_anc (by rw [power_level_eq hm]; omega)
    have h2 := IsAnc.of_power ((T.power n₀ hn).anc_isAnc v (j + 1))
    have h3 : (T.power n₀ hn).anc v (j + 1) = u := by
      refine Subtype.ext ?_
      rw [← h2.anc_eq, level_of_power_level h1, ← hj, h.anc_eq]
    rw [← h3]
    exact (T.power n₀ hn).anc_isAnc v (j + 1)

/-! ### Rays -/

theorem Ray.toPower_succ (ξ : T.Ray) (k : ℕ) : ((ξ.toPower hn (k + 1) : T.PowerVertex n₀) : V) =
    ξ (n₀ ^ k) := rfl

theorem Ray.level_power_apply (ξ : (T.power n₀ hn).Ray) (k : ℕ) :
    T.level (ξ (k + 1) : V) = n₀ ^ k := level_of_power_level (hn := hn) (by simp)

theorem Ray.isAnc_power_apply (ξ : (T.power n₀ hn).Ray) {j k : ℕ} (h : j ≤ k) :
    T.IsAnc (ξ j : V) (ξ k) := IsAnc.of_power (ξ.isAnc h)

/-- A ray of the power tree defines a ray of the tree. -/
noncomputable def Ray.ofPower (ξ : (T.power n₀ hn).Ray) : T.Ray where
  toFun n := T.anc (ξ (n + 1)) n
  zero' := T.anc_zero _
  succ_mem' n := by
    have h1 : n < n₀ ^ n := Nat.lt_pow_self (by omega)
    have h2 : n + 1 < n₀ ^ (n + 1) := Nat.lt_pow_self (by omega)
    have h3 : T.anc (ξ (n + 1)) n = T.anc (ξ (n + 1 + 1)) n :=
      ((ξ.isAnc_power_apply (Nat.le_succ (n + 1))).anc_eq_anc
        (by rw [ξ.level_power_apply]; exact h1.le)).symm
    rw [h3, T.mem_children]
    refine ⟨T.anc_ne_root (by omega) (by rw [ξ.level_power_apply]; exact h2.le), ?_⟩
    exact T.parent_anc (by rw [ξ.level_power_apply]; omega)

theorem Ray.ofPower_apply_pow (ξ : (T.power n₀ hn).Ray) (k : ℕ) : ξ.ofPower (n₀ ^ k) = ξ (k + 1) := by
  have h1 : k ≤ n₀ ^ k := (Nat.lt_pow_self (by omega)).le
  have h2 := ξ.isAnc_power_apply (show k + 1 ≤ n₀ ^ k + 1 by omega)
  have h3 := h2.2
  rw [ξ.level_power_apply] at h3
  exact h3

/-! ### Cutsets -/

/-- The vertices of the power tree in the set `S`. -/
def powerSet (n₀ : ℕ) (S : Set V) : Set (T.PowerVertex n₀) := {v | (v : V) ∈ S}

theorem IsSubtree.powerSet {S : Set V} (hS : T.IsSubtree S) :
    (T.power n₀ hn).IsSubtree (powerSet n₀ S) :=
  ⟨hS.root_mem, fun v hv ↦ hS.mem_of_isAnc (power_parent_isAnc (hn := hn) v) hv⟩

theorem level_powerProj {e : V} (h : e ≠ T.root) :
    (T.power n₀ hn).level (powerProj hn e) = Nat.log n₀ (T.level e) + 1 := by
  refine power_level_eq ?_
  rw [coe_powerProj hn h]
  exact T.level_anc (Nat.pow_log_le_self n₀ (Nat.pos_iff_ne_zero.1 (T.level_pos_iff.2 h)))

/-- The first part of the proof of Lemma 4.5, for a subtree `S`: a cutset `π` of the tree defines the
cutset `π̃` of the power tree which consists of the projections of the edges in `π`. -/
theorem minCut_power_le {S : Set V} (hS : T.IsSubtree S) {lam : ℝ} (hlam : 0 ≤ lam) :
    (T.power n₀ hn).minCut
      ((powerSet n₀ S).indicator ((T.power n₀ hn).expWeight ((n₀ : ℝ) ^ lam))) ≤
      T.minCut (S.indicator (T.powWeight lam)) := by
  classical
  refine le_iInf₂ fun π hπ ↦ ?_
  have hn0 : (0 : ℝ) < n₀ := by
    have : 0 < n₀ := by omega
    exact_mod_cast this
  -- the projections of the edges in `π ∩ S` and the edges that leave `S`
  set π' : Set (T.PowerVertex n₀) := powerProj hn '' (π ∩ S) ∪ (powerSet n₀ S)ᶜ with hπ'
  have hsep : (T.power n₀ hn).Separates π' := by
    intro ξ
    by_cases hξ : ∀ n, (ξ n : V) ∈ S
    · obtain ⟨n, hn'⟩ := hπ.separates ξ.ofPower
      set e := ξ.ofPower (n + 1) with he
      have he0 : e ≠ T.root := ξ.ofPower.succ_ne_root n
      have hle : T.level e = n + 1 := by simp [he]
      have heS : e ∈ S := hS.mem_of_isAnc (T.anc_isAnc _ _) (hξ (n + 1 + 1))
      refine ⟨Nat.log n₀ (n + 1), Or.inl ⟨e, ⟨hn', heS⟩, Subtype.ext ?_⟩⟩
      rw [coe_powerProj hn he0, hle, ← ξ.ofPower_apply_pow]
      exact ξ.ofPower.anc_apply (Nat.pow_log_le_self n₀ (by omega))
    · push Not at hξ
      obtain ⟨n, hn'⟩ := hξ
      cases n with
      | zero => exact absurd (by rw [ξ.apply_zero]; exact hS.root_mem) hn'
      | succ n => exact ⟨n, Or.inr hn'⟩
  refine (minCut_le_of_separates hsep _).trans ?_
  set w := (T.power n₀ hn).expWeight ((n₀ : ℝ) ^ lam) with hw
  -- the comparison `(n₀^λ)^(-|ẽ|) ≤ |e|^(-λ)`
  have hle : ∀ e, e ≠ T.root → w (powerProj hn e) ≤ T.powWeight lam e := by
    intro e he
    have hlev := T.level_pos_iff.2 he
    rw [hw, expWeight, powWeight, level_powerProj he]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (T.level e : ℝ) ≤ (n₀ : ℝ) ^ (Nat.log n₀ (T.level e) + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by omega) (T.level e)).le
    have h2 : (0 : ℝ) < T.level e := by exact_mod_cast hlev
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, mul_comm lam, Real.rpow_mul hn0.le,
      Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)
  calc ∑' e : π', (powerSet n₀ S).indicator w e
      ≤ ∑' e : (powerProj hn '' (π ∩ S) : Set (T.PowerVertex n₀)),
          (powerSet n₀ S).indicator w e +
        ∑' e : ((powerSet n₀ S)ᶜ : Set (T.PowerVertex n₀)), (powerSet n₀ S).indicator w e :=
        ENNReal.tsum_union_le _ _ _
    _ = ∑' e : (powerProj hn '' (π ∩ S) : Set (T.PowerVertex n₀)),
          (powerSet n₀ S).indicator w e := by
        have h0 : ∑' e : ((powerSet n₀ S)ᶜ : Set (T.PowerVertex n₀)),
            (powerSet n₀ S).indicator w e = 0 :=
          ENNReal.tsum_eq_zero.2 fun e ↦ Set.indicator_of_notMem e.2 _
        rw [h0, add_zero]
    _ ≤ ∑' e : (powerProj hn '' (π ∩ S) : Set (T.PowerVertex n₀)), w e :=
        ENNReal.tsum_le_tsum fun e ↦ Set.indicator_le_self _ _ _
    _ ≤ ∑' e : (π ∩ S : Set V), w (powerProj hn e) := by
        have hfin : (π ∩ S).Finite := hπ.finite.subset Set.inter_subset_left
        obtain ⟨F, hF⟩ := hfin.exists_finset_coe
        rw [← hF, Finset.tsum_subtype' F fun e ↦ w (powerProj hn e), ← Finset.coe_image,
          Finset.tsum_subtype' (F.image (powerProj hn)) w]
        exact Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le
    _ ≤ ∑' e : (π ∩ S : Set V), T.powWeight lam e :=
        ENNReal.tsum_le_tsum fun e ↦ hle e (hπ.ne_root e.2.1)
    _ = ∑' e : π, S.indicator (T.powWeight lam) e := by
        rw [tsum_subtype (π ∩ S) (T.powWeight lam), tsum_subtype π (S.indicator (T.powWeight lam)),
          Set.indicator_indicator]

/-- The second part of the proof of Lemma 4.5, for a subtree `S`: a cutset of the power tree is also
a cutset of the tree. -/
theorem minCut_le_power (S : Set V) (lam : ℝ) :
    T.minCut (S.indicator (T.powWeight lam)) ≤ ENNReal.ofReal ((n₀ : ℝ) ^ lam) *
      (T.power n₀ hn).minCut
        ((powerSet n₀ S).indicator ((T.power n₀ hn).expWeight ((n₀ : ℝ) ^ lam))) := by
  classical
  rw [← minCut_const_mul _ ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun π hπ ↦ ?_
  have hn0 : (0 : ℝ) < n₀ := by
    have : 0 < n₀ := by omega
    exact_mod_cast this
  have hsep : T.Separates (Subtype.val '' π) := by
    intro ξ
    obtain ⟨k, hk⟩ := hπ.separates (ξ.toPower hn)
    have h1 : 0 < n₀ ^ k := pow_pos (by omega) k
    refine ⟨n₀ ^ k - 1, ?_⟩
    rw [Nat.sub_add_cancel h1]
    exact ⟨_, hk, ξ.toPower_succ k⟩
  refine (minCut_le_of_separates hsep _).trans ?_
  rw [tsum_image (fun e ↦ S.indicator (T.powWeight lam) e) Subtype.val_injective.injOn]
  refine ENNReal.tsum_le_tsum fun e ↦ ?_
  have he : ((e : T.PowerVertex n₀) : V) ≠ T.root := power_ne_root_iff.1 (hπ.ne_root e.2)
  beta_reduce
  by_cases heS : ((e : T.PowerVertex n₀) : V) ∈ S
  · rw [Set.indicator_of_mem heS, Set.indicator_of_mem (show (e : T.PowerVertex n₀) ∈ powerSet n₀ S
      from heS)]
    obtain ⟨k, hk⟩ := PowerVertex.exists_level (e : T.PowerVertex n₀) he
    rw [powWeight, expWeight, hk, power_level_eq hk, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    push_cast
    rw [← Real.rpow_natCast ((n₀ : ℝ) ^ lam), ← Real.rpow_neg (by positivity), ← Real.rpow_mul hn0.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  · rw [Set.indicator_of_notMem heS]
    exact zero_le

theorem infinite_powerVertex [Infinite V] (hn : 2 ≤ n₀) : Infinite (T.PowerVertex n₀) := by
  obtain ⟨ξ⟩ : Nonempty T.Ray := inferInstance
  refine Infinite.of_injective (fun k : ℕ ↦ ξ.toPower hn k) fun i j h ↦ ?_
  have := congrArg (T.power n₀ hn).level h
  simpa using this

theorem infinite_powerSet (hn : 2 ≤ n₀) {S : Set V} (hS : T.IsSubtree S) (hinf : S.Infinite) :
    (powerSet (T := T) n₀ S).Infinite := by
  have := hinf.to_subtype
  obtain ⟨ξ⟩ : Nonempty (T.restrict S hS).Ray := inferInstance
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ξ.ofRestrict.toPower hn k)
    (fun i j h ↦ ?_) fun k ↦ ?_
  · have := congrArg (T.power n₀ hn).level h
    simpa using this
  · cases k with
    | zero => exact hS.root_mem
    | succ k => exact (ξ (n₀ ^ k)).2

/-- **Lemma 4.5 for a subtree** `S` of `𝒯`: we have `br(S^{n₀}) = n₀^{br_r(S)}`, where the tree `S^{n₀}` is the subtree
of `𝒯^{n₀}` with the vertices in `S`. The right-hand side is written as `exp(br_r(S) log n₀)`, with values in
`[0, ∞]`. -/
theorem br_power_restrict (hn : 2 ≤ n₀) {S : Set V} (hS : T.IsSubtree S) (hinf : S.Infinite) :
    ((T.power n₀ hn).restrict (powerSet n₀ S) hS.powerSet).br =
      EReal.exp (((T.restrict S hS).brr : EReal) * (Real.log n₀ : EReal)) := by
  have := (infinite_powerSet hn hS hinf).to_subtype
  have hn0 : (0 : ℝ) < n₀ := by
    have : 0 < n₀ := by omega
    exact_mod_cast this
  have hn1 : (1 : ℝ) < n₀ := by exact_mod_cast (by omega : 1 < n₀)
  set T₁ := T.restrict S hS with hT₁
  set T₂ := (T.power n₀ hn).restrict (powerSet n₀ S) hS.powerSet with hT₂
  -- the cutsets of the subtrees
  have hcut₁ : ∀ lam, T₁.minCut (T₁.powWeight lam) = T.minCut (S.indicator (T.powWeight lam)) := fun lam ↦
    minCut_restrict hS (T.powWeight lam)
  have hcut₂ : ∀ γ, T₂.minCut (T₂.expWeight γ) =
      (T.power n₀ hn).minCut ((powerSet n₀ S).indicator ((T.power n₀ hn).expWeight γ)) := fun γ ↦
    minCut_restrict hS.powerSet ((T.power n₀ hn).expWeight γ)
  set L := Real.log n₀ with hL
  have hL0 : 0 < L := Real.log_pos hn1
  have hbrr0 : (0 : EReal) ≤ (T₁.brr : EReal) := EReal.coe_ennreal_nonneg _
  have hexp : ∀ r : ℝ, (n₀ : ℝ) ^ (r / L) = Real.exp r := fun r ↦ by
    rw [Real.rpow_def_of_pos hn0, ← hL, mul_div_cancel₀ _ hL0.ne']
  refine le_antisymm (iSup_le fun γ ↦ iSup_le fun hγ1 ↦ iSup_le fun hpos ↦ ?_) ?_
  · -- `br(S^{n₀}) ≤ n₀^{br_r(S)}`
    have hγ0 : 0 < γ := by linarith
    set lam := Real.log γ / L with hlam
    have hγ : (n₀ : ℝ) ^ lam = γ := by rw [hlam, hexp, Real.exp_log hγ0]
    rcases hγ1.eq_or_lt with h1 | hlt
    · rw [← h1, ENNReal.ofReal_one, EReal.one_le_exp_iff]
      exact mul_nonneg hbrr0 (by exact_mod_cast hL0.le)
    · have hlam0 : 0 < lam := div_pos (Real.log_pos hlt) hL0
      have h1 := minCut_power_le (hn := hn) hS hlam0.le
      rw [hγ, ← hcut₁, ← hcut₂] at h1
      have h2 := le_brr hlam0 (hpos.trans_le h1)
      have h3 : ENNReal.ofReal γ = EReal.exp ((lam : EReal) * (L : EReal)) := by
        rw [← EReal.coe_mul, EReal.exp_coe, hlam, div_mul_cancel₀ _ hL0.ne', Real.exp_log hγ0]
      rw [h3, EReal.exp_le_exp_iff]
      refine mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast hL0.le)
      rwa [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
        max_eq_left hlam0.le] at h2
  · -- `n₀^{br_r(S)} ≤ br(S^{n₀})`
    by_contra! hlt
    have h1 : ENNReal.log T₂.br < (T₁.brr : EReal) * (L : EReal) := by
      rw [← EReal.exp_lt_exp_iff, ENNReal.exp_log]
      exact hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 h1
    have hr0 : 0 < r := by
      have h2 : (0 : EReal) ≤ ENNReal.log T₂.br := ENNReal.zero_le_log_iff.2 one_le_br
      have h3 := h2.trans_lt hr1
      exact_mod_cast h3
    have h2 : ENNReal.ofReal (r / L) < T₁.brr := by
      generalize T₁.brr = x at hr2
      induction x with
      | top => exact ENNReal.ofReal_lt_top
      | coe x =>
        rw [EReal.coe_nnreal_eq_coe_real] at hr2
        have h3 : r < x * L := by exact_mod_cast hr2
        rw [ENNReal.ofReal_lt_coe_iff (by positivity)]
        exact (div_lt_iff₀ hL0).2 h3
    have h3 := minCut_powWeight_pos h2
    have h4 := minCut_le_power (T := T) (hn := hn) S (r / L)
    rw [hexp, ← hcut₁, ← hcut₂] at h4
    have h5 : 0 < T₂.minCut (T₂.expWeight (Real.exp r)) := by
      refine pos_iff_ne_zero.2 fun h0 ↦ ?_
      rw [h0, mul_zero] at h4
      exact absurd h3 (not_lt.2 h4)
    have h6 := le_br (Real.one_le_exp hr0.le) h5
    have h7 := ENNReal.log_monotone h6
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos r), Real.log_exp] at h7
    exact absurd hr1 (not_lt.2 h7)

/-- **Lemma 4.5.** We have `br(𝒯^{n₀}) = n₀^{br_r(𝒯)}`. The right-hand side is written as
`exp(br_r(𝒯) log n₀)`, with values in `[0, ∞]`. -/
theorem br_power [Infinite V] (hn : 2 ≤ n₀) :
    (T.power n₀ hn).br = EReal.exp ((T.brr : EReal) * (Real.log n₀ : EReal)) := by
  have h := br_power_restrict (T := T) hn isSubtree_univ Set.infinite_univ
  rw [brr_restrict_univ] at h
  exact (br_restrict_univ (T := T.power n₀ hn)).symm.trans h

/-- Lemma 4.5 in the case `br_r(𝒯) < ∞`. -/
theorem br_power_of_ne_top [Infinite V] (hn : 2 ≤ n₀) (h : T.brr ≠ ∞) :
    (T.power n₀ hn).br = ENNReal.ofReal ((n₀ : ℝ) ^ T.brr.toReal) := by
  have hn0 : (0 : ℝ) < n₀ := by
    have : 0 < n₀ := by omega
    exact_mod_cast this
  rw [br_power hn, ← EReal.coe_ennreal_toReal h, ← EReal.coe_mul, EReal.exp_coe,
    Real.rpow_def_of_pos hn0, mul_comm]

end RWRETrees.RootedTree
