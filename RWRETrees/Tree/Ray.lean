module

public import RWRETrees.Tree.Basic

/-! # Rays and cutsets

* `RootedTree.Ray`: the infinite self-avoiding paths from the root; they form the boundary `∂𝒯`.
* `RootedTree.exists_ray`: König's lemma. A vertex with infinitely many descendants lies on a ray.
* `RootedTree.Separates`, `RootedTree.IsCutset`: a cutset is a minimal set of edges that separates
  the root from infinity.
* `RootedTree.IsCutset.finite`: cutsets are finite, and `RootedTree.countable_setOf_isCutset`: the
  set `Π` of all cutsets is countable.
* `RootedTree.minCut w`: the infimum over all cutsets `π` of `∑_{e ∈ π} w(e)`. -/

@[expose] public section

open Finset
open scoped ENNReal

namespace RWRETrees

namespace RootedTree

variable {V : Type*} (T : RootedTree V)

/-! ### Rays -/

/-- A ray: an infinite self-avoiding path from the root. -/
structure Ray where
  /-- The vertices of the path. -/
  toFun : ℕ → V
  zero' : toFun 0 = T.root
  succ_mem' : ∀ n, toFun (n + 1) ∈ T.children (toFun n)

variable {T}

namespace Ray

instance : FunLike T.Ray ℕ V where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    congr

variable (ξ : T.Ray)

@[simp]
theorem apply_zero : ξ 0 = T.root := ξ.zero'

theorem succ_mem (n : ℕ) : ξ (n + 1) ∈ T.children (ξ n) := ξ.succ_mem' n

@[ext]
theorem ext {ξ η : T.Ray} (h : ∀ n, ξ n = η n) : ξ = η := DFunLike.ext _ _ h

theorem succ_ne_root (n : ℕ) : ξ (n + 1) ≠ T.root := ne_root_of_mem_children (ξ.succ_mem n)

theorem parent_succ (n : ℕ) : T.parent (ξ (n + 1)) = ξ n := parent_of_mem_children (ξ.succ_mem n)

@[simp]
theorem level_apply (n : ℕ) : T.level (ξ n) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [level_of_mem_children (ξ.succ_mem n), ih]

theorem ne_root {n : ℕ} (hn : 0 < n) : ξ n ≠ T.root := by
  rw [← T.level_pos_iff, ξ.level_apply]
  exact hn

theorem isAnc {k n : ℕ} (h : k ≤ n) : T.IsAnc (ξ k) (ξ n) := by
  induction n, h using Nat.le_induction with
  | base => exact T.isAnc_refl _
  | succ n _ ih => exact ih.trans (isAnc_of_mem_children (ξ.succ_mem n))

theorem anc_apply {k n : ℕ} (h : k ≤ n) : T.anc (ξ n) k = ξ k := by
  have := (ξ.isAnc h).2
  rwa [ξ.level_apply] at this

theorem mem_path_iff {n : ℕ} {u : V} : u ∈ T.path (ξ n) ↔ ∃ k ∈ Icc 1 n, ξ k = u := by
  rw [T.mem_path]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : T.level u ≤ n := by simpa using h2.1
    refine ⟨T.level u, mem_Icc.2 ⟨T.level_pos_iff.2 h1, h3⟩, ?_⟩
    rw [← ξ.anc_apply h3, h2.2]
  · rintro ⟨k, hk, rfl⟩
    rw [mem_Icc] at hk
    exact ⟨ξ.ne_root hk.1, ξ.isAnc hk.2⟩

/-- The rays through `v` pass through all ancestors of `v`. -/
theorem apply_level_of_isAnc {u v : V} (h : T.IsAnc u v) (hv : ξ (T.level v) = v) :
    ξ (T.level u) = u := by
  rw [← ξ.anc_apply h.1, hv, h.2]

theorem isAnc_apply_iff {n : ℕ} {u : V} (h : T.level u ≤ n) :
    T.IsAnc u (ξ n) ↔ ξ (T.level u) = u := by
  constructor
  · intro h1
    rw [← ξ.anc_apply h, h1.2]
  · intro h1
    have := ξ.isAnc h
    rwa [h1] at this

end Ray

/-! ### König's lemma -/

variable (T)

theorem descendants_eq (S : Set V) (v : V) : {w | w ∈ S ∧ T.IsAnc v w} ⊆
    {v} ∪ ⋃ w ∈ T.children v, {x | x ∈ S ∧ T.IsAnc w x} := by
  rintro x ⟨hxS, hx⟩
  by_cases h : v = x
  · exact Or.inl h.symm
  · obtain ⟨w, hw, hwx⟩ := hx.exists_mem_children h
    exact Or.inr (Set.mem_biUnion hw ⟨hxS, hwx⟩)

theorem exists_child_infinite {S : Set V} {v : V} (h : {w | w ∈ S ∧ T.IsAnc v w}.Infinite) :
    ∃ w ∈ T.children v, {x | x ∈ S ∧ T.IsAnc w x}.Infinite := by
  by_contra hc
  push Not at hc
  refine h (((Set.finite_singleton v).union ?_).subset (T.descendants_eq S v))
  exact (T.children v).finite_toSet.biUnion fun w hw ↦ hc w hw

/-- **König's lemma.** If the set `S` is closed under taking parents and `v` has infinitely many
descendants in `S`, then there is a ray through `v` whose vertices belong to `S`. -/
theorem exists_ray {S : Set V} (hS : ∀ w ∈ S, T.parent w ∈ S) {v : V}
    (h : {w | w ∈ S ∧ T.IsAnc v w}.Infinite) :
    ∃ ξ : T.Ray, ξ (T.level v) = v ∧ ∀ n, ξ n ∈ S := by
  classical
  choose! c hc1 hc2 using fun v ↦ T.exists_child_infinite (S := S) (v := v)
  let g : ℕ → V := fun n ↦ c^[n] v
  have hg : ∀ n, g (n + 1) = c (g n) := fun n ↦ Function.iterate_succ_apply' c n v
  have hinf : ∀ n, {w | w ∈ S ∧ T.IsAnc (g n) w}.Infinite := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => rw [hg]; exact hc2 _ ih
  have hmem : ∀ n, g (n + 1) ∈ T.children (g n) := fun n ↦ by rw [hg]; exact hc1 _ (hinf n)
  have hlevel : ∀ n, T.level (g n) = T.level v + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [level_of_mem_children (hmem n), ih]; rfl
  have hanc : ∀ m n, m ≤ n → T.IsAnc (g m) (g n) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact T.isAnc_refl _
    | succ n _ ih => exact ih.trans (isAnc_of_mem_children (hmem n))
  have hSanc : ∀ w ∈ S, ∀ u, T.IsAnc u w → u ∈ S := by
    intro w hw u hu
    rw [← hu.2, anc]
    generalize T.level w - T.level u = k
    induction k with
    | zero => exact hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hgS : ∀ n, g n ∈ S := by
    intro n
    obtain ⟨w, hw1, hw2⟩ := (hinf n).nonempty
    exact hSanc w hw1 _ hw2
  refine ⟨⟨fun n ↦ T.anc (g n) n, by simp, fun n ↦ ?_⟩, ?_, fun n ↦ ?_⟩
  · have h1 : n + 1 ≤ T.level (g (n + 1)) := by rw [hlevel]; omega
    refine T.mem_children.2 ⟨T.anc_ne_root (by omega) h1, ?_⟩
    rw [T.parent_anc (by omega)]
    exact (hanc n (n + 1) (by omega)).anc_eq_anc (by rw [hlevel]; omega)
  · change T.anc (g (T.level v)) (T.level v) = v
    exact (hanc 0 (T.level v) (by omega)).2
  · exact hSanc _ (hgS n) _ (T.anc_isAnc _ _)

/-- An infinite locally finite tree contains a ray. -/
instance [Infinite V] : Nonempty T.Ray := by
  have h : {w | w ∈ Set.univ ∧ T.IsAnc T.root w}.Infinite := by
    have : {w | w ∈ Set.univ ∧ T.IsAnc T.root w} = Set.univ := by
      ext w
      simp [T.root_isAnc w]
    rw [this]
    exact Set.infinite_univ
  obtain ⟨ξ, -⟩ := T.exists_ray (fun _ _ ↦ Set.mem_univ _) h
  exact ⟨ξ⟩

/-- A vertex has infinitely many descendants if and only if it lies on a ray. -/
theorem infinite_descendants_iff {v : V} :
    {w | T.IsAnc v w}.Infinite ↔ ∃ ξ : T.Ray, ξ (T.level v) = v := by
  constructor
  · intro h
    have h1 : {w | w ∈ Set.univ ∧ T.IsAnc v w}.Infinite := by simpa using h
    obtain ⟨ξ, hξ, -⟩ := T.exists_ray (fun _ _ ↦ Set.mem_univ _) h1
    exact ⟨ξ, hξ⟩
  · rintro ⟨ξ, hξ⟩
    refine Set.infinite_of_injective_forall_mem (f := fun n ↦ ξ (T.level v + n)) ?_ fun n ↦ ?_
    · intro m n hmn
      have := congrArg T.level hmn
      simpa using this
    · have := ξ.isAnc (Nat.le_add_right (T.level v) n)
      rwa [hξ] at this

/-! ### Cutsets -/

/-- The set `π` of edges separates the root from infinity: every ray uses an edge of `π`. -/
def Separates (π : Set V) : Prop := ∀ ξ : T.Ray, ∃ n, ξ (n + 1) ∈ π

/-- A cutset is a minimal set of edges that separates the root from infinity. -/
def IsCutset (π : Set V) : Prop := Minimal T.Separates π

variable {T}

theorem Separates.mono {π π' : Set V} (h : T.Separates π) (hsub : π ⊆ π') : T.Separates π' :=
  fun ξ ↦ (h ξ).imp fun _ hn ↦ hsub hn

theorem IsCutset.separates {π : Set V} (h : T.IsCutset π) : T.Separates π := h.prop

/-- If `π` separates the root from infinity, then every path from the root to a sufficiently
distant vertex uses an edge of `π`. -/
theorem Separates.exists_level {π : Set V} (h : T.Separates π) :
    ∃ N, ∀ v, N ≤ T.level v → ∃ u ∈ T.path v, u ∈ π := by
  by_contra hc
  push Not at hc
  let S : Set V := {v | ∀ u ∈ T.path v, u ∉ π}
  have hS : ∀ w ∈ S, T.parent w ∈ S := fun w hw u hu ↦ hw u (T.path_parent_subset w hu)
  have hinf : {w | w ∈ S ∧ T.IsAnc T.root w}.Infinite := by
    intro hfin
    obtain ⟨N, hN⟩ := (hfin.image T.level).bddAbove
    obtain ⟨v, hv1, hv2⟩ := hc (N + 1)
    have := hN ⟨v, ⟨hv2, T.root_isAnc v⟩, rfl⟩
    omega
  obtain ⟨ξ, -, hξ⟩ := T.exists_ray hS hinf
  obtain ⟨n, hn⟩ := h ξ
  exact hξ (n + 1) _ (T.self_mem_path (ξ.succ_ne_root n)) hn

variable (T) in
/-- The edges of a separating set that lie on a ray and have no other edge of the set above them. -/
def cutsetOf (π : Set V) : Set V :=
  {e | e ∈ π ∧ e ≠ T.root ∧ (∃ ξ : T.Ray, ξ (T.level e) = e) ∧ ∀ u ∈ T.path e, u ∈ π → u = e}

theorem cutsetOf_subset (π : Set V) : T.cutsetOf π ⊆ π := fun _ h ↦ h.1

theorem Separates.isCutset_cutsetOf {π : Set V} (h : T.Separates π) :
    T.IsCutset (T.cutsetOf π) := by
  classical
  constructor
  · intro ξ
    have hex := h ξ
    refine ⟨Nat.find hex, Nat.find_spec hex, ξ.succ_ne_root _, ⟨ξ, by simp⟩, fun u hu huπ ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := ξ.mem_path_iff.1 hu
    rw [mem_Icc] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := Nat.find_min' hex huπ
    congr 1
    omega
  · intro π' hπ' hsub e he
    obtain ⟨heπ, hroot, ⟨ξ, hξ⟩, hmin⟩ := he
    obtain ⟨n, hn⟩ := hπ' ξ
    obtain ⟨hn1, -, -, hn4⟩ := hsub hn
    have hpos : 0 < T.level e := T.level_pos_iff.2 hroot
    rcases le_total (n + 1) (T.level e) with hle | hle
    · have h1 : ξ (n + 1) ∈ T.path e := by
        rw [← hξ]
        exact ξ.mem_path_iff.2 ⟨n + 1, mem_Icc.2 ⟨by omega, hle⟩, rfl⟩
      rwa [← hmin _ h1 hn1]
    · have h1 : e ∈ T.path (ξ (n + 1)) :=
        ξ.mem_path_iff.2 ⟨T.level e, mem_Icc.2 ⟨hpos, hle⟩, hξ⟩
      rwa [hn4 e h1 heπ]

/-- Every separating set contains a cutset. -/
theorem Separates.exists_isCutset_subset {π : Set V} (h : T.Separates π) :
    ∃ π' ⊆ π, T.IsCutset π' := ⟨_, cutsetOf_subset π, h.isCutset_cutsetOf⟩

theorem IsCutset.cutsetOf_eq {π : Set V} (h : T.IsCutset π) : T.cutsetOf π = π :=
  (h.eq_of_superset h.separates.isCutset_cutsetOf.separates (cutsetOf_subset π)).symm

theorem IsCutset.ne_root {π : Set V} (h : T.IsCutset π) {e : V} (he : e ∈ π) : e ≠ T.root := by
  rw [← h.cutsetOf_eq] at he
  exact he.2.1

theorem IsCutset.exists_ray {π : Set V} (h : T.IsCutset π) {e : V} (he : e ∈ π) :
    ∃ ξ : T.Ray, ξ (T.level e) = e := by
  rw [← h.cutsetOf_eq] at he
  exact he.2.2.1

theorem IsCutset.eq_of_mem_path {π : Set V} (h : T.IsCutset π) {e u : V} (he : e ∈ π)
    (hu : u ∈ T.path e) (huπ : u ∈ π) : u = e := by
  rw [← h.cutsetOf_eq] at he
  exact he.2.2.2 u hu huπ

/-- Distinct edges of a cutset are not comparable. -/
theorem IsCutset.eq_of_isAnc {π : Set V} (h : T.IsCutset π) {e f : V} (he : e ∈ π) (hf : f ∈ π)
    (hef : T.IsAnc e f) : e = f :=
  h.eq_of_mem_path hf (T.mem_path.2 ⟨h.ne_root he, hef⟩) he

/-- Every ray uses exactly one edge of a cutset. -/
theorem IsCutset.existsUnique {π : Set V} (h : T.IsCutset π) (ξ : T.Ray) :
    ∃! n, ξ (n + 1) ∈ π := by
  obtain ⟨n, hn⟩ := h.separates ξ
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  have key : ∀ j k, j ≤ k → ξ (j + 1) ∈ π → ξ (k + 1) ∈ π → j = k := by
    intro j k hjk hj hk
    have := congrArg T.level (h.eq_of_isAnc hj hk (ξ.isAnc (by omega)))
    simpa using this
  rcases le_total m n with hmn | hmn
  · exact key m n hmn hm hn
  · exact (key n m hmn hn hm).symm

/-- Conversely, a set of edges is a cutset if every ray uses exactly one of its edges and each of
its edges lies on a ray. -/
theorem isCutset_of_existsUnique {π : Set V} (h1 : ∀ ξ : T.Ray, ∃! n, ξ (n + 1) ∈ π)
    (h2 : ∀ e ∈ π, e ≠ T.root ∧ ∃ ξ : T.Ray, ξ (T.level e) = e) : T.IsCutset π := by
  refine ⟨fun ξ ↦ (h1 ξ).exists, fun π' hπ' hsub e he ↦ ?_⟩
  obtain ⟨hroot, ξ, hξ⟩ := h2 e he
  obtain ⟨n, hn⟩ := hπ' ξ
  have hpos : 0 < T.level e := T.level_pos_iff.2 hroot
  have h3 : ξ (T.level e - 1 + 1) ∈ π := by
    rwa [Nat.sub_add_cancel hpos, hξ]
  have h4 := (h1 ξ).unique (hsub hn) h3
  rw [h4, Nat.sub_add_cancel hpos, hξ] at hn
  exact hn

/-- The cutsets of a locally finite tree are finite. -/
theorem IsCutset.finite {π : Set V} (h : T.IsCutset π) : π.Finite := by
  obtain ⟨N, hN⟩ := h.separates.exists_level
  refine (T.finite_level_le N).subset fun e he ↦ ?_
  by_contra hlt
  rw [Set.mem_ofPred_eq, not_le] at hlt
  obtain ⟨ξ, hξ⟩ := h.exists_ray he
  obtain ⟨u, hu1, hu2⟩ := hN (ξ N) (by simp)
  have h1 : T.IsAnc (ξ N) e := by
    rw [← hξ]
    exact ξ.isAnc hlt.le
  have h2 := h.eq_of_mem_path he (h1.path_subset hu1) hu2
  have h3 := (T.mem_path.1 hu1).2.1
  rw [h2, ξ.level_apply] at h3
  omega

variable (T)

/-- The set `Π` of all cutsets is countable. -/
theorem countable_setOf_isCutset : {π : Set V | T.IsCutset π}.Countable := by
  have := T.countable
  exact (Set.Countable.ofPred_finite (α := V)).mono fun _ h ↦ h.finite

/-- The edges at distance `n + 1` from the root separate the root from infinity. -/
theorem separates_levelSet (n : ℕ) : T.Separates (T.levelSet (n + 1)) := fun ξ ↦ ⟨n, by simp⟩

/-- The infimum over all cutsets `π` of `∑_{e ∈ π} w(e)`. -/
noncomputable def minCut (w : V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (π : Set V) (_ : T.IsCutset π), ∑' e : π, w e

variable {T}

theorem minCut_le_of_separates {π : Set V} (h : T.Separates π) (w : V → ℝ≥0∞) :
    T.minCut w ≤ ∑' e : π, w e := by
  refine (iInf₂_le _ h.isCutset_cutsetOf).trans ?_
  exact ENNReal.tsum_mono_subtype w (cutsetOf_subset π)

theorem minCut_le {π : Set V} (h : T.IsCutset π) (w : V → ℝ≥0∞) :
    T.minCut w ≤ ∑' e : π, w e := iInf₂_le _ h

theorem minCut_mono {w w' : V → ℝ≥0∞} (h : ∀ e, e ≠ T.root → w e ≤ w' e) :
    T.minCut w ≤ T.minCut w' :=
  le_iInf₂ fun _ hπ ↦ (minCut_le hπ w).trans
    (ENNReal.tsum_le_tsum fun e ↦ h e (hπ.ne_root e.2))

theorem minCut_lt_iff {w : V → ℝ≥0∞} {a : ℝ≥0∞} :
    T.minCut w < a ↔ ∃ π, T.IsCutset π ∧ ∑' e : π, w e < a := by
  simp [minCut, iInf_lt_iff]

theorem minCut_le_levelSet (n : ℕ) (w : V → ℝ≥0∞) :
    T.minCut w ≤ ∑ e ∈ T.levelSet (n + 1), w e := by
  refine (minCut_le_of_separates (T.separates_levelSet n) w).trans_eq ?_
  exact Finset.tsum_subtype (T.levelSet (n + 1)) w

theorem minCut_const_mul (c : ℝ≥0∞) (hc : c ≠ ∞) (w : V → ℝ≥0∞) :
    T.minCut (fun e ↦ c * w e) = c * T.minCut w := by
  rcases eq_or_ne c 0 with rfl | h0
  · simp only [zero_mul]
    exact le_antisymm ((T.minCut_le_levelSet 0 _).trans (by simp)) zero_le
  · simp only [minCut, ENNReal.tsum_mul_left, ENNReal.mul_iInf_of_ne h0 hc]

end RootedTree

end RWRETrees
