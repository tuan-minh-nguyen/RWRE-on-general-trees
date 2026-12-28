module

public import RWRETrees.Percolation.SecondMoment

/-! # Percolation with independent openings at distinct parents

* `Percolation.HasIndependentOpenings`: the second assumption in Proposition 3.2. For each sequence
  of edges with distinct upper endpoints, the events that these edges are open are independent.
* `Percolation.isQuasiIndependent`: such a percolation is quasi-independent, if the edges far from
  the root are open with probability at least `p - ε`.
* `Percolation.ae_finite_cluster`: Proposition 3.2(a).
* `Percolation.measure_exists_subtree_pos`: Proposition 3.2(b).
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees.Percolation

variable {V : Type*} {T : RootedTree V} {Ω : Type*} [MeasurableSpace Ω]

/-- For each sequence `(u_n)` of vertices in `V ∖ {ρ}` with `u_i⁻¹ ≠ u_j⁻¹` for `i ≠ j`, the events
that the edges `{u_n⁻¹, u_n}` are open are mutually independent. -/
def HasIndependentOpenings (T : RootedTree V) (Q : Measure Ω) (O : Ω → Set V) : Prop :=
  ∀ u : ℕ → V, (∀ n, u n ≠ T.root) → (∀ i j, i ≠ j → T.parent (u i) ≠ T.parent (u j)) →
    ProbabilityTheory.iIndepSet (fun n ↦ {ω | u n ∈ O ω}) Q

/-- The probability that the edge `e` is open. -/
noncomputable def openProb (Q : Measure Ω) (O : Ω → Set V) (e : V) : ℝ := Q.real {ω | e ∈ O ω}

/-- A finite set of edges with distinct upper endpoints is contained in the range of a sequence of
edges with distinct upper endpoints. -/
theorem exists_seq [Infinite V] (F : Finset V) (hF : ∀ e ∈ F, e ≠ T.root)
    (hinj : Set.InjOn T.parent F) :
    ∃ u : ℕ → V, (∀ n, u n ≠ T.root) ∧ (∀ i j, i ≠ j → T.parent (u i) ≠ T.parent (u j)) ∧
      ∀ f : V → ℝ≥0∞, ∏ i ∈ Finset.range #F, f (u i) = ∏ e ∈ F, f e ∧
        ∀ O : Set V, (∀ i ∈ Finset.range #F, u i ∈ O) ↔ ∀ e ∈ F, e ∈ O := by
  classical
  -- there are infinitely many other vertices with children
  set A : Set V := {v | v ≠ T.root ∧ T.parent v ∉ F.image T.parent} with hA
  have hAinf : A.Infinite := by
    have h1 : (Set.univ : Set V) ⊆ {T.root} ∪ (⋃ p ∈ F.image T.parent, (T.children p : Set V)) ∪ A := by
      intro v _
      by_cases h1 : v = T.root
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : T.parent v ∈ F.image T.parent
        · exact Or.inl (Or.inr (Set.mem_biUnion h2 (T.mem_children_parent h1)))
        · exact Or.inr ⟨h1, h2⟩
    by_contra h2
    rw [Set.not_infinite] at h2
    refine Set.infinite_univ (α := V) ((((Set.finite_singleton _).union ?_).union h2).subset h1)
    exact (F.image T.parent).finite_toSet.biUnion fun p _ ↦ (T.children p).finite_toSet
  have hBinf : (T.parent '' A).Infinite := by
    intro h1
    refine hAinf ((h1.biUnion fun p _ ↦ (T.children p).finite_toSet).subset fun v hv ↦ ?_)
    exact Set.mem_biUnion (Set.mem_image_of_mem _ hv) (T.mem_children_parent hv.1)
  let g := hBinf.natEmbedding
  have hg : ∀ n, ∃ v ∈ A, T.parent v = g n := fun n ↦ (g n).2
  choose a haA hap using hg
  set k := #F with hk
  set u : ℕ → V := fun n ↦ if h : n < k then (F.equivFin.symm ⟨n, h⟩ : V) else a (n - k) with hu
  have hu1 : ∀ n (h : n < k), u n = (F.equivFin.symm ⟨n, h⟩ : V) := fun n h ↦ dif_pos h
  have hu2 : ∀ n, ¬n < k → u n = a (n - k) := fun n h ↦ dif_neg h
  have huF : ∀ n, n < k → u n ∈ F := fun n h ↦ by
    rw [hu1 n h]
    exact (F.equivFin.symm ⟨n, h⟩).2
  refine ⟨u, fun n ↦ ?_, fun i j hij ↦ ?_, fun f ↦ ⟨?_, fun O ↦ ⟨fun h e he ↦ ?_, fun h i hi ↦ ?_⟩⟩⟩
  · by_cases h : n < k
    · exact hF _ (huF n h)
    · rw [hu2 n h]
      exact (haA _).1
  · by_cases hi : i < k <;> by_cases hj : j < k
    · intro h
      have h1 := hinj (huF i hi) (huF j hj) h
      rw [hu1 i hi, hu1 j hj, Subtype.coe_inj, F.equivFin.symm.injective.eq_iff, Fin.mk.injEq] at h1
      exact hij h1
    · intro h
      refine (haA (j - k)).2 ?_
      rw [← hu2 j hj, ← h]
      exact Finset.mem_image_of_mem _ (huF i hi)
    · intro h
      refine (haA (i - k)).2 ?_
      rw [← hu2 i hi, h]
      exact Finset.mem_image_of_mem _ (huF j hj)
    · rw [hu2 i hi, hu2 j hj, hap, hap]
      intro h
      have := g.injective (Subtype.ext h)
      omega
  · rw [← Fin.prod_univ_eq_prod_range fun i ↦ f (u i), ← Finset.prod_coe_sort F f,
      ← F.equivFin.symm.prod_comp fun e : F ↦ f e]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hu1 i i.2]
  · have h1 := h (F.equivFin ⟨e, he⟩) (Finset.mem_range.2 (F.equivFin ⟨e, he⟩).2)
    rwa [hu1 _ (F.equivFin ⟨e, he⟩).2, Fin.eta, Equiv.symm_apply_apply] at h1
  · exact h _ (huF i (Finset.mem_range.1 hi))

variable {Q : Measure Ω} {O : Ω → Set V}

theorem openProb_nonneg (e : V) : 0 ≤ openProb Q O e := measureReal_nonneg

theorem openProb_le_one [IsProbabilityMeasure Q] (e : V) : openProb Q O e ≤ 1 := measureReal_le_one

/-- Independence for finite sets of edges with distinct upper endpoints. -/
theorem HasIndependentOpenings.measure_forall_mem [Infinite V]
    (hind : HasIndependentOpenings T Q O) (F : Finset V)
    (hF : ∀ e ∈ F, e ≠ T.root) (hinj : Set.InjOn T.parent F) :
    Q.real {ω | ∀ e ∈ F, e ∈ O ω} = ∏ e ∈ F, openProb Q O e := by
  obtain ⟨u, h1, h2, h3⟩ := exists_seq F hF hinj
  have h4 := (hind u h1 h2).meas_biInter (Finset.range #F)
  have h5 : {ω | ∀ e ∈ F, e ∈ O ω} = ⋂ i ∈ Finset.range #F, {ω | u i ∈ O ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ((h3 fun _ ↦ 0).2 (O ω)).symm
  rw [Measure.real, h5, h4, (h3 fun e ↦ Q {ω | e ∈ O ω}).1, ENNReal.toReal_prod]
  rfl

theorem injOn_parent_path (x : V) : Set.InjOn T.parent (T.path x) := by
  intro e he f hf h
  rw [Finset.mem_coe, T.mem_path] at he hf
  have h1 := T.level_parent_add_one he.1
  have h2 := T.level_parent_add_one hf.1
  rw [h] at h1
  rw [← he.2.2, ← hf.2.2, ← h1, ← h2]

/-- The probability `Q(ρ ↔ x)` is the product of the probabilities that the edges on the path from
the root to `x` are open. -/
theorem HasIndependentOpenings.connProb_eq [Infinite V] (hind : HasIndependentOpenings T Q O)
    (x : V) : connProb T Q O x = ∏ e ∈ T.path x, openProb Q O e :=
  hind.measure_forall_mem _ (fun _ he ↦ (T.mem_path.1 he).1) (injOn_parent_path x)

variable [IsProbabilityMeasure Q]

/-- The probabilities that an edge is open are bounded below by a positive constant, except for the
edges which are closed almost surely. -/
theorem exists_lower_bound {p : ℝ} (hp : 0 < p)
    (hlow : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e → p - ε ≤ openProb Q O e) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ e, e ≠ T.root → 0 < openProb Q O e → c ≤ openProb Q O e := by
  classical
  obtain ⟨n₀, hn₀⟩ := hlow (p / 2) (by positivity)
  set F := (T.finite_level_lt n₀).toFinset.filter fun e ↦ 0 < openProb Q O e with hF
  have hprod : 0 < ∏ e ∈ F, openProb Q O e :=
    Finset.prod_pos fun e he ↦ (Finset.mem_filter.1 he).2
  refine ⟨min (min (p / 2) 1) (∏ e ∈ F, openProb Q O e), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), fun e he hpos ↦ ?_⟩
  by_cases h : n₀ ≤ T.level e
  · refine ((min_le_left _ _).trans (min_le_left _ _)).trans ?_
    have := hn₀ e he h
    linarith
  · refine (min_le_right _ _).trans ?_
    have hmem : e ∈ F := Finset.mem_filter.2 ⟨by simpa using h, hpos⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    exact mul_le_of_le_one_right hpos.le (Finset.prod_le_one (fun f _ ↦ openProb_nonneg f)
      fun f _ ↦ openProb_le_one f)

/-- **Proposition 3.2**, first claim: the percolation is quasi-independent. -/
theorem isQuasiIndependent [Infinite V] {p : ℝ} (hp : 0 < p)
    (hlow : ∀ ε > 0, ∃ n₀ : ℕ, ∀ e, e ≠ T.root → n₀ ≤ T.level e → p - ε ≤ openProb Q O e)
    (hind : HasIndependentOpenings T Q O) : IsQuasiIndependent T Q O := by
  classical
  obtain ⟨c, hc0, hc1, hc⟩ := exists_lower_bound hp hlow
  have hK : 1 ≤ (c ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hc0.le hc1)
  refine ⟨(c ^ 2)⁻¹, by positivity, fun x y hx hy ↦ ?_⟩
  have hPx := connProb_nonneg (T := T) (Q := Q) (O := O) x
  have hPy := connProb_nonneg (T := T) (Q := Q) (O := O) y
  -- the inequality is trivial if one of the two probabilities is zero
  rcases hPx.eq_or_lt with h0 | hxpos
  · have h1 : Q.real (conn T O x ∩ conn T O y) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq h0.symm) measureReal_nonneg
    rw [h1, zero_mul, ← h0]
    simp
  rcases hPy.eq_or_lt with h0 | hypos
  · have h1 : Q.real (conn T O x ∩ conn T O y) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq h0.symm) measureReal_nonneg
    rw [h1, zero_mul, ← h0]
    simp
  have hxy : connProb T Q O x * connProb T Q O y ≤
      (c ^ 2)⁻¹ * connProb T Q O x * connProb T Q O y := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hPx hPy) hK
  -- the case `x ∧ y ∈ {x, y}`
  by_cases h1 : T.IsAnc x y
  · rw [RootedTree.meet_eq_left h1, Set.inter_eq_self_of_subset_right (conn_anti h1)]
    exact (mul_comm _ _).trans_le hxy
  by_cases h2 : T.IsAnc y x
  · rw [RootedTree.meet_eq_right h2, Set.inter_eq_self_of_subset_left (conn_anti h2)]
    exact hxy
  -- the vertices `z₁` and `z₂`
  set w := T.meet x y with hw
  have hwx : T.IsAnc w x := T.meet_isAnc_left x y
  have hwy : T.IsAnc w y := T.meet_isAnc_right x y
  obtain ⟨z₁, hz₁, hz₁x⟩ := hwx.exists_mem_children (fun h ↦ h1 (h ▸ hwy))
  obtain ⟨z₂, hz₂, hz₂y⟩ := hwy.exists_mem_children (fun h ↦ h2 (h ▸ hwx))
  have hlz₁ := T.level_of_mem_children hz₁
  have hlz₂ := T.level_of_mem_children hz₂
  have hcommon : ∀ u, T.IsAnc u x → T.IsAnc u y → T.level u ≤ T.level w := fun u hux huy ↦
    (RootedTree.isAnc_meet hux huy).1
  have hz₁y : ¬T.IsAnc z₁ y := fun h ↦ by
    have := hcommon z₁ hz₁x h
    omega
  have hz₂x : ¬T.IsAnc z₂ x := fun h ↦ by
    have := hcommon z₂ h hz₂y
    omega
  have hne : z₁ ≠ z₂ := fun h ↦ hz₁y (h ▸ hz₂y)
  have hz₁r := T.ne_root_of_mem_children hz₁
  have hz₂r := T.ne_root_of_mem_children hz₂
  have hz₁mem : z₁ ∈ T.path x ∪ T.path y :=
    Finset.mem_union_left _ (T.mem_path.2 ⟨hz₁r, hz₁x⟩)
  have hz₂mem : z₂ ∈ T.path x ∪ T.path y :=
    Finset.mem_union_right _ (T.mem_path.2 ⟨hz₂r, hz₂y⟩)
  -- the remaining edges on the two paths
  set F := ((T.path x ∪ T.path y).erase z₁).erase z₂ with hF
  have hFmem : ∀ e, e ∈ F ↔ e ≠ z₂ ∧ e ≠ z₁ ∧ (e ∈ T.path x ∨ e ∈ T.path y) := fun e ↦ by
    rw [hF, Finset.mem_erase, Finset.mem_erase, Finset.mem_union]
  have hsame : ∀ {u e f : V}, T.IsAnc e u → T.IsAnc f u → T.level e = T.level f → e = f := by
    intro u e f he hf hl
    rw [← he.2, ← hf.2, hl]
  -- edges on different paths with the same parent coincide or are equal to `z₁` and `z₂`
  have hkey : ∀ e ∈ T.path x, ∀ f ∈ T.path y, T.parent e = T.parent f →
      e = f ∨ e = z₁ := by
    intro e he f hf hpar
    rw [T.mem_path] at he hf
    have hle := T.level_parent_add_one he.1
    have hlf := T.level_parent_add_one hf.1
    rw [hpar] at hle
    have h3 : T.level (T.parent f) ≤ T.level w := by
      refine hcommon _ ?_ ((T.parent_isAnc f).trans hf.2)
      rw [← hpar]
      exact (T.parent_isAnc e).trans he.2
    rcases h3.lt_or_eq with h4 | h4
    · left
      exact hsame (he.2.of_level_le hwx (by omega)) (hf.2.of_level_le hwy (by omega))
        (by omega)
    · right
      exact hsame he.2 hz₁x (by omega)
  have hFinj : Set.InjOn T.parent F := by
    intro e he f hf hpar
    rw [Finset.mem_coe, hFmem] at he hf
    rcases he.2.2 with he' | he' <;> rcases hf.2.2 with hf' | hf'
    · exact injOn_parent_path x he' hf' hpar
    · exact (hkey e he' f hf' hpar).resolve_right he.2.1
    · exact ((hkey f hf' e he' hpar.symm).resolve_right hf.2.1).symm
    · exact injOn_parent_path y he' hf' hpar
  have hFroot : ∀ e ∈ F, e ≠ T.root := fun e he ↦ by
    rcases ((hFmem e).1 he).2.2 with h | h
    exacts [(T.mem_path.1 h).1, (T.mem_path.1 h).1]
  have hle : Q.real (conn T O x ∩ conn T O y) ≤ ∏ e ∈ F, openProb Q O e := by
    rw [← hind.measure_forall_mem F hFroot hFinj]
    refine measureReal_mono fun ω ⟨h3, h4⟩ e he ↦ ?_
    rcases ((hFmem e).1 he).2.2 with h | h
    exacts [h3 e h, h4 e h]
  have hprod : connProb T Q O x * connProb T Q O y =
      openProb Q O z₁ * openProb Q O z₂ * (∏ e ∈ F, openProb Q O e) * connProb T Q O w := by
    rw [hind.connProb_eq x, hind.connProb_eq y, hind.connProb_eq w, hw, T.path_meet,
      ← Finset.prod_union_inter, ← Finset.mul_prod_erase _ _ hz₁mem,
      ← Finset.mul_prod_erase ((T.path x ∪ T.path y).erase z₁) _
        (Finset.mem_erase.2 ⟨hne.symm, hz₂mem⟩)]
    ring
  have hzpos : ∀ {z u : V}, z ∈ T.path u → 0 < connProb T Q O u → 0 < openProb Q O z := by
    intro z u hz hu
    refine hu.trans_le (measureReal_mono fun ω hω ↦ ?_)
    exact hω z hz
  have h3 := hc z₁ hz₁r (hzpos (T.mem_path.2 ⟨hz₁r, hz₁x⟩) hxpos)
  have h4 := hc z₂ hz₂r (hzpos (T.mem_path.2 ⟨hz₂r, hz₂y⟩) hypos)
  have hFnn : 0 ≤ ∏ e ∈ F, openProb Q O e := Finset.prod_nonneg fun e _ ↦ openProb_nonneg e
  have hwnn := connProb_nonneg (T := T) (Q := Q) (O := O) w
  rw [mul_assoc, hprod]
  calc Q.real (conn T O x ∩ conn T O y) * connProb T Q O w
      ≤ (∏ e ∈ F, openProb Q O e) * connProb T Q O w := mul_le_mul_of_nonneg_right hle hwnn
    _ = (c ^ 2)⁻¹ * (c * c * (∏ e ∈ F, openProb Q O e) * connProb T Q O w) := by
        field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h3 h4 hc0.le (openProb_nonneg _)) hFnn) hwnn) (by positivity)

end RWRETrees.Percolation
