module

public import StatementCheck.Trees

/-! # The dictionary for the boundary of the tree

Let `D` be a metric space whose points are the infinite self-avoiding paths from the root, with the metric
`d` of Section 2.2. Then `D` is isometric to the space `T.Ray` of the library.

* `isBoundaryDist_iff`: the metric `d` is that of the library.
* `isometryEquiv`: the isometry between `D` and `T.Ray`.
* `exists_boundary`: such a metric space `D` exists.
* `coveringNumber_eq`: the covering numbers of the two spaces. -/

@[expose] public section

open Filter MeasureTheory Finset RWRETrees
open scoped ENNReal Topology

namespace StatementCheck

universe u

variable {V : Type u} {G : SimpleGraph V} {T : RootedTree V}

/-- The metric `d` on the boundary is that of the library. -/
theorem isBoundaryDist_iff (ξ η : T.Ray) {r : ℝ} : IsBoundaryDist ξ η r ↔ r = dist ξ η := by
  classical
  rw [RootedTree.Ray.dist_def]
  constructor
  · rintro (⟨h1, rfl⟩ | ⟨n, h1, h2, rfl⟩)
    · rw [if_pos (DFunLike.coe_injective h1)]
    · have hne : ξ ≠ η := by
        rintro rfl
        exact absurd (h2 (n + 1) rfl) (by omega)
      have h3 : ξ.commonLevel η = n := by
        refine le_antisymm (h2 _ ?_) ((RootedTree.Ray.apply_eq_iff hne).1 h1)
        exact (RootedTree.Ray.apply_eq_iff hne).2 le_rfl
      rw [if_neg hne, h3, one_div]
  · rintro rfl
    by_cases hne : ξ = η
    · exact Or.inl ⟨by rw [hne], if_pos hne⟩
    · refine Or.inr ⟨ξ.commonLevel η, (RootedTree.Ray.apply_eq_iff hne).2 le_rfl,
        fun m hm ↦ (RootedTree.Ray.apply_eq_iff hne).1 hm, ?_⟩
      rw [if_neg hne, one_div]

/-- The covering numbers are invariant under isometries. -/
theorem coveringNumber_eq {D E : Type*} [PseudoMetricSpace D] [PseudoMetricSpace E] (f : D ≃ᵢ E) {ε : ℝ}
    (hε : 0 ≤ ε) : coveringNumber D ε = coverNumber E ε := by
  rw [coveringNumber, coverNumber]
  congr 1
  ext n
  have h1 : ∀ C : Set E, Metric.ediam C ≤ ENNReal.ofReal ε ↔ ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ ε :=
    fun C ↦ by
      rw [Metric.ediam_le_iff]
      simp only [edist_dist, ENNReal.ofReal_le_ofReal_iff hε]
  simp only [h1, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨C, hC, hC'⟩
    refine ⟨fun i ↦ f.symm ⁻¹' C i, ?_, fun i x hx y hy ↦ ?_⟩
    · rw [← Set.preimage_iUnion, hC, Set.preimage_univ]
    · rw [← f.symm.dist_eq x y]
      exact hC' i _ hx _ hy
  · rintro ⟨C, hC, hC'⟩
    refine ⟨fun i ↦ f ⁻¹' C i, ?_, fun i x hx y hy ↦ ?_⟩
    · rw [← Set.preimage_iUnion, hC, Set.preimage_univ]
    · rw [← f.dist_eq x y]
      exact hC' i _ hx _ hy

namespace Represents

variable (h : Represents T G)

/-- The infinite self-avoiding paths from the root are the rays of the library. -/
noncomputable def rayEquiv : {ξ : ℕ → V // IsRay G T.root ξ} ≃ T.Ray where
  toFun ξ := (h.isRay_iff.1 ξ.2).choose
  invFun η := ⟨η, h.isRay_iff.2 ⟨η, rfl⟩⟩
  left_inv ξ := Subtype.ext (h.isRay_iff.1 ξ.2).choose_spec
  right_inv η := DFunLike.coe_injective (h.isRay_iff.1 (h.isRay_iff.2 ⟨η, rfl⟩)).choose_spec

theorem coe_rayEquiv (ξ : {ξ : ℕ → V // IsRay G T.root ξ}) : ⇑(h.rayEquiv ξ) = ξ :=
  (h.isRay_iff.1 ξ.2).choose_spec

/-- The isometry between the metric space `D` and the boundary in the library. -/
noncomputable def isometryEquiv {D : Type*} [MetricSpace D] (e : D ≃ {ξ : ℕ → V // IsRay G T.root ξ})
    (he : ∀ x y, IsBoundaryDist (e x).1 (e y).1 (dist x y)) : D ≃ᵢ T.Ray where
  toEquiv := e.trans h.rayEquiv
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have h1 := he x y
    rw [← h.coe_rayEquiv, ← h.coe_rayEquiv, isBoundaryDist_iff] at h1
    exact h1.symm

include h in
/-- The metric `d` makes the set of the infinite self-avoiding paths from the root a metric space. -/
theorem exists_boundary : ∃ (D : Type u) (_ : MetricSpace D) (e : D ≃ {ξ : ℕ → V // IsRay G T.root ξ}),
    ∀ x y, IsBoundaryDist (e x).1 (e y).1 (dist x y) :=
  ⟨T.Ray, inferInstance, h.rayEquiv.symm, fun ξ η ↦ (isBoundaryDist_iff ξ η).2 rfl⟩

include h in
/-- If the tree has no leaves other than possibly the root, then each vertex has a child. -/
theorem children_nonempty [Infinite V] [G.LocallyFinite] (hleaf : ∀ v, v ≠ T.root → G.degree v ≠ 1)
    (v : V) : (T.children v).Nonempty := by
  by_cases hv : v = T.root
  · have h1 := T.nbrs_nonempty v
    rwa [hv, T.nbrs_root, ← hv] at h1
  · by_contra h1
    rw [Finset.not_nonempty_iff_eq_empty] at h1
    refine hleaf v hv ?_
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h.neighborFinset, RootedTree.nbrs, if_neg hv, h1]
    rfl

end Represents

end StatementCheck
