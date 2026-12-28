module

public import RWRETrees.Tree.Meet
public import RWRETrees.Tree.Subtree
public import RWRETrees.Walk.Lyapunov

/-! # Quasi-independent percolation

A percolation is given by the random set `O` of open edges.

* `Percolation.connProb Q O x`: the probability `Q(ρ ↔ x)`.
* `Percolation.IsQuasiIndependent`: Definition 2 of the paper, inequality (19).
* `Percolation.adaptedCond`: the conductances adapted to the percolation, with values in `[0, ∞]`.
* `Percolation.measure_infinite_cluster_pos`: Lemma 3.1, Theorem 5.19 in Lyons and Peres. If the
  random walk with the adapted conductances is transient, then the cluster of the root is infinite
  with positive probability. An adapted conductance is infinite if the edge is open almost surely.
  Therefore transience is expressed by the criterion in Proposition 2.2. The proof is by the second
  moment method for `Z_N = ∑_{|x| = N} θ(x) 1{ρ ↔ x} / Q(ρ ↔ x)`.
* `Percolation.measure_infinite_cluster_pos_of_isTransient`: the case of finite positive conductances.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees.Percolation

variable {V : Type*} {T : RootedTree V} {Ω : Type*}

/-- The event `ρ ↔ x`. -/
def conn (T : RootedTree V) (O : Ω → Set V) (x : V) : Set Ω := {ω | x ∈ T.cluster (O ω)}

/-- The event that the cluster of the root reaches level `N`. -/
def reach (T : RootedTree V) (O : Ω → Set V) (N : ℕ) : Set Ω :=
  {ω | ∃ x ∈ T.levelSet N, x ∈ T.cluster (O ω)}

section

variable {O : Ω → Set V}

theorem conn_root : conn T O T.root = Set.univ := by
  ext ω
  simp only [conn, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact (T.isSubtree_cluster (O ω)).root_mem

theorem conn_anti {u v : V} (h : T.IsAnc u v) : conn T O v ⊆ conn T O u :=
  fun ω hω ↦ (T.isSubtree_cluster (O ω)).mem_of_isAnc h hω

theorem setOf_infinite_eq : {ω | (T.cluster (O ω)).Infinite} = ⋂ N, reach T O N := by
  ext ω
  simp only [reach, Set.mem_ofPred_eq, Set.mem_iInter, RootedTree.infinite_cluster_iff_forall_level]

theorem antitone_reach : Antitone (reach T O) := by
  refine antitone_nat_of_succ_le fun N ω ↦ ?_
  rintro ⟨x, hx, hxc⟩
  refine ⟨T.parent x, ?_, (T.isSubtree_cluster (O ω)).parent_mem x hxc⟩
  rw [T.mem_levelSet] at hx ⊢
  rw [T.level_parent, hx, Nat.add_sub_cancel]

end

variable [MeasurableSpace Ω]

theorem integral_indicator_fun_one {μ : Measure Ω} {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real s := integral_indicator_one hs

/-- The probability `Q(ρ ↔ x)`. -/
noncomputable def connProb (T : RootedTree V) (Q : Measure Ω) (O : Ω → Set V) (x : V) : ℝ :=
  Q.real (conn T O x)

/-- **Definition 2.** The percolation is quasi-independent: for some constant `K`
`Q(ρ ↔ x, ρ ↔ y) Q(ρ ↔ x ∧ y) ≤ K Q(ρ ↔ x) Q(ρ ↔ y)` for all vertices `x, y ≠ ρ`. -/
def IsQuasiIndependent (T : RootedTree V) (Q : Measure Ω) (O : Ω → Set V) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x y, x ≠ T.root → y ≠ T.root →
    Q.real (conn T O x ∩ conn T O y) * connProb T Q O (T.meet x y) ≤
      K * connProb T Q O x * connProb T Q O y

/-- The conductance adapted to the percolation: `ĉ(e) = Q(u ∈ 𝒦_ρ) / Q(e is closed ∣ u⁻¹ ∈ 𝒦_ρ)` for
the edge `e = {u⁻¹, u}`, with values in `[0, ∞]`. -/
noncomputable def adaptedCond (T : RootedTree V) (Q : Measure Ω) (O : Ω → Set V) (u : V) : ℝ≥0∞ :=
  Q (conn T O u) / ProbabilityTheory.cond Q (conn T O (T.parent u)) {ω | u ∉ O ω}

variable {Q : Measure Ω} {O : Ω → Set V}

theorem measurableSet_conn (hO : ∀ e, MeasurableSet {ω | e ∈ O ω}) (x : V) :
    MeasurableSet (conn T O x) := by
  have : conn T O x = ⋂ e ∈ T.path x, {ω | e ∈ O ω} := by
    ext ω
    simp only [conn, Set.mem_ofPred_eq, RootedTree.mem_cluster, Set.mem_iInter]
  rw [this]
  exact Finset.measurableSet_biInter _ fun e _ ↦ hO e

theorem connProb_nonneg (x : V) : 0 ≤ connProb T Q O x := measureReal_nonneg

theorem measurableSet_reach (hO : ∀ e, MeasurableSet {ω | e ∈ O ω}) (N : ℕ) :
    MeasurableSet (reach T O N) := by
  have : reach T O N = ⋃ x ∈ T.levelSet N, conn T O x := by
    ext ω
    simp only [reach, conn, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_conn hO x

theorem measurableSet_infinite (hO : ∀ e, MeasurableSet {ω | e ∈ O ω}) :
    MeasurableSet {ω | (T.cluster (O ω)).Infinite} := by
  rw [setOf_infinite_eq]
  exact MeasurableSet.iInter fun N ↦ measurableSet_reach hO N

variable [IsProbabilityMeasure Q]

theorem connProb_root : connProb T Q O T.root = 1 := by
  rw [connProb, conn_root, probReal_univ]

/-- The effective resistance between the root and `x`, for the adapted conductances, is
`1 / Q(ρ ↔ x) - 1`. -/
theorem inv_connProb_eq (x : V) : (connProb T Q O x)⁻¹ =
    1 + ∑ e ∈ T.path x, ((connProb T Q O e)⁻¹ - (connProb T Q O (T.parent e))⁻¹) := by
  induction x using T.induction with
  | root => rw [connProb_root, T.path_root, Finset.sum_empty, inv_one, add_zero]
  | step x hx ih =>
    rw [T.sum_path_of_ne_root hx, ← add_assoc, ← ih]
    ring

/-- The second moment bound: `Q(𝒦_ρ reaches level N) ≥ 1 / (K (1 + S))`. The flow `θ` vanishes on the
edges that are almost surely not connected to the root. -/
theorem le_measure_reach (hO : ∀ e, MeasurableSet {ω | e ∈ O ω}) {K : ℝ} (hK : 0 < K)
    (hqi : ∀ x y, x ≠ T.root → y ≠ T.root →
      Q.real (conn T O x ∩ conn T O y) * connProb T Q O (T.meet x y) ≤
        K * connProb T Q O x * connProb T Q O y)
    {θ : T.Flow} (hpos : ∀ x, 0 < θ x → 0 < connProb T Q O x) (hθ : θ.IsUnit) {S : ℝ}
    (hS : ∀ v, ∑ e ∈ T.path v,
      θ e * ((connProb T Q O e)⁻¹ - (connProb T Q O (T.parent e))⁻¹) ≤ S)
    {N : ℕ} (hN : 1 ≤ N) : (K * (1 + S))⁻¹ ≤ Q.real (reach T O N) := by
  classical
  set P := connProb T Q O with hP
  have hS0 : 0 ≤ S := by simpa [T.path_root] using hS T.root
  set M := K * (1 + S) with hM
  have hMpos : 0 < M := mul_pos hK (by linarith)
  have hmeas : ∀ x, MeasurableSet (conn T O x) := measurableSet_conn hO
  -- the random variable `Z_N`
  set Z : Ω → ℝ := fun ω ↦
    ∑ x ∈ T.levelSet N, θ x / P x * (conn T O x).indicator (fun _ ↦ (1 : ℝ)) ω with hZ
  have hint1 : ∀ x, Integrable ((conn T O x).indicator fun _ ↦ (1 : ℝ)) Q := fun x ↦
    (integrable_const _).indicator (hmeas x)
  have hZint : Integrable Z Q := integrable_finsetSum _ fun x _ ↦ (hint1 x).const_mul _
  have hZ1 : ∫ ω, Z ω ∂Q = 1 := by
    rw [hZ, integral_finsetSum _ fun x _ ↦ (hint1 x).const_mul _]
    have h1 : ∀ x ∈ T.levelSet N, ∫ ω, θ x / P x * (conn T O x).indicator (fun _ ↦ (1 : ℝ)) ω ∂Q =
        θ x := fun x _ ↦ by
      rw [integral_const_mul, integral_indicator_fun_one (hmeas x)]
      rcases (θ.nonneg x).eq_or_lt with h2 | h2
      · rw [← h2, zero_div, zero_mul]
      · exact div_mul_cancel₀ _ (hpos x h2).ne'
    rw [Finset.sum_congr rfl h1, θ.sum_levelSet]
    exact hθ
  -- the square of `Z_N`
  have hsq : ∀ ω, Z ω ^ 2 = ∑ x ∈ T.levelSet N, ∑ y ∈ T.levelSet N, θ x / P x * (θ y / P y) *
      (conn T O x ∩ conn T O y).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rw [sq, hZ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h1 : ω ∈ conn T O x <;> by_cases h2 : ω ∈ conn T O y <;> simp [h1, h2]
  have hint2 : ∀ x y, Integrable ((conn T O x ∩ conn T O y).indicator fun _ ↦ (1 : ℝ)) Q :=
    fun x y ↦ (integrable_const _).indicator ((hmeas x).inter (hmeas y))
  have hZ2int : Integrable (fun ω ↦ Z ω ^ 2) Q := by
    simp only [hsq]
    exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
      (hint2 x y).const_mul _
  have hZ2 : ∫ ω, Z ω ^ 2 ∂Q ≤ M := by
    simp only [hsq]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ (hint2 x y).const_mul _]
    have hroot : ∀ x ∈ T.levelSet N, x ≠ T.root := fun x hx ↦
      T.level_pos_iff.1 (by rw [T.mem_levelSet.1 hx]; omega)
    -- quasi-independence
    have h1 : ∀ x ∈ T.levelSet N, ∫ ω, ∑ y ∈ T.levelSet N, θ x / P x * (θ y / P y) *
        (conn T O x ∩ conn T O y).indicator (fun _ ↦ (1 : ℝ)) ω ∂Q ≤
          ∑ y ∈ T.levelSet N, K * (θ x * θ y) * (P (T.meet x y))⁻¹ := by
      intro x hx
      rw [integral_finsetSum _ fun y _ ↦ (hint2 x y).const_mul _]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [integral_const_mul, integral_indicator_fun_one ((hmeas x).inter (hmeas y))]
      rcases (θ.nonneg x).eq_or_lt with hθx | hθx
      · simp [← hθx]
      rcases (θ.nonneg y).eq_or_lt with hθy | hθy
      · simp [← hθy]
      have hPm : 0 < P (T.meet x y) := (hpos x hθx).trans_le
        (measureReal_mono (conn_anti (T.meet_isAnc_left x y)))
      have h2 := hqi x y (hroot x hx) (hroot y hy)
      have h3 : Q.real (conn T O x ∩ conn T O y) ≤ K * P x * P y * (P (T.meet x y))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hPm]
        exact h2
      have h4 : 0 ≤ θ x / P x * (θ y / P y) :=
        mul_nonneg (div_nonneg hθx.le (hpos x hθx).le) (div_nonneg hθy.le (hpos y hθy).le)
      refine (mul_le_mul_of_nonneg_left h3 h4).trans_eq ?_
      have := (hpos x hθx).ne'
      have := (hpos y hθy).ne'
      field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    -- the identity `1 / Q(ρ ↔ w) = 1 + ∑_{e ≤ w} 1 / c(e)`
    set r : V → ℝ := fun e ↦ (P e)⁻¹ - (P (T.parent e))⁻¹ with hr
    have h2 : ∀ x ∈ T.levelSet N, ∑ y ∈ T.levelSet N, K * (θ x * θ y) * (P (T.meet x y))⁻¹ =
        K * θ x * (1 + ∑ e ∈ T.path x, θ e * r e) := by
      intro x hx
      have h3 : ∀ y ∈ T.levelSet N, K * (θ x * θ y) * (P (T.meet x y))⁻¹ =
          K * θ x * (θ y + ∑ e ∈ T.path x, if T.IsAnc e y then θ y * r e else 0) := by
        intro y _
        rw [hP, inv_connProb_eq, T.path_meet]
        have h4 : ∑ e ∈ T.path x ∩ T.path y, r e =
            ∑ e ∈ T.path x, if T.IsAnc e y then r e else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext e
          rw [Finset.mem_inter, Finset.mem_filter]
          refine and_congr_right fun he ↦ ?_
          rw [T.mem_path]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(T.mem_path.1 he).1, h⟩⟩
        rw [h4]
        have h5 : ∑ e ∈ T.path x, (if T.IsAnc e y then θ y * r e else 0) =
            θ y * ∑ e ∈ T.path x, if T.IsAnc e y then r e else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
        rw [h5]
        ring
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, Finset.sum_add_distrib, θ.sum_levelSet,
        show θ.strength = 1 from hθ, Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      refine RootedTree.sum_levelSet_filter_isAnc θ.node_law e ?_
      rw [← T.mem_levelSet.1 hx]
      exact (T.mem_path.1 he).2.1
    rw [Finset.sum_congr rfl h2]
    calc ∑ x ∈ T.levelSet N, K * θ x * (1 + ∑ e ∈ T.path x, θ e * r e)
        ≤ ∑ x ∈ T.levelSet N, K * θ x * (1 + S) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by linarith [hS x])
            (mul_nonneg hK.le (θ.nonneg x))
      _ = M := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, θ.sum_levelSet, show θ.strength = 1 from hθ,
            mul_one]
  -- the Cauchy-Schwarz inequality for `Z_N = Z_N 1{Z_N ≠ 0}`
  have hle : ∀ ω, Z ω ≤ Z ω ^ 2 / (2 * M) + M / 2 * (reach T O N).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases h1 : ω ∈ reach T O N
    · rw [Set.indicator_of_mem h1, mul_one, ← sub_nonneg]
      have : Z ω ^ 2 / (2 * M) + M / 2 - Z ω = (Z ω - M) ^ 2 / (2 * M) := by
        field_simp
        ring
      rw [this]
      positivity
    · have h2 : Z ω = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have h3 : ω ∉ conn T O x := fun h ↦ h1 ⟨x, hx, h⟩
        rw [Set.indicator_of_notMem h3, mul_zero]
      rw [h2, Set.indicator_of_notMem h1]
      simp
  have hreach := measurableSet_reach (T := T) hO N
  have h3 : (1 : ℝ) ≤ M / (2 * M) + M / 2 * Q.real (reach T O N) := by
    rw [← hZ1]
    calc ∫ ω, Z ω ∂Q ≤ ∫ ω, (Z ω ^ 2 / (2 * M) +
          M / 2 * (reach T O N).indicator (fun _ ↦ (1 : ℝ)) ω) ∂Q :=
          integral_mono hZint ((hZ2int.div_const _).add
            (((integrable_const _).indicator hreach).const_mul _)) hle
      _ = (∫ ω, Z ω ^ 2 ∂Q) / (2 * M) + M / 2 * Q.real (reach T O N) := by
          rw [integral_add (hZ2int.div_const _) (((integrable_const _).indicator hreach).const_mul _),
            integral_div, integral_const_mul, integral_indicator_fun_one hreach]
      _ ≤ _ := by gcongr
  rw [inv_le_iff_one_le_mul₀' hMpos]
  have h4 : M / (2 * M) = 1 / 2 := by field_simp
  rw [h4] at h3
  linarith

/-- **Lemma 3.1**, in terms of the probabilities `Q(ρ ↔ u)`. Here `1 / Q(ρ ↔ u) - 1 / Q(ρ ↔ u⁻¹)` is the
inverse of the adapted conductance of the edge `{u⁻¹, u}`. -/
theorem measure_infinite_cluster_pos_of_flow (hO : ∀ e, MeasurableSet {ω | e ∈ O ω})
    (hqi : IsQuasiIndependent T Q O) {θ : T.Flow} (hpos : ∀ x, 0 < θ x → 0 < connProb T Q O x)
    (hθ : θ.IsUnit) (hb : BddAbove (Set.range fun v ↦ ∑ e ∈ T.path v,
      θ e * ((connProb T Q O e)⁻¹ - (connProb T Q O (T.parent e))⁻¹))) :
    0 < Q {ω | (T.cluster (O ω)).Infinite} := by
  obtain ⟨K, hK, hqi⟩ := hqi
  obtain ⟨S, hS⟩ := hb
  have hS' : ∀ v, ∑ e ∈ T.path v,
      θ e * ((connProb T Q O e)⁻¹ - (connProb T Q O (T.parent e))⁻¹) ≤ S := fun v ↦ hS ⟨v, rfl⟩
  have hS0 : 0 ≤ S := by simpa [T.path_root] using hS' T.root
  have h1 := fun N (hN : 1 ≤ N) ↦ le_measure_reach hO hK hqi hpos hθ hS' hN
  have h2 : Tendsto (fun N ↦ Q.real (reach T O N)) atTop
      (𝓝 (Q.real {ω | (T.cluster (O ω)).Infinite})) := by
    rw [setOf_infinite_eq]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (fun N ↦ (measurableSet_reach hO N).nullMeasurableSet) antitone_reach
      ⟨0, measure_ne_top _ _⟩)
  have h3 : (K * (1 + S))⁻¹ ≤ Q.real {ω | (T.cluster (O ω)).Infinite} :=
    ge_of_tendsto h2 ((eventually_ge_atTop 1).mono h1)
  have h4 : 0 < Q.real {ω | (T.cluster (O ω)).Infinite} :=
    lt_of_lt_of_le (inv_pos.2 (mul_pos hK (by linarith))) h3
  exact (ENNReal.toReal_pos_iff.1 h4).1

/-- The adapted conductances satisfy `1 / ĉ(e) = 1 / Q(ρ ↔ u) - 1 / Q(ρ ↔ u⁻¹)`, if `Q(ρ ↔ u) > 0`. -/
theorem inv_adaptedCond (hO : ∀ e, MeasurableSet {ω | e ∈ O ω}) {u : V} (hu : u ≠ T.root)
    (hP : 0 < connProb T Q O u) : (adaptedCond T Q O u)⁻¹ =
      ENNReal.ofReal ((connProb T Q O u)⁻¹ - (connProb T Q O (T.parent u))⁻¹) := by
  have hle : connProb T Q O u ≤ connProb T Q O (T.parent u) :=
    measureReal_mono (conn_anti (T.parent_isAnc u))
  have hPp : 0 < connProb T Q O (T.parent u) := hP.trans_le hle
  have h1 : ProbabilityTheory.cond Q (conn T O (T.parent u)) {ω | u ∉ O ω} =
      ENNReal.ofReal ((connProb T Q O (T.parent u) - connProb T Q O u) / connProb T Q O (T.parent u)) := by
    have h4 : conn T O (T.parent u) ∩ {ω | u ∉ O ω} = conn T O (T.parent u) \ conn T O u := by
      ext ω
      simp only [conn, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff,
        RootedTree.mem_cluster_iff_of_ne_root hu]
      tauto
    rw [ProbabilityTheory.cond_apply (measurableSet_conn hO _), h4, ENNReal.ofReal_div_of_pos hPp,
      connProb, connProb, ← measureReal_sdiff (conn_anti (T.parent_isAnc u)) (measurableSet_conn hO _),
      ofReal_measureReal, ofReal_measureReal, ENNReal.div_eq_inv_mul]
  have h2 : Q (conn T O u) = ENNReal.ofReal (connProb T Q O u) := by
    rw [connProb, ofReal_measureReal]
  have h3 : ENNReal.ofReal (connProb T Q O u) ≠ 0 := (ENNReal.ofReal_pos.2 hP).ne'
  rw [adaptedCond, h1, h2, ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr h3),
    ← ENNReal.ofReal_div_of_pos hP]
  congr 1
  have := hP.ne'
  have := hPp.ne'
  field_simp

/-- **Lemma 3.1** (Theorem 5.19 in Lyons and Peres). Let `Q` be a quasi-independent percolation on the tree.
Suppose that the random walk with the adapted conductances is transient, that is, there is a unit flow
`θ` such that the sums `∑_{e ∈ 𝒫_v} θ(e) / ĉ(e)` are bounded (Proposition 2.2). Then the cluster of the root is
infinite with positive probability. The values `0` and `∞` of `ĉ(e)` are allowed. -/
theorem measure_infinite_cluster_pos (hO : ∀ e, MeasurableSet {ω | e ∈ O ω})
    (hqi : IsQuasiIndependent T Q O) {θ : T.Flow} (hθ : θ.IsUnit) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ v, ∑ e ∈ T.path v, ENNReal.ofReal (θ e) / adaptedCond T Q O e ≤ C) :
    0 < Q {ω | (T.cluster (O ω)).Infinite} := by
  -- the flow vanishes on the edges with `ĉ(e) = 0`
  have hpos : ∀ x, 0 < θ x → 0 < connProb T Q O x := by
    intro x hx
    by_cases hx0 : x = T.root
    · rw [hx0, connProb_root]
      exact zero_lt_one
    · refine lt_of_le_of_ne (connProb_nonneg x) fun h ↦ ?_
      have h1 : Q (conn T O x) = 0 := by
        rw [← ofReal_measureReal (μ := Q) (s := conn T O x), show Q.real (conn T O x) = 0 from h.symm,
          ENNReal.ofReal_zero]
      have h2 := (Finset.single_le_sum (f := fun e ↦ ENNReal.ofReal (θ e) / adaptedCond T Q O e)
        (fun _ _ ↦ zero_le) (T.self_mem_path hx0)).trans (hb x)
      rw [adaptedCond, h1, ENNReal.zero_div, ENNReal.div_zero (ENNReal.ofReal_pos.2 hx).ne'] at h2
      exact hC (top_le_iff.1 h2)
  refine measure_infinite_cluster_pos_of_flow hO hqi hpos hθ ⟨C.toReal, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h1 : ∀ e ∈ T.path v, ENNReal.ofReal (θ e) / adaptedCond T Q O e =
      ENNReal.ofReal (θ e * ((connProb T Q O e)⁻¹ - (connProb T Q O (T.parent e))⁻¹)) := by
    intro e he
    rcases (θ.nonneg e).eq_or_lt with h2 | h2
    · rw [← h2, ENNReal.ofReal_zero, ENNReal.zero_div, zero_mul, ENNReal.ofReal_zero]
    · rw [ENNReal.ofReal_mul h2.le, ← inv_adaptedCond hO (T.mem_path.1 he).1 (hpos e h2), div_eq_mul_inv]
  have h2 := hb v
  rw [Finset.sum_congr rfl h1] at h2
  refine (ENNReal.ofReal_le_iff_le_toReal hC).1 (le_trans ?_ h2)
  exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ ↦ ENNReal.ofReal_add_le) _ _

/-- **Lemma 3.1** for conductances in `(0, ∞)`. If the random walk with the adapted conductances is transient, then
the cluster of the root is infinite with positive probability. -/
theorem measure_infinite_cluster_pos_of_isTransient [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (hO : ∀ e, MeasurableSet {ω | e ∈ O ω}) (hqi : IsQuasiIndependent T Q O) {c : V → ℝ}
    (hc : ∀ v, v ≠ T.root → ENNReal.ofReal (c v) = adaptedCond T Q O v)
    (hcpos : ∀ v, v ≠ T.root → 0 < c v) {ω : Env T} (hω : ω.HasConductance c) (hT : ω.IsTransient) :
    0 < Q {ω | (T.cluster (O ω)).Infinite} := by
  obtain ⟨θ, hθ, S, hS⟩ := hT.exists_flow hω hcpos
  refine measure_infinite_cluster_pos hO hqi hθ (C := ENNReal.ofReal S) ENNReal.ofReal_ne_top fun v ↦ ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hS ⟨v, rfl⟩))
  have h1 : T.lyapunov c θ v = ∑ e ∈ T.path v, θ e / c e := rfl
  rw [h1, ENNReal.ofReal_sum_of_nonneg fun e he ↦
    div_nonneg (θ.nonneg e) (hcpos e (T.mem_path.1 he).1).le]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (hcpos e (T.mem_path.1 he).1), hc e (T.mem_path.1 he).1]

end RWRETrees.Percolation
