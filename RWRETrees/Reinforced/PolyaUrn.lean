module

public import RWRETrees.Reinforced.EdgeReinforced

/-! # Pólya urns and Lemma 6.1

We follow the proof of Lemma 6.1. A Pólya urn is assigned to each vertex `x`. Its colours are the neighbours of `x`, the
initial weights are `U_0(x, x⁻¹) = 1 + δ(x)` and `U_0(x, y) = 1` for the children `y` of `x`, and each draw of the colour
`y` increases the weight of `y` by `2 δ(x)`. The numbers of the draws and of the visits start with `0` in Lean: `d (x, n)`
is the colour of the draw number `n + 1` from the urn at `x`.

* `IsPolyaUrn T δ μ x ξ`: the random variables `ξ_0, ξ_1, …` are the colours that are drawn from the urn at `x`.
* `Env.drawLaw ω`, `urnLaw P env`: the law of independent draws with the distributions `ω_x` for a given environment `ω`,
  and the mixture of these laws for a random environment.
* `IsDirichletEnv.isPolyaUrn`: Theorem 2.4.2 of Renlund. In the Dirichlet environment (59) the draws at `x` are the draws
  from the Pólya urn at `x`.
* `IsRandomEnv.iIndepFun_draws`: the urns at distinct vertices are independent.
* `urnWalk T d`: the walk that is reconstructed from the draws. After the visit number `n` to `x` it moves to the vertex
  that is given by the draw number `n` from the urn at `x`.
* `urnWeight_exitVertex`: the identity `U_{n-1}(x, y) = 1 + δ(x) Ξ_{τ_n(x)}(x, y)`.
* `IsDirichletEnv.map_urnWalk_cyl_succ`: the walk that is reconstructed from the urns has the transition law (8).
* `IsERRW.map_eq_annealedLaw`: Lemma 6.1. The edge-reinforced random walk is a random walk in the Dirichlet random
  environment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*}

/-! ### The visits of a path -/

open scoped Classical in
/-- The number of the visits of the path `b` to `v` before the time `n`. -/
noncomputable def visitCount (b : ℕ → V) (v : V) (n : ℕ) : ℕ := Nat.count (fun k ↦ b k = v) n

open scoped Classical in
/-- The time of the visit number `j + 1` of the path `b` to `v`. In the manuscript this is `τ_{j+1}(v)`. -/
noncomputable def visitTime (b : ℕ → V) (v : V) (j : ℕ) : ℕ := Nat.nth (fun k ↦ b k = v) j

/-- The vertex to which the path `b` moves after the visit number `j + 1` to `v`. -/
noncomputable def exitVertex (b : ℕ → V) (v : V) (j : ℕ) : V := b (visitTime b v j + 1)

theorem visitCount_zero (b : ℕ → V) (v : V) : visitCount b v 0 = 0 := by
  classical
  exact Nat.count_zero _

open scoped Classical in
theorem visitCount_succ (b : ℕ → V) (v : V) (n : ℕ) :
    visitCount b v (n + 1) = visitCount b v n + if b n = v then 1 else 0 := Nat.count_succ _ _

theorem visitCount_congr {b b' : ℕ → V} {n : ℕ} (h : ∀ k < n, b k = b' k) (v : V) :
    visitCount b v n = visitCount b' v n := by
  classical
  induction n with
  | zero => rw [visitCount_zero, visitCount_zero]
  | succ n ih =>
    rw [visitCount_succ, visitCount_succ, ih fun k hk ↦ h k (hk.trans (Nat.lt_succ_self n)),
      h n (Nat.lt_succ_self n)]

theorem visitCount_lt (b : ℕ → V) {k n : ℕ} (h : k < n) :
    visitCount b (b k) k < visitCount b (b k) n := by
  classical
  exact Nat.count_strict_mono (p := fun j ↦ b j = b k) rfl h

theorem exitVertex_visitCount (b : ℕ → V) (k : ℕ) :
    exitVertex b (b k) (visitCount b (b k) k) = b (k + 1) := by
  classical
  have h : visitTime b (b k) (visitCount b (b k) k) = k := Nat.nth_count (p := fun j ↦ b j = b k) rfl
  rw [exitVertex, h]

theorem exists_of_lt_visitCount {b : ℕ → V} {v : V} {j n : ℕ} (h : j < visitCount b v n) :
    ∃ k < n, b k = v ∧ visitCount b v k = j := by
  classical
  have h1 : ∀ hf : (Set.ofPred fun k ↦ b k = v).Finite, j < hf.toFinset.card := fun hf ↦
    h.trans_le (Nat.count_le_card hf n)
  exact ⟨Nat.nth (fun k ↦ b k = v) j, Nat.nth_lt_of_lt_count h, Nat.nth_mem j h1, Nat.count_nth h1⟩

theorem visitCount_injOn (b : ℕ → V) : Function.Injective fun k ↦ (b k, visitCount b (b k) k) := by
  classical
  intro k k' h
  have h1 : b k = b k' := congrArg Prod.fst h
  have h2 : visitCount b (b k) k = visitCount b (b k') k' := congrArg Prod.snd h
  rw [← h1] at h2
  exact Nat.count_injective (p := fun j ↦ b j = b k) rfl h1.symm h2

open scoped Classical in
/-- The number of the steps from `v` to `u` is the number of the visits to `v` after which the path moves to `u`. -/
theorem stepCount_eq_card (b : ℕ → V) (n : ℕ) (v u : V) :
    stepCount b n v u = #{j ∈ range (visitCount b v n) | exitVertex b v j = u} := by
  induction n with
  | zero => simp [stepCount_zero, visitCount_zero]
  | succ n ih =>
    rw [stepCount_succ, visitCount_succ, ih]
    by_cases h : b n = v
    · subst h
      rw [if_pos rfl, Finset.range_add_one, Finset.filter_insert, exitVertex_visitCount]
      by_cases h1 : b (n + 1) = u
      · rw [if_pos ⟨rfl, h1⟩, if_pos h1, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg fun h2 ↦ h1 h2.2, if_neg h1, add_zero]
    · rw [if_neg fun h1 ↦ h h1.1, if_neg h, add_zero, add_zero]

/-! ### The urns -/

variable {T : RootedTree V} {δ : V → ℝ}

open scoped Classical in
/-- The initial weights of the urn at `x`: `U_0(x, x⁻¹) = 1 + δ(x)` for `x ≠ ρ`, and `U_0(x, y) = 1` for the children `y`
of `x`. -/
noncomputable def urnInit (T : RootedTree V) (δ : V → ℝ) (x y : V) : ℝ :=
  if y = T.parent x then 1 + δ x else 1

open scoped Classical in
/-- The weight `U_n(x, y) = U_0(x, y) + 2 δ(x) ∑_{j ≤ n} ξ_j(x, y)` of the colour `y` in the urn at `x` after `n` draws,
where `c` is the sequence of the colours that are drawn. -/
noncomputable def urnWeight (T : RootedTree V) (δ : V → ℝ) (x : V) (c : ℕ → V) (n : ℕ) (y : V) : ℝ :=
  urnInit T δ x y + 2 * δ x * #{j ∈ range n | c j = y}

open scoped Classical in
/-- The random variables `ξ_0, ξ_1, …` are the colours that are drawn from the Pólya urn at the vertex `x`: given the
first `n` draws, the colour `y` is drawn with the probability `U_n(x, y) / ∑_v U_n(x, v)`. -/
def IsPolyaUrn {Ω : Type*} [MeasurableSpace Ω] (T : RootedTree V) (δ : V → ℝ) (μ : Measure Ω) (x : V)
    (ξ : ℕ → Ω → V) : Prop :=
  ∀ (c : ℕ → V) (n : ℕ), μ {ω | ∀ j < n + 1, ξ j ω = c j} = μ {ω | ∀ j < n, ξ j ω = c j} *
    ENNReal.ofReal (if c n ∈ T.nbrs x then
      urnWeight T δ x c n (c n) / ∑ y ∈ T.nbrs x, urnWeight T δ x c n y else 0)

open scoped Classical in
theorem urnWeight_eq (hδ : ∀ v, 0 < δ v) (x : V) (c : ℕ → V) (n : ℕ) (y : V) :
    urnWeight T δ x c n y = 2 * δ x * (errwParam T δ x y + #{j ∈ range n | c j = y}) := by
  have := (hδ x).ne'
  rw [urnWeight, urnInit, errwParam]
  split_ifs
  all_goals field_simp

/-- **The identity `U_{n-1}(x, y) = 1 + δ(x) Ξ_{τ_n(x)}(x, y)`.** If a nearest-neighbour path from the root is at the
vertex `x` at time `n`, then the weights of the urn at `x`, after a draw for each of the previous visits to `x`, are the
weights in the transition law (8). The path leaves `x` and returns to `x` along the same edge between two visits, and it
arrives from the parent of `x` at the first visit. -/
theorem urnWeight_exitVertex {b : ℕ → V} (h0 : b 0 = T.root) {n : ℕ}
    (hb : ∀ k < n, b (k + 1) ∈ T.nbrs (b k)) {y : V} (hy : y ∈ T.nbrs (b n)) :
    urnWeight T δ (b n) (exitVertex b (b n)) (visitCount b (b n) n) y =
      1 + δ (b n) * traversals b n (b n) y := by
  classical
  rw [urnWeight, urnInit, ← stepCount_eq_card, traversals_eq h0 hb hy]
  split_ifs
  all_goals
    push_cast
    ring

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-! ### The draws in a given environment and in a random environment -/

/-- For a given environment `ω` the draws `ξ_n(x)` are independent and have the distributions `ω_x`. -/
noncomputable def Env.drawLaw (ω : Env T) : Measure (V × ℕ → V) :=
  Measure.infinitePi fun i : V × ℕ ↦ ω.stepKernel i.1

instance (ω : Env T) : IsProbabilityMeasure ω.drawLaw := by
  unfold Env.drawLaw
  infer_instance

theorem Env.drawLaw_forall_eq (ω : Env T) (F : Finset (V × ℕ)) (c : V × ℕ → V) :
    ω.drawLaw {d | ∀ i ∈ F, d i = c i} = ∏ i ∈ F, ENNReal.ofReal (ω.prob i.1 (c i)) := by
  have h1 : {d : V × ℕ → V | ∀ i ∈ F, d i = c i} = Set.pi F fun i ↦ {c i} := by
    ext d
    simp [Set.mem_pi]
  rw [h1, Env.drawLaw, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
  exact Finset.prod_congr rfl fun i _ ↦ ω.stepKernel_singleton i.1 (c i)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {env : Ω → Env T}

theorem measurable_drawLaw (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) :
    Measurable fun x ↦ (env x).drawLaw := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) fun _ ↦ .univ) ?_
  rintro _ ⟨F, S, hS, rfl⟩
  have h1 : ∀ x, (env x).drawLaw (Set.pi F S) = ∏ i ∈ F, (env x).stepKernel i.1 (S i) := fun x ↦
    Measure.infinitePi_pi _ fun i _ ↦ hS i (Set.mem_univ i)
  simp only [h1, Env.stepKernel_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  exact Finset.measurable_fun_prod _ fun i _ ↦ Finset.measurable_fun_sum _ fun u _ ↦
    (h _ _).ennreal_ofReal.mul measurable_const

/-- The law of the draws for a random environment: first the environment `ω` is sampled, and then the draws are
independent with the distributions `ω_x`. -/
noncomputable def urnLaw (P : Measure Ω) (env : Ω → Env T) : Measure (V × ℕ → V) :=
  P.bind fun x ↦ (env x).drawLaw

theorem urnLaw_apply (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) {E : Set (V × ℕ → V)}
    (hE : MeasurableSet E) : urnLaw P env E = ∫⁻ x, (env x).drawLaw E ∂P :=
  Measure.bind_apply hE (measurable_drawLaw h).aemeasurable

theorem measurableSet_forall_draw_eq (F : Finset (V × ℕ)) (c : V × ℕ → V) :
    MeasurableSet {d : V × ℕ → V | ∀ i ∈ F, d i = c i} := by
  have h1 : {d : V × ℕ → V | ∀ i ∈ F, d i = c i} = Set.pi F fun i ↦ {c i} := by
    ext d
    simp [Set.mem_pi]
  rw [h1]
  exact MeasurableSet.pi F.countable_toSet fun _ _ ↦ measurableSet_singleton _

open scoped Classical in
/-- The first draws from the urns at the vertices in a finite set `W`. -/
theorem urnLaw_forall_eq (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (W : Finset V) (m : V → ℕ)
    (c : V → ℕ → V) : urnLaw P env {d | ∀ v ∈ W, ∀ j < m v, d (v, j) = c v j} =
      ∫⁻ x, ∏ v ∈ W, ∏ j ∈ range (m v), ENNReal.ofReal ((env x).prob v (c v j)) ∂P := by
  set F : Finset (V × ℕ) := (W.sigma fun v ↦ range (m v)).map (Equiv.sigmaEquivProd V ℕ).toEmbedding with hF
  have h1 : {d : V × ℕ → V | ∀ v ∈ W, ∀ j < m v, d (v, j) = c v j} =
      {d | ∀ i ∈ F, d i = c i.1 i.2} := by
    ext d
    simp only [hF, Set.mem_ofPred_eq, Finset.mem_map_equiv, Finset.mem_sigma, Finset.mem_range, Prod.forall]
    exact ⟨fun h2 v j h3 ↦ h2 v h3.1 j h3.2, fun h2 v hv j hj ↦ h2 v j ⟨hv, hj⟩⟩
  rw [h1, urnLaw_apply h (measurableSet_forall_draw_eq F _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Env.drawLaw_forall_eq, hF, Finset.prod_map, Finset.prod_sigma]
  rfl

/-- The first draws from the urn at the vertex `v`. -/
theorem urnLaw_forall_eq_single (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) (v : V) (n : ℕ) (c : ℕ → V) :
    urnLaw P env {d | ∀ j < n, d (v, j) = c j} =
      ∫⁻ x, ∏ j ∈ range n, ENNReal.ofReal ((env x).prob v (c j)) ∂P := by
  have h1 := urnLaw_forall_eq (P := P) h {v} (fun _ ↦ n) fun _ ↦ c
  simpa only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] using h1

/-! ### The urns are Pólya urns and they are independent -/

/-- **Theorem 2.4.2 of Renlund** for the urn at `x`: if the vector `ω_x` has the Dirichlet distribution (59) and if,
given `ω_x`, the draws are independent with the distribution `ω_x`, then they are the draws from the Pólya urn at `x`. -/
theorem IsDirichletEnv.isPolyaUrn (h : IsDirichletEnv P env (errwParam T δ)) (hδ : ∀ v, 0 < δ v) (x : V) :
    IsPolyaUrn T δ (urnLaw P env) x fun n d ↦ d (x, n) := by
  classical
  intro c n
  rw [urnLaw_forall_eq_single h.measurable, urnLaw_forall_eq_single h.measurable]
  by_cases hc : ∀ j ∈ range n, c j ∈ T.nbrs x
  · split_ifs with hn
    · -- the product over the draws as a product over the colours
      have h1 : ∀ y, ∏ j ∈ range n, ENNReal.ofReal ((env y).prob x (c j)) =
          ∏ u ∈ T.nbrs x, ENNReal.ofReal ((env y).prob x u) ^ #{j ∈ range n | c j = u} := fun y ↦ by
        rw [← Finset.prod_fiberwise_of_maps_to hc]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2], Finset.prod_const]
      simp only [Finset.prod_range_succ, h1]
      rw [h.lintegral_prod_mul (fun v u _ ↦ errwParam_pos hδ v u) x (fun u ↦ #{j ∈ range n | c j = u}) hn, mul_comm]
      congr 2
      simp only [urnWeight_eq hδ]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ (mul_pos two_pos (hδ x)).ne']
    · simp only [Finset.prod_range_succ, Env.eq_zero _ _ _ hn, ENNReal.ofReal_zero, mul_zero, lintegral_zero]
  · -- a colour that does not exist
    push Not at hc
    obtain ⟨j, hj, hj'⟩ := hc
    have h1 : ∀ m, j ∈ range m → ∫⁻ y, ∏ j ∈ range m, ENNReal.ofReal ((env y).prob x (c j)) ∂P = 0 := fun m hm ↦ by
      have h2 : ∀ y, ∏ j ∈ range m, ENNReal.ofReal ((env y).prob x (c j)) = 0 := fun y ↦
        Finset.prod_eq_zero hm (by rw [(env y).eq_zero _ _ hj', ENNReal.ofReal_zero])
      simp only [h2, lintegral_zero]
    rw [h1 n hj, h1 (n + 1) (Finset.mem_range.2 ((Finset.mem_range.1 hj).trans (Nat.lt_succ_self n))), zero_mul]

/-- The first draws from the urns at distinct vertices are independent. -/
theorem IsRandomEnv.urnLaw_forall_eq_prod (h : IsRandomEnv P env) (W : Finset V) (m : V → ℕ)
    (c : V → ℕ → V) : urnLaw P env {d | ∀ v ∈ W, ∀ j < m v, d (v, j) = c v j} =
      ∏ v ∈ W, urnLaw P env {d | ∀ j < m v, d (v, j) = c v j} := by
  rw [urnLaw_forall_eq h.measurable]
  simp only [urnLaw_forall_eq_single h.measurable]
  have hm : ∀ v, Measurable fun y : V → ℝ ↦ ∏ j ∈ range (m v), ENNReal.ofReal (y (c v j)) := fun v ↦
    Finset.measurable_fun_prod _ fun j _ ↦ (measurable_pi_apply _).ennreal_ofReal
  exact lintegral_prod_eq_prod_lintegral_of_indepFun W
    (fun v x ↦ ∏ j ∈ range (m v), ENNReal.ofReal ((env x).prob v (c v j))) (h.indep.comp _ hm)
    fun v ↦ (hm v).comp (h.measurable_vector v)

/-- **The urns at distinct vertices are independent.** -/
theorem IsRandomEnv.iIndepFun_draws (h : IsRandomEnv P env) :
    iIndepFun (fun (v : V) (d : V × ℕ → V) (n : ℕ) ↦ d (v, n)) (urnLaw P env) := by
  have := T.countable
  have hm : ∀ v, Measurable fun (d : V × ℕ → V) (n : ℕ) ↦ d (v, n) := fun v ↦
    measurable_pi_iff.2 fun n ↦ measurable_pi_apply _
  refine iIndepSets.iIndep (fun v ↦ (hm v).comap_le)
    (fun v ↦ Set.preimage (fun d n ↦ d (v, n)) '' {S | ∃ a n, S = cyl a n}) (fun v ↦ isPiSystem_cyl.comap _)
    (fun v ↦ (congrArg (MeasurableSpace.comap _) generateFrom_cyl).trans MeasurableSpace.comap_generateFrom) ?_
  rw [iIndepSets_iff]
  intro W f hf
  have h1 : ∀ v, ∃ (a : ℕ → V) (n : ℕ), v ∈ W → f v = {d | ∀ j < n + 1, d (v, j) = a j} := fun v ↦ by
    by_cases hv : v ∈ W
    · obtain ⟨_, ⟨a, n, rfl⟩, h2⟩ := hf v hv
      refine ⟨a, n, fun _ ↦ h2.symm.trans ?_⟩
      ext d
      simp only [Set.mem_preimage, mem_cyl, Set.mem_ofPred_eq, Nat.lt_succ_iff]
    · exact ⟨fun _ ↦ T.root, 0, fun h2 ↦ absurd h2 hv⟩
  choose a n han using h1
  have h2 : ⋂ v ∈ W, f v = {d | ∀ v ∈ W, ∀ j < n v + 1, d (v, j) = a v j} := by
    ext d
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact forall₂_congr fun v hv ↦ by rw [han v hv, Set.mem_ofPred_eq]
  rw [h2, h.urnLaw_forall_eq_prod W (fun v ↦ n v + 1) a]
  exact Finset.prod_congr rfl fun v hv ↦ by rw [han v hv]

/-! ### The reconstruction of the walk -/

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
open scoped Classical in
/-- The walk that is reconstructed from the draws `d`: it starts at the root, and after the visit number `n` to `x` it
moves to the vertex that is given by the draw number `n` from the urn at `x`. -/
noncomputable def urnWalk (T : RootedTree V) (d : V × ℕ → V) : ℕ → V
  | 0 => T.root
  | n + 1 => d (urnWalk T d n, ∑ j : Fin n, if urnWalk T d j = urnWalk T d n then 1 else 0)
termination_by n => n
decreasing_by
  all_goals
    try have := j.2
    omega

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem urnWalk_zero (d : V × ℕ → V) : urnWalk T d 0 = T.root := by rw [urnWalk]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
theorem urnWalk_succ (d : V × ℕ → V) (n : ℕ) :
    urnWalk T d (n + 1) = d (urnWalk T d n, visitCount (urnWalk T d) (urnWalk T d n) n) := by
  classical
  rw [urnWalk, visitCount, Nat.count_eq_card_filter_range, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun j ↦ if urnWalk T d j = urnWalk T d n then 1 else 0)]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The walk follows the path `b` up to time `n` if and only if the draws are those which are given by `b`. -/
theorem urnWalk_mem_cyl_iff {d : V × ℕ → V} {b : ℕ → V} (h0 : b 0 = T.root) (n : ℕ) :
    urnWalk T d ∈ cyl b n ↔ ∀ k < n, d (b k, visitCount b (b k) k) = b (k + 1) := by
  induction n with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, iff_true]
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [urnWalk_zero, h0]
  | succ n ih =>
    have h1 : urnWalk T d ∈ cyl b n → urnWalk T d (n + 1) = d (b n, visitCount b (b n) n) := fun h2 ↦ by
      rw [urnWalk_succ, h2 n le_rfl, visitCount_congr fun k hk ↦ h2 k hk.le]
    rw [cyl_succ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h2, h3⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact ih.1 h2 k hk
      · rw [← h1 h2, h3]
    · intro h2
      have h3 := ih.2 fun k hk ↦ h2 k (hk.trans (Nat.lt_succ_self n))
      exact ⟨h3, by rw [h1 h3, h2 n (Nat.lt_succ_self n)]⟩

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The draws which are given by a path, ordered by the urns. -/
theorem forall_draw_iff {d : V × ℕ → V} {b : ℕ → V} {n : ℕ} {W : Finset V} (hW : ∀ k < n, b k ∈ W) :
    (∀ k < n, d (b k, visitCount b (b k) k) = b (k + 1)) ↔
      ∀ v ∈ W, ∀ j < visitCount b v n, d (v, j) = exitVertex b v j := by
  constructor
  · intro h v _ j hj
    obtain ⟨k, hk, rfl, rfl⟩ := exists_of_lt_visitCount hj
    rw [h k hk, exitVertex_visitCount]
  · intro h k hk
    rw [h (b k) (hW k hk) _ (visitCount_lt b hk), exitVertex_visitCount]

theorem measurable_urnWalk (T : RootedTree V) : Measurable (urnWalk T) := by
  classical
  have := T.countable
  refine measurable_pi_iff.2 fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp only [urnWalk_zero]
      exact measurable_const
    | succ n =>
      -- the vertex and the number of the draw
      have h1 : Measurable fun d : V × ℕ → V ↦
          (urnWalk T d n, ∑ j : Fin n, if urnWalk T d j = urnWalk T d n then 1 else 0) := by
        refine (ih n (Nat.lt_succ_self n)).prodMk (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
        exact Measurable.ite (measurableSet_eq_fun (ih j (j.2.trans (Nat.lt_succ_self n)))
          (ih n (Nat.lt_succ_self n))) measurable_const measurable_const
      have h2 : Measurable fun p : (V × ℕ → V) × (V × ℕ) ↦ p.1 p.2 :=
        measurable_from_prod_countable_left fun i ↦ measurable_pi_apply i
      have h3 : (fun d ↦ urnWalk T d (n + 1)) = (fun p : (V × ℕ → V) × (V × ℕ) ↦ p.1 p.2) ∘ fun d ↦
          (d, urnWalk T d n, ∑ j : Fin n, if urnWalk T d j = urnWalk T d n then 1 else 0) := by
        funext d
        rw [urnWalk]
        rfl
      rw [h3]
      exact h2.comp (measurable_id.prodMk h1)

/-- For a given environment `ω` the walk that is reconstructed from independent draws with the distributions `ω_x` is the
random walk in the environment `ω`. -/
theorem Env.map_urnWalk (ω : Env T) : ω.drawLaw.map (urnWalk T) = ω.law T.root := by
  classical
  have := T.countable
  have := Measure.isProbabilityMeasure_map (μ := ω.drawLaw) (measurable_urnWalk T).aemeasurable
  refine ext_of_cyl fun b n ↦ ?_
  rw [Measure.map_apply (measurable_urnWalk T) (measurableSet_cyl b n)]
  by_cases h0 : b 0 = T.root
  · set F : Finset (V × ℕ) := (range n).image fun k ↦ (b k, visitCount b (b k) k) with hF
    have h1 : urnWalk T ⁻¹' cyl b n = {d | ∀ i ∈ F, d i = exitVertex b i.1 i.2} := by
      ext d
      rw [Set.mem_preimage, urnWalk_mem_cyl_iff h0]
      simp only [hF, Set.mem_ofPred_eq, Finset.forall_mem_image, Finset.mem_range, exitVertex_visitCount]
    rw [h1, ω.drawLaw_forall_eq, ω.law_cyl h0, hF, Finset.prod_image (visitCount_injOn b).injOn]
    simp only [exitVertex_visitCount]
  · rw [ω.law_cyl_of_ne h0]
    have h1 : urnWalk T ⁻¹' cyl b n = ∅ := by
      ext d
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h2 ↦ h0 ((h2 0 (Nat.zero_le n)).symm.trans (urnWalk_zero d))
    rw [h1, measure_empty]

/-- For a random environment the walk that is reconstructed from the draws has the annealed law of the random walk. -/
theorem map_urnWalk_urnLaw (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) :
    (urnLaw P env).map (urnWalk T) = annealedLaw P env T.root := by
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply (measurable_urnWalk T) hE, urnLaw_apply h (measurable_urnWalk T hE),
    annealedLaw_apply h _ hE]
  exact lintegral_congr fun x ↦ by rw [← (env x).map_urnWalk, Measure.map_apply (measurable_urnWalk T) hE]

/-- **The walk that is reconstructed from the urns has the transition law (8).** -/
theorem IsDirichletEnv.map_urnWalk_cyl_succ (h : IsDirichletEnv P env (errwParam T δ)) (hδ : ∀ v, 0 < δ v)
    {b : ℕ → V} (h0 : b 0 = T.root) (n : ℕ) :
    (urnLaw P env).map (urnWalk T) (cyl b (n + 1)) =
      (urnLaw P env).map (urnWalk T) (cyl b n) * ENNReal.ofReal (errwProb T δ b n (b (n + 1))) := by
  classical
  simp only [Measure.map_apply (measurable_urnWalk T) (measurableSet_cyl _ _)]
  -- a path whose steps up to time `n` lead to neighbours
  have key : ∀ n, (∀ k < n, b (k + 1) ∈ T.nbrs (b k)) → urnLaw P env (urnWalk T ⁻¹' cyl b (n + 1)) =
      urnLaw P env (urnWalk T ⁻¹' cyl b n) * ENNReal.ofReal (errwProb T δ b n (b (n + 1))) := by
    intro n hb
    set W : Finset V := (range (n + 1)).image b with hW
    have hbW : ∀ k < n + 1, b k ∈ W := fun k hk ↦ Finset.mem_image_of_mem b (Finset.mem_range.2 hk)
    -- the draws from the urn at `v` up to time `m`
    set U : V → ℕ → ℝ≥0∞ := fun v m ↦ urnLaw P env {d | ∀ j < m, d (v, j) = exitVertex b v j} with hU
    have h1 : ∀ m ≤ n + 1, urnLaw P env (urnWalk T ⁻¹' cyl b m) = ∏ v ∈ W, U v (visitCount b v m) := by
      intro m hm
      rw [← h.toIsRandomEnv.urnLaw_forall_eq_prod W (fun v ↦ visitCount b v m) (exitVertex b)]
      congr 1
      ext d
      rw [Set.mem_preimage, urnWalk_mem_cyl_iff h0,
        forall_draw_iff fun k hk ↦ hbW k (hk.trans_le hm), Set.mem_ofPred_eq]
    have hn := hbW n (Nat.lt_succ_self n)
    rw [h1 _ le_rfl, h1 n (Nat.le_succ n), ← Finset.mul_prod_erase W _ hn, ← Finset.mul_prod_erase W _ hn]
    -- only the urn at `b_n` is used at time `n`
    have h2 : ∀ v ∈ W.erase (b n), U v (visitCount b v (n + 1)) = U v (visitCount b v n) := fun v hv ↦ by
      rw [visitCount_succ, if_neg (Finset.ne_of_mem_erase hv).symm, add_zero]
    have h3 := h.isPolyaUrn hδ (b n) (exitVertex b (b n)) (visitCount b (b n) n)
    rw [exitVertex_visitCount] at h3
    have h4 : U (b n) (visitCount b (b n) (n + 1)) =
        U (b n) (visitCount b (b n) n) * ENNReal.ofReal (errwProb T δ b n (b (n + 1))) := by
      rw [visitCount_succ, if_pos rfl]
      refine h3.trans ?_
      congr 2
      rw [errwProb]
      split_ifs with h5
      · rw [urnWeight_exitVertex h0 hb h5, Finset.sum_congr rfl fun y hy ↦ urnWeight_exitVertex h0 hb hy]
      · rfl
    rw [Finset.prod_congr rfl h2, h4]
    ring
  by_cases hb : ∀ k < n, b (k + 1) ∈ T.nbrs (b k)
  · exact key n hb
  · -- a path with a jump has the probability zero
    push Not at hb
    have h1 : ∃ k, b (k + 1) ∉ T.nbrs (b k) := ⟨_, hb.choose_spec.2⟩
    have h2 : Nat.find h1 < n := lt_of_le_of_lt (Nat.find_min' h1 hb.choose_spec.2) hb.choose_spec.1
    have h3 := key (Nat.find h1) fun k hk ↦ not_not.1 (Nat.find_min h1 hk)
    rw [errwProb, if_neg (Nat.find_spec h1), ENNReal.ofReal_zero, mul_zero] at h3
    have h4 : ∀ m, Nat.find h1 < m → urnLaw P env (urnWalk T ⁻¹' cyl b m) = 0 := fun m hm ↦ by
      have h5 : cyl b m ⊆ cyl b (Nat.find h1 + 1) := fun x hx k hk ↦ hx k (hk.trans hm)
      exact measure_mono_null (Set.preimage_mono h5) h3
    rw [h4 (n + 1) (h2.trans (Nat.lt_succ_self n)), h4 n h2, zero_mul]

/-! ### Lemma 6.1 -/

/-- The transition law (8) for the annealed law of the random walk in the Dirichlet environment (59). -/
theorem IsDirichletEnv.annealedLaw_cyl_succ (h : IsDirichletEnv P env (errwParam T δ)) (hδ : ∀ v, 0 < δ v)
    {b : ℕ → V} (h0 : b 0 = T.root) (n : ℕ) : annealedLaw P env T.root (cyl b (n + 1)) =
      annealedLaw P env T.root (cyl b n) * ENNReal.ofReal (errwProb T δ b n (b (n + 1))) := by
  have h1 := h.map_urnWalk_cyl_succ hδ h0 n
  rwa [map_urnWalk_urnLaw h.measurable] at h1

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {Y : ℕ → Ω' → V}
  [IsProbabilityMeasure P]

/-- **Lemma 6.1.** The edge-reinforced random walk is a random walk in the Dirichlet random environment (59): its law is
the annealed law of the walk in this environment. The walk that is reconstructed from the urns has the same transition
law (8), and for a given environment it is the random walk in this environment. -/
theorem IsERRW.map_eq_annealedLaw (hY : IsERRW T δ μ Y) (hδ : ∀ v, 0 < δ v)
    (henv : IsDirichletEnv P env (errwParam T δ)) :
    μ.map (fun x n ↦ Y n x) = annealedLaw P env T.root := by
  have := T.countable
  have hYm : Measurable fun x n ↦ Y n x := measurable_pi_iff.2 hY.measurable
  have := Measure.isProbabilityMeasure_map (μ := μ) hYm.aemeasurable
  have := isProbabilityMeasure_annealedLaw (P := P) henv.measurable T.root
  have hstart : ∀ᵐ x ∂annealedLaw P env T.root, x 0 = T.root :=
    ae_annealedLaw henv.measurable (Env.measurableSet_setOf_eq 0 T.root)
      (Eventually.of_forall fun x ↦ (env x).law_ae_zero T.root)
  have hstart' : ∀ᵐ x ∂μ.map (fun x n ↦ Y n x), x 0 = T.root :=
    (ae_map_iff hYm.aemeasurable (Env.measurableSet_setOf_eq 0 T.root)).2 hY.start
  -- a law on the paths from the root is determined by the transition law
  have hzero : ∀ {ν : Measure (ℕ → V)} [IsProbabilityMeasure ν], (∀ᵐ x ∂ν, x 0 = T.root) → ∀ {b : ℕ → V},
      b 0 = T.root → ν (cyl b 0) = 1 := fun {ν} _ hν {b} h0 ↦ by
    have h1 : (cyl b 0)ᶜ ⊆ {x | ¬x 0 = T.root} := fun x hx hx' ↦ hx fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      rw [h0]
      exact hx'
    exact (prob_compl_eq_zero_iff (measurableSet_cyl b 0)).1 (measure_mono_null h1 hν)
  refine ext_of_cyl fun b n ↦ ?_
  by_cases h0 : b 0 = T.root
  · induction n with
    | zero => rw [hzero hstart' h0, hzero hstart h0]
    | succ n ih =>
      rw [map_cyl_succ_of_condProb hY.measurable hY.start (fun b b' n y h ↦ errwProb_congr h y) hY.step h0 n,
        henv.annealedLaw_cyl_succ hδ h0 n, ih]
  · have h1 : cyl b n ⊆ {x | ¬x 0 = T.root} := fun x hx h2 ↦ h0 ((hx 0 (Nat.zero_le n)).symm.trans h2)
    rw [measure_mono_null h1 hstart', measure_mono_null h1 hstart]

/-- A property which holds almost surely for the walk in almost every Dirichlet environment holds almost
surely for the edge-reinforced random walk. -/
theorem IsERRW.ae_of_ae_env (hY : IsERRW T δ μ Y) (hδ : ∀ v, 0 < δ v)
    (henv : IsDirichletEnv P env (errwParam T δ)) {p : (ℕ → V) → Prop} (hp : MeasurableSet {y | p y})
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂(env x).law T.root, p y) : ∀ᵐ x ∂μ, p fun n ↦ Y n x := by
  have hYm : Measurable fun x n ↦ Y n x := measurable_pi_iff.2 hY.measurable
  have h1 := ae_annealedLaw henv.measurable hp h
  rw [← hY.map_eq_annealedLaw hδ henv] at h1
  exact ae_of_ae_map hYm.aemeasurable h1

end RWRETrees
