module

public import RWRETrees.Walk.ReturnTime

/-! # Conditioned random walks

* `hitTime W`: the hitting time `τ_W = inf {n ≥ 0 : X_n ∈ W}`.
* `Env.doob ω W h`: the environment `ω̃` in (18), the Doob transform of `ω` for the event that `W` is
  reached.
* `Env.cond_law_eq_doob_law`: Proposition 2.6. Up to time `τ_W`, the walk in the environment `ω`
  conditioned on `τ_W < ∞` has the law of the walk in the environment `ω̃`.
* `Env.IsStronglyTransient`, `Env.IsWeaklyTransient`: strong and weak transience.
* `Env.isStronglyTransient_iff`: Proposition 2.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Preorder
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*}

/-- The hitting time `τ_W = inf {n ≥ 0 : x_n ∈ W}`. -/
noncomputable def hitTime (W : Set V) (x : ℕ → V) : ℕ∞ := ⨅ (n : ℕ) (_ : x n ∈ W), (n : ℕ∞)

theorem hitTime_le_iff {W : Set V} {x : ℕ → V} {n : ℕ} :
    hitTime W x ≤ n ↔ ∃ i ≤ n, x i ∈ W := by
  rw [hitTime]
  constructor
  · intro h
    by_contra! h'
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (n : ℕ) (_ : x n ∈ W), (n : ℕ∞) := by
      refine le_iInf₂ fun i hi ↦ ?_
      have : ¬i ≤ n := fun hin ↦ h' i hin hi
      exact_mod_cast (by omega : n + 1 ≤ i)
    have h2 := h1.trans h
    have h3 : n + 1 ≤ n := by exact_mod_cast h2
    omega
  · rintro ⟨i, hi, hiW⟩
    exact (iInf₂_le i hiW).trans (by exact_mod_cast hi)

theorem hitTime_lt_top_iff {W : Set V} {x : ℕ → V} : hitTime W x < ⊤ ↔ ∃ n, x n ∈ W := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h.ne
    obtain ⟨i, -, hi⟩ := hitTime_le_iff.1 (show hitTime W x ≤ (n : ℕ∞) from hn.symm.le)
    exact ⟨i, hi⟩
  · rintro ⟨n, hn⟩
    exact (iInf₂_le n hn).trans_lt (WithTop.coe_lt_top _)

theorem setOf_hitTime_lt_top (W : Set V) : {x : ℕ → V | hitTime W x < ⊤} = hitSet W ∅ := by
  ext x
  rw [Set.mem_ofPred_eq, hitTime_lt_top_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn, fun _ _ ↦ Set.notMem_empty _⟩, fun ⟨n, hn, _⟩ ↦ ⟨n, hn⟩⟩

/-- The `σ`-field `ℱ_n = σ(X_0, …, X_n)`. -/
@[reducible] def pastField (V : Type*) [MeasurableSpace V] (n : ℕ) : MeasurableSpace (ℕ → V) :=
  MeasurableSpace.comap (fun (x : ℕ → V) (i : Iic n) ↦ x i) inferInstance

theorem pastField_le [MeasurableSpace V] (n : ℕ) : pastField V n ≤ MeasurableSpace.pi :=
  Measurable.comap_le (measurable_frestrictLe (X := fun _ : ℕ ↦ V) n)

namespace Env

variable {T : RootedTree V} [MeasurableSpace V] [DiscreteMeasurableSpace V] (ω : Env T)

open scoped Classical in
/-- The Doob transform `ω̃` of the environment `ω` in (18). -/
noncomputable def doob (W : Set V) (h : ∀ v ∉ W, 0 < ω.hit W ∅ v) : Env T where
  prob v u := if v ∈ W ∧ u ∉ W then ω.prob v u else ω.hit W ∅ u / ω.hit W ∅ v * ω.prob v u
  nonneg v u := by
    split_ifs
    · exact ω.nonneg v u
    · exact mul_nonneg (div_nonneg (ω.hit_nonneg _) (ω.hit_nonneg _)) (ω.nonneg v u)
  eq_zero v u hu := by
    rw [ω.eq_zero v u hu, mul_zero, ite_self]
  sum_eq_one v := by
    by_cases hv : v ∈ W
    · rw [← ω.sum_eq_one v]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu
      · rfl
      · have hu' : u ∈ W := by
          by_contra h'
          exact hu ⟨hv, h'⟩
        rw [ω.hit_eq_one hu' (Set.notMem_empty _), ω.hit_eq_one hv (Set.notMem_empty _), div_one,
          one_mul]
    · have h1 : ∀ u, (if v ∈ W ∧ u ∉ W then ω.prob v u else ω.hit W ∅ u / ω.hit W ∅ v * ω.prob v u) =
          ω.prob v u * ω.hit W ∅ u / ω.hit W ∅ v := fun u ↦ by
        rw [if_neg fun h' ↦ hv h'.1]
        ring
      simp only [h1]
      rw [← Finset.sum_div, ← ω.hit_eq_sum hv (Set.notMem_empty _)]
      exact div_self (h v hv).ne'

variable {ω} {W : Set V} {h : ∀ v ∉ W, 0 < ω.hit W ∅ v}

theorem hit_pos_of_pos_off (h : ∀ v ∉ W, 0 < ω.hit W ∅ v) (v : V) : 0 < ω.hit W ∅ v := by
  by_cases hv : v ∈ W
  · rw [ω.hit_eq_one hv (Set.notMem_empty _)]
    exact zero_lt_one
  · exact h v hv

theorem doob_prob_of_mem {v u : V} (hv : v ∈ W) : (ω.doob W h).prob v u = ω.prob v u := by
  classical
  change (if v ∈ W ∧ u ∉ W then ω.prob v u else ω.hit W ∅ u / ω.hit W ∅ v * ω.prob v u) = _
  split_ifs with hu
  · rfl
  · have hu' : u ∈ W := by
      by_contra h'
      exact hu ⟨hv, h'⟩
    rw [ω.hit_eq_one hu' (Set.notMem_empty _), ω.hit_eq_one hv (Set.notMem_empty _), div_one,
      one_mul]

theorem doob_prob_of_notMem {v u : V} (hv : v ∉ W) :
    (ω.doob W h).prob v u = ω.hit W ∅ u / ω.hit W ∅ v * ω.prob v u := by
  classical
  exact if_neg fun h' ↦ hv h'.1

theorem doob_pos (hω : ω.Pos) : (ω.doob W h).Pos := by
  intro v u hu
  by_cases hv : v ∈ W
  · rw [doob_prob_of_mem hv]
    exact hω v u hu
  · rw [doob_prob_of_notMem hv]
    exact mul_pos (div_pos (hit_pos_of_pos_off h u) (h v hv)) (hω v u hu)

/-- The probability of a path which does not visit `W` before its last vertex. -/
theorem law_cyl_eq_doob (v : V) (a : ℕ → V) (n : ℕ) (ha : ∀ i < n, a i ∉ W) :
    ω.law v (cyl a n) * ENNReal.ofReal (ω.hit W ∅ (a n)) =
      ENNReal.ofReal (ω.hit W ∅ v) * (ω.doob W h).law v (cyl a n) := by
  induction n with
  | zero =>
    by_cases h0 : a 0 = v
    · rw [law, law, chainLaw_cyl_zero_self _ v a h0, chainLaw_cyl_zero_self _ v a h0, h0, one_mul,
        mul_one]
    · rw [law, law, chainLaw_cyl_zero _ v a h0, chainLaw_cyl_zero _ v a h0, zero_mul, mul_zero]
  | succ n ih =>
    have hn := ha n n.lt_succ_self
    have hpos := h _ hn
    have h1 : ENNReal.ofReal (ω.prob (a n) (a (n + 1))) * ENNReal.ofReal (ω.hit W ∅ (a (n + 1))) =
        ENNReal.ofReal (ω.hit W ∅ (a n)) *
          ENNReal.ofReal ((ω.doob W h).prob (a n) (a (n + 1))) := by
      rw [doob_prob_of_notMem hn, ← ENNReal.ofReal_mul (ω.nonneg _ _),
        ← ENNReal.ofReal_mul hpos.le]
      congr 1
      field_simp
    rw [law_cyl_succ, law_cyl_succ, mul_assoc, h1, ← mul_assoc,
      ih fun i hi ↦ ha i (hi.trans n.lt_succ_self), mul_assoc]

/-- The identity of Proposition 2.6 on the event `τ_W = n`. -/
theorem law_inter_hitTime_eq (v : V) {B : Set (ℕ → V)} {n : ℕ}
    (hB : MeasurableSet[pastField V n] B) (hBn : ∀ x ∈ B, x n ∈ W ∧ ∀ i < n, x i ∉ W) :
    ω.law v B = ENNReal.ofReal (ω.hit W ∅ v) * (ω.doob W h).law v B := by
  have := T.countable
  obtain ⟨S, hS, rfl⟩ := hB
  have hmeas : Measurable (fun (x : ℕ → V) (i : Iic n) ↦ x i) :=
    measurable_frestrictLe (X := fun _ : ℕ ↦ V) n
  rw [← Measure.map_apply hmeas hS, ← Measure.map_apply hmeas hS,
    ← Measure.tsum_indicator_apply_singleton _ _ hS, ← Measure.tsum_indicator_apply_singleton _ _ hS,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ S
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs,
      Measure.map_apply hmeas (measurableSet_singleton _),
      Measure.map_apply hmeas (measurableSet_singleton _)]
    classical
    set a : ℕ → V := fun i ↦ if hi : i ≤ n then s ⟨i, mem_Iic.2 hi⟩ else v with ha
    have has : (fun i : Iic n ↦ a i) = s := by
      funext i
      have hi : (i : ℕ) ≤ n := mem_Iic.1 i.2
      simp only [ha, hi, dite_true]
    have hcyl : (fun (x : ℕ → V) (i : Iic n) ↦ x i) ⁻¹' {s} = cyl a n := by
      rw [cyl_eq_preimage, ← has]
      rfl
    obtain ⟨h1, h2⟩ := hBn a (show (fun i : Iic n ↦ a i) ∈ S by rwa [has])
    have h3 := law_cyl_eq_doob (h := h) v a n h2
    rwa [ω.hit_eq_one h1 (Set.notMem_empty _), ENNReal.ofReal_one, mul_one, ← hcyl] at h3
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]

/-- The identity of Proposition 2.6 on the event `τ_W < ∞`. -/
theorem law_inter_hitSet_eq (v : V) {B : Set (ℕ → V)}
    (hB : ∀ n : ℕ, MeasurableSet[pastField V n] (B ∩ {x | hitTime W x ≤ n})) :
    ω.law v (B ∩ hitSet W ∅) =
      ENNReal.ofReal (ω.hit W ∅ v) * (ω.doob W h).law v (B ∩ hitSet W ∅) := by
  -- the event `τ_W = n`
  set E : ℕ → Set (ℕ → V) := fun n ↦ {x | x n ∈ W ∧ ∀ i < n, x i ∉ W} with hE
  have hE' : ∀ n, MeasurableSet[pastField V n] (E n) := by
    intro n
    have : E n = (fun (x : ℕ → V) (i : Iic n) ↦ x i) ⁻¹'
        {s | s ⟨n, mem_Iic.2 le_rfl⟩ ∈ W ∧ ∀ i : Iic n, (i : ℕ) < n → s i ∉ W} := by
      ext x
      simp only [hE, Set.mem_ofPred_eq, Set.mem_preimage]
      exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ h i hi,
        fun h i hi ↦ h ⟨i, mem_Iic.2 hi.le⟩ hi⟩
    rw [this]
    have := T.countable
    exact ⟨_, .of_discrete, rfl⟩
  have hBE : ∀ n, MeasurableSet[pastField V n] (B ∩ E n) := by
    intro n
    have : B ∩ E n = (B ∩ {x | hitTime W x ≤ n}) ∩ E n := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hitTime_le_iff.2 ⟨n, le_rfl, h2.1⟩⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [this]
    exact (hB n).inter (hE' n)
  have hunion : B ∩ hitSet W ∅ = ⋃ n, B ∩ E n := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_and_left, hE, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨i, hi, _⟩ ↦ ?_, fun ⟨n, hn, _⟩ ↦
      ⟨n, hn, fun _ _ ↦ Set.notMem_empty _⟩⟩
    classical
    exact ⟨Nat.find ⟨i, hi⟩, Nat.find_spec (⟨i, hi⟩ : ∃ i, x i ∈ W),
      fun j hj ↦ Nat.find_min (⟨i, hi⟩ : ∃ i, x i ∈ W) hj⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ B ∩ E n) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨-, h1, h2⟩ ⟨-, h3, h4⟩
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact h4 m hlt h1
    · exact h2 n hlt h3
  rw [hunion, measure_iUnion hdisj fun n ↦ pastField_le n _ (hBE n),
    measure_iUnion hdisj fun n ↦ pastField_le n _ (hBE n), ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n ↦ law_inter_hitTime_eq v (hBE n) fun x hx ↦ hx.2

/-- In the environment `ω̃` the walk reaches `W` almost surely. -/
theorem doob_law_hitSet (v : V) : (ω.doob W h).law v (hitSet W ∅) = 1 := by
  have := T.countable
  have h1 := law_inter_hitSet_eq (h := h) v (B := Set.univ) fun n ↦ by
    rw [Set.univ_inter]
    have : {x : ℕ → V | hitTime W x ≤ n} = (fun (x : ℕ → V) (i : Iic n) ↦ x i) ⁻¹'
        {s | ∃ i, s i ∈ W} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hitTime_le_iff]
      exact ⟨fun ⟨i, hi, hiW⟩ ↦ ⟨⟨i, mem_Iic.2 hi⟩, hiW⟩, fun ⟨i, hiW⟩ ↦ ⟨i, mem_Iic.1 i.2, hiW⟩⟩
    rw [this]
    exact ⟨_, .of_discrete, rfl⟩
  rw [Set.univ_inter] at h1
  have h2 : ω.law v (hitSet W ∅) = ENNReal.ofReal (ω.hit W ∅ v) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hpos := hit_pos_of_pos_off h v
  rw [h2] at h1
  have h3 : ENNReal.ofReal (ω.hit W ∅ v) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hpos
  exact ((ENNReal.mul_right_inj h3 ENNReal.ofReal_ne_top).1 ((mul_one _).trans h1)).symm

theorem doob_hit_eq_one (v : V) : (ω.doob W h).hit W ∅ v = 1 := by
  rw [hit, Measure.real, doob_law_hitSet, ENNReal.toReal_one]

/-- **Proposition 2.6.** The law of the walk in the environment `ω`, conditioned on the event
`τ_W < ∞`, is equal, up to time `τ_W`, to the law of the walk in the environment `ω̃`: the two
probabilities agree for each event `B` in the `σ`-field `ℱ_{τ_W}`. -/
theorem cond_law_eq_doob_law (v : V) {B : Set (ℕ → V)} (_hB : MeasurableSet B)
    (hBn : ∀ n : ℕ, MeasurableSet[pastField V n] (B ∩ {x | hitTime W x ≤ n})) :
    ProbabilityTheory.cond (ω.law v) {x | hitTime W x < ⊤} B = (ω.doob W h).law v B := by
  have hpos := hit_pos_of_pos_off h v
  have h2 : ω.law v (hitSet W ∅) = ENNReal.ofReal (ω.hit W ∅ v) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have h3 : ENNReal.ofReal (ω.hit W ∅ v) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hpos
  rw [setOf_hitTime_lt_top, ProbabilityTheory.cond_apply (measurableSet_hitSet _ _), Set.inter_comm,
    law_inter_hitSet_eq (h := h) v hBn, h2, ← mul_assoc,
    ENNReal.inv_mul_cancel h3 ENNReal.ofReal_ne_top, one_mul]
  exact measure_inter_conull ((prob_compl_eq_zero_iff (measurableSet_hitSet _ _)).2
    (doob_law_hitSet v))

/-! ### Strong transience -/

variable (ω) in
/-- The walk is strongly transient: it is transient and `E_{ω,ρ}[τ⁺ ∣ τ⁺ < ∞] < ∞`. -/
def IsStronglyTransient : Prop := ω.IsTransient ∧
  ∫⁻ x, (returnTime T.root x : ℝ≥0∞)
    ∂ProbabilityTheory.cond (ω.law T.root) {x | returnTime T.root x < ⊤} < ∞

variable (ω) in
/-- The walk is weakly transient: it is transient but not strongly transient. -/
def IsWeaklyTransient : Prop := ω.IsTransient ∧ ¬ω.IsStronglyTransient

variable (ω) in
/-- The environment `ω̃` for `W = {ρ}`. -/
noncomputable def doobRoot (hω : ω.Pos) : Env T := ω.doob {T.root} fun v _ ↦ ω.hitRoot_pos hω v

theorem doobRoot_prob_root (hω : ω.Pos) (u : V) :
    (ω.doobRoot hω).prob T.root u = ω.prob T.root u := doob_prob_of_mem (Set.mem_singleton _)

theorem doobRoot_prob (hω : ω.Pos) {v : V} (hv : v ≠ T.root) (u : V) :
    (ω.doobRoot hω).prob v u = ω.hitRoot u / ω.hitRoot v * ω.prob v u :=
  doob_prob_of_notMem (by simpa using hv)

theorem doobRoot_isRecurrent (hω : ω.Pos) : (ω.doobRoot hω).IsRecurrent :=
  ((ω.doobRoot hω).isRecurrent_iff (doob_pos hω)).2 fun v ↦ doob_hit_eq_one v

/-- The conductances in the environment `ω̃`, for the child `w` of the root on the path to `v`:
`c_ω̃(e) = h_ω(v) h_ω(v⁻¹) / h_ω(w) c_ω(e)`. -/
theorem cond_doobRoot (hω : ω.Pos) {v : V} (hv : v ≠ T.root) :
    (ω.doobRoot hω).cond v =
      ω.hitRoot v * ω.hitRoot (T.parent v) / ω.hitRoot (T.anc v 1) * ω.cond v := by
  induction v using T.induction with
  | root => exact absurd rfl hv
  | step v hv0 ih =>
    have hc := T.mem_children_parent hv0
    by_cases hp : T.parent v = T.root
    · rw [hp] at hc ⊢
      have h1 : T.anc v 1 = v := by
        have := T.level_of_mem_children hc
        rw [T.level_root, zero_add] at this
        rw [← this, T.anc_level]
      rw [cond_of_mem_children _ hc, cond_of_mem_children _ hc, cond_root, cond_root, one_mul,
        one_mul, ratio_of_mem_children_root _ hc, ratio_of_mem_children_root _ hc, h1,
        ω.hitRoot_root, mul_one, div_self (ω.hitRoot_pos hω v).ne', one_mul]
      exact doobRoot_prob_root hω v
    · have h1 : T.anc v 1 = T.anc (T.parent v) 1 := by
        refine T.anc_of_mem_children hc ?_
        have := T.level_pos_iff.2 hp
        omega
      have hpos := ω.hitRoot_pos hω
      have hpp := (hω _ _ (T.parent_mem_nbrs hp)).ne'
      have hr : (ω.doobRoot hω).ratio v =
          ω.hitRoot v / ω.hitRoot (T.parent (T.parent v)) * ω.ratio v := by
        rw [ratio_of_mem_children _ hp hc, ratio_of_mem_children _ hp hc, doobRoot_prob hω hp,
          doobRoot_prob hω hp]
        have := (hpos v).ne'
        have := (hpos (T.parent v)).ne'
        have := (hpos (T.parent (T.parent v))).ne'
        field_simp
      rw [cond_of_mem_children _ hc, cond_of_mem_children _ hc, ih hp, hr, h1]
      have := (hpos (T.parent (T.parent v))).ne'
      have := (hpos (T.anc (T.parent v) 1)).ne'
      field_simp

/-- The event `τ⁺ = n + 1`, in terms of the walk after the first step. -/
theorem law_returnTime_eq (ω : Env T) (n : ℕ) :
    ω.law T.root {x | returnTime T.root x = ((n + 1 : ℕ) : ℕ∞)} =
      ∑ w ∈ T.nbrs T.root, ENNReal.ofReal (ω.prob T.root w) *
        ω.law w {x | x n = T.root ∧ ∀ i < n, x i ≠ T.root} := by
  have h1 : {x : ℕ → V | returnTime T.root x = ((n + 1 : ℕ) : ℕ∞)} =
      {x | x (n + 1) = T.root ∧ ∀ i < n, x (i + 1) ≠ T.root} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      have h2 : (n : ℕ∞) < returnTime T.root x := by
        rw [hx]
        exact_mod_cast n.lt_succ_self
      have h3 : ¬((n + 1 : ℕ) : ℕ∞) < returnTime T.root x := by rw [hx]; exact lt_irrefl _
      rw [lt_returnTime_iff] at h2 h3
      push Not at h3
      obtain ⟨i, hi1, hi, hir⟩ := h3
      have : i = n + 1 := by
        by_contra hne
        exact h2 i hi1 (by omega) hir
      exact ⟨this ▸ hir, fun j hj ↦ h2 (j + 1) (by omega) (by omega)⟩
    · rintro ⟨hx, hlt⟩
      refine le_antisymm (iInf₂_le (n + 1) ⟨by omega, hx⟩) ?_
      have h2 : (n : ℕ∞) < returnTime T.root x := lt_returnTime_iff.2 fun i hi1 hi ↦ by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact hlt j (by omega)
      have := Order.add_one_le_of_lt h2
      exact_mod_cast this
  have hmeas : MeasurableSet {x : ℕ → V | x (n + 1) = T.root ∧ ∀ i < n, x (i + 1) ≠ T.root} := by
    have : {x : ℕ → V | x (n + 1) = T.root ∧ ∀ i < n, x (i + 1) ≠ T.root} =
        {x | x (n + 1) = T.root} ∩ ⋂ i ∈ Finset.range n, {x : ℕ → V | x (i + 1) = T.root}ᶜ := by
      ext x
      simp
    rw [this]
    exact (measurableSet_setOf_eq _ _).inter
      (Finset.measurableSet_biInter _ fun i _ ↦ (measurableSet_setOf_eq _ _).compl)
  rw [h1, ω.law_apply _ hmeas]
  rfl

theorem lintegral_returnTime_lt_top (μ : Measure (ℕ → V)) (a : V) :
    ∫⁻ x in {x | returnTime a x < ⊤}, (returnTime a x : ℝ≥0∞) ∂μ =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * μ {x | returnTime a x = ((n + 1 : ℕ) : ℕ∞)} := by
  have hmeas : ∀ n : ℕ, MeasurableSet {x : ℕ → V | returnTime a x = ((n + 1 : ℕ) : ℕ∞)} := by
    intro n
    have : {x : ℕ → V | returnTime a x = ((n + 1 : ℕ) : ℕ∞)} =
        {x | (n : ℕ∞) < returnTime a x} \ {x | ((n + 1 : ℕ) : ℕ∞) < returnTime a x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      constructor
      · intro hx
        rw [hx]
        exact ⟨by exact_mod_cast n.lt_succ_self, le_rfl⟩
      · rintro ⟨h1, h2⟩
        exact le_antisymm h2 (by exact_mod_cast Order.add_one_le_of_lt h1)
    rw [this]
    exact (measurableSet_lt_returnTime a n).diff (measurableSet_lt_returnTime a (n + 1))
  have hunion : {x : ℕ → V | returnTime a x < ⊤} =
      ⋃ n : ℕ, {x | returnTime a x = ((n + 1 : ℕ) : ℕ∞)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hx.ne
      have h0 : ((0 : ℕ) : ℕ∞) < returnTime a x := lt_returnTime_iff.2 fun i hi1 hi ↦ by omega
      have hk0 : 0 < k := by
        have : ((0 : ℕ) : ℕ∞) < (k : ℕ∞) := h0.trans_eq hk.symm
        exact_mod_cast this
      exact ⟨k - 1, by rw [Nat.sub_add_cancel hk0]; exact hk.symm⟩
    · rintro ⟨n, hn⟩
      rw [hn]
      exact WithTop.coe_lt_top _
  rw [hunion, lintegral_iUnion hmeas]
  · refine tsum_congr fun n ↦ ?_
    rw [setLIntegral_congr_fun (g := fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) (hmeas n) fun x hx ↦ by
      rw [Set.mem_ofPred_eq] at hx
      simp only [hx]
      exact ENat.toENNReal_coe _, setLIntegral_const]
  · intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    rw [Set.mem_ofPred_eq] at hx hx'
    rw [hx] at hx'
    have : m + 1 = n + 1 := by exact_mod_cast hx'
    exact hmn (by omega)

/-- Comparison of the return times in the environments `ω` and `ω̃`. By Proposition 2.6,
`P_{ω,w}(τ = n) = h_ω(w) P_{ω̃,w}(τ = n)`. -/
theorem law_returnTime_eq_doobRoot (hω : ω.Pos) (n : ℕ) :
    ω.law T.root {x | returnTime T.root x = ((n + 1 : ℕ) : ℕ∞)} =
      ∑ w ∈ T.nbrs T.root, ENNReal.ofReal (ω.hitRoot w) * (ENNReal.ofReal (ω.prob T.root w) *
        (ω.doobRoot hω).law w {x | x n = T.root ∧ ∀ i < n, x i ≠ T.root}) := by
  rw [law_returnTime_eq]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [law_inter_hitTime_eq (W := {T.root}) (h := fun v _ ↦ ω.hitRoot_pos hω v) (n := n) w ?_
    fun x hx ↦ ⟨hx.1, fun i hi ↦ hx.2 i hi⟩]
  · change _ * (ENNReal.ofReal (ω.hitRoot w) * _) = _
    rw [mul_left_comm]
    rfl
  · have := T.countable
    refine ⟨{s | s ⟨n, mem_Iic.2 le_rfl⟩ = T.root ∧ ∀ i : Iic n, (i : ℕ) < n → s i ≠ T.root},
      .of_discrete, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ h ⟨i, mem_Iic.2 hi.le⟩ hi, fun h i hi ↦ h i hi⟩

theorem measurableSet_returnTime_lt_top (a : V) :
    MeasurableSet {x : ℕ → V | returnTime a x < ⊤} := by
  have : {x : ℕ → V | returnTime a x < ⊤} = ⋃ n : ℕ, {x | x (n + 1) = a} := by
    ext x
    simp only [Set.mem_ofPred_eq, returnTime_lt_top_iff, Set.mem_iUnion]
    exact ⟨fun ⟨n, h1, h2⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel h1]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n + 1, by omega, hn⟩⟩
  rw [this]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_setOf_eq _ _

theorem IsRecurrent.ae_returnTime_lt_top (hR : ω.IsRecurrent) (a v : V) :
    ∀ᵐ x ∂ω.law v, returnTime a x < ⊤ := by
  filter_upwards [hR v] with x hx
  obtain ⟨n, hn, hn'⟩ := (frequently_atTop.1 (hx a)) 1
  exact returnTime_lt_top_iff.2 ⟨n, hn, hn'⟩

theorem IsRecurrent.meanReturn_eq (hR : ω.IsRecurrent) (a : V) : ω.meanReturn a =
    ∫⁻ x in {x | returnTime a x < ⊤}, (returnTime a x : ℝ≥0∞) ∂ω.law a := by
  have h : (ω.law a).restrict {x | returnTime a x < ⊤} = ω.law a :=
    Measure.restrict_eq_self_of_ae_mem (hR.ae_returnTime_lt_top a a)
  rw [meanReturn, h]

theorem lintegral_cond_lt_top_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : Set Ω} (hs : μ s ≠ 0) (f : Ω → ℝ≥0∞) :
    ∫⁻ x, f x ∂ProbabilityTheory.cond μ s < ∞ ↔ ∫⁻ x in s, f x ∂μ < ∞ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  constructor
  · intro h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))] at h
    exact lt_irrefl _ h
  · exact fun h ↦ ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hs)) h

theorem mul_lt_top_iff_of_pos {a b : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) : a * b < ∞ ↔ b < ∞ := by
  constructor
  · intro h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top ha] at h
    exact lt_irrefl _ h
  · exact fun h ↦ ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ha') h

/-- The probability of a return to the root is positive. -/
theorem law_returnTime_lt_top_ne_zero (hω : ω.Pos) :
    ω.law T.root {x | returnTime T.root x < ⊤} ≠ 0 := by
  obtain ⟨u, hu⟩ := ω.nbrs_nonempty T.root
  have h1 := ω.law_apply T.root (measurableSet_returnTime_lt_top T.root)
  have h2 : consPath T.root ⁻¹' {x | returnTime T.root x < ⊤} = hitSet {T.root} ∅ := by
    ext x
    rw [Set.mem_preimage, Set.mem_ofPred_eq, returnTime_lt_top_iff]
    exact ⟨fun ⟨n, h1, h2⟩ ↦ ⟨n - 1, by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact h2, fun _ _ ↦ Set.notMem_empty _⟩, fun ⟨n, hn, _⟩ ↦ ⟨n + 1, by omega, hn⟩⟩
  rw [h1]
  intro h0
  refine (mul_ne_zero ?_ ?_) (Finset.sum_eq_zero_iff.1 h0 u hu)
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hω _ _ hu
  · rw [h2]
    intro h3
    have h4 := ω.hitRoot_pos hω u
    rw [hitRoot, hit, Measure.real, h3, ENNReal.toReal_zero] at h4
    exact lt_irrefl _ h4

/-- The conditional expectation of `τ⁺` in the environment `ω` is finite if and only if the
expectation of `τ⁺` in the environment `ω̃` is finite. -/
theorem lintegral_returnTime_lt_top_iff (hω : ω.Pos) :
    ∫⁻ x in {x | returnTime T.root x < ⊤}, (returnTime T.root x : ℝ≥0∞) ∂ω.law T.root < ∞ ↔
      (ω.doobRoot hω).meanReturn T.root < ∞ := by
  have hpos := ω.hitRoot_pos hω
  obtain ⟨u, hu, hmin⟩ := (T.nbrs T.root).exists_min_image ω.hitRoot (ω.nbrs_nonempty _)
  -- the terms of the two expectations are comparable
  have h1 : ∀ n : ℕ, ω.law T.root {x | returnTime T.root x = ((n + 1 : ℕ) : ℕ∞)} ≤
      (ω.doobRoot hω).law T.root {x | returnTime T.root x = ((n + 1 : ℕ) : ℕ∞)} := by
    intro n
    rw [law_returnTime_eq_doobRoot hω, law_returnTime_eq]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [doobRoot_prob_root]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (ω.hitRoot_le_one w))
  have h2 : ∀ n : ℕ, ENNReal.ofReal (ω.hitRoot u) *
      (ω.doobRoot hω).law T.root {x | returnTime T.root x = ((n + 1 : ℕ) : ℕ∞)} ≤
        ω.law T.root {x | returnTime T.root x = ((n + 1 : ℕ) : ℕ∞)} := by
    intro n
    rw [law_returnTime_eq_doobRoot hω, law_returnTime_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [doobRoot_prob_root]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmin w hw)) _
  rw [(doobRoot_isRecurrent hω).meanReturn_eq, lintegral_returnTime_lt_top,
    lintegral_returnTime_lt_top]
  constructor
  · intro h
    rw [← mul_lt_top_iff_of_pos (a := ENNReal.ofReal (ω.hitRoot u))
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hpos u) ENNReal.ofReal_ne_top,
      ← ENNReal.tsum_mul_left]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n ↦ ?_) h
    rw [mul_left_comm]
    exact mul_le_mul_right (h2 n) _
  · exact fun h ↦ lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_right (h1 n) _) h

theorem IsRecurrent.meanReturn_root_lt_top_iff (hR : ω.IsRecurrent) (hω : ω.Pos) :
    ω.meanReturn T.root < ∞ ↔ Summable fun e : T.Edge ↦ ω.cond e := by
  have hcond := hasConductance_cond hω
  have hcpos : ∀ v, v ≠ T.root → 0 < ω.cond v := fun v _ ↦ cond_pos hω v
  have hm : ENNReal.ofReal (T.mass ω.cond T.root) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact T.mass_pos hcpos (ω.nbrs_nonempty _)
  rw [T.summable_edge_iff fun v hv ↦ (hcpos v hv).le,
    ← mul_lt_top_iff_of_pos hm ENNReal.ofReal_ne_top, hR.mass_mul_meanReturn hcond hcpos,
    mul_lt_top_iff_of_pos two_ne_zero ENNReal.ofNat_ne_top, lt_top_iff_ne_top]

/-- **Proposition 2.7.** The walk is strongly transient if and only if it is transient and
`∑_v c_ω(v⁻¹, v) h_ω(v) h_ω(v⁻¹) < ∞`. -/
theorem isStronglyTransient_iff (hω : ω.Pos) :
    ω.IsStronglyTransient ↔ ω.IsTransient ∧
      Summable fun e : T.Edge ↦ ω.cond e * ω.hitRoot e * ω.hitRoot (T.parent e) := by
  refine and_congr_right fun _ ↦ ?_
  rw [lintegral_cond_lt_top_iff (law_returnTime_lt_top_ne_zero hω),
    lintegral_returnTime_lt_top_iff hω,
    (doobRoot_isRecurrent hω).meanReturn_root_lt_top_iff (doob_pos hω)]
  -- comparison of the conductances
  have hpos := ω.hitRoot_pos hω
  have hcpos : ∀ v, 0 < ω.cond v := cond_pos hω
  obtain ⟨u, hu, hmin⟩ := (T.nbrs T.root).exists_min_image ω.hitRoot (ω.nbrs_nonempty _)
  have h7 : ∀ e : T.Edge, T.anc (e : V) 1 ∈ T.nbrs T.root := by
    intro e
    rw [T.nbrs_root, ← T.levelSet_one, T.mem_levelSet]
    exact T.level_anc (T.level_pos_iff.2 e.2)
  have h8 : ∀ e : T.Edge, (ω.doobRoot hω).cond e = ω.hitRoot e * ω.hitRoot (T.parent e) /
      ω.hitRoot (T.anc (e : V) 1) * ω.cond e := fun e ↦ cond_doobRoot hω e.2
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun e ↦ ?_) (fun e ↦ ?_) h
    · exact mul_nonneg (mul_nonneg (hcpos _).le (hpos _).le) (hpos _).le
    · rw [h8, div_mul_eq_mul_div, le_div_iff₀ (hpos _)]
      have h9 := ω.hitRoot_le_one (T.anc (e : V) 1)
      have h10 : 0 < ω.cond e * ω.hitRoot e * ω.hitRoot (T.parent e) :=
        mul_pos (mul_pos (hcpos _) (hpos _)) (hpos _)
      calc _ ≤ ω.cond e * ω.hitRoot e * ω.hitRoot (T.parent e) := mul_le_of_le_one_right h10.le h9
        _ = _ := by ring
  · intro h
    refine Summable.of_nonneg_of_le (fun e ↦ (cond_pos (doob_pos hω) _).le) (fun e ↦ ?_)
      (h.mul_left (ω.hitRoot u)⁻¹)
    rw [h8, div_mul_eq_mul_div, div_eq_inv_mul]
    have h10 : 0 < ω.hitRoot e * ω.hitRoot (T.parent e) * ω.cond e :=
      mul_pos (mul_pos (hpos _) (hpos _)) (hcpos _)
    calc _ ≤ (ω.hitRoot u)⁻¹ * (ω.hitRoot e * ω.hitRoot (T.parent e) * ω.cond e) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (hpos u) (hmin _ (h7 e))) h10.le
      _ = _ := by ring

end Env

end RWRETrees
