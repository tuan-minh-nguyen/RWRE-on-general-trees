module

public import RWRETrees.Walk.ReturnTime

/-! # Conditioned random walks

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

/-- The return time after a first step from `v` is the hitting time of the walk after this step plus one. -/
theorem returnTime_consPath (a v : V) (x : ℕ → V) :
    returnTime a (consPath v x) = hitTime {a} x + 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun n hn ↦ ?_)
  · rcases eq_or_ne (hitTime {a} x) ⊤ with h | h
    · rw [h, top_add]
      exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
      rw [← hm]
      refine (iInf₂_le (m + 1) ⟨by omega, ?_⟩).trans (by push_cast; exact le_rfl)
      exact (hitTime_eq_coe_iff.1 hm.symm).1
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 : hitTime {a} x ≤ j := hitTime_le_iff.2 ⟨j, le_rfl, hn.2⟩
    push_cast
    gcongr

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

omit [DiscreteMeasurableSpace V] in
theorem measurable_hitTime [DiscreteMeasurableSpace V] (W : Set V) :
    Measurable (hitTime W : (ℕ → V) → ℕ∞) := by
  have h1 : ∀ i, MeasurableSet {x : ℕ → V | x i ∈ W} := fun i ↦ measurable_pi_apply i .of_discrete
  refine measurable_to_countable' fun m ↦ ?_
  induction m using ENat.recTopCoe with
  | top =>
    have h2 : (hitTime W : (ℕ → V) → ℕ∞) ⁻¹' {⊤} = (hitSet W ∅)ᶜ := by
      rw [← setOf_hitTime_lt_top]
      ext x
      simp
    rw [h2]
    exact (measurableSet_hitSet _ _).compl
  | coe n =>
    have h2 : (hitTime W : (ℕ → V) → ℕ∞) ⁻¹' {(n : ℕ∞)} =
        {x | x n ∈ W} ∩ ⋂ i ∈ Finset.range n, {x : ℕ → V | x i ∈ W}ᶜ := by
      ext x
      simp [hitTime_eq_coe_iff]
    rw [h2]
    exact (h1 n).inter (Finset.measurableSet_biInter _ fun i _ ↦ (h1 i).compl)

/-- By Proposition 2.6, `E_{ω,v}[τ_W ∣ τ_W < ∞] = E_{ω̃,v}[τ_W]`. -/
theorem lintegral_hitTime_cond_eq (v : V) :
    ∫⁻ x, (hitTime W x : ℝ≥0∞) ∂ProbabilityTheory.cond (ω.law v) {x | hitTime W x < ⊤} =
      ∫⁻ x, (hitTime W x : ℝ≥0∞) ∂(ω.doob W h).law v := by
  have hτ := measurable_hitTime W
  have hf : Measurable fun m : ℕ∞ ↦ (m : ℝ≥0∞) := .of_discrete
  -- the laws of `τ_W` agree, since the events `τ_W ∈ B` belong to `ℱ_{τ_W}`
  have hmap : (ProbabilityTheory.cond (ω.law v) {x | hitTime W x < ⊤}).map (hitTime W) =
      ((ω.doob W h).law v).map (hitTime W) := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hτ hB, Measure.map_apply hτ hB]
    refine cond_law_eq_doob_law v (hτ hB) fun n ↦ ?_
    classical
    have h1 : ∀ i ≤ n, MeasurableSet[pastField V n] {x : ℕ → V | x i ∈ W} := fun i hi ↦
      ⟨{s | s ⟨i, mem_Iic.2 hi⟩ ∈ W}, measurable_pi_apply _ .of_discrete, rfl⟩
    have h2 : hitTime W ⁻¹' B ∩ {x | hitTime W x ≤ n} =
        ⋃ m ∈ (Finset.range (n + 1)).filter fun m : ℕ ↦ (m : ℕ∞) ∈ B,
          ({x : ℕ → V | x m ∈ W} ∩ ⋂ i ∈ Finset.range m, {x : ℕ → V | x i ∈ W}ᶜ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_range, Set.mem_iInter, Set.mem_compl_iff, exists_prop]
      constructor
      · rintro ⟨hB', hn⟩
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn)
        rw [← hm] at hB' hn
        exact ⟨m, ⟨Nat.lt_succ_of_le (by exact_mod_cast hn), hB'⟩, hitTime_eq_coe_iff.1 hm.symm⟩
      · rintro ⟨m, ⟨hmn, hmB⟩, hm⟩
        rw [← hitTime_eq_coe_iff] at hm
        rw [hm]
        exact ⟨hmB, by exact_mod_cast Nat.le_of_lt_succ hmn⟩
    rw [h2]
    refine @Finset.measurableSet_biUnion _ _ (pastField V n) _ _ fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)
    refine @MeasurableSet.inter _ (pastField V n) _ _ (h1 m hmn)
      (@Finset.measurableSet_biInter _ _ (pastField V n) _ _ fun i hi ↦ ?_)
    exact @MeasurableSet.compl _ _ (pastField V n) (h1 i ((Finset.mem_range.1 hi).le.trans hmn))
  rw [← lintegral_map hf hτ, hmap, lintegral_map hf hτ]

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

theorem measurableSet_returnTime_lt_top (a : V) :
    MeasurableSet {x : ℕ → V | returnTime a x < ⊤} := by
  have : {x : ℕ → V | returnTime a x < ⊤} = ⋃ n : ℕ, {x | x (n + 1) = a} := by
    ext x
    simp only [Set.mem_ofPred_eq, returnTime_lt_top_iff, Set.mem_iUnion]
    exact ⟨fun ⟨n, h1, h2⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel h1]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n + 1, by omega, hn⟩⟩
  rw [this]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_setOf_eq _ _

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

/-- For the walk that starts at a neighbour `w` of the root, `E_{ω,w}[(τ + 1) 1{τ < ∞}] = h_ω(w) (E_{ω̃,w}[τ] + 1)`. -/
theorem lintegral_hitTime_add_one (hω : ω.Pos) (w : V) :
    ∫⁻ x in {x | hitTime {T.root} x < ⊤}, ((hitTime {T.root} x + 1 : ℕ∞) : ℝ≥0∞) ∂ω.law w =
      ENNReal.ofReal (ω.hitRoot w) *
        (∫⁻ x, (hitTime {T.root} x : ℝ≥0∞) ∂(ω.doobRoot hω).law w + 1) := by
  have hmeas : MeasurableSet {x : ℕ → V | hitTime {T.root} x < ⊤} := by
    rw [setOf_hitTime_lt_top]
    exact measurableSet_hitSet _ _
  have h1 : ω.law w {x | hitTime {T.root} x < ⊤} = ENNReal.ofReal (ω.hitRoot w) := by
    rw [setOf_hitTime_lt_top]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have h2 : ENNReal.ofReal (ω.hitRoot w) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact ω.hitRoot_pos hω w
  have h3 := lintegral_hitTime_cond_eq (ω := ω) (W := {T.root}) (h := fun v _ ↦ ω.hitRoot_pos hω v) w
  rw [ProbabilityTheory.cond, lintegral_smul_measure, h1, smul_eq_mul] at h3
  have h4 : ∀ x : ℕ → V, ((hitTime {T.root} x + 1 : ℕ∞) : ℝ≥0∞) = (hitTime {T.root} x : ℝ≥0∞) + 1 :=
    fun x ↦ by rw [ENat.toENNReal_add, ENat.toENNReal_one]
  simp only [h4]
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, one_mul, h1, mul_add, mul_one]
  congr 1
  exact ((ENNReal.mul_inv_cancel_left h2 ENNReal.ofReal_ne_top).symm.trans (congrArg _ h3))

/-- The conditional expectation of `τ⁺` in the environment `ω` is finite if and only if the expectation of `τ⁺` in
the environment `ω̃` is finite. After the first step to a neighbour `w` of the root, this follows from
`E_{ω,w}[τ ∣ τ < ∞] = E_{ω̃,w}[τ]`. -/
theorem lintegral_returnTime_lt_top_iff (hω : ω.Pos) :
    ∫⁻ x in {x | returnTime T.root x < ⊤}, (returnTime T.root x : ℝ≥0∞) ∂ω.law T.root < ∞ ↔
      (ω.doobRoot hω).meanReturn T.root < ∞ := by
  have hmeas := measurableSet_returnTime_lt_top (V := V) T.root
  have hret := measurable_returnTime (V := V) T.root
  -- the first step in the environment `ω`
  have h1 : ∫⁻ x in {x | returnTime T.root x < ⊤}, (returnTime T.root x : ℝ≥0∞) ∂ω.law T.root =
      ∑ w ∈ T.nbrs T.root, ENNReal.ofReal (ω.prob T.root w) * (ENNReal.ofReal (ω.hitRoot w) *
        (∫⁻ x, (hitTime {T.root} x : ℝ≥0∞) ∂(ω.doobRoot hω).law w + 1)) := by
    rw [← lintegral_indicator hmeas, ω.lintegral_law _ (hret.indicator hmeas)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hmeas' : MeasurableSet {x : ℕ → V | hitTime {T.root} x < ⊤} := by
      rw [setOf_hitTime_lt_top]
      exact measurableSet_hitSet _ _
    rw [← lintegral_hitTime_add_one hω w, ← lintegral_indicator hmeas']
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have h2 : returnTime T.root (consPath T.root x) < ⊤ ↔ hitTime {T.root} x < ⊤ := by
      rw [returnTime_consPath]
      simp
    by_cases hx : hitTime {T.root} x < ⊤
    · rw [Set.indicator_of_mem (by exact h2.2 hx), Set.indicator_of_mem (by exact hx), returnTime_consPath]
    · rw [Set.indicator_of_notMem (by exact fun h3 ↦ hx (h2.1 h3)), Set.indicator_of_notMem (by exact hx)]
  -- the first step in the environment `ω̃`
  have h2 : (ω.doobRoot hω).meanReturn T.root =
      ∑ w ∈ T.nbrs T.root, ENNReal.ofReal (ω.prob T.root w) *
        (∫⁻ x, (hitTime {T.root} x : ℝ≥0∞) ∂(ω.doobRoot hω).law w + 1) := by
    rw [meanReturn, (ω.doobRoot hω).lintegral_law _ hret]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [doobRoot_prob_root]
    congr 1
    simp only [returnTime_consPath, ENat.toENNReal_add, ENat.toENNReal_one]
    rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
  have hpos : ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r ≠ 0 := fun hr ↦ by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hr
  rw [h1, h2, ENNReal.sum_lt_top, ENNReal.sum_lt_top]
  refine forall₂_congr fun w hw ↦ ?_
  rw [mul_lt_top_iff_of_pos (hpos (hω _ _ hw)) ENNReal.ofReal_ne_top,
    mul_lt_top_iff_of_pos (hpos (hω _ _ hw)) ENNReal.ofReal_ne_top,
    mul_lt_top_iff_of_pos (hpos (ω.hitRoot_pos hω w)) ENNReal.ofReal_ne_top]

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
