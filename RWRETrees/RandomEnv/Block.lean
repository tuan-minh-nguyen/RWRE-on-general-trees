module

public import RWRETrees.RandomEnv.Independence
public import RWRETrees.LargeDeviation.PathBound

/-! # The conductances along blocks of edges

This file contains Lemma 4.6. For vertices `u ≤ v` with `|v| = n₀ |u|` it gives a lower bound for the
probability that the conductances of the edges between `u` and `v` are large.

* `Env.BlockCond ω a u v`, `blockEvent env U u v`: the condition and the event in (33).
* `IsRandomEnv.exists_path_sequence`: the sequence `Y_j = log A_{e_j}` in the proof of Lemma 4.6.
* `IsRandomEnv.block_lower`: Lemma 4.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V}

/-- The condition that `log (c(e) / c(u)) ≥ ∑_{|u| < j ≤ |e|} 1 / j + log a` for all edges `e` on the
path from `u` to `v`. Here `c(u)` is the conductance of the edge from the parent of `u` to `u`. -/
def Env.BlockCond (ω : Env T) (a : ℝ) (u v : V) : Prop :=
  ∀ e ∈ T.path v, e ∉ T.path u →
    ∑ j ∈ Ioc (T.level u) (T.level e), (1 / j : ℝ) + Real.log a ≤
      Real.log (ω.cond e / ω.cond u)

/-- The event in (33): the condition holds with `a = U`. -/
def blockEvent {Ω : Type*} (env : Ω → Env T) (U : Ω → ℝ) (u v : V) : Set Ω :=
  {x | (env x).BlockCond (U x) u v}

/-- For a positive environment the condition in (33) depends only on the ratios `A_f` for the edges `f`
between `u` and `v`. -/
theorem Env.blockCond_iff [DecidableEq V] {ω : Env T} (hω : ω.Pos) {a : ℝ} {u v : V}
    (huv : T.IsAnc u v) : ω.BlockCond a u v ↔ ∀ e ∈ T.path v, e ∉ T.path u →
      ∑ j ∈ Ioc (T.level u) (T.level e), (1 / j : ℝ) + Real.log a ≤
        Real.log (∏ f ∈ T.path e \ T.path u, ω.ratio f) := by
  refine forall₃_congr fun e he he' ↦ ?_
  have hev := (T.mem_path.1 he).2
  have hue : T.IsAnc u e := by
    rcases le_total (T.level u) (T.level e) with h | h
    · exact huv.of_level_le hev h
    · exact absurd (T.mem_path.2 ⟨(T.mem_path.1 he).1, hev.of_level_le huv h⟩) he'
  have h1 : ω.cond e = (∏ f ∈ T.path e \ T.path u, ω.ratio f) * ω.cond u := by
    rw [Env.cond, Env.cond, Finset.prod_sdiff hue.path_subset]
  rw [h1, mul_div_cancel_right₀ _ (Env.cond_pos hω u).ne']

theorem measurableSet_forall_le_log_prod [DecidableEq V] {Ω' : Type*} [MeasurableSpace Ω'] {u v : V}
    {r : V → Ω' → ℝ} {a : Ω' → ℝ} (ha : Measurable a)
    (hr : ∀ f ∈ T.path v, f ∉ T.path u → Measurable (r f)) :
    MeasurableSet {x | ∀ e ∈ T.path v, e ∉ T.path u →
      ∑ j ∈ Ioc (T.level u) (T.level e), (1 / j : ℝ) + Real.log (a x) ≤
        Real.log (∏ f ∈ T.path e \ T.path u, r f x)} := by
  have h1 : {x | ∀ e ∈ T.path v, e ∉ T.path u →
      ∑ j ∈ Ioc (T.level u) (T.level e), (1 / j : ℝ) + Real.log (a x) ≤
        Real.log (∏ f ∈ T.path e \ T.path u, r f x)} =
      ⋂ e ∈ T.path v \ T.path u, {x |
        ∑ j ∈ Ioc (T.level u) (T.level e), (1 / j : ℝ) + Real.log (a x) ≤
          Real.log (∏ f ∈ T.path e \ T.path u, r f x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_sdiff, and_imp]
  rw [h1]
  refine Finset.measurableSet_biInter _ fun e he ↦
    measurableSet_le (measurable_const.add ha.log) (Measurable.log ?_)
  refine Finset.measurable_fun_prod _ fun f hf ↦ ?_
  rw [Finset.mem_sdiff] at he hf
  exact hr f (T.path_subset_of_mem he.1 hf.1) hf.2

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} {env : Ω → Env T}

/-! ### Moments of the logarithms -/

theorem integrable_exp_iff_edgeMoment (h : IsRandomEnv P env) {x : ℝ} {e : V} (he : e ≠ T.root)
    {Y : Ω → ℝ} (hY : Y = fun ω ↦ Real.log ((env ω).ratio e)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (x * Y ω)) ∂P = edgeMoment P env x e := by
  refine lintegral_congr_ae ?_
  filter_upwards [h.pos] with ω hω
  rw [hY, Real.rpow_def_of_pos (Env.ratio_pos hω he), mul_comm]

theorem mgf_eq_toReal_edgeMoment (h : IsRandomEnv P env) {x : ℝ} {e : V} (he : e ≠ T.root)
    {Y : Ω → ℝ} (hY : Y = fun ω ↦ Real.log ((env ω).ratio e)) :
    mgf Y P x = (edgeMoment P env x e).toReal := by
  have hm : Measurable Y := by
    rw [hY]
    exact (measurable_ratio h.measurable e).log
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
    (by fun_prop), integrable_exp_iff_edgeMoment h he hY]

theorem integrable_exp_of_edgeMoment (h : IsRandomEnv P env) {x : ℝ} {e : V} (he : e ≠ T.root)
    {Y : Ω → ℝ} (hY : Y = fun ω ↦ Real.log ((env ω).ratio e)) (hfin : edgeMoment P env x e ≠ ∞) :
    Integrable (fun ω ↦ Real.exp (x * Y ω)) P := by
  have hm : Measurable Y := by
    rw [hY]
    exact (measurable_ratio h.measurable e).log
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le),
    integrable_exp_iff_edgeMoment h he hY]
  exact hfin.lt_top

/-- The bounds for `ψ_j(x)` from the bounds for the moments. -/
theorem psi_mem_of_edgeMoment [IsProbabilityMeasure P] (h : IsRandomEnv P env) {x a b : ℝ} {e : V}
    {j : ℕ} (hj : 1 ≤ j) (he : T.level e = j) {Y : ℕ → Ω → ℝ}
    (hY : Y j = fun ω ↦ Real.log ((env ω).ratio e))
    (ha : ENNReal.ofReal (Real.exp (a / j)) ≤ edgeMoment P env x e)
    (hb : edgeMoment P env x e ≤ ENNReal.ofReal (Real.exp (b / j))) :
    Integrable (fun ω ↦ Real.exp (x * Y j ω)) P ∧ a ≤ psi P Y j x ∧ psi P Y j x ≤ b := by
  have he0 : e ≠ T.root := T.level_pos_iff.1 (by omega)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hfin : edgeMoment P env x e ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨integrable_exp_of_edgeMoment h he0 hY hfin, ?_⟩
  have h1 : 0 < (edgeMoment P env x e).toReal :=
    ENNReal.toReal_pos (edgeMoment_ne_zero h x he0) hfin
  have h2 : Real.exp (a / j) ≤ (edgeMoment P env x e).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 ha
  have h3 : (edgeMoment P env x e).toReal ≤ Real.exp (b / j) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hb
  rw [psi, cgf, mgf_eq_toReal_edgeMoment h he0 hY]
  constructor
  · rw [← Real.le_log_iff_exp_le h1, div_le_iff₀ hj0] at h2
    linarith
  · rw [← Real.log_le_iff_le_exp h1, le_div_iff₀ hj0] at h3
    linarith

/-! ### The parameter `q̲` -/

theorem coe_sub_le_lowerPhi {q : ℝ} (hq : lowerQ P env ≤ q) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((x - q : ℝ) : EReal) ≤ lowerPhi P env x := by
  have h1 : (x : EReal) - lowerPhi P env x ≤ q :=
    (le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1) ↦ ((x : EReal) - lowerPhi P env x))
      x hx).trans hq
  generalize lowerPhi P env x = y at h1
  induction y with
  | bot => simp at h1
  | top => exact le_top
  | coe y =>
    have h2 : x - y ≤ q := by exact_mod_cast h1
    exact_mod_cast (by linarith : x - q ≤ y)

/-- For edges `e_j` with `|e_j| = j`, the random variables `Y_j = log A_{e_j}` satisfy the assumptions
of Theorem 4.3, and `I(1) ≤ q̲`. -/
theorem IsRandomEnv.boundedPsi_and_rate_le [IsProbabilityMeasure P] (h : IsRandomEnv P env) {q : ℝ}
    (hq : lowerQ P env ≤ q) (hφ : ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi P env x < ⊤) {e : ℕ → V}
    (he : ∀ j, T.level (e j) = j) {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, 1 ≤ j → Y j = fun ω ↦ Real.log ((env ω).ratio (e j))) :
    BoundedPsi P Y ∧ rate P Y 1 ≤ q := by
  have hlow : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ δ > 0, ∀ᶠ j : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((x - q - δ) / j)) ≤ edgeMoment P env x (e j) := by
    intro x hx δ hδ
    have h1 : ((x - q - δ : ℝ) : EReal) < lowerPhi P env x :=
      lt_of_lt_of_le (by exact_mod_cast (by linarith : x - q - δ < x - q))
        (coe_sub_le_lowerPhi hq (Set.Ioo_subset_Icc_self hx))
    exact (eventually_le_edgeMoment h1).mono fun j hj ↦ hj (e j) (he j)
  have hup : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ b : ℝ, ∀ᶠ j : ℕ in atTop,
      edgeMoment P env x (e j) ≤ ENNReal.ofReal (Real.exp (b / j)) := by
    intro x hx
    obtain ⟨b, hb, -⟩ := EReal.lt_iff_exists_real_btwn.1 (hφ x (Set.Ioo_subset_Ico_self hx))
    exact ⟨b, (eventually_edgeMoment_le hb).mono fun j hj ↦ hj (e j) (he j)⟩
  have hbdd : BoundedPsi P Y := by
    intro x hx
    obtain ⟨b, hb⟩ := hup x hx
    refine ⟨max |x - q - 1| |b|, ?_⟩
    filter_upwards [hlow x hx 1 one_pos, hb, eventually_ge_atTop 1] with j hj1 hj2 hj3
    obtain ⟨h1, h2, h3⟩ := psi_mem_of_edgeMoment h hj3 (he j) (hY j hj3) hj1 hj2
    exact ⟨h1, abs_le_max_abs_abs h2 h3⟩
  refine ⟨hbdd, ?_⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  refine ciSup_le fun x ↦ ?_
  have h1 : (x : ℝ) - q ≤ liminf (fun j ↦ psi P Y j x) atTop := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨b, hb⟩ := hup x x.2
    have h2 : (x : ℝ) - q - δ ≤ liminf (fun j ↦ psi P Y j x) atTop := by
      refine hbdd.le_liminf_of_eventually x.2 ?_
      filter_upwards [hlow x x.2 δ hδ, hb, eventually_ge_atTop 1] with j hj1 hj2 hj3
      exact (psi_mem_of_edgeMoment h hj3 (he j) (hY j hj3) hj1 hj2).2.1
    linarith
  linarith

/-! ### Lemma 4.6 -/

/-- The conductances of the edges between `u` and `v` are given by the partial sums of `log A_e`. -/
theorem log_cond_div_cond {ω : Env T} (hω : ω.Pos) {v : V} {N k : ℕ} (hk : N ≤ k)
    (hkv : k ≤ T.level v) {Y : ℕ → ℝ}
    (hY : ∀ j ∈ Ioc N k, Y j = Real.log (ω.ratio (T.anc v j))) :
    Real.log (ω.cond (T.anc v k) / ω.cond (T.anc v N)) = ∑ j ∈ Ioc N k, Y j := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [div_self (Env.cond_pos hω _).ne']
    simp
  | succ k hk ih =>
    have hne : T.anc v (k + 1) ≠ T.root := T.anc_ne_root (by omega) hkv
    have h1 : ω.cond (T.anc v (k + 1)) = ω.cond (T.anc v k) * ω.ratio (T.anc v (k + 1)) := by
      rw [Env.cond, Env.cond, T.prod_path_eq_prod_Icc, T.prod_path_eq_prod_Icc, T.level_anc hkv,
        T.level_anc (by omega), Finset.prod_Icc_succ_top (by omega)]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [T.anc_anc (by omega) hkv, T.anc_anc (by omega) (by omega)]
      · rw [T.anc_anc le_rfl hkv]
    have h2 := ih (by omega) fun j hj ↦ hY j (Finset.Ioc_subset_Ioc_right (Nat.le_succ k) hj)
    rw [Finset.sum_Ioc_succ_top hk, ← h2, h1, hY (k + 1) (Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩),
      mul_div_right_comm, Real.log_mul (div_pos (Env.cond_pos hω _) (Env.cond_pos hω _)).ne'
        (Env.ratio_pos hω hne).ne']

/-- A sequence of edges `e_j`, `|e_j| = j`, that contains the edges between `u_i` and `v_i` for each
`i`, if the intervals `(|u_i|, |v_i|]` are pairwise disjoint. -/
theorem exists_edge_sequence [Infinite V] {u v : ℕ → V}
    (hlt : ∀ i, T.level (v i) < T.level (u (i + 1))) (huv : ∀ i, T.level (u i) ≤ T.level (v i)) :
    ∃ e : ℕ → V, (∀ j, T.level (e j) = j) ∧
      ∀ i, ∀ j ∈ Ioc (T.level (u i)) (T.level (v i)), e j = T.anc (v i) j := by
  classical
  have hmono : ∀ i k, i < k → T.level (v i) < T.level (u k) := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => exact hlt i
    | succ k _ ih => exact (ih.trans_le (huv k)).trans (hlt k)
  have hbase : ∀ j, ∃ w, T.level w = j := fun j ↦ by
    obtain ⟨w, hw⟩ := T.levelSet_nonempty j
    exact ⟨w, T.mem_levelSet.1 hw⟩
  choose w hw using hbase
  refine ⟨fun j ↦ if h : ∃ i, j ∈ Ioc (T.level (u i)) (T.level (v i)) then T.anc (v h.choose) j
    else w j, fun j ↦ ?_, fun i j hj ↦ ?_⟩
  · by_cases h : ∃ i, j ∈ Ioc (T.level (u i)) (T.level (v i))
    · simp only [dif_pos h]
      exact T.level_anc (Finset.mem_Ioc.1 h.choose_spec).2
    · simp only [dif_neg h]
      exact hw j
  · have h : ∃ i, j ∈ Ioc (T.level (u i)) (T.level (v i)) := ⟨i, hj⟩
    simp only [dif_pos h]
    have h1 := h.choose_spec
    have h2 : h.choose = i := by
      rw [Finset.mem_Ioc] at h1 hj
      rcases lt_trichotomy h.choose i with h3 | h3 | h3
      · have := hmono _ _ h3
        omega
      · exact h3
      · have := hmono _ _ h3
        omega
    rw [h2]

/-- For a fixed random variable `U` which is uniform on `(0, 1)` and independent of the environment,
the bound of Lemma 4.6 holds for all sufficiently large `n₀`. -/
theorem IsRandomEnv.block_lower_of_uniform [Infinite V] [IsProbabilityMeasure P]
    (h : IsRandomEnv P env) {q : ℝ} (hq : lowerQ P env ≤ q)
    (hφ : ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi P env x < ⊤) {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Set.Ioo 0 1))
    (hUenv : IndepFun U (fun x v ↦ (env x).prob v) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n₀ : ℕ in atTop, ∀ u v, T.IsAnc u v → n₀ ≤ T.level u → T.level v = T.level u * n₀ →
      ENNReal.ofReal ((n₀ : ℝ) ^ (-q - ε)) ≤ P (blockEvent env U u v) := by
  by_contra hcon
  rw [not_eventually] at hcon
  -- the pairs that violate the bound
  have hbad : ∀ m : ℕ, ∃ n : ℕ, ∃ u v : V, m < n ∧ T.IsAnc u v ∧ n ≤ T.level u ∧
      T.level v = T.level u * n ∧
      P (blockEvent env U u v) < ENNReal.ofReal ((n : ℝ) ^ (-q - ε)) := by
    intro m
    obtain ⟨n, hn, hm⟩ := (hcon.and_eventually (eventually_gt_atTop m)).exists
    push Not at hn
    obtain ⟨u, v, h1, h2, h3, h4⟩ := hn
    exact ⟨n, u, v, hm, h1, h2, h3, h4⟩
  choose n u v hn huv hnu hvu hP using hbad
  -- choose the pairs such that the intervals `(|u_i|, |v_i|]` are pairwise disjoint
  set m : ℕ → ℕ := fun i ↦ Nat.rec 1 (fun _ k ↦ T.level (v k)) i with hm
  have hm_succ : ∀ i, m (i + 1) = T.level (v (m i)) := fun i ↦ rfl
  have hm1 : ∀ i, 1 ≤ m i := by
    intro i
    cases i with
    | zero => exact le_rfl
    | succ i =>
      rw [hm_succ, hvu]
      have h1 := hn (m i)
      have h2 := hnu (m i)
      exact Nat.mul_pos (by omega) (by omega)
  have hle : ∀ i, T.level (u (m i)) ≤ T.level (v (m i)) := fun i ↦ (huv (m i)).level_le
  have hlt : ∀ i, T.level (v (m i)) < T.level (u (m (i + 1))) := fun i ↦
    ((hm_succ i).symm.le.trans_lt (hn (m (i + 1)))).trans_le (hnu _)
  have hmi : ∀ i, i < m i := by
    intro i
    induction i with
    | zero => exact hm1 0
    | succ i ih =>
      rw [hm_succ]
      have h1 := hn (m i)
      have h2 := hnu (m i)
      have h3 := hle i
      omega
  obtain ⟨e, he, heq⟩ := exists_edge_sequence (T := T) (u := fun i ↦ u (m i)) (v := fun i ↦ v (m i))
    hlt hle
  -- the random variables `Y_j = log A_{e_j}`
  set Y : ℕ → Ω → ℝ := fun j x ↦ if 1 ≤ j then Real.log ((env x).ratio (e j)) else 0 with hY
  have hYj : ∀ j, 1 ≤ j → Y j = fun x ↦ Real.log ((env x).ratio (e j)) := fun j hj ↦
    funext fun x ↦ if_pos hj
  have hYm : ∀ j, Measurable (Y j) := fun j ↦ by
    by_cases hj : 1 ≤ j
    · rw [hYj j hj]
      exact (measurable_ratio h.measurable _).log
    · have : Y j = fun _ ↦ 0 := funext fun x ↦ if_neg hj
      rw [this]
      exact measurable_const
  have hYind : iIndepFun Y P := by
    refine h.iIndepFun_ratio (J := {j | 1 ≤ j}) (e := e) (fun i hi j hj hij ↦ ?_)
      (φ := fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log) (fun j hj ↦ hYj j hj) (c := fun _ ↦ 0)
      fun j hj ↦ funext fun x ↦ if_neg hj
    have h1 := congrArg T.level hij
    simp only [T.level_parent, he] at h1
    rw [Set.mem_ofPred_eq] at hi hj
    omega
  have hUY : IndepFun U (fun x j ↦ Y j x) P := by
    classical
    have h1 : Measurable fun (y : V → V → ℝ) (j : ℕ) ↦
        if 1 ≤ j then Real.log (vecRatio T (e j) (y (T.parent (e j)))) else 0 := by
      refine measurable_pi_iff.2 fun j ↦ ?_
      by_cases hj : 1 ≤ j
      · simp only [if_pos hj]
        exact ((measurable_vecRatio _).comp (measurable_pi_apply _)).log
      · simp only [if_neg hj]
        exact measurable_const
    have h2 := hUenv.comp measurable_id h1
    convert! h2 using 1
    funext x j
    simp only [hY, Function.comp_apply, ratio_eq_vecRatio]
  obtain ⟨hbdd, hrate⟩ := h.boundedPsi_and_rate_le hq hφ he hYj
  -- apply Theorem 4.3 with `γ(t) = t`
  have hγ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 1 :=
    (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
  have hpath := hbdd.path_laplace hγ hYm hYind rfl hU hUlaw hUY hε
  have hI : ∫ t in (0 : ℝ)..1, rate P Y (deriv (fun t : ℝ ↦ t) t) = rate P Y 1 := by
    simp
  rw [hI] at hpath
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hpath
  -- the pair with index `i = n₁`
  set k := m n₁ with hk
  have hkn : n₁ ≤ n k := ((hmi n₁).trans (hn k)).le
  have hn1 : 1 < n k := (hm1 n₁).trans_lt (hn k)
  have hN1 : 1 ≤ T.level (u k) := by
    have := hnu k
    omega
  have hbound := hn₁ (n k) hkn (T.level (u k)) hN1
  refine absurd (hP k) (not_lt.2 (le_trans ?_ (hbound.trans (measure_mono_ae ?_))))
  · refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith))
    exact_mod_cast hn1.le
  filter_upwards [h.pos] with x hx hxW
  change x ∈ blockEvent env U (u k) (v k)
  intro f hf hf'
  -- the level of `f`
  have hfv := (T.mem_path.1 hf).2
  set l := T.level f with hl
  have hlv : l ≤ T.level (v k) := hfv.level_le
  have hful : T.level (u k) < l := by
    by_contra! hle'
    refine hf' (T.mem_path.2 ⟨(T.mem_path.1 hf).1, ?_⟩)
    exact hfv.of_level_le (huv k) hle'
  have hN0 : (0 : ℝ) < T.level (u k) := by exact_mod_cast hN1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hn0 : (0 : ℝ) < n k := by exact_mod_cast (by omega : 0 < n k)
  have hL0 : 0 < Real.log (n k) := Real.log_pos (by exact_mod_cast hn1)
  -- the time `t = log (l / N) / log n₀`
  set t := Real.log ((l : ℝ) / T.level (u k)) / Real.log (n k) with ht
  have htL : t * Real.log (n k) = Real.log ((l : ℝ) / T.level (u k)) := div_mul_cancel₀ _ hL0.ne'
  have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div hN0).2 (by exact_mod_cast hful.le)))
    hL0.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hL0]
    refine Real.log_le_log (div_pos hl0 hN0) ?_
    rw [div_le_iff₀ hN0]
    have h1 := hlv
    rw [hvu] at h1
    calc (l : ℝ) ≤ ((T.level (u k) * n k : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; ring
  have hindex : timeIndex (T.level (u k)) (n k) t = l := by
    have h1 : ((n k : ℕ) : ℝ) ^ t = (l : ℝ) / T.level (u k) := by
      rw [Real.rpow_def_of_pos hn0, mul_comm, htL, Real.exp_log (div_pos hl0 hN0)]
    rw [timeIndex, h1, mul_div_cancel₀ _ hN0.ne', Nat.floor_natCast]
  have h1 := hxW t ⟨ht0, ht1⟩
  rw [rescaled, hindex, walkSum_sub Y hful.le, div_eq_mul_inv, div_eq_mul_inv,
    ← mul_le_mul_iff_left₀ hL0, add_mul, htL, mul_assoc, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one,
    mul_one] at h1
  have h2 : Real.log ((env x).cond f / (env x).cond (u k)) =
      ∑ j ∈ Ioc (T.level (u k)) l, Y j x := by
    have h3 : T.anc (v k) l = f := hfv.2
    have h4 : T.anc (v k) (T.level (u k)) = u k := (huv k).2
    conv_lhs => rw [← h3, ← h4]
    rw [h4]
    have h5 := log_cond_div_cond (Y := fun j ↦ Y j x) hx hful.le hlv fun j hj ↦ ?_
    · rwa [h4] at h5
    · have h6 := Finset.mem_Ioc.1 hj
      have h7 : e j = T.anc (v k) j :=
        heq n₁ j (Finset.mem_Ioc.2 ⟨h6.1, h6.2.trans hlv⟩)
      rw [hYj j (by omega), h7]
  rw [h2]
  have h3 := sum_inv_le_log hN1 hful.le
  rw [← Real.log_div hl0.ne' hN0.ne'] at h3
  linarith

/-- The event in (33) as an event for the pair of a number in `(0, 1)` and the vectors `ω_v`. -/
def blockSet (T : RootedTree V) (u v : V) : Set (ℝ × (V → V → ℝ)) :=
  {y | ∀ e ∈ T.path v, e ∉ T.path u →
    ∑ j ∈ Ioc (T.level u) (T.level e), (1 / j : ℝ) + Real.log y.1 ≤
      Real.log ((∏ f ∈ T.path e, vecRatio T f (y.2 (T.parent f))) /
        ∏ f ∈ T.path u, vecRatio T f (y.2 (T.parent f)))}

theorem measurableSet_blockSet (u v : V) : MeasurableSet (blockSet T u v) := by
  have h1 : blockSet T u v = ⋂ e ∈ T.path v, {y | e ∉ T.path u →
      ∑ j ∈ Ioc (T.level u) (T.level e), (1 / j : ℝ) + Real.log y.1 ≤
        Real.log ((∏ f ∈ T.path e, vecRatio T f (y.2 (T.parent f))) /
          ∏ f ∈ T.path u, vecRatio T f (y.2 (T.parent f)))} := by
    ext y
    simp only [blockSet, Set.mem_ofPred_eq, Set.mem_iInter]
  have h2 : ∀ w : V, Measurable fun y : ℝ × (V → V → ℝ) ↦
      ∏ f ∈ T.path w, vecRatio T f (y.2 (T.parent f)) := fun w ↦
    Finset.measurable_fun_prod _ fun f _ ↦
      (measurable_vecRatio f).comp ((measurable_pi_apply _).comp measurable_snd)
  rw [h1]
  refine Finset.measurableSet_biInter _ fun e _ ↦ ?_
  by_cases he : e ∈ T.path u
  · convert! MeasurableSet.univ using 1
    ext y
    simp [he]
  · simp only [he, not_false_eq_true, forall_const]
    exact measurableSet_le (measurable_const.add measurable_fst.log) ((h2 e).div (h2 u)).log

theorem blockEvent_eq_preimage {Ω : Type*} (env : Ω → Env T) (U : Ω → ℝ) (u v : V) :
    blockEvent env U u v = (fun x ↦ (U x, fun w ↦ (env x).prob w)) ⁻¹' blockSet T u v := by
  ext x
  simp only [blockEvent, Env.BlockCond, blockSet, Set.mem_preimage, Set.mem_ofPred_eq, Env.cond,
    ratio_eq_vecRatio]

theorem measurableSet_blockEvent (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) {U : Ω → ℝ}
    (hU : Measurable U) (u v : V) : MeasurableSet (blockEvent env U u v) := by
  rw [blockEvent_eq_preimage]
  exact (hU.prodMk (measurable_pi_iff.2 fun w ↦ measurable_pi_iff.2 (h w)))
    (measurableSet_blockSet u v)

/-- The probability of the event in (33) does not depend on the choice of the random variable `U`. -/
theorem measure_blockEvent_eq [IsProbabilityMeasure P]
    (h : ∀ v u, Measurable fun x ↦ (env x).prob v u) {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Set.Ioo 0 1))
    (hUenv : IndepFun U (fun x v ↦ (env x).prob v) P) (u v : V) :
    P (blockEvent env U u v) = ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (P.map fun x v ↦ (env x).prob v)) (blockSet T u v) := by
  have hm : Measurable fun x v ↦ (env x).prob v :=
    measurable_pi_iff.2 fun w ↦ measurable_pi_iff.2 (h w)
  rw [blockEvent_eq_preimage, ← Measure.map_apply (hU.prodMk hm) (measurableSet_blockSet u v),
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hm.aemeasurable).1 hUenv, hUlaw]

/-- **Lemma 4.6.** Let `(U_u)` be uniform random variables on `(0, 1)`, each independent of the
environment. If `q̲ ≤ q` and `φ̄(x) < ∞` for `x ∈ [0, 1)`, then for each `ε > 0`, all sufficiently
large `n₀` and all vertices `u ≤ v` with `|u| ≥ n₀` and `|v| = n₀ |u|`, with probability at least
`n₀^(-q - ε)` we have `log (c(e) / c(u)) ≥ ∑_{|u| < j ≤ |e|} 1 / j + log U_u` for all edges `e` on the
path from `u` to `v`. -/
theorem IsRandomEnv.block_lower [Infinite V] [IsProbabilityMeasure P] (h : IsRandomEnv P env)
    {q : ℝ} (hq : lowerQ P env ≤ q) (hφ : ∀ x ∈ Set.Ico (0 : ℝ) 1, upperPhi P env x < ⊤)
    {U : V → Ω → ℝ} (hU : ∀ u, Measurable (U u))
    (hUlaw : ∀ u, P.map (U u) = volume.restrict (Set.Ioo 0 1))
    (hUenv : ∀ u, IndepFun (U u) (fun x v ↦ (env x).prob v) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n₀ : ℕ in atTop, ∀ u v, T.IsAnc u v → n₀ ≤ T.level u → T.level v = T.level u * n₀ →
      ENNReal.ofReal ((n₀ : ℝ) ^ (-q - ε)) ≤ P (blockEvent env (U u) u v) := by
  filter_upwards [h.block_lower_of_uniform hq hφ (hU T.root) (hUlaw T.root) (hUenv T.root) hε]
    with n₀ hn₀ u v huv h1 h2
  refine (hn₀ u v huv h1 h2).trans_eq ?_
  rw [measure_blockEvent_eq h.measurable (hU _) (hUlaw _) (hUenv _),
    measure_blockEvent_eq h.measurable (hU _) (hUlaw _) (hUenv _)]

end RWRETrees
