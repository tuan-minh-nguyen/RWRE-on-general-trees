module

public import RWRETrees.Appendix.DirichletSeries
public import RWRETrees.Tree.Flow

/-! # The growth of a tree

* `RootedTree.brr`: the branching-ruin number `br_r(𝒯)`, equation (1) of the paper.
* `RootedTree.br`: the branching number `br(𝒯)`, equation (2).
* `RootedTree.grp`: the polynomial growth exponent `gr_p(𝒯)`, equation (3).
* `RootedTree.brr_eq_iSup_flow`: Proposition 2.5, the description of `br_r(𝒯)` by flows.
* `RootedTree.abscissa_levelCard`: the number `gr_p(𝒯) + 1` is the abscissa of convergence of the
  Dirichlet series `∑ M_n / n^s`.
* `RootedTree.brr_le_liminf`, `RootedTree.liminf_le_grp`, `RootedTree.grp_le_limsup`: Lemma B.2. -/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

namespace RootedTree

variable {V : Type*} (T : RootedTree V)

/-! ### The branching-ruin number and the branching number -/

/-- The weight `|e|^(-λ)` of an edge. -/
noncomputable def powWeight (lam : ℝ) (e : V) : ℝ≥0∞ := ENNReal.ofReal ((T.level e : ℝ) ^ (-lam))

/-- The weight `γ^(-|e|)` of an edge. -/
noncomputable def expWeight (γ : ℝ) (e : V) : ℝ≥0∞ := ENNReal.ofReal ((γ ^ T.level e)⁻¹)

/-- The branching-ruin number
`br_r(𝒯) = sup {λ > 0 : inf_{π ∈ Π} ∑_{e ∈ π} |e|^(-λ) > 0}`, with values in `[0, ∞]`. -/
noncomputable def brr : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : 0 < lam) (_ : 0 < T.minCut (T.powWeight lam)), ENNReal.ofReal lam

/-- The branching number
`br(𝒯) = sup {γ ≥ 1 : inf_{π ∈ Π} ∑_{e ∈ π} γ^(-|e|) > 0}`, with values in `[0, ∞]`. -/
noncomputable def br : ℝ≥0∞ :=
  ⨆ (γ : ℝ) (_ : 1 ≤ γ) (_ : 0 < T.minCut (T.expWeight γ)), ENNReal.ofReal γ

variable {T}

theorem powWeight_ne_top (lam : ℝ) (e : V) : T.powWeight lam e ≠ ∞ := ENNReal.ofReal_ne_top

theorem expWeight_ne_top (γ : ℝ) (e : V) : T.expWeight γ e ≠ ∞ := ENNReal.ofReal_ne_top

theorem one_le_level {e : V} (he : e ≠ T.root) : (1 : ℝ) ≤ T.level e := by
  exact_mod_cast T.level_pos_iff.2 he

theorem powWeight_anti {lam lam' : ℝ} (h : lam ≤ lam') {e : V} (he : e ≠ T.root) :
    T.powWeight lam' e ≤ T.powWeight lam e :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (one_le_level he) (by linarith))

theorem expWeight_anti {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ') (e : V) :
    T.expWeight γ' e ≤ T.expWeight γ e :=
  ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by gcongr))

theorem le_brr {lam : ℝ} (h0 : 0 < lam) (h : 0 < T.minCut (T.powWeight lam)) :
    ENNReal.ofReal lam ≤ T.brr :=
  le_iSup_of_le lam (le_iSup_of_le h0 (le_iSup_of_le h le_rfl))

theorem le_br {γ : ℝ} (h1 : 1 ≤ γ) (h : 0 < T.minCut (T.expWeight γ)) :
    ENNReal.ofReal γ ≤ T.br :=
  le_iSup_of_le γ (le_iSup_of_le h1 (le_iSup_of_le h le_rfl))

theorem minCut_powWeight_eq_zero {lam : ℝ} (h : T.brr < ENNReal.ofReal lam) :
    T.minCut (T.powWeight lam) = 0 := by
  by_contra hne
  have h0 : 0 < lam := ENNReal.ofReal_pos.1 (zero_le.trans_lt h)
  exact absurd (le_brr h0 (pos_iff_ne_zero.2 hne)) (not_le.2 h)

theorem minCut_powWeight_pos {lam : ℝ} (h : ENNReal.ofReal lam < T.brr) :
    0 < T.minCut (T.powWeight lam) := by
  simp only [brr, lt_iSup_iff] at h
  obtain ⟨lam', h0, hpos, hlt⟩ := h
  have hle : lam ≤ lam' := ((ENNReal.ofReal_lt_ofReal_iff h0).1 hlt).le
  exact hpos.trans_le (minCut_mono fun e he ↦ powWeight_anti hle he)

theorem minCut_expWeight_eq_zero {γ : ℝ} (h1 : 1 ≤ γ) (h : T.br < ENNReal.ofReal γ) :
    T.minCut (T.expWeight γ) = 0 := by
  by_contra hne
  exact absurd (le_br h1 (pos_iff_ne_zero.2 hne)) (not_le.2 h)

theorem minCut_expWeight_pos {γ : ℝ} (h0 : 0 < γ) (h : ENNReal.ofReal γ < T.br) :
    0 < T.minCut (T.expWeight γ) := by
  simp only [br, lt_iSup_iff] at h
  obtain ⟨γ', h1, hpos, hlt⟩ := h
  have hle : γ ≤ γ' := ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hlt).le
  exact hpos.trans_le (minCut_mono fun e _ ↦ expWeight_anti h0 hle e)

theorem exists_isCutset_of_minCut_eq_zero {w : V → ℝ≥0∞} (h : T.minCut w = 0) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ π, T.IsCutset π ∧ ∑' e : π, w e < ε :=
  minCut_lt_iff.1 (h.trans_lt hε)

theorem IsCutset.nonempty [Infinite V] {π : Set V} (h : T.IsCutset π) : π.Nonempty := by
  obtain ⟨ξ⟩ : Nonempty T.Ray := inferInstance
  obtain ⟨n, hn⟩ := h.separates ξ
  exact ⟨_, hn⟩

/-- The weights of an infinite tree satisfy `inf_π ∑_{e ∈ π} w(e) ≥ c` if `w ≥ c`. -/
theorem le_minCut_of_le [Infinite V] {w : V → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ e, e ≠ T.root → c ≤ w e) :
    c ≤ T.minCut w := by
  refine le_iInf₂ fun π hπ ↦ ?_
  obtain ⟨e, he⟩ := hπ.nonempty
  exact (h e (hπ.ne_root he)).trans (ENNReal.le_tsum (⟨e, he⟩ : π))

theorem one_le_br [Infinite V] : 1 ≤ T.br := by
  have h := le_br (T := T) (γ := 1) le_rfl
    (zero_lt_one.trans_le (le_minCut_of_le fun e _ ↦ by simp [expWeight]))
  simpa using h

/-! ### Proposition 2.5 -/

variable (T) in
/-- **Proposition 2.5.** The branching-ruin number is the supremum of the numbers `λ > 0` for which
there is a non-zero flow `θ` with `θ(e) ≤ |e|^(-λ)` for all edges `e`. -/
theorem brr_eq_iSup_flow : T.brr = ⨆ (lam : ℝ) (_ : 0 < lam)
    (_ : ∃ θ : T.Flow, (∃ e, θ e ≠ 0) ∧ ∀ e, e ≠ T.root → θ e ≤ (T.level e : ℝ) ^ (-lam)),
      ENNReal.ofReal lam := by
  have key : ∀ lam : ℝ, 0 < T.minCut (T.powWeight lam) ↔
      ∃ θ : T.Flow, (∃ e, θ e ≠ 0) ∧ ∀ e, e ≠ T.root → θ e ≤ (T.level e : ℝ) ^ (-lam) := by
    intro lam
    constructor
    · intro h
      obtain ⟨θ, hθ1, hθ2⟩ := T.exists_flow_eq_minCut (w := T.powWeight lam)
        fun e _ ↦ powWeight_ne_top lam e
      refine ⟨θ, ?_, fun e he ↦ ?_⟩
      · rw [← hθ2, ENNReal.ofReal_pos] at h
        exact θ.strength_pos_iff.1 h
      · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hθ1 e he)
    · rintro ⟨θ, hθ1, hθ2⟩
      refine (ENNReal.ofReal_pos.2 (θ.strength_pos_iff.2 hθ1)).trans_le ?_
      exact θ.strength_le_minCut fun e he ↦ ENNReal.ofReal_le_ofReal (hθ2 e he)
  simp only [brr, key]

/-! ### The polynomial growth exponent -/

variable (T)

/-- The polynomial growth exponent
`gr_p(𝒯) = limsup_n log (n⁻¹ ∑_{k = 1}^n M_k) / log n`. -/
noncomputable def grp : EReal :=
  limsup (fun n : ℕ ↦
    ((Real.log ((∑ k ∈ Icc 1 n, (T.levelCard k : ℝ)) / n) / Real.log n : ℝ) : EReal)) atTop

theorem natCast_le_sum_levelCard [Infinite V] (n : ℕ) :
    (n : ℝ) ≤ ∑ k ∈ Icc 1 n, (T.levelCard k : ℝ) := by
  calc (n : ℝ) = ∑ k ∈ Icc 1 n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by exact_mod_cast T.levelCard_pos k

/-- The second formula in (3): `gr_p(𝒯) = limsup_n log (∑_{k = 1}^n M_k) / log n - 1`. -/
theorem grp_add_one_eq [Infinite V] : T.grp + 1 = limsup (fun n : ℕ ↦
    ((Real.log (∑ k ∈ Icc 1 n, (T.levelCard k : ℝ)) / Real.log n : ℝ) : EReal)) atTop := by
  set u : ℕ → EReal := fun n ↦
    ((Real.log ((∑ k ∈ Icc 1 n, (T.levelCard k : ℝ)) / n) / Real.log n : ℝ) : EReal) with hu
  have h1 : limsup (u + fun _ ↦ 1) atTop = limsup u atTop + 1 := by
    refine le_antisymm ?_ ?_
    · have h1 : limsup (fun _ : ℕ ↦ (1 : EReal)) atTop = 1 := limsup_const 1
      refine (EReal.limsup_add_le (.inr ?_) (.inr ?_)).trans_eq (by rw [h1])
      · rw [h1]
        exact EReal.coe_ne_top 1
      · rw [h1]
        exact EReal.coe_ne_bot 1
    · exact (by simp : limsup u atTop + 1 = limsup u atTop + liminf (fun _ ↦ (1 : EReal)) atTop)
        |>.trans_le EReal.le_limsup_add
  rw [grp, ← h1]
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hsum : (0 : ℝ) < ∑ k ∈ Icc 1 n, (T.levelCard k : ℝ) :=
    hn0.trans_le (T.natCast_le_sum_levelCard n)
  rw [Pi.add_apply, hu]
  simp only
  rw [← EReal.coe_one, ← EReal.coe_add, Real.log_div hsum.ne' hn0.ne']
  congr 1
  field_simp
  ring

/-- The number `gr_p(𝒯) + 1` is the abscissa of convergence of the Dirichlet series
`∑ M_n / n^s`. -/
theorem abscissa_levelCard [Infinite V] :
    abscissa (fun n ↦ (T.levelCard n : ℂ)) = T.grp + 1 := by
  have hpart : ∀ n, partialSum (fun n ↦ (T.levelCard n : ℂ)) n =
      ((∑ k ∈ Icc 1 n, (T.levelCard k : ℝ) : ℝ) : ℂ) := fun n ↦ by
    simp [partialSum]
  have hdiv : ¬ ∃ l, Tendsto (partialSum fun n ↦ (T.levelCard n : ℂ)) atTop (𝓝 l) := by
    rintro ⟨l, hl⟩
    refine not_tendsto_nhds_of_tendsto_atTop ?_ ‖l‖ hl.norm
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [hpart, Complex.norm_real]
    exact (T.natCast_le_sum_levelCard n).trans (le_abs_self _)
  rw [grp_add_one_eq, abscissa, seriesLimit_of_not_tendsto hdiv]
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsum : (0 : ℝ) < ∑ k ∈ Icc 1 n, (T.levelCard k : ℝ) :=
    (by positivity : (0 : ℝ) < n).trans_le (T.natCast_le_sum_levelCard n)
  rw [sub_zero, hpart, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hsum.le,
    ENNReal.log_ofReal_of_pos hsum, EReal.coe_div]

theorem _root_.RWRETrees.sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (N : ℕ) : ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem summable_iff_dirichletConverges (s : ℝ) :
    (Summable fun n : ℕ ↦ (T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s)) ↔
      DirichletConverges (fun n ↦ (T.levelCard n : ℂ)) s := by
  have hterm : ∀ N : ℕ, ∑ n ∈ Icc 1 N, (T.levelCard n : ℂ) / (n : ℂ) ^ (s : ℂ) =
      ((∑ n ∈ range N, (T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro N
    rw [sum_Icc_one_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg,
      Complex.cpow_neg, div_eq_mul_inv]
    simp
  constructor
  · intro h
    refine ⟨_, ((Complex.continuous_ofReal.tendsto _).comp h.hasSum.tendsto_sum_nat).congr
      fun N ↦ (hterm N).symm⟩
  · rintro ⟨l, hl⟩
    have h1 := (Complex.continuous_re.tendsto l).comp hl
    refine ⟨l.re, (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).2
      (h1.congr fun N ↦ ?_)⟩
    rw [Function.comp_apply, hterm, Complex.ofReal_re]

/-- The series `∑ M_n n^(-s)` converges for `s > gr_p(𝒯) + 1`. -/
theorem summable_levelCard_of_lt [Infinite V] {s : ℝ} (h : T.grp + 1 < s) :
    Summable fun n : ℕ ↦ (T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  rw [summable_iff_dirichletConverges]
  exact dirichletConverges_of_abscissa_lt (by rwa [abscissa_levelCard, Complex.ofReal_re])

/-- The series `∑ M_n n^(-s)` diverges for `s < gr_p(𝒯) + 1`. -/
theorem not_summable_levelCard_of_lt [Infinite V] {s : ℝ} (h : (s : EReal) < T.grp + 1) :
    ¬ Summable fun n : ℕ ↦ (T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  rw [summable_iff_dirichletConverges]
  exact not_dirichletConverges_of_lt_abscissa (by rwa [abscissa_levelCard, Complex.ofReal_re])

/-! ### Lemma B.2 -/

variable {T}

theorem coe_brr_le {x : EReal} (hx : 0 ≤ x)
    (h : ∀ lam : ℝ, 0 < lam → 0 < T.minCut (T.powWeight lam) → (lam : EReal) ≤ x) :
    (T.brr : EReal) ≤ x := by
  rw [← EReal.coe_toENNReal hx, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup_le fun lam ↦ iSup_le fun h0 ↦ iSup_le fun hpos ↦ ?_
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hx,
    EReal.coe_ennreal_ofReal, max_eq_left h0.le]
  exact h lam h0 hpos

theorem log_div_log_nonneg [Infinite V] (n : ℕ) :
    0 ≤ Real.log (T.levelCard n) / Real.log n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast T.levelCard_pos n)) (Real.log_natCast_nonneg n)

variable (T)

/-- **Lemma B.2**, first inequality: `br_r(𝒯) ≤ liminf_n log M_n / log n`. -/
theorem brr_le_liminf [Infinite V] : (T.brr : EReal) ≤
    liminf (fun n : ℕ ↦ ((Real.log (T.levelCard n) / Real.log n : ℝ) : EReal)) atTop := by
  refine coe_brr_le (le_liminf_of_le (by isBoundedDefault)
    (Eventually.of_forall fun n ↦ by exact_mod_cast log_div_log_nonneg n)) fun lam h0 hpos ↦ ?_
  -- the infimum is at most `M_n n^(-λ)`
  have hle : ∀ n : ℕ, T.minCut (T.powWeight lam) ≤
      ENNReal.ofReal (T.levelCard (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-lam)) := by
    intro n
    refine (T.minCut_le_levelSet n _).trans_eq ?_
    have : ∀ e ∈ T.levelSet (n + 1), T.powWeight lam e =
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-lam)) := fun e he ↦ by
      rw [powWeight, T.mem_levelSet.1 he]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rfl
  have hfin : T.minCut (T.powWeight lam) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 0)
  set c := (T.minCut (T.powWeight lam)).toReal with hc
  have hc0 : 0 < c := ENNReal.toReal_pos hpos.ne' hfin
  have hbound : ∀ n : ℕ, 2 ≤ n →
      lam + Real.log c / Real.log n ≤ Real.log (T.levelCard n) / Real.log n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hn0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hlog : 0 < Real.log (m + 1 : ℕ) := Real.log_pos (by exact_mod_cast hn)
    have hM : (0 : ℝ) < T.levelCard (m + 1) := by exact_mod_cast T.levelCard_pos _
    have h1 : c ≤ T.levelCard (m + 1) * ((m + 1 : ℕ) : ℝ) ^ (-lam) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hle m)
    have h2 := Real.log_le_log hc0 h1
    rw [Real.log_mul hM.ne' (by positivity), Real.log_rpow hn0] at h2
    rw [le_div_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ ((lam + Real.log c / Real.log n : ℝ) : EReal)) atTop
      (𝓝 (lam : EReal)) := by
    have h1 : Tendsto (fun n : ℕ ↦ lam + Real.log c / Real.log n) atTop (𝓝 (lam + 0)) :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _).const_add lam
    rw [add_zero] at h1
    exact (continuous_coe_real_ereal.tendsto lam).comp h1
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact_mod_cast hbound n hn

theorem rpow_le_of_lt_log_div {x r : ℝ} (hx : 0 < x) {n : ℕ} (hn : 2 ≤ n)
    (h : r ≤ Real.log x / Real.log n) : (n : ℝ) ^ r ≤ x := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [le_div_iff₀ hlog] at h
  rwa [← Real.log_le_log_iff (by positivity) hx, Real.log_rpow hn0]

theorem le_rpow_of_log_div_le {x r : ℝ} (hx : 0 < x) {n : ℕ} (hn : 2 ≤ n)
    (h : Real.log x / Real.log n ≤ r) : x ≤ (n : ℝ) ^ r := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [div_le_iff₀ hlog] at h
  rwa [← Real.log_le_log_iff hx (by positivity), Real.log_rpow hn0]

/-- **Lemma B.2**, second inequality: `liminf_n log M_n / log n ≤ gr_p(𝒯)`. -/
theorem liminf_le_grp [Infinite V] :
    liminf (fun n : ℕ ↦ ((Real.log (T.levelCard n) / Real.log n : ℝ) : EReal)) atTop ≤
      T.grp := by
  by_contra! hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  -- the series `∑ M_n n^(-r-1)` converges, but its terms are at least `1 / n`
  have hsum := T.summable_levelCard_of_lt (s := r + 1) (by
    rw [EReal.coe_add, EReal.coe_one]
    exact EReal.add_lt_add_right_coe hr1 1)
  have hev : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ)⁻¹ ≤
      (T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by
    have h1 := (tendsto_add_atTop_nat 1).eventually
      ((eventually_lt_of_lt_liminf hr2 (by isBoundedDefault)).and (eventually_ge_atTop 2))
    filter_upwards [h1] with n hn
    have hn0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) ^ r ≤ T.levelCard (n + 1) :=
      rpow_le_of_lt_log_div (by exact_mod_cast T.levelCard_pos _) hn.2
        (by exact_mod_cast hn.1.le)
    calc ((n + 1 : ℕ) : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ) ^ r * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_neg_one]
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h3 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine (summable_nat_add_iff N).1 (Summable.of_nonneg_of_le (fun n ↦ by positivity)
      (fun n ↦ hN (n + N) (by omega)) ((summable_nat_add_iff N).2 hsum))
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h3)

/-- **Lemma B.2**, third inequality: `gr_p(𝒯) ≤ limsup_n log M_n / log n`. -/
theorem grp_le_limsup [Infinite V] : T.grp ≤
    limsup (fun n : ℕ ↦ ((Real.log (T.levelCard n) / Real.log n : ℝ) : EReal)) atTop := by
  by_contra! hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.1 hr2
  have hrq : r < q := by exact_mod_cast hq1
  -- the series `∑ M_n n^(-q-1)` diverges, but its terms are at most `n^(r-q-1)`
  refine T.not_summable_levelCard_of_lt (s := q + 1) (by
    rw [EReal.coe_add, EReal.coe_one]
    exact EReal.add_lt_add_right_coe hq2 1) ?_
  have hev : ∀ᶠ n : ℕ in atTop, (T.levelCard (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(q + 1)) ≤
      ((n + 1 : ℕ) : ℝ) ^ (r - q - 1) := by
    have h1 := (tendsto_add_atTop_nat 1).eventually
      ((eventually_lt_of_limsup_lt hr1 (by isBoundedDefault)).and (eventually_ge_atTop 2))
    filter_upwards [h1] with n hn
    have hn0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h2 : (T.levelCard (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ r :=
      le_rpow_of_log_div_le (by exact_mod_cast T.levelCard_pos _) hn.2 (by exact_mod_cast hn.1.le)
    calc _ ≤ ((n + 1 : ℕ) : ℝ) ^ r * ((n + 1 : ℕ) : ℝ) ^ (-(q + 1)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0]; ring_nf
  have h3 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (r - q - 1) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact (summable_nat_add_iff N).1 (Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ hN (n + N) (by omega)) ((summable_nat_add_iff N).2 h3))

/-- The inequality `br_r(𝒯) ≤ gr_p(𝒯)`. -/
theorem brr_le_grp [Infinite V] : (T.brr : EReal) ≤ T.grp :=
  T.brr_le_liminf.trans T.liminf_le_grp

/-- Each level of an infinite tree contains a vertex, so that `gr_p(𝒯) ≥ 0`. -/
theorem grp_nonneg [Infinite V] : 0 ≤ T.grp := by
  rw [grp]
  refine le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (∑ k ∈ Icc 1 n, (T.levelCard k : ℝ)) / n := by
    rw [one_le_div hn0]
    exact T.natCast_le_sum_levelCard n
  exact_mod_cast div_nonneg (Real.log_nonneg h1) (Real.log_natCast_nonneg n)

/-! ### Trees with `gr_p(𝒯) < ∞` -/

theorem coe_grp_toReal [Infinite V] (h : T.grp < ⊤) : ((T.grp.toReal : ℝ) : EReal) = T.grp :=
  EReal.coe_toReal h.ne (ne_of_gt (EReal.bot_lt_zero.trans_le T.grp_nonneg))

theorem brr_ne_top [Infinite V] (h : T.grp < ⊤) : T.brr ≠ ∞ := fun h1 ↦ by
  have h2 := T.brr_le_grp
  rw [h1, EReal.coe_ennreal_top, top_le_iff] at h2
  exact h.ne h2

theorem coe_brr_toReal [Infinite V] (h : T.grp < ⊤) :
    ((T.brr.toReal : ℝ) : EReal) = (T.brr : EReal) :=
  EReal.coe_ennreal_toReal (T.brr_ne_top h)

theorem brr_toReal_le_grp_toReal [Infinite V] (h : T.grp < ⊤) : T.brr.toReal ≤ T.grp.toReal := by
  have h1 := T.brr_le_grp
  rw [← T.coe_brr_toReal h, ← T.coe_grp_toReal h] at h1
  exact_mod_cast h1

end RootedTree

end RWRETrees
