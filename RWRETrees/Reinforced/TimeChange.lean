module

public import RWRETrees.Reinforced.VertexReinforced

/-! # The time change of the vertex-reinforced jump process

Let `D(t) = ∑_v (L(v, t)^2 - ℓ_v^2)`. The process `Z_{D^{-1}(t)}` has the same positions as `Z`, and its
holding time at the position after the `n`-th jump is `D(τ_{n+1}) - D(τ_n)`.

* `timeChange ℓ x s n`: the holding time `D(τ_{n+1}) - D(τ_n) = (L(x_n, τ_n) + s_n)^2 - L(x_n, τ_n)^2`.
* `newWeight ℓ x r n v`: the number `L(v, τ_n)` in terms of the new holding times `r`.
* `newDensity T ℓ x n r`: the joint density of the new holding times along the path `x`.
* `lmarginal_timeChange`: the change of variables.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace RWRETrees

variable {V : Type*} {T : RootedTree V} {ℓ : V → ℝ}

/-- The holding time after the `n`-th jump of the process `Z_{D^{-1}(t)}`, where
`D(t) = ∑_v (L(v, t)^2 - ℓ_v^2)`. -/
noncomputable def timeChange (ℓ : V → ℝ) (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (vrjpWeight ℓ x s n (x n) + s n) ^ 2 - vrjpWeight ℓ x s n (x n) ^ 2

open scoped Classical in
/-- The number `L(v, τ_n)` in terms of the holding times `r` of the time-changed process. -/
noncomputable def newWeight (ℓ : V → ℝ) (x : ℕ → V) (r : ℕ → ℝ) (n : ℕ) (v : V) : ℝ :=
  √(ℓ v ^ 2 + ∑ k ∈ range n, if x k = v then r k else 0)

theorem timeChange_congr {x x' : ℕ → V} {s s' : ℕ → ℝ} {n : ℕ} (hx : ∀ k ≤ n, x k = x' k)
    (hs : ∀ k ≤ n, s k = s' k) : timeChange ℓ x s n = timeChange ℓ x' s' n := by
  rw [timeChange, timeChange, vrjpWeight_congr hx fun k hk ↦ hs k hk.le, hx n le_rfl, hs n le_rfl]

theorem timeChange_eq_zero (x : ℕ → V) {s : ℕ → ℝ} {n : ℕ} (h : s n = 0) : timeChange ℓ x s n = 0 := by
  rw [timeChange, h, add_zero, sub_self]

/-- `L(v, τ_n)^2 = ℓ_v^2 + ∑_{k < n} 1{x_k = v} r_k`, where `r` are the new holding times. -/
theorem vrjpWeight_sq (x : ℕ → V) (s : ℕ → ℝ) (n : ℕ) (v : V) [DecidableEq V] :
    vrjpWeight ℓ x s n v ^ 2 =
      ℓ v ^ 2 + ∑ k ∈ range n, if x k = v then timeChange ℓ x s k else 0 := by
  induction n with
  | zero => rw [vrjpWeight_zero, Finset.sum_range_zero, add_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    split_ifs with h
    · rw [← h, vrjpWeight_succ_self, timeChange]
      ring
    · rw [vrjpWeight_succ_of_ne _ _ _ (Ne.symm h), add_zero]

theorem newWeight_timeChange (hℓ : ∀ v, 0 < ℓ v) (x : ℕ → V) {s : ℕ → ℝ} {n : ℕ}
    (hs : ∀ k < n, 0 ≤ s k) (v : V) :
    newWeight ℓ x (timeChange ℓ x s) n v = vrjpWeight ℓ x s n v := by
  classical
  rw [newWeight]
  convert! Real.sqrt_sq ((hℓ v).le.trans (le_vrjpWeight x hs v))
  rw [vrjpWeight_sq]

theorem newWeight_congr (x : ℕ → V) {r r' : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, r k = r' k) :
    newWeight ℓ x r n = newWeight ℓ x r' n := by
  classical
  funext v
  rw [newWeight, newWeight, Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.1 hk)]]

theorem newWeight_zero (hℓ : ∀ v, 0 < ℓ v) (x : ℕ → V) (r : ℕ → ℝ) (v : V) :
    newWeight ℓ x r 0 v = ℓ v := by
  rw [newWeight, Finset.sum_range_zero, add_zero, Real.sqrt_sq (hℓ v).le]

theorem newWeight_pos (hℓ : ∀ v, 0 < ℓ v) (x : ℕ → V) {r : ℕ → ℝ} {n : ℕ} (hr : ∀ k < n, 0 ≤ r k)
    (v : V) : 0 < newWeight ℓ x r n v := by
  rw [newWeight]
  refine Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (hℓ v) 2) (Finset.sum_nonneg fun k hk ↦ ?_))
  split_ifs
  exacts [hr k (Finset.mem_range.1 hk), le_rfl]

theorem newWeight_sq (x : ℕ → V) {r : ℕ → ℝ} {n : ℕ} (hr : ∀ k < n, 0 ≤ r k) (v : V)
    [DecidableEq V] :
    newWeight ℓ x r n v ^ 2 = ℓ v ^ 2 + ∑ k ∈ range n, if x k = v then r k else 0 := by
  rw [newWeight, Real.sq_sqrt]
  · congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by congr
  · refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k hk ↦ ?_)
    split_ifs
    exacts [hr k (Finset.mem_range.1 hk), le_rfl]

theorem newWeight_succ_of_ne (x : ℕ → V) (r : ℕ → ℝ) (n : ℕ) {v : V} (h : v ≠ x n) :
    newWeight ℓ x r (n + 1) v = newWeight ℓ x r n v := by
  rw [newWeight, newWeight, Finset.sum_range_succ, if_neg h.symm, add_zero]

theorem newWeight_succ_self (x : ℕ → V) {r : ℕ → ℝ} {n : ℕ} (hr : ∀ k < n, 0 ≤ r k) :
    newWeight ℓ x r (n + 1) (x n) = √(newWeight ℓ x r n (x n) ^ 2 + r n) := by
  classical
  rw [newWeight_sq x hr, newWeight, Finset.sum_range_succ, if_pos rfl, add_assoc]

open scoped Classical in
/-- The density of the new holding time `t` after the `n`-th jump on the event that the next position
is `x_{n+1}`, given the new holding times `r_k` for `k < n`. -/
noncomputable def newJumpDensity (T : RootedTree V) (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) (r : ℕ → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  (Set.Ioi 0).indicator (fun t ↦ ENNReal.ofReal
    ((2 * √(newWeight ℓ x r n (x n) ^ 2 + t))⁻¹ *
      ((if x (n + 1) ∈ T.nbrs (x n) then newWeight ℓ x r n (x (n + 1)) else 0) *
        Real.exp (-((∑ w ∈ T.nbrs (x n), newWeight ℓ x r n w) *
          (√(newWeight ℓ x r n (x n) ^ 2 + t) - newWeight ℓ x r n (x n))))))) t

/-- The joint density of the new holding times along the path `x`. -/
noncomputable def newDensity (T : RootedTree V) (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) (r : ℕ → ℝ) : ℝ≥0∞ :=
  ∏ k ∈ range n, newJumpDensity T ℓ x k r (r k)

/-- The substitution `t = √(a^2 + r) - a`, i.e. `r = (a + t)^2 - a^2`. -/
theorem lintegral_comp_timeChange {a : ℝ} (ha : 0 < a) (f g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioi (0 : ℝ), f t * g ((a + t) ^ 2 - a ^ 2) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * √(a ^ 2 + r))⁻¹ * (f (√(a ^ 2 + r) - a) * g r) := by
  have hsq : ∀ r : ℝ, 0 < r → √(a ^ 2 + r) ^ 2 = a ^ 2 + r := fun r hr ↦ Real.sq_sqrt (by positivity)
  have hlt : ∀ r : ℝ, 0 < r → a < √(a ^ 2 + r) := fun r hr ↦
    Real.lt_sqrt_of_sq_lt (by linarith)
  have himage : (fun r : ℝ ↦ √(a ^ 2 + r) - a) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      linarith [hlt r hr]
    · intro ht
      refine ⟨(a + t) ^ 2 - a ^ 2, by nlinarith, ?_⟩
      rw [add_sub_cancel, Real.sqrt_sq (by linarith), add_sub_cancel_left]
  have hinj : Set.InjOn (fun r : ℝ ↦ √(a ^ 2 + r) - a) (Set.Ioi 0) := fun r hr r' hr' h ↦ by
    have h1 : √(a ^ 2 + r) = √(a ^ 2 + r') := by simpa using h
    have h2 := congrArg (· ^ 2) h1
    simp only [hsq r hr, hsq r' hr'] at h2
    linarith
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ ↦ √(a ^ 2 + r) - a)
      (2 * √(a ^ 2 + r))⁻¹ (Set.Ioi 0) r := fun r (hr : 0 < r) ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ a ^ 2 + r) 1 r := (hasDerivAt_id r).const_add _
    have h2 := (h1.sqrt (by positivity)).sub_const a
    rw [one_div] at h2
    exact h2.hasDerivWithinAt
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    fun t ↦ f t * g ((a + t) ^ 2 - a ^ 2)
  rw [himage] at h1
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [abs_of_nonneg (by positivity), add_sub_cancel, hsq r hr, add_sub_cancel_left]

/-! ### Measurability -/

theorem measurable_vrjpWeight (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) (v : V) :
    Measurable fun s ↦ vrjpWeight ℓ x s n v := by
  simp only [vrjpWeight]
  refine measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦ ?_)
  split_ifs
  exacts [measurable_pi_apply k, measurable_const]

theorem measurable_newWeight (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) (v : V) :
    Measurable fun r ↦ newWeight ℓ x r n v := by
  simp only [newWeight]
  refine (measurable_const.add (Finset.measurable_fun_sum _ fun k _ ↦ ?_)).sqrt
  split_ifs
  exacts [measurable_pi_apply k, measurable_const]

theorem measurable_timeChange (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) :
    Measurable fun s ↦ timeChange ℓ x s n := by
  simp only [timeChange]
  exact (((measurable_vrjpWeight ℓ x n _).add (measurable_pi_apply n)).pow_const 2).sub
    ((measurable_vrjpWeight ℓ x n _).pow_const 2)

theorem measurable_cutTimeChange (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) :
    Measurable fun s ↦ (fun k ↦ if k < n then timeChange ℓ x s k else 0 : ℕ → ℝ) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  split_ifs
  exacts [measurable_timeChange ℓ x k, measurable_const]

theorem measurable_newJumpDensity (T : RootedTree V) (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ ↦ newJumpDensity T ℓ x n p.1 p.2 := by
  classical
  have h1 : ∀ v, Measurable fun p : (ℕ → ℝ) × ℝ ↦ newWeight ℓ x p.1 n v := fun v ↦
    (measurable_newWeight ℓ x n v).comp measurable_fst
  have h2 : Measurable fun p : (ℕ → ℝ) × ℝ ↦ √(newWeight ℓ x p.1 n (x n) ^ 2 + p.2) :=
    (((h1 _).pow_const 2).add measurable_snd).sqrt
  have h3 : (fun p : (ℕ → ℝ) × ℝ ↦ newJumpDensity T ℓ x n p.1 p.2) =
      (Prod.snd ⁻¹' Set.Ioi 0).indicator fun p ↦ ENNReal.ofReal
        ((2 * √(newWeight ℓ x p.1 n (x n) ^ 2 + p.2))⁻¹ *
          ((if x (n + 1) ∈ T.nbrs (x n) then newWeight ℓ x p.1 n (x (n + 1)) else 0) *
            Real.exp (-((∑ w ∈ T.nbrs (x n), newWeight ℓ x p.1 n w) *
              (√(newWeight ℓ x p.1 n (x n) ^ 2 + p.2) - newWeight ℓ x p.1 n (x n)))))) := by
    funext p
    rfl
  rw [h3]
  refine Measurable.indicator (Measurable.ennreal_ofReal (Measurable.mul (h2.const_mul 2).inv
    (Measurable.mul ?_ ?_))) (measurable_snd measurableSet_Ioi)
  · split_ifs
    exacts [h1 _, measurable_const]
  · exact ((Finset.measurable_fun_sum _ fun w _ ↦ h1 w).mul (h2.sub (h1 _))).neg.exp

theorem measurable_newJumpDensity_comp {Y : Type*} [MeasurableSpace Y] (T : RootedTree V) (ℓ : V → ℝ)
    (x : ℕ → V) (n : ℕ) {r : Y → ℕ → ℝ} (hr : Measurable r) {t : Y → ℝ} (ht : Measurable t) :
    Measurable fun y ↦ newJumpDensity T ℓ x n (r y) (t y) := by
  have h1 := (measurable_newJumpDensity T ℓ x n).comp (hr.prodMk ht)
  simpa only [Function.comp_def] using h1

theorem measurable_newDensity (T : RootedTree V) (ℓ : V → ℝ) (x : ℕ → V) (n : ℕ) :
    Measurable fun r ↦ newDensity T ℓ x n r := by
  simp only [newDensity]
  exact Finset.measurable_fun_prod _ fun k _ ↦
    measurable_newJumpDensity_comp T ℓ x k measurable_id (measurable_pi_apply k)

theorem newJumpDensity_congr (x : ℕ → V) {n : ℕ} {r r' : ℕ → ℝ} (h : ∀ k < n, r k = r' k) (t : ℝ) :
    newJumpDensity T ℓ x n r t = newJumpDensity T ℓ x n r' t := by
  rw [newJumpDensity, newJumpDensity, newWeight_congr x h]

theorem newDensity_succ (x : ℕ → V) (n : ℕ) (r : ℕ → ℝ) : newDensity T ℓ x (n + 1) r =
    newDensity T ℓ x n r * newJumpDensity T ℓ x n r (r n) := Finset.prod_range_succ _ _

theorem newDensity_congr (x : ℕ → V) {n : ℕ} {r r' : ℕ → ℝ} (h : ∀ k < n, r k = r' k) :
    newDensity T ℓ x n r = newDensity T ℓ x n r' := by
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  rw [h k hk', newJumpDensity_congr x fun j hj ↦ h j (hj.trans hk')]

/-! ### The change of variables -/

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **The change of variables.** On the event that the positions are `x_0, …, x_n`, the new holding
times `D(τ_{k+1}) - D(τ_k)`, `k < n`, have the joint density `newDensity`. -/
theorem lmarginal_timeChange (hℓ : ∀ v, 0 < ℓ v) (x : ℕ → V) (n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⋯∫⁻_range n, fun s ↦ pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x n s *
      F fun k ↦ if k < n then timeChange ℓ x s k else 0) 0 =
        (∫⋯∫⁻_range n, fun r ↦ newDensity T ℓ x n r * F r) 0 := by
  classical
  induction n generalizing F with
  | zero =>
    simp only [Finset.range_zero, lmarginal_empty, pathDensity, newDensity, Finset.prod_empty,
      one_mul, Nat.not_lt_zero, if_false]
    rfl
  | succ n ih =>
    have hq := isRate_vrjpWeight (V := V) ℓ
    have hpm : ∀ n, Measurable fun s ↦ pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x n s := fun n ↦ by
      have h1 : Measurable fun s : ℕ → ℝ ↦ (((), s) : Unit × (ℕ → ℝ)) :=
        measurable_const.prodMk measurable_id
      have h2 := (measurable_pathDensity (T := T) hq x n).comp h1
      simpa only [Function.comp_def] using h2
    have hm1 : Measurable fun s ↦ pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x (n + 1) s *
        F fun k ↦ if k < n + 1 then timeChange ℓ x s k else 0 :=
      (hpm (n + 1)).mul (hF.comp (measurable_cutTimeChange ℓ x (n + 1)))
    have hm2 : Measurable fun r ↦ newDensity T ℓ x (n + 1) r * F r :=
      (measurable_newDensity T ℓ x (n + 1)).mul hF
    have hupd : Measurable fun p : (ℕ → ℝ) × ℝ ↦ Function.update p.1 n p.2 := measurable_update'
    -- the function to which the induction hypothesis is applied
    set F' : (ℕ → ℝ) → ℝ≥0∞ := fun r ↦
      ∫⁻ t, newJumpDensity T ℓ x n r t * F (Function.update r n t) with hF'
    have hF'm : Measurable F' := by
      have h1 : Measurable fun p : (ℕ → ℝ) × ℝ ↦
          newJumpDensity T ℓ x n p.1 p.2 * F (Function.update p.1 n p.2) :=
        (measurable_newJumpDensity_comp T ℓ x n measurable_fst measurable_snd).mul (hF.comp hupd)
      exact h1.lintegral_prod_right'
    have hupd' : ∀ (r : ℕ → ℝ) (t : ℝ), ∀ k < n, r k = Function.update r n t k := fun r t k hk ↦
      (Function.update_of_ne hk.ne _ _).symm
    rw [Finset.range_add_one, lmarginal_insert' _ hm1 Finset.notMem_range_self,
      lmarginal_insert' _ hm2 Finset.notMem_range_self]
    have hR : (fun r ↦ ∫⁻ t, newDensity T ℓ x (n + 1) (Function.update r n t) *
        F (Function.update r n t)) = fun r ↦ newDensity T ℓ x n r * F' r := by
      funext r
      have h1 : Measurable fun t ↦ newJumpDensity T ℓ x n r t * F (Function.update r n t) :=
        (measurable_newJumpDensity_comp T ℓ x n measurable_const measurable_id).mul
          (hF.comp (measurable_update r))
      simp only [hF']
      rw [← lintegral_const_mul _ h1]
      refine lintegral_congr fun t ↦ ?_
      rw [newDensity_succ, ← newDensity_congr x (hupd' r t), ← newJumpDensity_congr x (hupd' r t),
        Function.update_self, mul_assoc]
    have hL : (fun s ↦ ∫⁻ t, pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x (n + 1)
        (Function.update s n t) * F fun k ↦ if k < n + 1 then
          timeChange ℓ x (Function.update s n t) k else 0) =
            fun s ↦ pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x n s *
              F' fun k ↦ if k < n then timeChange ℓ x s k else 0 := by
      funext s
      by_cases hs : ∀ k < n, 0 < s k
      swap
      · -- the density vanishes
        have h1 : ∀ t, pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x (n + 1)
            (Function.update s n t) = 0 := fun t ↦ by
          refine pathDensity_eq_zero _ _ fun h ↦ hs fun k hk ↦ ?_
          rw [hupd' s t k hk]
          exact h k (hk.trans (Nat.lt_succ_self n))
        simp only [h1, zero_mul, lintegral_zero, pathDensity_eq_zero () x hs]
      set a := vrjpWeight ℓ x s n (x n) with ha
      have ha0 : 0 < a := (hℓ _).trans_le (le_vrjpWeight x (fun k hk ↦ (hs k hk).le) _)
      -- the new holding times
      set σ : ℕ → ℝ := fun k ↦ if k < n then timeChange ℓ x s k else 0 with hσ
      have hσ1 : ∀ t, (fun k ↦ if k < n + 1 then timeChange ℓ x (Function.update s n t) k else 0) =
          Function.update σ n ((a + t) ^ 2 - a ^ 2) := by
        intro t
        funext k
        rcases lt_trichotomy k n with hk | rfl | hk
        · rw [if_pos (hk.trans (Nat.lt_succ_self n)), Function.update_of_ne hk.ne]
          simp only [hσ, if_pos hk]
          exact (timeChange_congr (fun _ _ ↦ rfl) fun j hj ↦ hupd' s t j (hj.trans_lt hk)).symm
        · rw [if_pos (Nat.lt_succ_self k), Function.update_self, timeChange, Function.update_self,
            ← vrjpWeight_congr (x := x) (fun _ _ ↦ rfl) (hupd' s t)]
        · rw [if_neg (by omega), Function.update_of_ne hk.ne']
          simp only [hσ, if_neg hk.not_gt]
      have hw : newWeight ℓ x σ n = vrjpWeight ℓ x s n := by
        funext v
        rw [← newWeight_timeChange hℓ x (fun k hk ↦ (hs k hk).le) v]
        exact congrFun (newWeight_congr x fun k hk ↦ by simp only [hσ, if_pos hk]) v
      have h1 : ∀ t, pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x (n + 1) (Function.update s n t) =
          pathDensity T (fun _ : Unit ↦ vrjpWeight ℓ) () x n s *
            jumpDensity T (x n) (vrjpWeight ℓ x s n) (x (n + 1)) t := fun t ↦ by
        rw [pathDensity_succ, ← pathDensity_congr hq () x (hupd' s t), Function.update_self,
          ← vrjpWeight_congr (x := x) (fun _ _ ↦ rfl) (hupd' s t)]
      simp only [h1, hσ1, mul_assoc]
      have h2 : Measurable fun t ↦ jumpDensity T (x n) (vrjpWeight ℓ x s n) (x (n + 1)) t *
          F (Function.update σ n ((a + t) ^ 2 - a ^ 2)) := by
        refine (measurable_jumpDensity (r := fun _ : ℝ ↦ vrjpWeight ℓ x s n)
          (fun u ↦ measurable_const) _ _ measurable_id).mul (hF.comp ((measurable_update σ).comp ?_))
        fun_prop
      rw [lintegral_const_mul _ h2]
      congr 1
      -- substitute `t = √(a^2 + r) - a`
      have h3 : ∀ f : ℝ → ℝ≥0∞, (∀ t, t ∉ Set.Ioi (0 : ℝ) → f t = 0) →
          ∫⁻ t, f t = ∫⁻ t in Set.Ioi (0 : ℝ), f t := fun f hf ↦ by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, hf t ht]
      simp only [hF']
      rw [h3 _ fun t ht ↦ by rw [jumpDensity, Set.indicator_of_notMem ht, zero_mul],
        h3 _ fun t ht ↦ by rw [newJumpDensity, Set.indicator_of_notMem ht, zero_mul],
        lintegral_comp_timeChange ha0 (fun t ↦ jumpDensity T (x n) (vrjpWeight ℓ x s n) (x (n + 1)) t)
          fun r ↦ F (Function.update σ n r)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have h4 : √(a ^ 2 + r) - a ∈ Set.Ioi (0 : ℝ) :=
        Set.mem_Ioi.2 (sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)))
      rw [← mul_assoc, jumpDensity, Set.indicator_of_mem h4, newJumpDensity,
        Set.indicator_of_mem (Set.mem_Ioi.2 hr), ← ENNReal.ofReal_mul (by positivity), hw, ← ha]
    rw [hL, hR]
    exact ih hF'm

end RWRETrees
