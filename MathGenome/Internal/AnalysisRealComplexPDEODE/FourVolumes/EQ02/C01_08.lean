import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.BoxIteration
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Filter Real
open scoped Topology
namespace FourVolumes.EQ02.Clocks

theorem existence : Expected.existence := by
  intro E _ _ _ f s ξ a b M h ha hb hh hle hm hf bound
  exact peano_box ha hb hh hle hm hf bound

private theorem build {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {I : Set ℝ}
    (hi : SolutionInterval I) (hz : 0 ∈ I) (hx : x 0 = 0)
    (hd : ∀ t ∈ I, HasDerivAt x (f t (x t)) t)
    (hf : Continuous (Function.uncurry f)) : solves f I x := by
  have hc : ContinuousOn x I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  exact ⟨⟨hi, fun _ _ => mem_univ _, hc, hf.comp_continuousOn (continuousOn_id.prodMk hc),
    fun t ht => (hd t ht).hasDerivWithinAt⟩, hz, hx⟩

private theorem whole : SolutionInterval univ :=
  ⟨ordConnected_univ, 0, mem_univ _, 1, mem_univ _, zero_ne_one⟩

private theorem dw (a t : ℝ) : HasDerivAt (waitPath a) (2 * max (t-a) 0) t := by
  have e : waitPath a = D13Unified.WaitingTime.curve a := by
    funext r
    rcases le_total r a with h|h
    · simp [waitPath, max_eq_right (sub_nonpos.mpr h), D13Unified.WaitingTime.curve_of_le h]
    · rw [D13Unified.WaitingTime.curve_of_ge h]
      simp [waitPath, max_eq_left (sub_nonneg.mpr h)]
  rw [e]
  exact D13Unified.WaitingTime.curve_hasDerivAt a t

private theorem cs : Continuous (Function.uncurry slow) := by
  unfold Function.uncurry slow
  fun_prop

private theorem cf : Continuous (Function.uncurry fast) := by
  unfold Function.uncurry fast
  fun_prop

private theorem cr : Continuous (Function.uncurry reverseField) := by
  unfold Function.uncurry reverseField
  fun_prop

theorem waiting : Expected.waiting := by
  constructor
  · refine build whole (mem_univ _) rfl (fun t _ => ?_) cf
    simpa [fast] using hasDerivAt_const t (0 : ℝ)
  intro a ha
  have z : waitPath a 0 = 0 := by simp [waitPath, ha]
  refine ⟨build whole (mem_univ _) z (fun t _ => ?_) cf, ?_,
    build whole (mem_univ _) (by simp [delay, z]) (fun t _ => ?_) cs, ?_⟩
  · have h : 0 ≤ max (t-a) 0 := le_max_right _ _
    simpa only [fast, waitPath, max_eq_left (sq_nonneg _), sqrt_sq h] using dw a t
  · simp [waitPath]
  · have h : 0 ≤ max (t-a) 0 := le_max_right _ _
    have e : slow t (delay a t) = 2 * max (t-a) 0 / 4 := by
      unfold slow delay waitPath
      rw [abs_of_nonneg (by positivity), sqrt_div (sq_nonneg _), sqrt_sq h,
        show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
      ring
    rw [e]
    exact (dw a t).div_const 4
  · simpa using! (dw a a).div_const 4

private theorem decreasing {I : Set ℝ} {x v : ℝ → ℝ} (hi : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (hv : ∀ t ∈ I, v t ≤ 0) : AntitoneOn x I :=
  antitoneOn_of_hasDerivWithinAt_nonpos hi
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hv t (interior_subset ht))

private theorem boundHeight {I : Set ℝ} {x : ℝ → ℝ} (h : solves slow I x) (ht : 2 ∈ I) :
    x 2 ∈ Icc (0:ℝ) 1 := by
  have sub : Icc (0:ℝ) 2 ⊆ I := h.1.1.1.out h.2.1 ht
  have hd := h.1.2.2.2.2
  have m : MonotoneOn x I := monotoneOn_of_hasDerivWithinAt_nonneg h.1.1.1.convex
    h.1.2.2.1 (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun _ _ => sqrt_nonneg _)
  have nn : ∀ t ∈ Icc (0:ℝ) 2, 0 ≤ x t := fun t ht =>
    h.2.2 ▸ m h.2.1 (sub ht) ht.1
  have hl : (0:ℝ) ∈ Icc (0:ℝ) 2 := by norm_num
  have hr : (2:ℝ) ∈ Icc (0:ℝ) 2 := by norm_num
  refine ⟨nn 2 hr, ?_⟩
  by_contra! hb
  let e := (x 2 - 1) / 4
  have he : 0 < e := by unfold e; linarith
  have pos : ∀ t ∈ Icc (0:ℝ) 2, 0 < x t + e^2 :=
    fun t ht => add_pos_of_nonneg_of_pos (nn t ht) (by positivity)
  have ma : AntitoneOn (fun t => √(x t + e^2) - t / 2) (Icc (0:ℝ) 2) := by
    apply decreasing (v := fun t => slow t (x t) / (2 * √(x t + e^2)) - 1 / 2)
      (convex_Icc _ _)
    · intro t ht
      exact ((((hd t (sub ht)).mono sub).add_const (e^2)).sqrt (pos t ht).ne').sub
        ((hasDerivAt_id' t).div_const 2).hasDerivWithinAt
    · intro t ht
      have hp := sqrt_pos.mpr (pos t ht)
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      unfold slow
      rw [abs_of_nonneg (nn t ht)]
      linarith [sqrt_le_sqrt (show x t ≤ x t + e^2 by nlinarith)]
  have b := ma hl hr (by norm_num)
  dsimp at b
  rw [h.2.2, zero_add, sqrt_sq he.le] at b
  have s := pow_le_pow_left₀ (sqrt_nonneg _) (show √(x 2 + e^2) ≤ 1 + e by linarith) 2
  rw [sq_sqrt (pos 2 hr).le] at s
  nlinarith [show 4 * e = x 2 - 1 by unfold e; ring]

theorem heights : Expected.heights := by
  intro y
  have get : y ∈ Icc (0:ℝ) 1 → ∃ a : ℝ, 0 ≤ a ∧ delay a 2 = y := by
    rintro ⟨hy, hy'⟩
    have u := sqrt_le_sqrt hy'
    rw [sqrt_one] at u
    refine ⟨2 - 2 * √y, by linarith, ?_⟩
    unfold delay waitPath
    rw [sub_sub_cancel, max_eq_left (by positivity)]
    nlinarith [sq_sqrt hy]
  have take : (∃ a : ℝ, 0 ≤ a ∧ delay a 2 = y) → ∃ I x, solves slow I x ∧ 2 ∈ I ∧ x 2 = y := by
    rintro ⟨a, ha, e⟩
    exact ⟨univ, delay a, (waiting.2 a ha).2.2.1, mem_univ _, e⟩
  have back : (∃ I x, solves slow I x ∧ 2 ∈ I ∧ x 2 = y) → y ∈ Icc (0:ℝ) 1 := by
    rintro ⟨I, x, hx, ht, rfl⟩
    exact boundHeight hx ht
  exact ⟨⟨get, back ∘ take⟩, ⟨take ∘ get, back⟩⟩

theorem forward : Expected.forward := by
  constructor
  · let k : ℝ := (√5 - 1) / 2
    have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have hk : 0 ≤ k := by unfold k; nlinarith [sqrt_nonneg 5]
    have eq : k^2 = 1 - k := by unfold k; nlinarith
    refine ⟨fun t => (k*t)^2, build ⟨ordConnected_Ici, 0, self_mem_Ici, 1, (by norm_num),
      zero_ne_one⟩ self_mem_Ici (by simp) (fun t ht => ?_) cr⟩
    change 0 ≤ t at ht
    unfold reverseField
    rw [max_eq_left (sq_nonneg _), sqrt_sq (mul_nonneg hk ht)]
    convert ((hasDerivAt_id' t).const_mul k).fun_pow 2 using 1
    norm_num
    nlinarith [congrArg (fun r => r*t) eq]
  intro I J x y hx hy t ht
  have d : AntitoneOn (fun r => (x r - y r)^2) (I ∩ J) := by
    apply decreasing (v := fun r => 2 * (x r - y r) *
      (reverseField r (x r) - reverseField r (y r)))
      (hx.1.1.1.convex.inter hy.1.1.1.convex)
    · intro r hr
      simpa using! (((hx.1.2.2.2.2 r hr.1).mono (inter_subset_left (t := J))).sub
        ((hy.1.2.2.2.2 r hr.2).mono inter_subset_right)).fun_pow 2
    · intro r _
      unfold reverseField
      rcases le_total (x r) (y r) with h|h
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))
          (by linarith [sqrt_le_sqrt (max_le_max_left (0:ℝ) h),
            sqrt_le_sqrt (max_le_max h (le_refl (0:ℝ)))])
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
          (by linarith [sqrt_le_sqrt (max_le_max h (le_refl (0:ℝ)))])
  have b := d (show (0:ℝ) ∈ I ∩ J from ⟨hx.2.1, hy.2.1⟩) ht.1 ht.2
  simp only [hx.2.2, hy.2.2, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at b
  nlinarith [sq_nonneg (x t - y t)]

private theorem step (f : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    iter f (n+1) t = ∫ r in (0:ℝ)..t, f r (iter f n r) := by
  unfold iter
  rw [Function.iterate_succ_apply']

/-- The total iterates restrict to the shared Picard iterates whenever the
closed-ball self-map is available on an interval containing zero. -/
theorem iter_on_interval (f : ℝ → ℝ → ℝ) {J : Set ℝ} (hJ : OrdConnected J)
    (hz : 0 ∈ J) {b : ℝ} (hb : 0 ≤ b)
    (H : PicardPreserves f (⟨0, hz⟩ : J)
      (⟨0, Metric.mem_closedBall_self hb⟩ : ↥(Metric.closedBall (0:ℝ) b)))
    (n : ℕ) (t : J) :
    iter f n t = (picardFromInitial f _ _ H n t : ℝ) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [step, picardFromInitial, picardIterate, Function.iterate_succ_apply']
    change _ = 0 + ∫ r in (0:ℝ)..(t:ℝ), f r (ballPathFun (picardFromInitial f _ _ H n) r)
    rw [zero_add]
    apply intervalIntegral.integral_congr
    intro r hr
    let s : J := ⟨r, hJ.uIcc_subset hz t.property hr⟩
    exact congrArg (f r) ((ih s).trans (ballPathFun_apply _ s).symm)

private theorem cycle (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    iter reverseField (2*n) t = 0 ∧ iter reverseField (2*n+1) t = t^2 := by
  have odd (m : ℕ) (h : ∀ u : ℝ, 0 ≤ u → iter reverseField (2*m) u = 0)
      (t : ℝ) (ht : 0 ≤ t) : iter reverseField (2*m+1) t = t^2 := by
    rw [step]
    calc
      _ = ∫ s in (0:ℝ)..t, 2*s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        simp [reverseField, h s hs.1]
      _ = t^2 := by
        have hd : ∀ s : ℝ, HasDerivAt (fun z : ℝ => z^2) (2*s) s :=
          fun s => by simpa using (hasDerivAt_id' s).fun_pow 2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          (by exact (by fun_prop : Continuous (fun s : ℝ => 2*s)).intervalIntegrable _ _)]
        simp

  have even : ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → iter reverseField (2*k) u = 0 := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      rw [Nat.mul_succ, show 2*k+2 = 2*k+1+1 by omega, step]
      suffices ∀ r : ℝ, 0 ≤ r → iter reverseField (2*k+1) r = r^2 by
        calc
          _ = ∫ _ in (0:ℝ)..u, (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro r hr
            rw [uIcc_of_le hu] at hr
            simp [reverseField, this r hr.1, max_eq_left (sq_nonneg r), sqrt_sq hr.1]
          _ = 0 := by simp
      exact odd k ih
  exact ⟨even n t ht, odd n (even n) t ht⟩

theorem iteration : Expected.iteration := by
  refine ⟨cs, cr, build whole (mem_univ _) rfl (fun t _ => ?_) cs, ?_, cycle, ?_⟩
  · simpa [slow] using hasDerivAt_const t (0:ℝ)
  · intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih => intro t; simp [step, ih, slow]
  intro t ht
  rintro ⟨l, hl⟩
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have a := hl.comp he
  have b := hl.comp ho
  simp only [Function.comp_def, fun n => (cycle n t ht.le).1] at a
  simp only [Function.comp_def, fun n => (cycle n t ht.le).2] at b
  have ha : l = 0 := tendsto_nhds_unique a tendsto_const_nhds
  have hb : l = t^2 := tendsto_nhds_unique b tendsto_const_nhds
  nlinarith

theorem tangent : Expected.tangent := by
  have hz : 0 ∈ lifetime := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine ⟨?_, fun h => by linarith [show (2:ℝ) < π/2 from h.2, pi_lt_four], ?_,
    fun y hy => ⟨arctan_pos.mpr hy, ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩,
      tan_arctan _⟩⟩
  · refine build ⟨ordConnected_Ioo, 0, hz, 1, ⟨by linarith [pi_pos],
      by linarith [pi_gt_three]⟩, zero_ne_one⟩ hz tan_zero (fun t ht => ?_) ?_
    · have hc := (cos_pos_of_mem_Ioo ht).ne'
      have d := hasDerivAt_tan hc
      rw [one_div, ← inv_one_add_tan_sq hc, inv_inv] at d
      exact d
    · unfold Function.uncurry
      fun_prop
  intro I x hx
  have sol : ClassicalSolution univ (fun _ _ : ℝ => (1:ℝ)) I (fun t => arctan (x t)) := by
    refine ⟨hx.1.1, fun _ _ => mem_univ _, continuous_arctan.comp_continuousOn hx.1.2.2.1,
      continuousOn_const, fun t ht => ?_⟩
    have d := (hx.1.2.2.2.2 t ht).arctan
    rw [one_div, inv_mul_cancel₀ (by positivity : 1 + x t ^ 2 ≠ 0)] at d
    exact d
  have e : ∀ t ∈ I, arctan (x t) = t := by
    intro t ht
    simpa [hx.2.2] using (sol.rebase hx.2.1).2.2.2.2.2 t ht
  constructor
  · intro t ht
    rw [← e t ht]
    exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  · intro t ht
    exact ⟨e t ht, (tan_arctan _).symm.trans (congrArg tan (e t ht))⟩

end FourVolumes.EQ02.Clocks
