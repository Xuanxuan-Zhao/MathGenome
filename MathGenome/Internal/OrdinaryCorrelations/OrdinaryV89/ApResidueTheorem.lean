import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueTheorem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Complex Filter Metric Set
open scoped Topology Interval

namespace OrdinaryV89.ApResidueTheorem

open ApResidueTheoremSpec

private theorem analyticAt_cleared {f : ℂ → ℂ} {a : ℂ} (h : MeromorphicAt f a) :
    AnalyticAt ℂ (cleared f a (poleBound f a)) a := by
  classical
  rw [poleBound, dite_eq_left h]
  change AnalyticAt ℂ (fun z ↦ (z - a) ^ Nat.find h * f z) a
  simpa only [smul_eq_mul] using (Nat.find_spec h)

theorem laurentExpansion : ApResidueTheoremSpec.laurentExpansion := by
  intro f F a m ha he
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    (ha.hasFPowerSeriesAt.eventually_hasSum_sub.and (eventually_nhdsWithin_iff.mp he))
  refine ⟨r, hr, fun z hz hza ↦ ?_⟩
  have hw := sub_ne_zero.mpr hza
  have ht : HasSum (fun j => taylorCoefficient F a j * (z - a) ^ j) (F z) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, taylorCoefficient]
      using (hs hz).1
  convert ht.mul_left ((z - a) ^ m)⁻¹ using 1
  · ext j
    rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    ring
  · rw [← (hs hz).2 (show z ∈ ({a}ᶜ : Set ℂ) from hza)]
    simp [cleared, hw]

theorem laurentAtMeromorphicPoint : ApResidueTheoremSpec.laurentAtMeromorphicPoint :=
  fun h ↦ laurentExpansion (analyticAt_cleared h) (EventuallyEq.rfl)

private theorem local_circle_clearing {f F : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F a) (he : cleared f a m =ᶠ[𝓝[≠] a] F) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ,
      (∮ z in C(a, r), f z) = (2 * (Real.pi : ℂ) * I) * residueOfClearing F a m := by
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hF.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  have hd : DifferentiableOn ℂ F (closedBall a r) := fun z hz ↦
    (h (closedBall_subset_closedBall hr.2.le hz)).1.differentiableAt.differentiableWithinAt
  have hc : EqOn (fun z ↦ (1 / (z - a)^m) • F z) f (sphere a r) := by
    intro z hz
    have hn := ne_of_mem_sphere hz hr.1.ne'
    have hzF := (h (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall hz))).2 hn
    change (1 / (z - a) ^ m) • F z = f z
    rw [← hzF, cleared, smul_eq_mul, one_div,
      inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr hn))]
  rw [← circleIntegral.integral_congr hr.1.le hc]
  cases m with
  | zero =>
    simpa [residueOfClearing] using
      (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.1.le
  | succ m =>
    rw [hd.circleIntegral_one_div_sub_center_pow_smul hr.1 m]
    simp only [residueOfClearing, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      taylorCoefficient, smul_eq_mul]
    ring

theorem residue_eq_of_clearing : ApResidueTheoremSpec.residue_eq_of_clearing := by
  intro f F a m hf hF he
  obtain ⟨d, hd, h₁⟩ := local_circle_clearing (analyticAt_cleared hf) EventuallyEq.rfl
  obtain ⟨e, he', h₂⟩ := local_circle_clearing hF he
  have hde : 0 < min d e := lt_min hd he'
  let r := min d e / 2
  have hrd : r ∈ Ioo 0 d := ⟨half_pos hde, (half_lt_self hde).trans_le (min_le_left _ _)⟩
  have hre : r ∈ Ioo 0 e := ⟨half_pos hde, (half_lt_self hde).trans_le (min_le_right _ _)⟩
  exact mul_left_cancel₀ two_pi_I_ne_zero ((h₁ r hrd).symm.trans (h₂ r hre))

private noncomputable def principal (f : ℂ → ℂ) (a : ℂ) (z : ℂ) : ℂ :=
  let m := poleBound f a
  ∑ j ∈ Finset.range m, coefficient f a m j * (z - a) ^ ((j : ℤ) - m)

private theorem analyticAt_principal {f : ℂ → ℂ} {a z : ℂ} (hz : z ≠ a) :
    AnalyticAt ℂ (principal f a) z := by
  unfold principal
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul ?_
  exact ((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hz))

private theorem dslope_taylor_identity (g : ℂ → ℂ) (a z : ℂ) (n : ℕ) :
    g z = (∑ j ∈ Finset.range n, (Function.swap dslope a)^[j] g a * (z - a) ^ j) +
      (z - a) ^ n * (Function.swap dslope a)^[n] g z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, Function.iterate_succ_apply']
    have h := sub_smul_dslope ((Function.swap dslope a)^[n] g) a z
    simp only [smul_eq_mul] at h
    change (z - a) * dslope ((Function.swap dslope a)^[n] g) a z = _ at h
    change _ = _ + ((z - a) ^ n * (z - a)) *
      dslope ((Function.swap dslope a)^[n] g) a z
    linear_combination ih - (z - a) ^ n * h

private theorem principal_remainder {f : ℂ → ℂ} {a : ℂ} (h : MeromorphicAt f a) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ z ≠ a, f z = g z + principal f a z := by
  let m := poleBound f a
  let F := cleared f a m
  have ha : AnalyticAt ℂ F a := analyticAt_cleared h
  let p := FormalMultilinearSeries.ofScalars ℂ (coefficient f a m)
  have hp : HasFPowerSeriesAt F p a := ha.hasFPowerSeriesAt
  have hc (j : ℕ) : (Function.swap dslope a)^[j] F a = coefficient f a m j := by
    have hj := (hp.has_fpower_series_iterate_dslope_fslope j).coeff_zero 1
    change (FormalMultilinearSeries.fslope^[j] p).coeff 0 = _ at hj
    rw [FormalMultilinearSeries.coeff_iterate_fslope, zero_add] at hj
    rw [← hj]
    change (FormalMultilinearSeries.ofScalars ℂ (coefficient f a m) j) (fun _ ↦ 1) = _
    simpa only [one_pow, smul_eq_mul, mul_one] using
      (FormalMultilinearSeries.ofScalars_apply_eq (coefficient f a m) (1 : ℂ) j)
  refine ⟨_, (hp.has_fpower_series_iterate_dslope_fslope m).analyticAt, fun z hz ↦ ?_⟩
  have hw := sub_ne_zero.mpr hz
  have ht := dslope_taylor_identity F a z m
  simp_rw [hc] at ht
  have he := congrArg (fun w : ℂ ↦ ((z - a) ^ m)⁻¹ * w) ht
  simp only [F, cleared, inv_mul_cancel_left₀ (pow_ne_zero _ hw), mul_add,
    Finset.mul_sum] at he
  rw [he, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

/-- Subtract all principal parts and fill in the finite set using the analytic remainders. -/
private theorem analytic_principal_remainder {U V : Set ℂ} {P : Finset ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hh : AnalyticOnNhd ℂ f (V \ ↑P)) (hP : ↑P ⊆ U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧
      ∀ z ∉ P, f z = g z + ∑ a ∈ P, principal f a z := by
  classical
  have hex (a : ℂ) (ha : a ∈ P) := principal_remainder (hf a (hP ha))
  let G (a : ℂ) : ℂ → ℂ :=
    if ha : a ∈ P then Classical.choose (hex a ha) else 0
  have hg (a : ℂ) (ha : a ∈ P) :
      AnalyticAt ℂ (G a) a ∧ ∀ z ≠ a, f z = G a z + principal f a z := by
    simpa only [G, dite_eq_left ha] using Classical.choose_spec (hex a ha)
  let g (z : ℂ) := if z ∈ P then G z z - ∑ a ∈ P.erase z, principal f a z
    else f z - ∑ a ∈ P, principal f a z
  refine ⟨g, ?_, fun z hz ↦ by simp [g, hz]⟩
  intro z hz
  by_cases h : z ∈ P
  · have han : AnalyticAt ℂ (fun w ↦ G z w - ∑ a ∈ P.erase z, principal f a w) z :=
      (hg z h).1.sub (Finset.analyticAt_fun_sum _ fun a ha ↦
        analyticAt_principal (Finset.ne_of_mem_erase ha).symm)
    apply han.congr
    filter_upwards [(P.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show z ∈ (↑(P.erase z) : Set ℂ)ᶜ by simp)] with w hw
    by_cases hwz : w = z
    · subst w
      simp [g, h]
    · have hwn : w ∉ P := fun hp ↦ hw (Finset.mem_erase.mpr ⟨hwz, hp⟩)
      rw [show g w = f w - ∑ a ∈ P, principal f a w by simp [g, hwn],
        (hg z h).2 w hwz, ← Finset.sum_erase_add _ _ h]
      ring
  · have han : AnalyticAt ℂ (fun w ↦ f w - ∑ a ∈ P, principal f a w) z :=
      (hh z ⟨hz, h⟩).sub (Finset.analyticAt_fun_sum _ fun a ha ↦
        analyticAt_principal (ne_of_mem_of_not_mem ha h).symm)
    apply han.congr
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds h] with w hw
    simp [g, show w ∉ P from hw]

private theorem principal_sum_eq {f : ℂ → ℂ} {a K : ℂ} {L : ℤ → ℂ}
    (hone : L (-1) = K) (hzero : ∀ n ≠ -1, L n = 0) :
    (∑ j ∈ Finset.range (poleBound f a),
      coefficient f a (poleBound f a) j * L ((j : ℤ) - (poleBound f a : ℤ))) =
      K * residue f a := by
  let m := poleBound f a
  change (∑ j ∈ Finset.range m, coefficient f a m j * L ((j : ℤ) - (m : ℤ))) =
    K * (if m = 0 then 0 else coefficient f a m (m - 1))
  by_cases hm : m = 0
  · simp [hm]
  rw [ite_eq_right hm, Finset.sum_eq_single (m - 1)]
  · have he : ((m - 1 : ℕ) : ℤ) - (m : ℤ) = -1 := by omega
    rw [he, hone, mul_comm]
  · intro j hj hj'
    rw [hzero _ (by omega), mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_range.mpr (by omega)))

theorem diskResidueFormula : ApResidueTheoremSpec.diskResidueFormula := by
  rintro U f P c r ⟨_, hf, hfa, hr, hU, hP⟩
  obtain ⟨g, hg, he⟩ := analytic_principal_remainder hf hfa
    (hP.trans (ball_subset_closedBall.trans hU))
  have hdis {a : ℂ} (ha : a ∈ P) {z : ℂ} (hz : z ∈ sphere c r) : z ≠ a := by
    rintro rfl
    exact (sphere_disjoint_ball (x := c) (ε := r)).le_bot ⟨hz, hP ha⟩
  have hpg (a : ℂ) (ha : a ∈ P) : ContinuousOn (principal f a) (sphere c r) :=
    fun z hz ↦ (analyticAt_principal (hdis ha hz)).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (sphere c r) := hg.continuousOn.mono sphere_subset_closedBall
  have hgz : (∮ z in C(c, r), g z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      hg.continuousOn (fun z hz ↦ (hg z (ball_subset_closedBall hz.1)).differentiableAt)
  have hsum : ContinuousOn (fun z ↦ ∑ a ∈ P, principal f a z) (sphere c r) :=
    continuousOn_finsetSum _ hpg
  calc
    (∮ z in C(c, r), f z) = ∮ z in C(c, r), g z + ∑ a ∈ P, principal f a z :=
      circleIntegral.integral_congr hr.le (fun z hz ↦ he z (fun ha ↦ hdis ha hz rfl))
    _ = (∮ z in C(c, r), g z) + ∑ a ∈ P, ∮ z in C(c, r), principal f a z := by
      rw [circleIntegral.integral_add (hcg.circleIntegrable hr.le) (hsum.circleIntegrable hr.le),
        circleIntegral.integral_fun_sum (fun a ha ↦ (hpg a ha).circleIntegrable hr.le)]
    _ = _ := by
      rw [hgz, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      unfold principal
      rw [circleIntegral.integral_fun_sum]
      · simp_rw [circleIntegral.integral_const_mul]
        apply principal_sum_eq (L := fun n ↦ ∮ z in C(c, r), (z - a) ^ n)
        · simpa only [zpow_neg_one] using circleIntegral.integral_sub_inv_of_mem_ball (hP ha)
        · intro n hn
          exact circleIntegral.integral_sub_zpow_of_ne hn c a r
      · intro j _
        apply ContinuousOn.circleIntegrable hr.le
        intro z hz
        have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
        exact (analyticAt_const.mul (hsub.zpow (sub_ne_zero.mpr (hdis ha hz)))).continuousAt.continuousWithinAt

private def rectangleBoundary (u v : ℂ) : Set ℂ :=
  closedRectangle u v \ openRectangle u v

private theorem on_horizontal {u v : ℂ} {x y : ℝ}
    (hx : x ∈ Icc u.re v.re) (hy : u.im ≤ v.im) (he : y = u.im ∨ y = v.im) :
    (x + y * I : ℂ) ∈ rectangleBoundary u v := by
  rcases he with rfl | rfl <;>
    simp [rectangleBoundary, closedRectangle, openRectangle, mem_reProdIm, hx, hy]

private theorem on_vertical {u v : ℂ} {x y : ℝ}
    (hy : y ∈ Icc u.im v.im) (hx : u.re ≤ v.re) (he : x = u.re ∨ x = v.re) :
    (x + y * I : ℂ) ∈ rectangleBoundary u v := by
  rcases he with rfl | rfl <;>
    simp [rectangleBoundary, closedRectangle, openRectangle, mem_reProdIm, hy, hx]

private theorem integrable_horizontal {u v : ℂ} {f : ℂ → ℂ} {y : ℝ}
    (hc : ContinuousOn f (rectangleBoundary u v)) (hx : u.re ≤ v.re) (hy : u.im ≤ v.im)
    (he : y = u.im ∨ y = v.im) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) MeasureTheory.volume u.re v.re :=
  (hc.comp (by fun_prop) (fun _ ht ↦ on_horizontal ht hy he)).intervalIntegrable_of_Icc hx

private theorem integrable_vertical {u v : ℂ} {f : ℂ → ℂ} {x : ℝ}
    (hc : ContinuousOn f (rectangleBoundary u v)) (hx : u.re ≤ v.re) (hy : u.im ≤ v.im)
    (he : x = u.re ∨ x = v.re) :
    IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) MeasureTheory.volume u.im v.im :=
  (hc.comp (by fun_prop) (fun _ ht ↦ on_vertical ht hx he)).intervalIntegrable_of_Icc hy

private theorem rectangleIntegral_congr {u v : ℂ} {f g : ℂ → ℂ}
    (hx : u.re ≤ v.re) (hy : u.im ≤ v.im) (he : EqOn f g (rectangleBoundary u v)) :
    rectangleIntegral u v f = rectangleIntegral u v g := by
  unfold rectangleIntegral
  have hh (y : ℝ) (hy' : y = u.im ∨ y = v.im) :
      (∫ x : ℝ in u.re..v.re, f (x + y * I)) = ∫ x : ℝ in u.re..v.re, g (x + y * I) :=
    intervalIntegral.integral_congr fun _ ht ↦ he (on_horizontal ((uIcc_of_le hx) ▸ ht) hy hy')
  have hv (x : ℝ) (hx' : x = u.re ∨ x = v.re) :
      (∫ y : ℝ in u.im..v.im, f (x + y * I)) = ∫ y : ℝ in u.im..v.im, g (x + y * I) :=
    intervalIntegral.integral_congr fun _ ht ↦ he (on_vertical ((uIcc_of_le hy) ▸ ht) hx hx')
  rw [hh _ (Or.inl rfl), hh _ (Or.inr rfl), hv _ (Or.inr rfl), hv _ (Or.inl rfl)]

private theorem rectangleIntegral_add {u v : ℂ} {f g : ℂ → ℂ}
    (hx : u.re ≤ v.re) (hy : u.im ≤ v.im)
    (hf : ContinuousOn f (rectangleBoundary u v)) (hg : ContinuousOn g (rectangleBoundary u v)) :
    rectangleIntegral u v (fun z ↦ f z + g z) =
      rectangleIntegral u v f + rectangleIntegral u v g := by
  unfold rectangleIntegral
  rw [intervalIntegral.integral_add (integrable_horizontal hf hx hy (Or.inl rfl))
        (integrable_horizontal hg hx hy (Or.inl rfl)),
      intervalIntegral.integral_add (integrable_horizontal hf hx hy (Or.inr rfl))
        (integrable_horizontal hg hx hy (Or.inr rfl)),
      intervalIntegral.integral_add (integrable_vertical hf hx hy (Or.inr rfl))
        (integrable_vertical hg hx hy (Or.inr rfl)),
      intervalIntegral.integral_add (integrable_vertical hf hx hy (Or.inl rfl))
        (integrable_vertical hg hx hy (Or.inl rfl))]
  ring

private theorem rectangleIntegral_sum {u v : ℂ} {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (hx : u.re ≤ v.re) (hy : u.im ≤ v.im)
    (h : ∀ i ∈ s, ContinuousOn (F i) (rectangleBoundary u v)) :
    rectangleIntegral u v (fun z ↦ ∑ i ∈ s, F i z) = ∑ i ∈ s, rectangleIntegral u v (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectangleIntegral]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs i (hi : i ∈ s) := h i (Finset.mem_insert_of_mem hi)
    rw [rectangleIntegral_add hx hy (h a (Finset.mem_insert_self a s))
      (continuousOn_finsetSum _ hs), ih hs]

private theorem rectangleIntegral_const_mul (u v k : ℂ) (f : ℂ → ℂ) :
    rectangleIntegral u v (fun z ↦ k * f z) = k * rectangleIntegral u v f := by
  simp only [rectangleIntegral, intervalIntegral.integral_const_mul]
  ring

private theorem horizontal_ftc {u v : ℂ} {y : ℝ} {F f : ℂ → ℂ} (hx : u.re ≤ v.re)
    (h : ∀ x ∈ Icc u.re v.re, HasDerivAt F (f (x + y * I)) (x + y * I))
    (hi : IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) MeasureTheory.volume u.re v.re) :
    (∫ x : ℝ in u.re..v.re, f (x + y * I)) = F (v.re + y * I) - F (u.re + y * I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ F (x + y * I)) (fun x ht ↦ ?_) hi
  have hd := (h x ((uIcc_of_le hx) ▸ ht)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (y * I))
  simpa [Function.comp_def] using hd.comp_ofReal

private theorem vertical_ftc {u v : ℂ} {x : ℝ} {F f : ℂ → ℂ} (hy : u.im ≤ v.im)
    (h : ∀ y ∈ Icc u.im v.im, HasDerivAt F (f (x + y * I)) (x + y * I))
    (hi : IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) MeasureTheory.volume u.im v.im) :
    I * (∫ y : ℝ in u.im..v.im, f (x + y * I)) =
      F (x + v.im * I) - F (x + u.im * I) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ F (x + y * I)) (fun y ht ↦ ?_) (hi.const_mul I)
  have hd := (h y ((uIcc_of_le hy) ▸ ht)).comp (y : ℂ)
    (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ))
  simpa [Function.comp_def, mul_comm] using hd.comp_ofReal

private theorem rectangleIntegral_zpow_ne {u v a : ℂ} {n : ℤ}
    (hx : u.re ≤ v.re) (hy : u.im ≤ v.im) (ha : a ∈ openRectangle u v) (hn : n ≠ -1) :
    rectangleIntegral u v (fun z ↦ (z - a) ^ n) = 0 := by
  have hne (z : ℂ) (hz : z ∈ rectangleBoundary u v) : z ≠ a := fun e ↦ hz.2 (e.symm ▸ ha)
  let F (z : ℂ) : ℂ := (z - a) ^ (n + 1) / ((n + 1 : ℤ) : ℂ)
  have hd (z : ℂ) (hz : z ∈ rectangleBoundary u v) : HasDerivAt F ((z - a) ^ n) z := by
    have hn' : ((n + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    convert (((hasDerivAt_zpow (n + 1) (z - a) (Or.inl (sub_ne_zero.mpr (hne z hz)))).comp z
      ((hasDerivAt_id z).sub_const a)).div_const ((n + 1 : ℤ) : ℂ)) using 1
    · simp [F]
    · simp only [add_sub_cancel_right, mul_one, mul_div_cancel_left₀ _ hn']
  have hc : ContinuousOn (fun z ↦ (z - a) ^ n) (rectangleBoundary u v) := fun z hz ↦
    have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
    (hsub.zpow (sub_ne_zero.mpr (hne z hz))).continuousAt.continuousWithinAt
  have hh (y : ℝ) (he : y = u.im ∨ y = v.im) :=
    horizontal_ftc (f := fun z ↦ (z - a) ^ n) hx
      (fun _ ht ↦ hd _ (on_horizontal ht hy he)) (integrable_horizontal hc hx hy he)
  have hv (x : ℝ) (he : x = u.re ∨ x = v.re) :=
    vertical_ftc (f := fun z ↦ (z - a) ^ n) hy
      (fun _ ht ↦ hd _ (on_vertical ht hx he)) (integrable_vertical hc hx hy he)
  unfold rectangleIntegral
  rw [hh _ (Or.inl rfl), hh _ (Or.inr rfl), hv _ (Or.inr rfl), hv _ (Or.inl rfl)]
  ring

private theorem log_neg_of_im_pos {z : ℂ} (h : 0 < z.im) :
    log (-z) = log z - (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]

private theorem log_neg_of_im_neg {z : ℂ} (h : z.im < 0) :
    log (-z) = log z + (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

/-- The logarithm has a branch on each edge. The change on the left edge gives the residue. -/
private theorem rectangleIntegral_inv {u v a : ℂ} (hx : u.re ≤ v.re) (hy : u.im ≤ v.im)
    (ha : a ∈ openRectangle u v) :
    rectangleIntegral u v (fun z ↦ (z - a)⁻¹) = 2 * (Real.pi : ℂ) * I := by
  let F (z : ℂ) : ℂ := log (z - a)
  let G (z : ℂ) : ℂ := log (-(z - a))
  have hd (z : ℂ) (hz : z - a ∈ slitPlane) : HasDerivAt F (z - a)⁻¹ z := by
    simpa [F, Function.comp_def] using
      (hasDerivAt_log hz).comp z ((hasDerivAt_id z).sub_const a)
  have hl (z : ℂ) (hz : -(z - a) ∈ slitPlane) : HasDerivAt G (z - a)⁻¹ z := by
    simpa only [G, Function.comp_def, Pi.neg_apply, id_eq, inv_neg, mul_neg, mul_one, neg_neg] using
      (hasDerivAt_log hz).comp z (((hasDerivAt_id z).sub_const a).neg)
  have hc : ContinuousOn (fun z ↦ (z - a)⁻¹) (rectangleBoundary u v) := by
    intro z hz
    have hne : z ≠ a := fun h ↦ hz.2 (h.symm ▸ ha)
    exact ((continuousAt_id.sub (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ a) z)).inv₀
      (sub_ne_zero.mpr hne)).continuousWithinAt
  have hax : u.re < a.re ∧ a.re < v.re := ha.1
  have hay : u.im < a.im ∧ a.im < v.im := ha.2
  have hb := horizontal_ftc (u := u) (v := v) (y := u.im) (f := fun z ↦ (z - a)⁻¹) hx
    (fun x _ ↦ hd _ (mem_slitPlane_iff.2 (Or.inr (by simp; linarith [hay.1]))))
    (integrable_horizontal hc hx hy (Or.inl rfl))
  have ht := horizontal_ftc (u := u) (v := v) (y := v.im) (f := fun z ↦ (z - a)⁻¹) hx
    (fun x _ ↦ hd _ (mem_slitPlane_iff.2 (Or.inr (by simp; linarith [hay.2]))))
    (integrable_horizontal hc hx hy (Or.inr rfl))
  have hr := vertical_ftc (u := u) (v := v) (x := v.re) (f := fun z ↦ (z - a)⁻¹) hy
    (fun y _ ↦ hd _ (mem_slitPlane_iff.2 (Or.inl (by simp [sub_pos.mpr hax.2]))))
    (integrable_vertical hc hx hy (Or.inr rfl))
  have hleft := vertical_ftc (u := u) (v := v) (x := u.re) (f := fun z ↦ (z - a)⁻¹) hy
    (fun y _ ↦ hl _ (mem_slitPlane_iff.2 (Or.inl (by simpa using hax.1))))
    (integrable_vertical hc hx hy (Or.inl rfl))
  have htop : G (u.re + v.im * I) = F (u.re + v.im * I) - (Real.pi : ℂ) * I :=
    log_neg_of_im_pos (by simpa using sub_pos.mpr hay.2)
  have hbot : G (u.re + u.im * I) = F (u.re + u.im * I) + (Real.pi : ℂ) * I :=
    log_neg_of_im_neg (by simpa using sub_neg.mpr hay.1)
  unfold rectangleIntegral
  rw [hb, ht, hr, hleft, htop, hbot]
  ring

private theorem rectangleIntegral_affine_kernel {u v b d p : ℂ}
    (n : ℤ) :
    rectangleIntegral u v (fun z ↦ d * (rectangleMap b d z - rectangleMap b d p) ^ n) =
      (d * d ^ n) * rectangleIntegral u v (fun z ↦ (z - p) ^ n) := by
  rw [← rectangleIntegral_const_mul]
  congr 1
  funext z
  rw [show rectangleMap b d z - rectangleMap b d p = d * (z - p) by unfold rectangleMap; ring,
    mul_zpow, mul_assoc]

theorem mappedRectangleResidueFormula : ApResidueTheoremSpec.mappedRectangleResidueFormula := by
  rintro U f P u v b d ⟨hd, _, hf, hfa, hx, hy, hU, hP⟩
  let T := rectangleMap b d
  have hT : Function.Injective T := fun x y he ↦
    mul_left_cancel₀ hd (add_left_cancel he)
  have hTa (z : ℂ) : AnalyticAt ℂ T z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hsub : openRectangle u v ⊆ closedRectangle u v :=
    fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  obtain ⟨g, hg, he⟩ := analytic_principal_remainder hf hfa
    (hP.trans ((Set.image_mono hsub).trans hU))
  have hdis {a : ℂ} (ha : a ∈ P) {z : ℂ} (hz : z ∈ rectangleBoundary u v) : T z ≠ a := by
    obtain ⟨p, hp, rfl⟩ := hP ha
    intro heq
    exact hz.2 (hT heq ▸ hp)
  have hpg (a : ℂ) (ha : a ∈ P) :
      ContinuousOn (fun z ↦ principal f a (T z)) (rectangleBoundary u v) :=
    fun z hz ↦ ((analyticAt_principal (hdis ha hz)).comp (hTa z)).continuousAt.continuousWithinAt
  have hgc : DifferentiableOn ℂ (g ∘ T) (closedRectangle u v) := fun z hz ↦
    ((hg (T z) (mem_image_of_mem T hz)).comp (hTa z)).differentiableAt.differentiableWithinAt
  have hgz : rectangleIntegral u v (g ∘ T) = 0 := by
    rw [closedRectangle, ← uIcc_of_le hx.le, ← uIcc_of_le hy.le] at hgc
    simpa only [rectangleIntegral, smul_eq_mul] using
      integral_boundary_rect_eq_zero_of_differentiableOn (g ∘ T) u v hgc
  calc
    mappedRectangleIntegral u v b d f = d * rectangleIntegral u v (fun z ↦ f (T z)) :=
      rectangleIntegral_const_mul u v d _
    _ = d * rectangleIntegral u v (fun z ↦ g (T z) + ∑ a ∈ P, principal f a (T z)) := by
      congr 1
      exact rectangleIntegral_congr hx.le hy.le
        (fun z hz ↦ he (T z) (fun ha ↦ hdis ha hz rfl))
    _ = d * (rectangleIntegral u v (g ∘ T) +
        ∑ a ∈ P, rectangleIntegral u v (fun z ↦ principal f a (T z))) := by
      rw [rectangleIntegral_add (f := fun z ↦ g (T z)) hx.le hy.le
        (hgc.continuousOn.mono sdiff_subset) (continuousOn_finsetSum _ hpg),
        rectangleIntegral_sum hx.le hy.le hpg]
      rfl
    _ = _ := by
      rw [hgz, zero_add, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨p, hp, hpa⟩ := hP ha
      unfold principal
      rw [rectangleIntegral_sum hx.le hy.le]
      · simp_rw [rectangleIntegral_const_mul, Finset.mul_sum, mul_left_comm d]
        apply principal_sum_eq (L := fun n ↦
          d * rectangleIntegral u v (fun z ↦ (T z - a) ^ n))
        · rw [← rectangleIntegral_const_mul, ← hpa]
          unfold T
          rw [rectangleIntegral_affine_kernel]
          simp only [zpow_neg_one, mul_inv_cancel₀ hd, one_mul]
          exact rectangleIntegral_inv hx.le hy.le hp
        · intro n hn
          rw [← rectangleIntegral_const_mul, ← hpa]
          unfold T
          rw [rectangleIntegral_affine_kernel,
            rectangleIntegral_zpow_ne hx.le hy.le hp hn, mul_zero]
      · intro j _ z hz
        have hsub' : AnalyticAt ℂ (fun w ↦ T w - a) z := (hTa z).sub analyticAt_const
        exact (analyticAt_const.mul
          (hsub'.zpow (sub_ne_zero.mpr (hdis ha hz)))).continuousAt.continuousWithinAt

theorem rectangleResidueFormula : ApResidueTheoremSpec.rectangleResidueFormula := by
  rintro U f P u v ⟨ho, hf, hfa, hx, hy, hU, hP⟩
  have h : rectangleMap 0 1 = id := by funext z; simp [rectangleMap]
  have ha : mappedRectangleAdmissible U f P u v 0 1 := by
    simp only [mappedRectangleAdmissible, h, image_id]
    exact ⟨one_ne_zero, ho, hf, hfa, hx, hy, hU, hP⟩
  simpa only [mappedRectangleIntegral, h, id_eq, one_mul] using mappedRectangleResidueFormula ha

theorem truncatedContourLimit : ApResidueTheoremSpec.truncatedContourLimit := by
  intro ι l _ f P J B j b s he hj hb hs
  have h := tendsto_nhds_unique_of_eventuallyEq (hj.add hb) (tendsto_const_nhds.mul hs) he
  exact eq_sub_of_add_eq h

theorem truncatedDiskLimit : ApResidueTheoremSpec.truncatedDiskLimit := by
  intro ι l _ f U P c r J B j b s ha he hj hb hs
  apply truncatedContourLimit (f := f) (P := P) _ hj hb hs
  filter_upwards [ha, he] with n hna hne
  exact hne.trans (diskResidueFormula hna)

theorem truncatedRectangleLimit : ApResidueTheoremSpec.truncatedRectangleLimit := by
  intro ι l _ f U P u v J B j b s ha he hj hb hs
  apply truncatedContourLimit (f := f) (P := P) _ hj hb hs
  filter_upwards [ha, he] with n hna hne
  exact hne.trans (rectangleResidueFormula hna)

theorem truncatedMappedRectangleLimit : ApResidueTheoremSpec.truncatedMappedRectangleLimit := by
  intro ι l _ f U P u v b d J B j β s ha he hj hb hs
  apply truncatedContourLimit (f := f) (P := P) _ hj hb hs
  filter_upwards [ha, he] with n hna hne
  exact hne.trans (mappedRectangleResidueFormula hna)

end OrdinaryV89.ApResidueTheorem
