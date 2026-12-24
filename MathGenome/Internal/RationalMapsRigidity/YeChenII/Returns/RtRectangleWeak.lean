import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangleWeak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangleAverage
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Thintorus
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weyl
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Filter MeasureTheory Complex
open scoped ENNReal NNReal ContDiff Topology

namespace YeChenII

open private rectangle_open rectangle_convex rectangle_margin from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRectangleAverage
open private composition_derivative fderiv_complex coordinate_change from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

namespace RtRectangleWeak

open RtRectangleDefSpec RtRectangleAverageSpec RtRectangleWeakSpec
open QcSpec QcweakSpec
open DiskSpec (HolomorphicOn planeArea)

private theorem rectangle_mono {X Y s t : ℝ} (h : t ≤ s) :
    trimmedRectangle X Y s ⊆ trimmedRectangle X Y t :=
  fun _ hz => rectangle_margin hz (by simpa using sub_nonneg.mpr h)

private def coordinateHomeomorph {X Y r d ε c C : ℝ} {P Θ T : ℂ → ℂ}
    (h : SmoothCoordinate X Y r d ε c C P Θ T) : OpenPartialHomeomorph ℂ ℂ where
  toFun := Θ
  invFun := T
  source := trimmedRectangle X Y r
  target := Θ '' trimmedRectangle X Y r
  map_source' := fun _ hz => mem_image_of_mem _ hz
  map_target' := fun _ hw => by
    obtain ⟨z, hz, rfl⟩ := hw
    rwa [h.leftInverse hz]
  left_inv' := h.leftInverse
  right_inv' := h.rightInverse
  continuousOn_toFun := h.regular.continuousOn
  continuousOn_invFun := h.inverseRegular.continuousOn
  open_source := rectangle_open X Y r
  open_target := h.openImage

private theorem inverse_error {L M : ℂ →L[ℝ] ℂ} {δ : ℝ}
    (hcomp : L.comp M = ContinuousLinearMap.id ℝ ℂ)
    (hL : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    ‖M‖ ≤ 2 ∧ ‖M - ContinuousLinearMap.id ℝ ℂ‖ ≤ 2 * δ := by
  let E := ContinuousLinearMap.id ℝ ℂ
  have hdiff : M - E = (E - L).comp M := by
    ext v
    have hv := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) hcomp
    change L (M v) = v at hv
    simp [E, hv]
  have hb : ‖M - E‖ ≤ δ * ‖M‖ := by
    rw [hdiff]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  have hm : ‖M‖ ≤ 2 := by
    have ht := norm_add_le (M - E) E
    rw [sub_add_cancel, ContinuousLinearMap.norm_id] at ht
    linarith [mul_le_mul_of_nonneg_right hδ (norm_nonneg M)]
  exact ⟨hm, hb.trans (by simpa [mul_comm] using
    mul_le_mul_of_nonneg_left hm ((norm_nonneg _).trans hL))⟩

private theorem wirtinger_error {L : ℂ →L[ℝ] ℂ} {δ : ℝ}
    (hL : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ) :
    ‖wirtingerZ (L 1) (L I) - 1‖ ≤ δ ∧ ‖wirtingerBar (L 1) (L I)‖ ≤ δ := by
  have hx := ((L - ContinuousLinearMap.id ℝ ℂ).le_opNorm (1 : ℂ))
  have hy := ((L - ContinuousLinearMap.id ℝ ℂ).le_opNorm I)
  simp only [sub_apply, ContinuousLinearMap.id_apply, norm_one,
    norm_I, mul_one] at hx hy
  have hy' : ‖I * (L I - I)‖ ≤ δ := by simpa [norm_mul] using hy.trans hL
  constructor
  · rw [show wirtingerZ (L 1) (L I) - 1 =
      ((L 1 - 1) - I * (L I - I)) / 2 by
        change (L 1 - I * L I) / 2 - 1 = _
        linear_combination -(1 / 2 : ℂ) * I_mul_I]
    rw [norm_div, norm_ofNat]
    linarith [(norm_sub_le (L 1 - 1) (I * (L I - I))).trans (add_le_add (hx.trans hL) hy')]
  · rw [show wirtingerBar (L 1) (L I) =
      ((L 1 - 1) + I * (L I - I)) / 2 by
        change (L 1 + I * L I) / 2 = _
        linear_combination (1 / 2 : ℂ) * I_mul_I]
    rw [norm_div, norm_ofNat]
    linarith [(norm_add_le (L 1 - 1) (I * (L I - I))).trans (add_le_add (hx.trans hL) hy')]

private theorem inverse_bounds {X Y r d ε c C : ℝ} {P Θ T : ℂ → ℂ}
    (h : SmoothCoordinate X Y r d ε c C P Θ T) (hδ : C * ε / r ≤ 1 / 8)
    {w : ℂ} (hw : w ∈ trimmedRectangle X Y (2 * r)) :
    planeDz T w ≠ 0 ∧ ‖inverseCoefficient T w‖ ≤ 4 * C * ε / r ∧
      0 < planeJacobian T w ∧ planeJacobian T w ≤ 4 := by
  let e := coordinateHomeomorph h
  have hs : SmoothPlaneCoordinate e := ⟨h.regular, h.inverseRegular⟩
  have hw' : w ∈ e.target := h.imageContains hw
  have hc := composition_derivative (T := e.symm) ⟨hs.2, hs.1⟩ hw'
  change (fderiv ℝ Θ (T w)).comp (fderiv ℝ T w) = _ at hc
  have hT : T w ∈ trimmedRectangle X Y r := e.map_target hw'
  obtain ⟨_, hinv⟩ := inverse_error hc (h.derivativeBound _ hT) (by linarith)
  obtain ⟨hz, hb⟩ := wirtinger_error hinv
  change ‖planeDz T w - 1‖ ≤ _ at hz
  change ‖planeDbar T w‖ ≤ _ at hb
  have hzl : 1 - 2 * (C * ε / r) ≤ ‖planeDz T w‖ := by
    have hh := norm_add_le (1 - planeDz T w) (planeDz T w)
    rw [sub_add_cancel, norm_one, norm_sub_rev] at hh
    linarith
  have hzu : ‖planeDz T w‖ ≤ 1 + 2 * (C * ε / r) := by
    have hh := norm_add_le (planeDz T w - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at hh
    linarith
  have hzpos : 0 < ‖planeDz T w‖ := by linarith
  have hnonneg : 0 ≤ C * ε / r := by nlinarith [norm_nonneg (planeDbar T w)]
  refine ⟨norm_pos_iff.mp hzpos, ?_, ?_, ?_⟩
  · rw [inverseCoefficient, norm_div, div_le_iff₀ hzpos]
    have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ ‖planeDz T w‖ by linarith)
      (show 0 ≤ 4 * (C * ε / r) by positivity)
    calc
      ‖planeDbar T w‖ ≤ 2 * (C * ε / r) := hb
      _ ≤ (4 * C * ε / r) * ‖planeDz T w‖ := by
        convert hh using 1 <;> ring
  · unfold planeJacobian
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hzpos.le).mpr (by linarith))
  · unfold planeJacobian
    have hsquare : ‖planeDz T w‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (by linarith)
    nlinarith [sq_nonneg ‖planeDbar T w‖]

private theorem centered_mem {L : ℝ} (hL : 0 < L) (x : ℝ) :
    centeredRepresentative L x ∈ Ico (-(L / 2)) (L / 2) := by
  have hl := mul_le_mul_of_nonneg_right (Int.floor_le (x / L + 1 / 2)) hL.le
  have hu := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / L + 1 / 2)) hL
  rw [add_mul, div_mul_cancel₀ _ hL.ne'] at hl hu
  exact ⟨by unfold centeredRepresentative; linarith, by unfold centeredRepresentative; linarith⟩

private theorem centered_eq_self {L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Ico (-(L / 2)) (L / 2)) : centeredRepresentative L x = x := by
  have hfloor : ⌊x / L + 1 / 2⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    have h1 := (le_div_iff₀ hL).2 (by linarith [hx.1] : -(1 / 2 : ℝ) * L ≤ x)
    have h2 := (div_lt_iff₀ hL).2 (by linarith [hx.2] : x < (1 / 2 : ℝ) * L)
    constructor <;> linarith
  unfold centeredRepresentative
  rw [hfloor]
  simp

private theorem centered_periodic {L : ℝ} (hL : L ≠ 0) :
    Periodic (centeredRepresentative L) L := by
  intro x
  unfold centeredRepresentative
  rw [show (x + L) / L + 1 / 2 = (x / L + 1 / 2) + 1 by
    rw [add_div, div_self hL]; ring, Int.floor_add_one]
  push_cast
  ring

private theorem centered_measurable (L : ℝ) : Measurable (centeredRepresentative L) := by
  unfold centeredRepresentative
  exact measurable_id.sub (((continuous_of_discreteTopology : Continuous (fun n : ℤ => (n : ℝ))).measurable.comp
    (Int.measurable_floor.comp ((measurable_id.div_const L).add_const (1 / 2)))).mul_const L)

private theorem eq_of_integer_steps {A D : ℝ} {f : ℝ → ℂ}
    (hD : 0 < D) (hstep : ∀ x, |x| < A → |x + D| < A → f (x + D) = f x)
    (n : ℤ) (x : ℝ) (hx : |x| < A) (hy : |x + (n : ℝ) * D| < A) :
    f (x + (n : ℝ) * D) = f x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at hy ⊢
    have hn : 0 ≤ (n : ℝ) * D := by positivity
    have hi : |x + (n : ℝ) * D| < A := by
      rw [abs_lt] at hx hy ⊢
      constructor <;> linarith
    rw [show x + ((n : ℝ) + 1) * D = (x + (n : ℝ) * D) + D by ring] at hy ⊢
    rw [hstep _ hi hy]
    exact ih (by exact_mod_cast hi)
  | pred n ih =>
    push_cast at hy ⊢
    have hn : 0 ≤ (n : ℝ) * D := by positivity
    have hi : |x + -(n : ℝ) * D| < A := by
      rw [abs_lt] at hx hy ⊢
      constructor <;> linarith
    have he : (x + (-(n : ℝ) - 1) * D) + D = x + -(n : ℝ) * D := by ring
    have hs := hstep _ hy (he ▸ hi)
    rw [he] at hs
    exact hs.symm.trans (by simpa using ih (by exact_mod_cast hi))

private theorem coefficient_step {X Y r d ε c C : ℝ} {P Θ T : ℂ → ℂ}
    (h : SmoothCoordinate X Y r d ε c C P Θ T)
    (hP : HolomorphicOn (trimmedRectangle X Y 0) P)
    (hr : 0 < r) (hd : |d| ≤ r / 4) (he : C * ε ≤ r / 4)
    (hδ : C * ε / r ≤ 1 / 8) {w : ℂ} (hw : w ∈ trimmedRectangle X Y (9 * r / 4)) :
    w + (d : ℂ) ∈ trimmedRectangle X Y (2 * r) ∧
      inverseCoefficient T (w + (d : ℂ)) = inverseCoefficient T w := by
  have hw2 := rectangle_mono (show 2 * r ≤ 9 * r / 4 by linarith) hw
  have hw' : w + (d : ℂ) ∈ trimmedRectangle X Y (2 * r) := by
    apply rectangle_margin hw
    simpa [norm_real, Real.norm_eq_abs, show 9*r/4-2*r = r/4 by ring] using hd
  have hinv : ∀ u ∈ trimmedRectangle X Y (9 * r / 4),
      T (u + (d : ℂ)) = P (T u) := by
    intro u hu
    have hu2 := rectangle_mono (show 2 * r ≤ 9 * r / 4 by linarith) hu
    obtain ⟨z, hz, rfl⟩ := h.imageContains hu2
    have hz' : z ∈ trimmedRectangle X Y (2 * r) :=
      rectangle_margin hu (by simpa [norm_sub_rev z (Θ z)] using
        (h.valueBound z hz).trans (show C * ε ≤ 9*r/4-2*r by linarith))
    rw [h.leftInverse hz, ← h.conjugacy z hz', h.leftInverse (h.stepMapsTo hz')]
  have ht : T w ∈ trimmedRectangle X Y 0 := by
    obtain ⟨z, hz, heq⟩ := h.imageContains hw2
    rw [← heq, h.leftInverse hz]
    exact rectangle_mono hr.le hz
  have hderiv : ∀ u ∈ trimmedRectangle X Y (2 * r), DifferentiableAt ℝ T u :=
    fun u hu => (h.inverseRegular.contDiffAt (h.openImage.mem_nhds
      (h.imageContains hu))).differentiableAt (by simp)
  have hP' := hP.2 _ ht
  have ht' := (hderiv _ hw').hasFDerivAt.comp w ((hasFDerivAt_id w).add_const (d : ℂ))
  have hp' := (hP'.restrictScalars ℝ).hasFDerivAt.comp w (hderiv _ hw2).hasFDerivAt
  have heq := ht'.unique (hp'.congr_of_eventuallyEq
    ((show ∀ᶠ u in 𝓝 w, u ∈ trimmedRectangle X Y (9*r/4) from
      (rectangle_open X Y (9 * r / 4)).mem_nhds hw).mono fun u hu => hinv u hu))
  have hcol (v : ℂ) :
      fderiv ℝ T (w + (d : ℂ)) v = deriv P (T w) * fderiv ℝ T w v := by
    have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) heq
    change fderiv ℝ T (w + (d : ℂ)) v = fderiv ℝ P (T w) (fderiv ℝ T w v) at hh
    rw [fderiv_complex hP'] at hh
    simpa [mul_comm] using hh
  have hZ : QcSpec.planeDz T (w + (d : ℂ)) = deriv P (T w) * QcSpec.planeDz T w := by
    simp only [QcSpec.planeDz, QcSpec.planePartial, QcSpec.wirtingerZ, hcol]
    ring
  have hB : QcSpec.planeDbar T (w + (d : ℂ)) = deriv P (T w) * QcSpec.planeDbar T w := by
    simp only [QcSpec.planeDbar, QcSpec.planePartial, QcSpec.wirtingerBar, hcol]
    ring
  have hn : QcSpec.planeDz T (w + (d : ℂ)) ≠ 0 := (inverse_bounds h hδ hw').1
  have hne : deriv P (T w) ≠ 0 := fun hh => hn (by rw [hZ, hh, zero_mul])
  refine ⟨hw', ?_⟩
  unfold inverseCoefficient
  rw [hB, hZ, mul_div_mul_left _ _ hne]

private theorem extension_properties {X Y r d ε c C M : ℝ} {P Θ T : ℂ → ℂ}
    (h : SmoothCoordinate X Y r d ε c C P Θ T)
    (hP : HolomorphicOn (trimmedRectangle X Y 0) P)
    (hr : 0 < r) (hX : 4*r < X) (hY : Y < M/2) (hM : 0 < M)
    (hd : 0 < |d|) (hd' : |d| ≤ r / 4) (he : C * ε ≤ r / 4)
    (hδ : C * ε / r ≤ 1 / 8) (hnonneg : 0 ≤ C * ε / r) :
    CoefficientExtension X Y r d ε M (4 * C) T (extendedCoefficient Y r d M T) := by
  let g : ℂ → ℂ := fun w => ⟨centeredRepresentative |d| w.re, centeredRepresentative M w.im⟩
  let S : Set ℂ := {w | |w.im| < Y - 9*r/4}
  have hS : IsOpen S := isOpen_lt continuous_im.abs continuous_const
  have hsmall : |d| / 2 < X - 9*r/4 := by linarith
  have harg : ∀ w, g w ∈ S → g w ∈ trimmedRectangle X Y (9*r/4) := by
    intro w hw
    have hm := centered_mem hd w.re
    exact ⟨abs_lt.mpr ⟨by linarith [hm.1], hm.2.trans hsmall⟩, hw⟩
  have hb : ∀ w ∈ trimmedRectangle X Y (2*r),
      planeDz T w ≠ 0 ∧ ‖inverseCoefficient T w‖ ≤ 4*C*ε/r := by
    intro w hw
    obtain ⟨h1, h2, _⟩ := inverse_bounds h hδ hw
    exact ⟨h1, h2⟩
  have hstep := fun w hw => coefficient_step h hP hr hd' he hδ (w := w) hw
  -- Cut off only where the centered cell lies inside the smooth inverse chart.
  have hcut : ContinuousOn (inverseCoefficient T) (trimmedRectangle X Y (2*r)) := by
    have hf := (h.inverseRegular.mono h.imageContains).continuousOn_fderiv_of_isOpen
      (rectangle_open X Y (2*r)) (by simp)
    have heval (v : ℂ) : ContinuousOn (fun z => fderiv ℝ T z v)
        (trimmedRectangle X Y (2*r)) :=
      (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn hf
    exact (((heval 1).add (continuous_const.continuousOn.mul (heval I))).div_const 2).div
      (((heval 1).sub (continuous_const.continuousOn.mul (heval I))).div_const 2)
      (fun w hw => (hb w hw).1)
  have hg : Measurable g := by
    have hre := (centered_measurable |d|).comp measurable_re
    have him := (centered_measurable M).comp measurable_im
    have hm := (measurable_ofReal.comp hre).add ((measurable_ofReal.comp him).mul_const I)
    convert hm using 1
    funext w
    apply Complex.ext <;> simp [g]
  have hcoeffMeas : Measurable (extendedCoefficient Y r d M T) := by
    classical
    let V := S ∩ trimmedRectangle X Y (2*r)
    have hm : Measurable (V.piecewise (inverseCoefficient T) 0) :=
      (hcut.mono inter_subset_right).measurable_piecewise continuousOn_const
        (hS.inter (rectangle_open X Y (2*r))).measurableSet
    convert hm.comp hg using 1
    funext w
    by_cases hw : g w ∈ S
    · have hwV : g w ∈ V := ⟨hw, rectangle_mono (by linarith) (harg w hw)⟩
      simp [extendedCoefficient, g, S, V, show
        |centeredRepresentative M w.im| < Y - 9*r/4 from hw,
        hwV]
    · have hwV : g w ∉ V := fun hh => hw hh.1
      simp [extendedCoefficient, show
        ¬ |centeredRepresentative M w.im| < Y - 9*r/4 from hw, hwV]
  have hp : Periodic (extendedCoefficient Y r d M T) ((|d| : ℝ) : ℂ) := by
    intro w
    simp only [extendedCoefficient, add_re, ofReal_re, add_im, ofReal_im, add_zero,
      centered_periodic hd.ne' w.re]
  have hpd : Periodic (extendedCoefficient Y r d M T) (d : ℂ) := by
    rcases le_total 0 d with hh | hh
    · simpa [abs_of_nonneg hh] using hp
    · simpa [abs_of_nonpos hh] using hp.neg
  refine ⟨rfl, hb, hstep, hcoeffMeas, hpd, ?_, ?_, ?_⟩
  · intro w
    simp only [extendedCoefficient, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, centered_periodic hM.ne' w.im]
  · intro w
    by_cases hw : g w ∈ S
    · rw [extendedCoefficient, ite_eq_left (show |centeredRepresentative M w.im| < _ from hw)]
      exact (hb _ (rectangle_mono (by linarith) (harg w hw))).2
    · rw [extendedCoefficient, ite_eq_right (show ¬ |centeredRepresentative M w.im| < _ from hw),
        norm_zero]
      convert mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hnonneg using 1
      ring
  · intro w hw
    have hw' : w ∈ trimmedRectangle X Y (9*r/4) := rectangle_mono (by linarith) hw
    have hy : centeredRepresentative M w.im = w.im := by
      apply centered_eq_self hM
      have hy := abs_lt.mp hw'.2
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [extendedCoefficient, hy, ite_eq_left hw'.2]
    let f := fun x : ℝ => inverseCoefficient T ⟨x, w.im⟩
    have hhstep : ∀ x, |x| < X - 9*r/4 → |x + (|d|)| < X - 9*r/4 →
        f (x + |d|) = f x := by
      intro x hx hx'
      rcases le_total 0 d with hh | hh
      · have heq := (hstep ⟨x,w.im⟩ ⟨hx, hw'.2⟩).2
        have hpoint : (⟨x,w.im⟩ : ℂ) + (d : ℂ) = ⟨x + |d|,w.im⟩ := by
          apply Complex.ext <;> simp [abs_of_nonneg hh]
        simpa only [hpoint] using heq
      · have heq := (hstep ⟨x + |d|,w.im⟩ ⟨hx', hw'.2⟩).2
        have hpoint : (⟨x + |d|,w.im⟩ : ℂ) + (d : ℂ) = ⟨x,w.im⟩ := by
          apply Complex.ext <;> simp [abs_of_nonpos hh]
        simpa only [hpoint] using heq.symm
    have hcent : |centeredRepresentative |d| w.re| < X - 9*r/4 := by
      have hm := centered_mem hd w.re
      exact abs_lt.mpr ⟨by linarith [hm.1], hm.2.trans hsmall⟩
    let n : ℤ := -⌊w.re / |d| + 1 / 2⌋
    have hn : w.re + (n : ℝ) * |d| = centeredRepresentative |d| w.re := by
      simp [n, centeredRepresentative, sub_eq_add_neg]
    have heq := eq_of_integer_steps hd hhstep n w.re hw'.1 (by rwa [hn])
    change f (centeredRepresentative |d| w.re) = inverseCoefficient T w
    rw [← hn, heq]

private def smallRadius (lower C : ℝ) : ℝ :=
  min (lower / 16) (min (1 / 8) (1 / (16 * (C + 1))))

private theorem smallRadius_pos {lower C : ℝ} (hl : 0 < lower) (hC : 0 < C) :
    0 < smallRadius lower C := by
  unfold smallRadius
  exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))

private theorem small_bounds {lower C r d ε : ℝ} {r₀ : ℝ}
    (hC : 0 < C) (h₀ : r₀ ≤ smallRadius lower C)
    (h : rectangleSmallStepBounds r₀ r d ε) :
    16*r < lower ∧ |d| ≤ r/4 ∧ C*ε ≤ r/4 ∧
      0 ≤ C*ε/r ∧ C*ε/r ≤ 1/8 ∧ (1+ε)*|d| ≤ r := by
  obtain ⟨hr, hrr, hd, hd', he, he'⟩ := h
  have hs := hrr.trans_le h₀
  have hrl : r < lower / 16 := hs.trans_le (min_le_left ..)
  have hr8 : r < 1 / 8 := hs.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hrC : r < 1 / (16 * (C+1)) :=
    hs.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hrC' := (lt_div_iff₀ (by positivity : 0 < 16 * (C+1))).mp hrC
  have hr1 : r ≤ 1 := by linarith
  have he2 : ε ≤ r^2 := he'.trans (by
    simpa using pow_le_pow_of_le_one hr.le hr1 (show 2 ≤ 5 by decide))
  have hm : C*ε ≤ (1/16)*r := by
    calc
      C*ε ≤ C*(r^2) := mul_le_mul_of_nonneg_left he2 hC.le
      _ = (C*r)*r := by ring
      _ ≤ (1/16)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
  have hd4 : |d| ≤ r/4 := hd'.trans (by nlinarith)
  have he1 : ε ≤ 1 := he2.trans (by nlinarith)
  refine ⟨by linarith, hd4, by linarith, by positivity, (div_le_iff₀ hr).mpr (by linarith), ?_⟩
  calc
    (1+ε)*|d| ≤ 2*|d| := mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ ≤ r := by linarith

theorem extend_coefficient : extend_coefficient_type := by
  intro lower upper C M hl hlu hC hM
  refine ⟨smallRadius lower C, 4*C, smallRadius_pos hl hC, by positivity, ?_⟩
  intro X Y r d ε c P Θ T hD hΘ
  obtain ⟨hS, hR, hP, _⟩ := hD
  obtain ⟨hrl, hd, he, he0, hδ, _⟩ := small_bounds hC le_rfl hR
  exact extension_properties hΘ hP hR.1 (by linarith [hS.2.1])
    (by linarith [hS.2.2.2.2]) (by linarith) hR.2.2.1 hd he hδ he0


open private pair_restrict coordinate_map_apply pull_ae from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private square_rpow_half closedBall_area_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Thintorus

private theorem restrict_weakPartial {U V : Set ℂ} {f g : ℂ → ℂ} {e : ℂ}
    (h : QcSpec.HasWeakPartial V e f g) (hU : IsOpen U) (hUV : U ⊆ V) :
    QcSpec.HasWeakPartial U e f g := by
  refine ⟨hU, h.2.1.mono_set hUV, h.2.2.1.mono_set hUV, ?_⟩
  intro φ hs
  have hsub := (subset_tsupport (φ : ℂ → ℂ)).trans hs
  have hder : support (QcSpec.planePartial e φ) ⊆ U :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ e).trans hs)
  have hh := h.2.2.2 φ (hs.trans hUV)
  rwa [pair_restrict hsub hUV, pair_restrict hder hUV] at hh

private theorem restrict_w12 {U V : Set ℂ} {f dx dy : ℂ → ℂ}
    (h : QcSpec.HasW12Derivatives V f dx dy) (hU : IsOpen U) (hUV : U ⊆ V) :
    QcSpec.HasW12Derivatives U f dx dy :=
  ⟨fun K hK hs => h.1 K hK (hs.trans hUV),
    fun K hK hs => h.2.1 K hK (hs.trans hUV),
    fun K hK hs => h.2.2.1 K hK (hs.trans hUV),
    restrict_weakPartial h.2.2.2.1 hU hUV, restrict_weakPartial h.2.2.2.2 hU hUV⟩

private theorem weakDbar_zero {U : Set ℂ} {f dx dy : ℂ → ℂ}
    (h : QcSpec.HasW12Derivatives U f dx dy)
    (hz : ∀ᵐ z ∂planeArea.restrict U, QcSpec.wirtingerBar (dx z) (dy z) = 0) :
    QcSpec.HasWeakDbar U f 0 := by
  obtain ⟨ho, hf, hdx, hx⟩ := h.2.2.2.1
  obtain ⟨_, _, hdy, hy⟩ := h.2.2.2.2
  refine ⟨ho, hf, locallyIntegrableOn_zero, ?_⟩
  intro φ hφ
  let K := tsupport (φ : ℂ → ℂ)
  have hc : IsCompact K := φ.hasCompactSupport
  let px := QcSpec.planePartial 1 φ
  let py := QcSpec.planePartial I φ
  have hsx : support px ⊆ K := (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ 1)
  have hsy : support py ⊆ K := (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ I)
  have hcx : Continuous px :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcy : Continuous py :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hxd := hx φ hφ
  have hyd := hy φ hφ
  rw [pair_restrict (subset_tsupport _) hφ, pair_restrict hsx hφ] at hxd
  rw [pair_restrict (subset_tsupport _) hφ, pair_restrict hsy hφ] at hyd
  have ix := (hdx.integrableOn_compact_subset hφ hc).mul_continuousOn
    φ.continuous.continuousOn hc
  have iy := (hdy.integrableOn_compact_subset hφ hc).mul_continuousOn
    φ.continuous.continuousOn hc
  have ipx := (hf.integrableOn_compact_subset hφ hc).mul_continuousOn hcx.continuousOn hc
  have ipy := (hf.integrableOn_compact_subset hφ hc).mul_continuousOn hcy.continuousOn hc
  have hzero : (∫ z in K, dx z * φ z ∂planeArea) +
      I * (∫ z in K, dy z * φ z ∂planeArea) = 0 := by
    rw [← integral_const_mul, ← integral_add ix (iy.const_mul I)]
    calc
      _ = ∫ _ in K, (0 : ℂ) ∂planeArea := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hφ hz] with z hz
        change (dx z + I * dy z) / 2 = 0 at hz
        change (dx z * φ z) + I * (dy z * φ z) = 0
        linear_combination 2 * (φ z) * hz
      _ = 0 := integral_zero _ _
  have hsup : support (QcSpec.planeDbar φ) ⊆ K := by
    intro z hz
    by_contra hn
    have hzx := notMem_support.mp (fun hz' => hn (hsx hz'))
    have hzy := notMem_support.mp (fun hz' => hn (hsy hz'))
    exact (mem_support.mp hz) (by
      change (px z + I * py z) / 2 = 0
      rw [hzx, hzy]; simp)
  have hsplit : (fun z => f z * QcSpec.planeDbar φ z) =
      fun z => (f z * px z + I * (f z * py z)) / 2 := by
    funext z
    change f z * ((px z + I * py z) / 2) = _
    ring
  rw [pair_restrict hsup hφ, hsplit, integral_div,
    integral_add ipx (ipy.const_mul I), integral_const_mul]
  change (∫ z in U, (0 : ℂ) * φ z ∂planeArea) =
    -(((∫ z in K, f z * px z ∂planeArea) + I * (∫ z in K, f z * py z ∂planeArea)) / 2)
  simp only [zero_mul, integral_zero]
  rw [hxd, hyd] at hzero
  linear_combination -(1 / 2 : ℂ) * hzero

private theorem jacobian_map_bound (e : OpenPartialHomeomorph ℂ ℂ)
    (hs : SmoothPlaneCoordinate e) (hJ : ∀ w ∈ e.target, 0 < QcweakSpec.planeJacobian e.symm w ∧
      QcweakSpec.planeJacobian e.symm w ≤ 4) :
    (planeArea.restrict e.source).map e ≤ (4 : ℝ≥0∞) • planeArea.restrict e.target := by
  apply Measure.le_iff.mpr
  intro s hs'
  rw [coordinate_map_apply hs e.open_source.measurableSet (Subset.rfl) hs',
    e.image_source_eq_target, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs',
    ← setLIntegral_const]
  apply setLIntegral_mono' (hs'.inter e.open_target.measurableSet)
  intro w hw
  rw [← Qcweak.jacobian_eq_det e.symm w, abs_of_pos (hJ w hw.2).1]
  exact (ENNReal.ofReal_le_ofReal (hJ w hw.2).2).trans_eq (by norm_num)

private theorem compose_error {U : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (he : e.source = U) (hs : SmoothPlaneCoordinate e)
    (hJ : ∀ w ∈ e.target, 0 < QcweakSpec.planeJacobian e.symm w ∧
      QcweakSpec.planeJacobian e.symm w ≤ 4)
    {R : ℝ≥0} {H : ℂ → ℂ} {B b A : ℝ}
    (hf : QcSpec.PlaneLocallyL2 univ H) (hB : 0 ≤ B) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hU : U ⊆ Metric.closedBall 0 (R : ℝ))
    (hV : e.target ⊆ Metric.closedBall 0 (R : ℝ))
    (harea : ((planeArea.restrict (Metric.closedBall 0 (R : ℝ))) univ) ^ (1/2 : ℝ) ≤
      ENNReal.ofReal A)
    (hH : eLpNorm (fun w => H w - w) 2
      (planeArea.restrict (Metric.closedBall 0 (R : ℝ))) ≤ ENNReal.ofReal B)
    (hnear : ∀ z ∈ U, ‖e z - z‖ ≤ b) :
    eLpNorm (fun z => H (e z) - z) 2 (planeArea.restrict U) ≤
      ENNReal.ofReal (2 * B + A*b) := by
  let K := Metric.closedBall (0 : ℂ) (R : ℝ)
  let F := fun w => H w - w
  have hm := jacobian_map_bound e hs hJ
  rw [he] at hm
  have hFm : AEStronglyMeasurable F ((planeArea.restrict U).map e) := by
    have hFK : AEStronglyMeasurable F (planeArea.restrict K) :=
      (hf K (isCompact_closedBall _ _) (subset_univ _)).aestronglyMeasurable.sub
        continuous_id.aestronglyMeasurable
    exact hFK.mono_ac ((Measure.absolutelyContinuous_of_le_smul hm).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hV le_rfl)))
  have hme : AEMeasurable e (planeArea.restrict U) :=
    he ▸ e.continuousOn.aemeasurable e.open_source.measurableSet
  have hF : eLpNorm (F ∘ e) 2 (planeArea.restrict U) ≤ ENNReal.ofReal (2*B) := by
    rw [← eLpNorm_map_measure hFm hme]
    refine (eLpNorm_le_of_measure_le_smul hm).trans ?_
    have hsqrt : (4 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal = 2 := by
      convert square_rpow_half (2 : ℝ≥0∞) using 1
      norm_num
    rw [hsqrt, smul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    gcongr
    exact (eLpNorm_mono_measure F (Measure.restrict_mono hV le_rfl)).trans hH
  have hUm : MeasurableSet U := he ▸ e.open_source.measurableSet
  have hN : eLpNorm (fun z => e z - z) 2 (planeArea.restrict U) ≤ ENNReal.ofReal (A*b) := by
    have hme' := (e.continuousOn.sub continuousOn_id).aestronglyMeasurable (μ := planeArea)
      e.open_source.measurableSet
    have hbound := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (he ▸ hme')
      ((ae_restrict_mem hUm).mono hnear)
    refine hbound.trans ?_
    rw [ENNReal.ofReal_mul hA]
    gcongr
    norm_num only [ENNReal.toReal_ofNat]
    exact (ENNReal.rpow_le_rpow (Measure.restrict_mono hU le_rfl univ) (by norm_num)).trans harea
  have hsum : (fun z => H (e z) - z) = (F ∘ e) + (fun z => e z - z) := by
    funext z
    change H (e z) - z = (H (e z) - e z) + (e z - z)
    abel
  rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hF hN)


private theorem rectangle_in_ball {X Y s upper : ℝ} (hs : 0 ≤ s)
    (hx : X ≤ upper) (hy : Y ≤ upper) :
    trimmedRectangle X Y s ⊆ Metric.closedBall 0 (2*upper) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])

private theorem rect_step_maps {X Y r d ε : ℝ} {P : ℂ → ℂ}
    (hr : 0 < r) (hsmall : (1 + ε) * |d| ≤ r)
    (hstep : ∀ z ∈ trimmedRectangle X Y 0, ‖P z - z - (d : ℂ)‖ ≤ ε * |d|) :
    MapsTo P (trimmedRectangle X Y (5 * r)) (trimmedRectangle X Y (4 * r)) := by
  intro z hz
  have h0 := rectangle_mono (show 0 ≤ 5*r by positivity) hz
  apply rectangle_margin hz
  calc
    ‖P z - z‖ = ‖(P z - z - (d : ℂ)) + (d : ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε * |d| + |d| := add_le_add (hstep z h0) (by rw [norm_real, Real.norm_eq_abs])
    _ ≤ _ := by rw [add_mul, one_mul] at hsmall; linarith

private theorem translation_of_representative {X Y r d ε c C : ℝ} {P Θ T H Ψ : ℂ → ℂ}
    (h : SmoothCoordinate X Y r d ε c C P Θ T) (hr : 0 < r)
    (hX : 16*r < X) (hY : 16*r < Y)
    (hP : HolomorphicOn (trimmedRectangle X Y 0) P)
    (hm : MapsTo P (trimmedRectangle X Y (5*r)) (trimmedRectangle X Y (4*r)))
    (hΨ : HolomorphicOn (trimmedRectangle X Y (3*r)) Ψ)
    (hrep : Ψ =ᵐ[planeArea.restrict (trimmedRectangle X Y (3*r))] H ∘ Θ)
    (hH : ∀ᵐ w ∂planeArea, H (w + (d : ℂ)) = H w + (d : ℂ)) :
    ∀ z ∈ trimmedRectangle X Y (5*r), Ψ (P z) = Ψ z + (d : ℂ) := by
  classical
  let U := trimmedRectangle X Y (5*r)
  let V := trimmedRectangle X Y (3*r)
  let e := coordinateHomeomorph h
  have hU : IsOpen U := rectangle_open X Y (5*r)
  have hV : IsOpen V := hΨ.1
  have hUV : U ⊆ V := rectangle_mono (by linarith)
  have hP0 : U ⊆ trimmedRectangle X Y 0 := rectangle_mono (by linarith)
  have hPV : MapsTo P U V := hm.mono_right (rectangle_mono (by linarith))
  have hinj : InjOn P U := by
    intro z hz w hw hzw
    have hz2 := rectangle_mono (show 2*r ≤ 5*r by linarith) hz
    have hw2 := rectangle_mono (show 2*r ≤ 5*r by linarith) hw
    have hc := congrArg Θ hzw
    rw [h.conjugacy z hz2, h.conjugacy w hw2] at hc
    exact e.injOn (rectangle_mono (by linarith) hz) (rectangle_mono (by linarith) hw)
      (add_right_cancel hc)
  have hnon : GermSpec.ComponentwiseNonconstant U P := by
    intro z hz heq
    rw [(rectangle_convex X Y (5*r)).isPreconnected.connectedComponentIn hz] at heq
    have h0 : (0 : ℂ) ∈ U := by
      change |(0 : ℂ).re| < X - 5*r ∧ |(0 : ℂ).im| < Y - 5*r
      simp only [zero_re, zero_im, abs_zero]
      exact ⟨by linarith, by linarith⟩
    have h1 : (r : ℂ) ∈ U := by
      change |(r : ℂ).re| < X - 5*r ∧ |(r : ℂ).im| < Y - 5*r
      simp only [ofReal_re, ofReal_im, abs_of_pos hr, abs_zero]
      exact ⟨by linarith, by linarith⟩
    have h01 := hinj h0 h1 ((heq h0).trans (heq h1).symm)
    exact (ofReal_ne_zero.mpr hr.ne') h01.symm
  have hq := Null.pullback_area (M := .plane) (N := .plane)
    (U := U) (f := P) ⟨hU, fun z hz => hP.2 z (hP0 hz)⟩ hnon 0
  -- Transport the exceptional set of the representative through the holomorphic step.
  have hrepP : ∀ᵐ z ∂planeArea.restrict U, Ψ (P z) = H (Θ (P z)) := by
    have ha := hq.ae ((ae_restrict_iff' hV.measurableSet).mp hrep)
    filter_upwards [ha, ae_restrict_mem hU.measurableSet (μ := planeArea)] with z hz hzU
    have hh := hz (by simpa [hzU] using hPV hzU)
    simpa [hzU, Function.comp_def] using hh
  have hH' : ∀ᵐ z ∂planeArea.restrict U, H (Θ z + (d : ℂ)) = H (Θ z) + (d : ℂ) :=
    ae_restrict_of_ae_restrict_of_subset (rectangle_mono (by linarith))
      (pull_ae (T := e) ⟨h.regular, h.inverseRegular⟩ (ae_restrict_of_ae hH))
  have heq : (fun z => Ψ (P z)) =ᵐ[planeArea.restrict U] fun z => Ψ z + (d : ℂ) := by
    filter_upwards [hrepP, ae_restrict_of_ae_restrict_of_subset hUV hrep, hH',
      ae_restrict_mem hU.measurableSet (μ := planeArea)] with z hz hz' hzt hzU
    change Ψ z = H (Θ z) at hz'
    rw [hz, h.conjugacy z (rectangle_mono (by linarith) hzU), hzt, hz']
  have hΨc : ContinuousOn Ψ V := fun z hz => (hΨ.2 _ hz).continuousAt.continuousWithinAt
  exact Measure.eqOn_open_of_ae_eq (μ := volume) heq hU
    (hΨc.comp (fun z hz => (hP.2 _ (hP0 hz)).continuousAt.continuousWithinAt) hPV)
    ((hΨc.mono hUV).add continuousOn_const)

theorem straighten : straighten_type := by
  intro lower upper C M hl hlu hC hM
  have hu : 0 < upper := hl.trans_le hlu
  have hM' : 0 < M := by linarith
  obtain ⟨F, hsolve⟩ := ThinTorus.solve M hM'
  let R : ℝ≥0 := ⟨2*upper, by positivity⟩
  let A : ℝ := 2*(R : ℝ)+2*M
  let K : ℝ := 8*C*(F R : ℝ) + A*C + 1
  refine ⟨smallRadius lower C, K, smallRadius_pos hl hC, by dsimp [K, A]; positivity, ?_⟩
  intro X Y r d ε c P Θ T hD hΘ
  obtain ⟨hS, hR, hP, hstep⟩ := hD
  obtain ⟨hrl, hd, he, he0, hδ, hsmall⟩ := small_bounds hC le_rfl hR
  obtain ⟨hl', hXl, hXu, hYl, hYu⟩ := hS
  obtain ⟨hr, hrr, hd0, hd2, he0', he5⟩ := hR
  let β := extendedCoefficient Y r d M T
  obtain ⟨_, _, _, hβm, hβp, hβv, hβb, hβeq⟩ := extension_properties hΘ hP hr
    (by linarith) (by linarith) hM' hd0 hd he hδ he0
  let κ : ℝ≥0 := ⟨4*C*ε/r, by positivity⟩
  have hκ : κ ≤ 1/2 := by
    have hle : (κ : ℝ) ≤ (1 : ℝ)/2 := by
      change 4*C*ε/r ≤ 1/2
      convert mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring
    exact_mod_cast hle
  have hdM : |d| ≤ M := by linarith
  obtain ⟨w, u, S, H, dx, dy, _, _, _, hW, hHper, hHeq, hHbound⟩ :=
    hsolve d (abs_pos.mp hd0) hdM β κ hβm hβp hβv (Eventually.of_forall hβb) hκ
  let U := trimmedRectangle X Y (3*r)
  let e₀ := coordinateHomeomorph hΘ
  let e := e₀.restrOpen U (rectangle_open X Y (3*r))
  have hsource : e.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (rectangle_mono (by linarith))
  have htarget : e.target = Θ '' U := by
    rw [← e.image_source_eq_target, hsource]
    rfl
  have hmaps : MapsTo Θ U (trimmedRectangle X Y (5*r/2)) := by
    intro z hz
    exact rectangle_margin hz ((hΘ.valueBound z (rectangle_mono (by linarith) hz)).trans
      (by linarith))
  have htar : e.target ⊆ trimmedRectangle X Y (5*r/2) := htarget ▸ hmaps.image_subset
  have hs : SmoothPlaneCoordinate e := by
    refine ⟨?_, ?_⟩
    · rw [hsource]
      exact hΘ.regular.mono (rectangle_mono (by linarith))
    · rw [htarget]
      exact hΘ.inverseRegular.mono (image_mono (rectangle_mono (by linarith)))
  have hJ : ∀ z ∈ e.target, 0 < QcweakSpec.planeJacobian e.symm z ∧
      QcweakSpec.planeJacobian e.symm z ≤ 4 := by
    intro z hz
    exact (inverse_bounds hΘ hδ (rectangle_mono (by linarith) (htar hz))).2.2
  obtain ⟨dx', dy', hW', hbar⟩ := Qcweak.inverse_dbar e.symm
    (show SmoothPlaneCoordinate e.symm from ⟨hs.2, hs.1⟩)
    (fun z hz => (hJ z hz).1) (restrict_w12 hW e.open_target (subset_univ _))
  -- The Beltrami equation cancels the numerator in the inverse chain rule.
  have habar : ∀ᵐ z ∂planeArea.restrict e.target,
      QcSpec.wirtingerBar (dx' (T z)) (dy' (T z)) = 0 := by
    filter_upwards [hbar, ae_restrict_of_ae hHeq, ae_restrict_mem e.open_target.measurableSet
      (μ := planeArea)] with z hz heq hz'
    have hβ : β z = inverseCoefficient T z := hβeq (htar hz')
    have hn := (inverse_bounds hΘ hδ (rectangle_mono (by linarith) (htar hz'))).1
    change QcSpec.planeDz T z ≠ 0 at hn
    change QcSpec.wirtingerBar (dx' (T z)) (dy' (T z)) = _ at hz
    rw [hz, heq.2.1]
    change ((β z * QcSpec.wirtingerZ (dx z) (dy z)) * QcSpec.planeDz T z -
      QcSpec.wirtingerZ (dx z) (dy z) * QcSpec.planeDbar T z) / _ = 0
    rw [hβ, inverseCoefficient]
    have heq' : QcSpec.planeDbar T z / QcSpec.planeDz T z *
        QcSpec.wirtingerZ (dx z) (dy z) * QcSpec.planeDz T z =
          QcSpec.wirtingerZ (dx z) (dy z) * QcSpec.planeDbar T z := by
      field_simp
    rw [heq', sub_self, zero_div]
  have haz : ∀ᵐ z ∂planeArea.restrict e.source, QcSpec.wirtingerBar (dx' z) (dy' z) = 0 := by
    filter_upwards [pull_ae hs habar, ae_restrict_mem e.open_source.measurableSet
      (μ := planeArea)] with z hz hz'
    exact (e.left_inv hz') ▸ hz
  obtain ⟨Ψ, hΨ, hrep, _⟩ := Weyl.holomorphic_representative (weakDbar_zero hW' haz)
  change QcSpec.HasW12Derivatives univ H dx dy at hW
  change HolomorphicOn e.source Ψ at hΨ
  rw [hsource] at hΨ
  change Ψ =ᵐ[planeArea.restrict e.source] H ∘ Θ at hrep
  rw [hsource] at hrep
  have hpmap := rect_step_maps hr hsmall hstep
  refine ⟨H, dx, dy, Ψ, hW, hHeq.mono (fun _ hh => hh.2.1), hHper, hmaps, hΨ, hrep,
    ?_, hpmap, translation_of_representative hΘ hr (by linarith) (by linarith) hP
      hpmap hΨ hrep hHper⟩
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have harea : (planeArea.restrict (Metric.closedBall 0 (R : ℝ)) univ) ^ (1/2 : ℝ) ≤
      ENNReal.ofReal A := (ENNReal.rpow_le_rpow (closedBall_area_le |d| M hd0 hdM R)
        (by norm_num)).trans_eq (square_rpow_half _)
  have hbound := compose_error e hsource hs hJ hW.1
    (show 0 ≤ (F R : ℝ) * (κ : ℝ) by positivity) (show 0 ≤ C*ε by positivity) hA
    (rectangle_in_ball (by positivity) hXu hYu)
    (htar.trans (rectangle_in_ball (by positivity) hXu hYu)) harea (by
      rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
      exact hHbound R)
    (fun z hz => hΘ.valueBound z (rectangle_mono (by linarith) hz))
  change eLpNorm (fun z => H (Θ z) - z) 2 (planeArea.restrict U) ≤ _ at hbound
  have hae : (fun z => Ψ z - z) =ᵐ[planeArea.restrict U] fun z => H (Θ z) - z :=
    hrep.mono fun z hz => congrArg (fun x : ℂ => x - z) hz
  change eLpNorm (fun z => Ψ z - z) 2 (planeArea.restrict U) ≤ _
  rw [eLpNorm_congr_ae hae]
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr1 : r ≤ 1 := hrr.le.trans ((min_le_right ..).trans ((min_le_left ..).trans (by norm_num)))
  change 2 * ((F R : ℝ) * (4*C*ε/r)) + A*(C*ε) ≤ K*ε/r
  apply (le_div_iff₀ hr).mpr
  have hAr : A*(C*ε)*r ≤ A*(C*ε) :=
    mul_le_of_le_one_right (by positivity) hr1
  have hnon : 0 ≤ ε := he0'
  dsimp [K]
  calc
    (2 * ((F R : ℝ) * (4*C*ε/r)) + A*(C*ε))*r =
        8*C*(F R : ℝ)*ε + A*(C*ε)*r := by field_simp; ring
    _ ≤ (8*C*(F R : ℝ) + A*C + 1)*ε := by linarith

end RtRectangleWeak
end YeChenII
