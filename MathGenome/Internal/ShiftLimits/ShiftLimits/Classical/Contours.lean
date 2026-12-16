import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Contours
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPrimitive
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApHomotopy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApContour
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApComplexLimits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApParameterIntegrals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDiskBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueTheorem

namespace ShiftLimits.Classical.Contours


theorem triangleIntegralZero : Specs.ShiftLimits.Classical.Contours.triangleIntegralZero :=
  OrdinaryV89.ApPrimitive.triangleIntegralZero

theorem primitiveOnBall : Specs.ShiftLimits.Classical.Contours.primitiveOnBall :=
  OrdinaryV89.ApPrimitive.primitiveOnBall

theorem existsSubdivision : Specs.ShiftLimits.Classical.Contours.existsSubdivision :=
  OrdinaryV89.ApHomotopy.existsSubdivision

theorem integral_eq_of_subdivision : Specs.ShiftLimits.Classical.Contours.integral_eq_of_subdivision :=
  OrdinaryV89.ApHomotopy.integral_eq_of_subdivision

theorem integral_add : Specs.ShiftLimits.Classical.Contours.integral_add :=
  OrdinaryV89.ApHomotopy.integral_add

theorem integral_reverse : Specs.ShiftLimits.Classical.Contours.integral_reverse :=
  OrdinaryV89.ApHomotopy.integral_reverse

theorem integral_affine : Specs.ShiftLimits.Classical.Contours.integral_affine :=
  OrdinaryV89.ApHomotopy.integral_affine

theorem integral_eq_intervalIntegral : Specs.ShiftLimits.Classical.Contours.integral_eq_intervalIntegral :=
  OrdinaryV89.ApHomotopy.integral_eq_intervalIntegral

theorem pathIntegral_trans : Specs.ShiftLimits.Classical.Contours.pathIntegral_trans :=
  OrdinaryV89.ApHomotopy.pathIntegral_trans

theorem pathIntegral_symm : Specs.ShiftLimits.Classical.Contours.pathIntegral_symm :=
  OrdinaryV89.ApHomotopy.pathIntegral_symm

theorem pathIntegral_eq_curveIntegral : Specs.ShiftLimits.Classical.Contours.pathIntegral_eq_curveIntegral :=
  OrdinaryV89.ApHomotopy.pathIntegral_eq_curveIntegral

theorem closed_homotopy : Specs.ShiftLimits.Classical.Contours.closed_homotopy :=
  OrdinaryV89.ApHomotopy.closed_homotopy

theorem cauchyIntegralFormula : Specs.ShiftLimits.Classical.Contours.cauchyIntegralFormula :=
  OrdinaryV89.ApContour.cauchyIntegralFormula

theorem taylorSeriesAndEstimate : Specs.ShiftLimits.Classical.Contours.taylorSeriesAndEstimate :=
  OrdinaryV89.ApContour.taylorSeriesAndEstimate

theorem zeroOrder : Specs.ShiftLimits.Classical.Contours.zeroOrder :=
  OrdinaryV89.ApContour.zeroOrder

theorem identityPrinciple : Specs.ShiftLimits.Classical.Contours.identityPrinciple :=
  OrdinaryV89.ApContour.identityPrinciple

theorem holomorphicLogOnDisk : Specs.ShiftLimits.Classical.Contours.holomorphicLogOnDisk :=
  OrdinaryV89.ApContour.holomorphicLogOnDisk

theorem holomorphicLimit : Specs.ShiftLimits.Classical.Contours.holomorphicLimit :=
  OrdinaryV89.ApComplexLimits.holomorphicLimit

theorem circleIntegralCommutes.{u} : Specs.ShiftLimits.Classical.Contours.circleIntegralCommutes.{u} :=
  OrdinaryV89.ApParameterIntegrals.circleIntegralCommutes.{u}

theorem holomorphicIntegral.{u} : Specs.ShiftLimits.Classical.Contours.holomorphicIntegral.{u} :=
  OrdinaryV89.ApParameterIntegrals.holomorphicIntegral.{u}

theorem iteratedDerivIntegral.{u} : Specs.ShiftLimits.Classical.Contours.iteratedDerivIntegral.{u} :=
  OrdinaryV89.ApParameterIntegrals.iteratedDerivIntegral.{u}

theorem maximumModulus : Specs.ShiftLimits.Classical.Contours.maximumModulus :=
  OrdinaryV89.ApDiskBounds.maximumModulus

theorem constantOfLocalMaximum : Specs.ShiftLimits.Classical.Contours.constantOfLocalMaximum :=
  OrdinaryV89.ApDiskBounds.constantOfLocalMaximum

theorem halfPlaneDiskBound : Specs.ShiftLimits.Classical.Contours.halfPlaneDiskBound :=
  OrdinaryV89.ApDiskBounds.halfPlaneDiskBound

theorem polynomialHasRoot : Specs.ShiftLimits.Classical.Contours.polynomialHasRoot :=
  OrdinaryV89.ApDiskBounds.polynomialHasRoot

theorem normalizedRootFactorization : Specs.ShiftLimits.Classical.Contours.normalizedRootFactorization :=
  OrdinaryV89.ApDiskBounds.normalizedRootFactorization

theorem laurentExpansion : Specs.ShiftLimits.Classical.Contours.laurentExpansion :=
  OrdinaryV89.ApResidueTheorem.laurentExpansion

theorem residue_eq_of_clearing : Specs.ShiftLimits.Classical.Contours.residue_eq_of_clearing :=
  OrdinaryV89.ApResidueTheorem.residue_eq_of_clearing

theorem laurentAtMeromorphicPoint : Specs.ShiftLimits.Classical.Contours.laurentAtMeromorphicPoint :=
  OrdinaryV89.ApResidueTheorem.laurentAtMeromorphicPoint

theorem diskResidueFormula : Specs.ShiftLimits.Classical.Contours.diskResidueFormula :=
  OrdinaryV89.ApResidueTheorem.diskResidueFormula

theorem rectangleResidueFormula : Specs.ShiftLimits.Classical.Contours.rectangleResidueFormula :=
  OrdinaryV89.ApResidueTheorem.rectangleResidueFormula

theorem mappedRectangleResidueFormula : Specs.ShiftLimits.Classical.Contours.mappedRectangleResidueFormula :=
  OrdinaryV89.ApResidueTheorem.mappedRectangleResidueFormula

theorem truncatedContourLimit : Specs.ShiftLimits.Classical.Contours.truncatedContourLimit :=
  OrdinaryV89.ApResidueTheorem.truncatedContourLimit

theorem truncatedDiskLimit : Specs.ShiftLimits.Classical.Contours.truncatedDiskLimit :=
  OrdinaryV89.ApResidueTheorem.truncatedDiskLimit

theorem truncatedRectangleLimit : Specs.ShiftLimits.Classical.Contours.truncatedRectangleLimit :=
  OrdinaryV89.ApResidueTheorem.truncatedRectangleLimit

theorem truncatedMappedRectangleLimit : Specs.ShiftLimits.Classical.Contours.truncatedMappedRectangleLimit :=
  OrdinaryV89.ApResidueTheorem.truncatedMappedRectangleLimit

open Complex Filter MeasureTheory Metric Set
open scoped Interval Topology
open OrdinaryV89.ApResidueTheoremSpec (closedRectangle openRectangle rectangleMap
  mappedRectangleIntegral rectangleIntegral residue residueOfClearing cleared poleBound)
open Specs.ShiftLimits.Classical.Contours (polesIn)

/-- On a compact contour region, poles lie in the finite support of the divisor. -/
private theorem finitePoles {U K : Set ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    (polesIn f K).Finite := by
  have hmer : MeromorphicOn f K := fun z hz ↦ hf z (hKU hz)
  apply ((MeromorphicOn.divisor f K).finiteSupport hK).subset
  intro z hz
  change z ∈ K ∧ meromorphicOrderAt f z < 0 at hz
  rw [Function.mem_support, hmer.divisor_apply hz.1]
  exact ne_of_lt (not_le.mp (fun h ↦ (not_le_of_gt hz.2) (WithTop.untop₀_nonneg.mp h)))

private theorem analyticNormalOffPoles {U K : Set ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hKU : K ⊆ U) {P : Finset ℂ}
    (he : (↑P : Set ℂ) = polesIn f K) :
    AnalyticOnNhd ℂ (toMeromorphicNFOn f U) (K \ ↑P) := by
  intro z hz
  apply ((meromorphicNFOn_toMeromorphicNFOn f U) (hKU hz.1)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_toMeromorphicNFOn hf (hKU hz.1)]
  exact le_of_not_gt (fun h ↦ hz.2 (he ▸ ⟨hz.1, h⟩))

private theorem residueNormal {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : z ∈ U) :
    residue (toMeromorphicNFOn f U) z = residue f z := by
  classical
  have hm := hf z hz
  let m := poleBound f z
  have ha : AnalyticAt ℂ (cleared f z m) z := by
    dsimp only [m, poleBound]
    rw [dite_eq_left hm]
    change AnalyticAt ℂ (fun w ↦ (w - z) ^ Nat.find hm * f w) z
    simpa only [smul_eq_mul] using Nat.find_spec hm
  have he : cleared (toMeromorphicNFOn f U) z m =ᶠ[𝓝[≠] z] cleared f z m :=
    (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz).mono fun _ heq ↦ by
      simp only [cleared, heq]
  exact (residue_eq_of_clearing ((meromorphicNFOn_toMeromorphicNFOn f U).meromorphicOn z hz)
    ha he).trans (residue_eq_of_clearing (f := f) hm ha EventuallyEq.rfl).symm

theorem diskResidueAtPoles : Specs.ShiftLimits.Classical.Contours.diskResidueAtPoles := by
  intro U f c r hU hf hr hKU hp
  classical
  let P := (finitePoles hf (isCompact_closedBall c r) hKU).toFinset
  have hP : (↑P : Set ℂ) = polesIn f (closedBall c r) := Set.Finite.coe_toFinset _
  let g := toMeromorphicNFOn f U
  have hformula := diskResidueFormula (U := U) (f := g) (P := P) (c := c) (r := r)
    ⟨hU, (meromorphicNFOn_toMeromorphicNFOn f U).meromorphicOn, analyticNormalOffPoles hf hKU hP,
      hr, hKU, hP.symm ▸ hp⟩
  have hcircle : (∮ z in C(c, r), f z) = ∮ z in C(c, r), g z := by
    apply circleIntegral.circleIntegral_congr_codiscreteWithin _ hr.ne'
    rw [abs_of_pos hr]
    exact (toMeromorphicNFOn_eqOn_codiscrete hf).filter_mono
      (Filter.codiscreteWithin_mono (sphere_subset_closedBall.trans hKU))
  refine ⟨P, hP, hcircle.trans (hformula.trans ?_)⟩
  congr 1
  exact Finset.sum_congr rfl fun z hz ↦ residueNormal hf (hKU (hP ▸ hz : z ∈ polesIn f _).1)

private theorem edgeIntegralNormal {U : Set ℂ} {f : ℂ → ℂ} {a b : ℝ} {e : ℝ → ℂ}
    (hf : MeromorphicOn f U) (he : Function.Injective e) (hU : MapsTo e (uIoc a b) U) :
    (∫ x in a..b, f (e x)) = ∫ x in a..b, toMeromorphicNFOn f U (e x) := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(hf.countable_compl_analyticAt_inter.preimage he).ae_notMem volume]
    with x hx hxab
  have ha : AnalyticAt ℂ f (e x) := by
    by_contra hn
    exact hx ⟨hn, hU hxab⟩
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (hU hxab),
    toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]

theorem mappedRectangleResidueAtPoles :
    Specs.ShiftLimits.Classical.Contours.mappedRectangleResidueAtPoles := by
  intro U f u v b d hU hf hd hx hy hKU hp
  classical
  let T := rectangleMap b d
  let K := T '' closedRectangle u v
  have hT : Function.Injective T := fun _ _ he ↦ mul_left_cancel₀ hd (add_left_cancel he)
  have hTc : Continuous T := continuous_const.add (continuous_const.mul continuous_id)
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).image hTc
  let P := (finitePoles hf hK hKU).toFinset
  have hP : (↑P : Set ℂ) = polesIn f K := Set.Finite.coe_toFinset _
  let g := toMeromorphicNFOn f U
  have hformula := mappedRectangleResidueFormula
    (U := U) (f := g) (P := P) (u := u) (v := v) (b := b) (d := d)
    ⟨hd, hU, (meromorphicNFOn_toMeromorphicNFOn f U).meromorphicOn,
      analyticNormalOffPoles hf hKU hP, hx, hy, hKU, hP.symm ▸ hp⟩
  have horizontal (y : ℝ) (hy' : y ∈ Icc u.im v.im) :
      (∫ x : ℝ in u.re..v.re, f (T (x + y * I))) =
        ∫ x : ℝ in u.re..v.re, g (T (x + y * I)) := by
    apply edgeIntegralNormal hf
    · intro x x' h
      simpa using congrArg Complex.re (hT h)
    · intro x h
      rw [uIoc_of_le hx.le] at h
      apply hKU
      exact mem_image_of_mem T (show _ ∈ closedRectangle u v from by
        exact ⟨by simpa using (show x ∈ Icc u.re v.re from ⟨h.1.le, h.2⟩),
          by simpa using hy'⟩)
  have vertical (x : ℝ) (hx' : x ∈ Icc u.re v.re) :
      (∫ y : ℝ in u.im..v.im, f (T (x + y * I))) =
        ∫ y : ℝ in u.im..v.im, g (T (x + y * I)) := by
    apply edgeIntegralNormal hf
    · intro y y' h
      simpa using congrArg Complex.im (hT h)
    · intro y h
      rw [uIoc_of_le hy.le] at h
      apply hKU
      exact mem_image_of_mem T (show _ ∈ closedRectangle u v from by
        exact ⟨by simpa using hx',
          by simpa using (show y ∈ Icc u.im v.im from ⟨h.1.le, h.2⟩)⟩)
  have hrect : mappedRectangleIntegral u v b d f = mappedRectangleIntegral u v b d g := by
    simp only [mappedRectangleIntegral, rectangleIntegral, intervalIntegral.integral_const_mul]
    rw [horizontal _ ⟨le_rfl, hy.le⟩, horizontal _ ⟨hy.le, le_rfl⟩,
      vertical _ ⟨hx.le, le_rfl⟩, vertical _ ⟨le_rfl, hx.le⟩]
  refine ⟨P, hP, hrect.trans (hformula.trans ?_)⟩
  congr 1
  exact Finset.sum_congr rfl fun z hz ↦ residueNormal hf (hKU (hP ▸ hz : z ∈ polesIn f K).1)

theorem rectangleResidueAtPoles :
    Specs.ShiftLimits.Classical.Contours.rectangleResidueAtPoles := by
  intro U f u v hU hf hx hy hKU hp
  have h : rectangleMap 0 1 = id := by ext z; simp [rectangleMap]
  obtain ⟨P, hP, hres⟩ :=
    mappedRectangleResidueAtPoles (b := 0) (d := 1) hU hf one_ne_zero hx hy
      (by simpa only [h, image_id] using hKU) (by simpa only [h, image_id] using hp)
  rw [h, image_id] at hP
  exact ⟨P, hP, by simpa [mappedRectangleIntegral, rectangleMap] using hres⟩

theorem hasHolomorphicLogOnDisk :
    Specs.ShiftLimits.Classical.Contours.hasHolomorphicLogOnDisk := by
  intro f a r hr hf hn
  have ha := mem_ball_self hr (x := a)
  obtain ⟨g, _, hg, he⟩ := holomorphicLogOnDisk hf hn ha (exp_log (hn a ha))
  exact ⟨g, fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt, he⟩

theorem truncatedContourConvergence.{u} :
    Specs.ShiftLimits.Classical.Contours.truncatedContourConvergence.{u} := by
  intro ι l f P J B s he hB
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  have hc : c ≠ 0 := two_pi_I_ne_zero
  constructor
  · intro hJ
    change Tendsto J l (𝓝 (c * s)) at hJ
    have h : Tendsto (fun n ↦ c⁻¹ * (J n + B n)) l (𝓝 s) :=
      by simpa [← mul_assoc, hc] using tendsto_const_nhds (x := c⁻¹) |>.mul (hJ.add hB)
    apply h.congr'
    filter_upwards [he] with n hn
    change J n + B n = c * ∑ a ∈ P n, residue f a at hn
    simp [hn, hc]
  · intro hS
    have h : Tendsto (fun n ↦ c * (∑ a ∈ P n, residue f a) - B n) l (𝓝 (c * s)) := by
      simpa using (tendsto_const_nhds (x := c) |>.mul hS).sub hB
    apply h.congr'
    exact he.mono fun _ hn ↦ (eq_sub_of_add_eq hn).symm

end ShiftLimits.Classical.Contours
