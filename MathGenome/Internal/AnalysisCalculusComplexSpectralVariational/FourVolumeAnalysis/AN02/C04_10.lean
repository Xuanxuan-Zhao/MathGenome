import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_10
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.InjectiveChart
import Mathlib.MeasureTheory.Function.Jacobian

open D04 MeasureTheory
open scoped ENNReal
namespace FourVolumeAnalysis.AN02

theorem completed_lebesgue_jacobian {n : ℕ} {U : Set (E n)} {φ : E n → E n} :
    IsOpen U → Set.InjOn φ U → ContDiffOn ℝ 1 φ U →
    (∀ x ∈ U, (fderiv ℝ φ x).det ≠ 0) →
    IsOpen (φ '' U) ∧
    (∃ p : OpenPartialHomeomorph (E n) (E n),
      IsC1Diffeomorphism U (φ '' U) p ∧ ⇑p = φ) ∧
    (∀ S ⊆ U, NullMeasurableSet S volume →
      NullMeasurableSet (φ '' S) volume ∧
      volume (φ '' S) = ∫⁻ x in S, ENNReal.ofReal (absJacobian φ x)) ∧
    (∀ h : E n → ℝ≥0∞, AEMeasurable h (volume.restrict (φ '' U)) →
      AEMeasurable (h ∘ φ) (volume.restrict U) ∧
      AEMeasurable (fun x => h (φ x) * ENNReal.ofReal (absJacobian φ x))
        (volume.restrict U) ∧
      (∫⁻ y in φ '' U, h y) = ∫⁻ x in U, h (φ x) * ENNReal.ofReal (absJacobian φ x)) ∧
    (∀ h : E n → ℝ, AEMeasurable h (volume.restrict (φ '' U)) →
      AEMeasurable (h ∘ φ) (volume.restrict U) ∧
      AEMeasurable (fun x => h (φ x) * absJacobian φ x) (volume.restrict U) ∧
      (IntegrableOn h (φ '' U) ↔ IntegrableOn (fun x => h (φ x) * absJacobian φ x) U) ∧
      (IntegrableOn h (φ '' U) →
        (∫ y in φ '' U, h y) = ∫ x in U, h (φ x) * absJacobian φ x)) := by
  intro hU hi hf hd
  obtain ⟨hV, p, hp, rfl⟩ := injective_chart hU hi hf hd
  have hm : AEMeasurable p (volume.restrict U) := hf.continuousOn.aemeasurable hU.measurableSet
  -- Null sets pull back to null sets by differentiability of the inverse.
  have hac : (volume.restrict U).map p ≪ volume.restrict (p '' U) := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
    rw [Measure.map_apply_of_aemeasurable hm hS, Measure.restrict_apply' hU.measurableSet]
    rw [Measure.restrict_apply hS] at hzero
    have hg := (hp.2.2.2.differentiableOn one_ne_zero).mono
      (show S ∩ (p '' U) ⊆ p '' U from Set.inter_subset_right)
    refine measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg hzero)
    rintro x ⟨hx, hxU⟩
    exact ⟨p x, ⟨hx, x, hxU, rfl⟩, p.left_inv (hp.1.symm ▸ hxU)⟩
  have deriv : ∀ S ⊆ U, ∀ x ∈ S, HasFDerivWithinAt p (fderiv ℝ p x) S x :=
    fun _ hS x hx => ((hf.contDiffAt (hU.mem_nhds (hS hx))).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have d := deriv U Set.Subset.rfl
  refine ⟨hV, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · intro S hS hs
    exact ⟨nullMeasurable_image_of_fderivWithin volume hs (deriv S hS) (hi.mono hS),
      (lintegral_abs_det_fderiv_eq_addHaar_image₀ volume hs (deriv S hS) (hi.mono hS)).symm⟩
  · intro h hh
    have hc := (hh.mono_ac hac).comp_aemeasurable hm
    refine ⟨hc, hc.mul (aemeasurable_ofReal_abs_det_fderivWithin volume hU.measurableSet d), ?_⟩
    simpa only [absJacobian, mul_comm] using
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU.measurableSet d hi h
  · intro h hh
    have hc := (hh.mono_ac hac).comp_aemeasurable hm
    have hj : AEMeasurable (absJacobian p) (volume.restrict U) :=
      continuous_abs.measurable.comp_aemeasurable
        (ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
          (aemeasurable_fderivWithin volume hU.measurableSet d))
    refine ⟨hc, hc.mul hj, ?_, fun _ => ?_⟩
    · simpa only [absJacobian, smul_eq_mul, mul_comm] using
        integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU.measurableSet d hi h
    · simpa only [absJacobian, smul_eq_mul, mul_comm] using
        integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet d hi h

end FourVolumeAnalysis.AN02
