import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.InjectiveChart
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

open D04 MeasureTheory
open scoped ENNReal
namespace Specs.FourVolumeAnalysis.AN02

/-- Functions are arbitrary ambient extensions. Restricted a.e. measurability
expresses Lebesgue measurability on the indicated domain. -/
def completed_lebesgue_jacobian : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {φ : E n → E n},
    IsOpen U → Set.InjOn φ U → ContDiffOn ℝ 1 φ U →
    (∀ x ∈ U, (fderiv ℝ φ x).det ≠ 0) →
    IsOpen (φ '' U) ∧
    (∃ p : OpenPartialHomeomorph (E n) (E n),
      IsC1DiffeomorphismValue U (φ '' U) p ∧ ⇑p = φ) ∧
    (∀ S ⊆ U, NullMeasurableSet S volume →
      NullMeasurableSet (φ '' S) volume ∧
      volume (φ '' S) = ∫⁻ x in S, ENNReal.ofReal (absJacobianValue φ x)) ∧
    (∀ h : E n → ℝ≥0∞, AEMeasurable h (volume.restrict (φ '' U)) →
      AEMeasurable (h ∘ φ) (volume.restrict U) ∧
      AEMeasurable (fun x => h (φ x) * ENNReal.ofReal (absJacobianValue φ x))
        (volume.restrict U) ∧
      (∫⁻ y in φ '' U, h y) = ∫⁻ x in U, h (φ x) * ENNReal.ofReal (absJacobianValue φ x)) ∧
    (∀ h : E n → ℝ, AEMeasurable h (volume.restrict (φ '' U)) →
      AEMeasurable (h ∘ φ) (volume.restrict U) ∧
      AEMeasurable (fun x => h (φ x) * absJacobianValue φ x) (volume.restrict U) ∧
      (IntegrableOn h (φ '' U) ↔ IntegrableOn (fun x => h (φ x) * absJacobianValue φ x) U) ∧
      (IntegrableOn h (φ '' U) →
        (∫ y in φ '' U, h y) = ∫ x in U, h (φ x) * absJacobianValue φ x))

end Specs.FourVolumeAnalysis.AN02
