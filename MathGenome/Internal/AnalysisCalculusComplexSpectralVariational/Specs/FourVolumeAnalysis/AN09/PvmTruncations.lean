import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmBounded
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.MeasurableSpectralCalculus

noncomputable section
open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded
open ExpandedFA.Unbounded.MeasurableSpectralCalculus MeasureTheory Filter
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

abbrev pvmIntegralType := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ProjectionValuedMeasure Ω H → (Ω → ℂ) → Operator ℂ H H

abbrev pvmIntegralValue : pvmIntegralType.{u,v} :=
  fun E f => limitOperator (fun n => E.spectralIntegral (truncation f n))

def realizationLaws : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H),
    Nonempty (BoundedRealization E) ∧
    ∀ C : BoundedRealization E,
      C.measure = E.diagonalMeasure ∧
      (∀ f, ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f →
        C.integral f = E.spectralIntegral f) ∧
      ∀ f, Measurable f → measurableIntegral C f = pvmIntegralValue E f

def truncationLaws : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f : Ω → ℂ), Measurable f →
    (∀ x, x ∈ (pvmIntegralValue E f).domain ↔
      (∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 2) ∂E.diagonalMeasure x) < ⊤) ∧
    Dense ((pvmIntegralValue E f).domain : Set H) ∧
    (pvmIntegralValue E f).IsClosed ∧
    (pvmIntegralValue E f).adjoint = pvmIntegralValue E (star f) ∧
    (∀ x : (pvmIntegralValue E f).domain,
      Tendsto (fun n => E.spectralIntegral (truncation f n) x) atTop
        (nhds (pvmIntegralValue E f x))) ∧
    (ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f →
      pvmIntegralValue E f = (E.spectralIntegral f).toPMap ⊤)

end FourVolumeAnalysis.AN09.PVMSpec
