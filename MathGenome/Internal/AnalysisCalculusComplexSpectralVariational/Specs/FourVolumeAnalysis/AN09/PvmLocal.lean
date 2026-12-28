import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmTruncations

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

def projectionMeasure : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (x : H) (B : Set Ω), MeasurableSet B →
    E.diagonalMeasure (E B x) = (E.diagonalMeasure x).restrict B

def localLaws : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f : Ω → ℂ), Measurable f →
    ∀ x : (pvmIntegralValue E f).domain,
    ENNReal.ofReal (‖pvmIntegralValue E f x‖ ^ 2) =
      (∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 2) ∂E.diagonalMeasure x) ∧
    ∀ B : Set Ω, MeasurableSet B →
      (∃ hx : E B x ∈ (pvmIntegralValue E f).domain,
        E B (pvmIntegralValue E f x) = pvmIntegralValue E f ⟨E B x, hx⟩) ∧
      E.diagonalMeasure (pvmIntegralValue E f x) B =
        ∫⁻ s in B, ENNReal.ofReal (‖f s‖ ^ 2) ∂E.diagonalMeasure x

end FourVolumeAnalysis.AN09.PVMSpec
