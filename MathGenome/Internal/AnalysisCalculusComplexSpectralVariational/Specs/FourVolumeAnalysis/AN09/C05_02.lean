import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_01

open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded OperatorDomainsSpec MeasureTheory
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

def sumsProducts : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f g : Ω → ℂ), Measurable f → Measurable g →
    let T := pvmIntegralValue E
    let S := T f + T g
    let P := productValue (T f) (T g)
    S.domain = (T f).domain ⊓ (T g).domain ∧
    S ≤ T (f + g) ∧ S.IsClosable ∧ S.closure = T (f + g) ∧ Dense (S.domain : Set H) ∧
    P.domain = (T g).domain ⊓ (T (f * g)).domain ∧
    P ≤ T (f * g) ∧ P.IsClosable ∧ P.closure = T (f * g) ∧ Dense (P.domain : Set H) ∧
    ((∃ M : ℝ, ∀ s, ‖g s‖ ≤ M) → P = T (f * g))

def adjointProducts : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (f : Ω → ℂ), Measurable f →
    let A := pvmIntegralValue E f
    let B := pvmIntegralValue E (fun s => (‖f s‖ : ℂ) ^ 2)
    productValue A.adjoint A = B ∧ productValue A A.adjoint = B ∧
    ∀ x, x ∈ B.domain ↔ (∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 4) ∂E.diagonalMeasure x) < ⊤

end FourVolumeAnalysis.AN09.PVMSpec
