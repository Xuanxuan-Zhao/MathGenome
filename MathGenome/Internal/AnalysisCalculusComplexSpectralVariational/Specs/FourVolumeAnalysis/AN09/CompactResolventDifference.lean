import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GraphFredholm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_04

open ExpandedFA.Unbounded Complex
namespace FourVolumeAnalysis.AN09.CompactResolventDifference.Spec
open GraphSpec GraphFredholm.Spec SymmetricSpec

def graphIso : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : Operator ℂ H H), selfAdjoint C →
    CompleteSpace (graphL2 C) ∧
    ∃ e : graphL2 C ≃L[ℂ] H, e.toContinuousLinearMap = shiftValue C I

/-- Surjectivity of C - i makes the left inverse equation determine R on all of H. -/
def fredholmIff : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : Operator ℂ H H), selfAdjoint C →
    ∀ R : H →L[ℂ] H, (∀ x : C.domain, R (C x - I • (x : H)) = (x : H)) →
    ∀ z : ℂ, ExpandedFA.Fredholm.DefinitionsSpec.IsFredholmValue (shiftValue C z) ↔
      C02_02.Spec.IsFredholmValue (ContinuousLinearMap.id ℂ H + (I - z) • R)

def essentialSpectrumEq : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : Operator ℂ H H), selfAdjoint A → selfAdjoint B →
    ∀ R S : H →L[ℂ] H, (∀ x : A.domain, R (A x - I • (x : H)) = (x : H)) →
      (∀ x : B.domain, S (B x - I • (x : H)) = (x : H)) →
      IsCompactOperator (R - S) → essentialSpectrumValue A = essentialSpectrumValue B

end FourVolumeAnalysis.AN09.CompactResolventDifference.Spec
