import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CompactResolventDifference
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_04

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.PerturbationSpec
open GraphSpec GraphFredholm.Spec SymmetricSpec

/-- K represents the restriction of B to D(A) in graph coordinates. -/
def relativelyCompactPerturbation : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : Operator ℂ H H), selfAdjoint A → symmetric B →
    (h : A.domain ≤ B.domain) →
    ∀ K : graphL2 A →L[ℂ] H, IsCompactOperator K →
    (∀ x : A.domain, K (graphPoint A x) = B ⟨x, h x.prop⟩) →
    selfAdjoint (A + B) ∧ (A + B).domain = A.domain ∧
      essentialSpectrumValue (A + B) = essentialSpectrumValue A

def compactResolventInvariance.{u} : Prop :=
  CompactResolventDifference.Spec.essentialSpectrumEq.{u}

end FourVolumeAnalysis.AN09.PerturbationSpec
