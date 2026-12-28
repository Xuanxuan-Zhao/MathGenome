import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GraphRoot
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Symmetric

open ExpandedFA.Unbounded ContinuousLinearMap
namespace FourVolumeAnalysis.AN09.GraphSpec

def boundedTransform : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Operator ℂ H H), Dense (N.domain : Set H) → N.IsClosed →
    ∃ R : H →L[ℂ] H,
      let P := OperatorDomainsSpec.productValue N.adjoint N
      let Q := CFC.sqrt R
      R.IsPositive ∧ Function.Injective R ∧ ‖R‖ ≤ 1 ∧
      (∀ x : H, ∃ h : R x ∈ P.domain, R x + P ⟨R x, h⟩ = x) ∧
      (∀ y : P.domain, R ((y : H) + P y) = (y : H)) ∧
      Q.IsPositive ∧ Q ^ 2 = R ∧ Set.range Q = (N.domain : Set H) ∧
      ∃ B : H →L[ℂ] H, (∀ x, ∃ h : Q x ∈ N.domain, B x = N ⟨Q x, h⟩) ∧
        ‖B‖ ≤ 1 ∧ adjoint B * B = 1 - R ∧
        (SymmetricSpec.normal N →
          (∀ x, ∃ h : Q x ∈ N.adjoint.domain, adjoint B x = N.adjoint ⟨Q x, h⟩) ∧
          B * adjoint B = 1 - R ∧ IsStarNormal B)

end FourVolumeAnalysis.AN09.GraphSpec
