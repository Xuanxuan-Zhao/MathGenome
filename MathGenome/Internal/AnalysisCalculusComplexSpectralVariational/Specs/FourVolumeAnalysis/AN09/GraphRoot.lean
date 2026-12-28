import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GraphInverse
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_05

open ExpandedFA.Unbounded ContinuousLinearMap
namespace FourVolumeAnalysis.AN09.GraphSpec

/-- The general bounded transform, together with its graph parametrization. -/
def graphRoot : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Operator ℂ H H), Dense (N.domain : Set H) → N.IsClosed →
    ∃ c : CompleteSpace (graphL2 N),
      letI := c
      ∃ j : graphL2 N →L[ℂ] H, (∀ v, j v = v.val.fst) ∧
        let R := j.comp (adjoint j)
        let P := OperatorDomainsSpec.productValue N.adjoint N
        let Q := CFC.sqrt R
        R.IsPositive ∧ Function.Injective R ∧ ‖R‖ ≤ 1 ∧
        (∀ x : H, ∃ h : R x ∈ P.domain, R x + P ⟨R x, h⟩ = x) ∧
        (∀ y : P.domain, R ((y : H) + P y) = (y : H)) ∧
        Q.IsPositive ∧ Q ^ 2 = R ∧
        (∃ U : H ≃ₗᵢ[ℂ] graphL2 N, (∀ x, U (Q x) = adjoint j x) ∧
          ∀ x, j (U x) = Q x) ∧
        Set.range Q = (N.domain : Set H) ∧
        ∃ B : H →L[ℂ] H, (∀ x, ∃ h : Q x ∈ N.domain, B x = N ⟨Q x, h⟩) ∧
          ‖B‖ ≤ 1 ∧ adjoint B * B = 1 - R

end FourVolumeAnalysis.AN09.GraphSpec
