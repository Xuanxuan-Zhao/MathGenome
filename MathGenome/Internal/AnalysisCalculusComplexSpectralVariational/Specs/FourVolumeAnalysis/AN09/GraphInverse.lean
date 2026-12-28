import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_04
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Positive

open ExpandedFA.Unbounded ContinuousLinearMap
namespace FourVolumeAnalysis.AN09.GraphSpec

/-- The domain with its graph inner product is represented by its L² graph.
The two inverse laws use the exact domain of the unbounded product. -/
def graphInverse : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Operator ℂ H H), Dense (N.domain : Set H) → N.IsClosed →
    ∃ c : CompleteSpace (graphL2 N),
      letI := c
      ∃ j : graphL2 N →L[ℂ] H,
        (∀ v, j v = v.val.fst) ∧ DenseRange j ∧ ‖j‖ ≤ 1 ∧
        (∀ (x : H) (v : N.domain),
          inner ℂ (adjoint j x).val.fst (v : H) +
          inner ℂ (adjoint j x).val.snd (N v) = inner ℂ x (v : H)) ∧
        let R := j.comp (adjoint j)
        let P := OperatorDomainsSpec.productValue N.adjoint N
        R.IsPositive ∧ Function.Injective R ∧ ‖R‖ ≤ 1 ∧
        (∀ x : H, ∃ h : R x ∈ P.domain, R x + P ⟨R x, h⟩ = x) ∧
        (∀ y : P.domain, R ((y : H) + P y) = (y : H))

end FourVolumeAnalysis.AN09.GraphSpec
