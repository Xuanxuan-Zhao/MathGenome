import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative

open ExpandedFA ExpandedFA.Semigroups Unbounded MeasureTheory Set
open scoped NNReal
namespace FourVolumes.EQ01.D02_06.Expected
open Evolution.Expected

/-- Either distributional W¹¹ regularity or an a.e. integrable graph lift
suffices. The converse needs only continuity of the source. -/
def ClassicalTrajectory : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (S : C0Semigroup 𝕜 X) (b : ℝ≥0) (hb : 0 < (b : ℝ)) (x : X) (f : ℝ → X),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ContinuousOn f (Icc 0 (b : ℝ)) →
    (x ∈ (GeneratorValue S).domain →
      (Time.MemTimeW1p ⟨b, hb⟩ 1 f ∨
        ∃ F : ℝ → GraphDomain (GeneratorValue S), IntegrableOn F (Icc 0 (b : ℝ)) ∧
          f =ᵐ[volume.restrict (Icc 0 (b : ℝ))] (fun s => (GraphDomain.toDomain _ (F s) : X))) →
      IsClassicalSolutionValue S b x f (mildSolutionValue S x f)) ∧
    ∀ u : ℝ → X, IsClassicalSolutionValue S b x f u →
      EqOn u (mildSolutionValue S x f) (Icc 0 (b : ℝ))

end FourVolumes.EQ01.D02_06.Expected
