import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set
open scoped NNReal
namespace FourVolumes.EQ01.WeakSource.Expected
open FourVolumes.EQ01.Evolution.Expected

/-- The zero-initial-data convolution, with its graph lift and generator image. -/
def weakSource : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (S : C0Semigroup 𝕜 X) (b : ℝ≥0) (hb : 0 < (b : ℝ)) (f g : ℝ → X),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ContinuousOn f (Icc 0 (b : ℝ)) →
    Integrable g (Time.timeMeasure ⟨b, hb⟩) → Time.HasTimeDeriv ⟨b, hb⟩ f g →
    ∃ h : ∀ t : Icc (0 : ℝ) (b : ℝ), mildSolutionValue S 0 f t ∈ (GeneratorValue S).domain,
      (@Continuous (Icc (0 : ℝ) (b : ℝ)) (Unbounded.GraphDomain (GeneratorValue S))
        inferInstance inferInstance (fun t => ⟨mildSolutionValue S 0 f t, h t⟩)) ∧
      ∀ t : Icc (0 : ℝ) (b : ℝ),
        GeneratorValue S ⟨mildSolutionValue S 0 f t, h t⟩ =
          S.operators t.val.toNNReal (f 0) - f t +
            ∫ s in (0 : ℝ)..t.val, S.operators (t.val - s).toNNReal (g s)

end FourVolumes.EQ01.WeakSource.Expected
