import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

open ExpandedFA.Semigroups MeasureTheory Set
open scoped NNReal

namespace FourVolumes.EQ01.D02_03.Expected
open FourVolumes.EQ01.Evolution.Expected

/-- Quantify over the graph of the Banach transpose. The continuous
linear functional g extends ℓ ∘ G from the generator domain to X. -/
def AdjointTest : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (S : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < (b : ℝ) →
    ∀ (x : X) (f : ℝ → X), IntegrableOn f (Icc 0 (b : ℝ)) →
    ∀ u : ℝ → X, ContinuousOn u (Icc 0 (b : ℝ)) →
      (IsMildSolutionValue S b x f u ↔
        ∀ ℓ g : X →L[𝕜] 𝕜,
          (∀ v : (GeneratorValue S).domain, g v = ℓ (GeneratorValue S v)) →
          ∀ t ∈ Icc 0 (b : ℝ),
            ℓ (u t - x) = ∫ s in (0 : ℝ)..t, g (u s) + ℓ (f s))

end FourVolumes.EQ01.D02_03.Expected
