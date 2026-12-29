import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

open ExpandedFA.Semigroups MeasureTheory Set
open scoped NNReal

namespace FourVolumes.EQ01.D02_02.Expected
open FourVolumes.EQ01.Evolution.Expected

/-- The variation-of-constants path solves the primitive equation and
every continuous solution agrees with it throughout the closed interval. -/
def PrimitiveEquation : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (S : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < (b : ℝ) →
    ∀ (x : X) (f : ℝ → X), IntegrableOn f (Icc 0 (b : ℝ)) →
      IsIntegratedSolutionValue S b x f (mildSolutionValue S x f) ∧
      ∀ u : ℝ → X, IsIntegratedSolutionValue S b x f u →
        EqOn u (mildSolutionValue S x f) (Icc 0 (b : ℝ))

end FourVolumes.EQ01.D02_02.Expected
