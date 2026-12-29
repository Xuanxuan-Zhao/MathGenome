import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpaceComparison
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SemigroupFacts

open ExpandedFA ExpandedFA.Semigroups LaplaceResolventSpec MeasureTheory Set
open scoped NNReal
namespace FourVolumes.EQ01.LaplaceComparison.Expected
open SpaceComparison.Expected

def comparison : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) (M ω lam C : ℝ),
    CommonBoundAtValue T U M ω lam → (∀ n, ‖P n‖ ≤ C) →
    (∀ n, ‖BValue T U P lam n‖ ≤ 2 * M * C / (lam - ω)) ∧
    (∀ (n : ℕ) (x : X),
      letI : NormedSpace ℝ (Y n) := NormedSpace.restrictScalars ℝ 𝕜 (Y n)
      let f := fun t : ℝ => kernel (lam : 𝕜) t • DValue T U P n t.toNNReal x
      IntegrableOn f (Ioi 0) ∧
      BValue T U P lam n x = (∫ t in Ioi (0 : ℝ), f t) ∧
      ∀ b : ℝ≥0, ‖∫ t in Ioi (b : ℝ), f t‖ ≤
        2 * M * C * Real.exp (-(lam - ω) * b) * ‖x‖ / (lam - ω)) ∧
    (StrongOrbitComparisonValue T U P → StrongResolventComparisonValue T U P lam)

end FourVolumes.EQ01.LaplaceComparison.Expected
