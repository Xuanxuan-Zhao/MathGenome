import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpectralHeat

open ExpandedFA.Unbounded
namespace FourVolumes.EQ01.GraphZero.Expected
open PositiveOperators.Expected
universe u v

/-- EQ01-D03-07, second equivalence, with the two equivalent convergence
conditions of the first part given at a fixed positive parameter. -/
def projectionCriterion : Prop :=
  ∀ {𝕜 : Type u} {H : Type v} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (K : ℕ → ClosedSubmodule 𝕜 H) (L : ClosedSubmodule 𝕜 H)
    (A : ∀ n, Operator 𝕜 (K n) (K n)) (B : Operator 𝕜 L L),
    (∀ n, NonnegativeSelfAdjointValue (A n)) → NonnegativeSelfAdjointValue B →
    ∀ r : {r : ℝ // 0 < r},
    StrongConvergenceValue (fun n => projectedResolventValue (K n) (A n) r)
      (projectedResolventValue L B r) →
    StrongAwayFromZeroValue (fun n => projectedHeatValue (K n) (A n))
      (projectedHeatValue L B) →
    (StrongDownToZeroValue (fun n => projectedHeatValue (K n) (A n))
      (projectedHeatValue L B) ↔
      StrongConvergenceValue (fun n => projectionValue (K n)) (projectionValue L))

end FourVolumes.EQ01.GraphZero.Expected
