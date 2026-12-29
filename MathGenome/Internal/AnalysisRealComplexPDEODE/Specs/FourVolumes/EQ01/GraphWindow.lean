import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PositiveOperators

open ExpandedFA.Unbounded
namespace FourVolumes.EQ01.GraphWindow.Expected
open PositiveOperators.Expected
universe u

def Window (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (K : ClosedSubmodule 𝕜 H) (A : Operator 𝕜 K K)
    (L : ℕ → ClosedSubmodule 𝕜 H) (D : ∀ n, Operator 𝕜 (L n) (L n)),
    NonnegativeSelfAdjointValue A → (∀ n, NonnegativeSelfAdjointValue (D n)) →
    ∀ r : {r : ℝ // 0 < r},
      StrongConvergenceValue (fun n => projectedResolventValue (L n) (D n) r)
        (projectedResolventValue K A r) →
      StrongAwayFromZeroValue (fun n => projectedHeatValue (L n) (D n))
        (projectedHeatValue K A)

def realWindow : Prop := Window.{u} ℝ
def complexWindow : Prop := Window.{u} ℂ
end FourVolumes.EQ01.GraphWindow.Expected
