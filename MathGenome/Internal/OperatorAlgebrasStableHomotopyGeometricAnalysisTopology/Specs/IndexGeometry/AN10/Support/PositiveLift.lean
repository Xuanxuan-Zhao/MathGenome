import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Predual
import Mathlib.Analysis.Complex.Order

namespace IndexGeometry.AN10.C05.Spec
open TraceClass Star.Spec ExpandedFA.TraceIdeals.TraceClassDefinitions
open scoped ComplexOrder
universe u

def positiveLift : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ a : M, 0 ≤ φ (star a * a)) →
    isNormalFunctional H M φ.toLinearMap →
    ∃ s : S₁ H, (op s).IsPositive ∧ ∀ a : M, φ a = trace (a.val * op s)

end IndexGeometry.AN10.C05.Spec
