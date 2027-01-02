import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections
import Mathlib.Analysis.InnerProductSpace.StarOrder

namespace IndexGeometry.AN10.TraceInterval.Spec
open Star.Spec Projections.Spec
open scoped ComplexOrder
universe u

/-- AN-10, Ch. 6, interval assertion. Only positivity and normality
of the functional and diffuseness of the von Neumann algebra are needed. -/
def traceInterval : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    (∀ r, ¬ isMinimal H M r) →
    ∀ τ : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ τ (star x * x)) →
    C05.Spec.isNormalFunctional H M τ.toLinearMap →
    ∀ p : M, isProjection H M p.val →
    ∀ t : ℝ, 0 ≤ t → t ≤ (τ p).re →
    ∃ q : M, subprojection H M q.val p.val ∧ τ q = (t : ℂ)

end IndexGeometry.AN10.TraceInterval.Spec
