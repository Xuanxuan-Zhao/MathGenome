import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections

namespace IndexGeometry.AN10.FiniteTraceProjection.Spec
open Star.Spec TraceData.Spec Projections.Spec
open scoped ENNReal
universe u

/-- AN-10, first assertion of the trace bounds proposition. -/
def finite_of_trace_lt_top : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (τ : Cone M → ℝ≥0∞),
    IsTrace M τ → IsFaithful M τ →
    ∀ p : Cone M, isProjection H M p.val.val → τ p < ⊤ → isFinite H M p.val.val

end IndexGeometry.AN10.FiniteTraceProjection.Spec
