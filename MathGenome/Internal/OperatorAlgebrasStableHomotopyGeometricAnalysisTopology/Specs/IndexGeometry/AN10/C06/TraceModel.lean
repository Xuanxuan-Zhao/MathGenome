import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CanonicalTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FiniteTraceProjection

namespace IndexGeometry.AN10.C06.Spec
open Star.Spec TraceData.Spec Projections.Spec
open scoped ENNReal
universe u v w

def noTraceIII : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isTypeIII H M →
    ¬ ∃ τ : Cone M → ℝ≥0∞, τ ≠ 0 ∧ IsTrace M τ ∧ IsFaithful M τ ∧
      IsNormal.{u,v} M τ ∧ IsSemifinite M τ

def traceModel : Prop :=
  FiniteTraceProjection.Spec.finite_of_trace_lt_top.{u} ∧ noTraceIII.{u,v} ∧
  CanonicalTrace.Spec.properties.{u,v} ∧ CanonicalTrace.Spec.formula.{u,w} ∧
  CanonicalTrace.Spec.compatibility.{u}

end IndexGeometry.AN10.C06.Spec
