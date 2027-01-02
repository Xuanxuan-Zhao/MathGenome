import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideCancelScalar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideCancelProduct

namespace IndexGeometry.TOP08.SideMorse
universe u

/-- Replace a single transverse pair by a regular slab, retaining the
height and flow germs at both ends and along the marked side. -/
theorem cancelPair : cancelType.{u} := by
  intro d k q C H a b c P Q once
  obtain ⟨g, S, compact, old, new, same, smooth, reg⟩ := cancelScalar P Q once
  have ac := P.interval.2.1.trans Q.interval.2.1
  obtain ⟨j, F, emb, onto, plots, surj, _, lower, upper, side⟩ :=
    cancelProduct H P.interval.1 ac Q.interval.2.2 g S compact old new same smooth reg
  exact Cancellation.installParametrization P Q j emb onto plots F surj lower upper side

end IndexGeometry.TOP08.SideMorse
