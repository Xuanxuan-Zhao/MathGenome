import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.StrictBV
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LocalBVCompact

namespace A056

/-- The three assertions of AN-18-01, Theorem 4.2, with independent hypotheses. -/
def bvApproximationSpec : Prop :=
  strictBVSpec ∧ LocalBVCompactSpec.compactness ∧ LocalBVCompactSpec.indicatorLimit

end A056
