import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullStable

namespace IndexGeometry.TOP08.OddNullCancelSpec
open OddNullTraceSpec OddNullStableSpec

def conclusion : Prop :=
  ∀ (F : Family) (m : OddNullRoundSpec.Round F) (t : Trace F),
    t.T = m.T → HEq t.j m.j → Stable t → ProductEnds t → Comparison t

end IndexGeometry.TOP08.OddNullCancelSpec
