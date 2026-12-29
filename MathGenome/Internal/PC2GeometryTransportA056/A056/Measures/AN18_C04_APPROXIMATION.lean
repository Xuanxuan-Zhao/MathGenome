import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_APPROXIMATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.StrictBV
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalBVCompact

namespace A056

/-- Strict approximation, local BV compactness and closure of indicators in local L¹. -/
theorem bvApproximation : bvApproximationSpec :=
  ⟨strictBV, BV.compactness, BV.indicatorLimit⟩

end A056
