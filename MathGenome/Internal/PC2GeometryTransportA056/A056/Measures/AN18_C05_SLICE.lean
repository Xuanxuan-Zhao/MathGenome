import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_SLICE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.IntegerSlice

namespace A056

/-- Slicing by one Lipschitz function (AN-18-01, Theorem 5.6). -/
theorem slicingByOneLipschitzFunction : slicingByOneLipschitzFunctionSpec :=
  ⟨SliceData.currentSlice_degreeZero, NormalSlice.support, NormalSlice.boundary,
    NormalSlice.measurableMass, NormalSlice.bound, NormalSlice.normal,
    IntegerSlice.integer, IntegerSlice.formula⟩

end A056
