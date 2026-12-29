import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.IntegerSlice

namespace A056

/-- AN-18-01, Theorem 5.6. The strict sublevel boundary difference is
`currentSlice`. Support and the boundary identity hold at every level.
The mass estimate allows arbitrary open sets of levels and any Lipschitz
constant. The last clause applies to each oriented presentation of T. -/
def slicingByOneLipschitzFunctionSpec : Prop :=
  SliceDataSpec.currentSlice_degreeZero ∧
  NormalSliceSpec.support ∧
  NormalSliceSpec.boundary ∧
  NormalSliceSpec.measurableMass ∧
  NormalSliceSpec.bound ∧
  NormalSliceSpec.normal ∧
  IntegerSliceSpec.integer ∧
  IntegerSliceSpec.formula

end A056
