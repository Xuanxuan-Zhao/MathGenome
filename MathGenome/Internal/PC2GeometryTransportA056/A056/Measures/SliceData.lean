import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SliceData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentData

noncomputable section
namespace A056.SliceData

abbrev sliceSublevel := @A056.sliceSublevel
abbrev currentSlice := @A056.currentSlice
abbrev sliceMassOn := @A056.sliceMassOn

theorem currentSlice_degreeZero : SliceDataSpec.currentSlice_degreeZero := by
  intro N U K T hT f hf t
  letI := current_outside (U := U) (m := 0 - 1) (Or.inl (by decide))
  exact Subsingleton.elim _ _

end A056.SliceData
