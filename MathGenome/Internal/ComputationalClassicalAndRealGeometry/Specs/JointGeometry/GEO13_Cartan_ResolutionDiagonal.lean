import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan_FourTensor

universe w

namespace JointGeometry.Cartan.ResolutionDiagonal.Specs

open JointGeometry.HigherDiagonals.Specs (Operation Coherent)
open JointGeometry.Cartan.FourTensor.Specs (EquivariantFamily diagonalViaResolution)

/-- The Alexander–Whitney construction with the twisted resolution diagonal is
natural in both spaces and obeys the differential equation on each generator. -/
def equivariant : Prop :=
  ∀ (D : ∀ i, Operation.{w} i), Coherent D →
    EquivariantFamily (fun i X Y m => diagonalViaResolution D X Y m i)

end JointGeometry.Cartan.ResolutionDiagonal.Specs
