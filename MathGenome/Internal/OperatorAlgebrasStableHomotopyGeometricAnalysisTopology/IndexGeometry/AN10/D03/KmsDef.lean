import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.KmsDef

namespace IndexGeometry.AN10.D03
universe u

/-- A real one-parameter group of star automorphisms with WOT-continuous orbits. -/
def IsWOTGroup : Spec.IsWOTGroupType.{u} := Spec.IsWOTGroup.{u}

/-- The state and action satisfy the upper unit strip convention of AN-10, 9.5. -/
def IsUpperKMS : Spec.IsUpperKMSType.{u} := Spec.IsUpperKMS.{u}

end IndexGeometry.AN10.D03
