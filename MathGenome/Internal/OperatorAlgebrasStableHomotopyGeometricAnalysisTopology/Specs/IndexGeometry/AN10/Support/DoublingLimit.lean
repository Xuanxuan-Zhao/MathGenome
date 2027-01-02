import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.LogIdeal

namespace IndexGeometry.AN10.LogIdeal.Spec

def exists_doublingLimitType : Prop :=
  ∃ ω : BoundedSequence →ₗ[ℂ] ℂ, IsGeneralizedLimit ω

end IndexGeometry.AN10.LogIdeal.Spec
