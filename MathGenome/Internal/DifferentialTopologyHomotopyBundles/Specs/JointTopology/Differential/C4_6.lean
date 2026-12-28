import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCuspDivision

namespace JointTopology.SurfaceGerm.Cusp.Contracts

/-- TOP02-4.6, in the adapted coordinates centered at the source and target. -/
def cuspNormalForm : Prop :=
  ∀ g : Scalar, g 0 = 0 → Hyp g → IsCusp (GraphMap g) 0

end JointTopology.SurfaceGerm.Cusp.Contracts
