import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DGerms

namespace JointTopology.SurfaceGerm.Contracts

/-- Fold normal form in coordinates centered at the source and target points. -/
def foldNormalForm : Prop :=
  ∀ g : Plane → ℝ, SmoothNear g 0 → g 0 = 0 →
    fderiv ℝ g 0 (0,1) = 0 →
    fderiv ℝ (fun z => fderiv ℝ g z (0,1)) 0 (0,1) ≠ 0 →
    IsFold (GraphMap g) 0

end JointTopology.SurfaceGerm.Contracts
