import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripBlocks

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation
open JointTopology HandleData Set
open scoped ContDiff

def curve_of_branchesSpec : Prop :=
  ∀ {g : Plane → ℝ} {V : Set Plane} {x : Plane}, IsOpen V →
    ContDiffOn ℝ ∞ g V → Branches g V x →
    ∃ P : Pair.Curve g, P.α '' Icc 0 3 ⊆ V ∧ x ∈ P.α '' Icc 0 3

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing.Cancellation
