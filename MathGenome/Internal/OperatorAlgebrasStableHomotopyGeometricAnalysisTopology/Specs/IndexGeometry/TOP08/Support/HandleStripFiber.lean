import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripReduction

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData

def strip_fiber_coordinateSpec : Prop :=
  ∀ {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
    {C : BandChart U d v} (A : BandMap f C u),
    IsOpen U → IsEmbedding f → Continuous d → 0 < u → u < v →
    (∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
    (∀ x : Core d u, x ∉ A.critical) →
    ∃ g : Plane → ℝ, ∀ x ∈ Transport.fiber A.level (BandMap.imageCore f d u) 0,
      Transport.Good A.level A.horizontal (BandMap.sides f d u) u g x

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
