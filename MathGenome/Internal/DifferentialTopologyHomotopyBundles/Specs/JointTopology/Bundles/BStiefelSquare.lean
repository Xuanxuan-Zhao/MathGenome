import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelBoundary

noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb
open scoped unitInterval
def faceSquareType : Prop :=
  ∀ (N j n : ℕ) (x : V ℝ N (j+1)) (D : Chart (n+1)), good D →
    ∀ (u : relativeCube (n+1) (F drop x) (pt drop x)) (A : Family (n+2) N)
      (d : ℤ), Spans (drop x) (A (D 0)) → LiftDegree x D A u d →
      Even d → ∃ w, cubeClass (topFace u) = w ^ (2 : ℕ)
end JointTopology.Bundles.Stages.Connecting
