import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelBoundary
noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb
open scoped unitInterval
def clutchingComparisonType : Prop :=
  ∀ (N j n : ℕ) (x : V ℝ N (j+1)) (D : Chart (n+1)), good D →
    ∀ (u : relativeCube (n+1) (F drop x) (pt drop x)) (A : Family (n+2) N)
      (b : C(S (n+2),S (n+2))) (d : ℤ),
    Continuous (fun z : Disk (n+2) × DiskSpec.E (n+2) => A z.1 z.2) →
    (∀ z, Spans (drop (u.val z)) (A (D z))) →
    Obstruction x A b → Degree b d → LiftDegree x D A u d
end JointTopology.Bundles.Stages.Connecting
