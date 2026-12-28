import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelBoundary

namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb

def stableParityStatement : Prop :=
  ∀ (N j n : ℕ) (p : S (n+3)) (f : C(S (n+3), V ℝ N j))
    (χ : C(Disk (n+2), S (n+3))) (A : Family (n+2) N) (d : ℤ),
    EulerValue f p χ A d → Even d

end JointTopology.Bundles.Stages.Connecting
