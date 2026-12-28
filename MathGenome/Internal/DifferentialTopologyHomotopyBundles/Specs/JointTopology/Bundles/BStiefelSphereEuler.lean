import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelBoundary

noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open JointTopology.Homotopy C1_8.Spec C1_2.Spec HRel.Spec HMarkedDisk.Spec
open P202Specs.Topology P202.Cellular EulerOb
open scoped unitInterval
def sphereEulerType : Prop :=
  ∀ (N j n : ℕ), N = j + (n+2) → ∀ (x : V ℝ N (j+1)) (p : S (n+3))
    (f : PointedMap _ _ p (drop x)) (χ : C(Disk (n+2), S (n+3))),
    Topology.IsQuotientMap χ → (∀ y, χ y = p ↔ y ∈ HMarkedDisk.Spec.rim (n+1)) →
    (∀ y z, χ y = χ z → y = z ∨ χ y = p) →
    ∃ (A : Family (n+2) N) (b : C(S (n+2), S (n+2))) (d : ℤ),
      DiskFrame f.map χ A ∧ Obstruction x A b ∧ Degree b d ∧ EulerValue f.map p χ A d
end JointTopology.Bundles.Stages.Connecting
