import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSpin
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCGroup

noncomputable section
namespace JointTopology.Bundles.C4_8
open Geo0702 Geo0702.CliffordSpec Geo0702.SpinCoverSpec Geo0702.SpinCSpec

/-- TOP06-4.8, using the Clifford spin group and its diagonal sign quotient.
The joint covering is expressed in standard frame coordinates. -/
def spinDoubleCoversType : Prop :=
  BSpin.spinType ∧ DiagonalPair ∧ RepresentativeFormulas ∧ CircleKernel ∧
  JointKernel ∧ ProductBranches ∧ SmoothJointCover ∧
  ∀ (n : ℕ) (hn : 2 ≤ n),
    PathConnectedSpace (SpinC n) ∧
    (∀ d : SpinGroup n, spinVal d = -1 →
      classOf n (d, 1) = circle n (-1) ∧ circle n (-1) ≠ 1) ∧
    ∀ e : SpinActionSpec.SO n ≃* MatrixGroup.SO n, IsFrameEquiv e →
      IsCoveringMap (matrixJoint hn e) ∧ Function.Surjective (matrixJoint hn e) ∧
      ∀ c, matrixJoint hn e c = 1 ↔ c = 1 ∨ c = circle n (-1)

end JointTopology.Bundles.C4_8
