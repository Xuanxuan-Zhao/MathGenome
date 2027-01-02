import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum

namespace IndexGeometry.TOP08.OddTrackLiftSpec
open Geometry IntersectionSpec P202Specs.Topology JointTopology.Homotopy.HCover.Spec

def liftTrack : Prop :=
  ∀ (P : Space) (_ : FramedSumSpec.Sphere P) (Z N M : Space)
    (e : Z ≃ₜ unitInterval × P) (b : M) (π : C(N,M)) (F : C(Z,N))
    (H : C(unitInterval × P, Total b)),
    (∀ z, π (F z) = down (H (e z))) →
    ∃ (c : N) (U : C(Z,Total c)) (φ : Pi1 N c →* Pi1 M b),
      (∀ z, down (U z) = F z) ∧
      ∀ z w g, prepend g (U w) = U z → prepend (φ g) (H (e w)) = H (e z)

end IndexGeometry.TOP08.OddTrackLiftSpec
