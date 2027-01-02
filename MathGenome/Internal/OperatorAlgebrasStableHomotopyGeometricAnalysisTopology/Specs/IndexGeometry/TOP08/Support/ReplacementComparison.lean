import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

namespace Specs.IndexGeometry.TOP08.ReplacementComparison
open JointTopology JointTopology.HandleData JointTopology.SurgeryData

def compare : Prop :=
  ∀ {d k r : ℕ} {L B N : HandleData.Closed.{0} d}, 5 ≤ d → 2 ≤ k → 1 ≤ r →
    ∀ (a : Framing L (k+1) (r+1)) (T : Replacement a B) (S : Replacement a N)
      (V : Set L.X), IsClosed V → Disjoint (Set.range a.a) V →
      ∃ e : B.X ≃ₜ N.X, IsDiffeomorphism B.smooth N.smooth e ∧
        ∀ y : SurgeryData.complement a, y.val ∈ V → e (T.keep y) = S.keep y

end Specs.IndexGeometry.TOP08.ReplacementComparison
