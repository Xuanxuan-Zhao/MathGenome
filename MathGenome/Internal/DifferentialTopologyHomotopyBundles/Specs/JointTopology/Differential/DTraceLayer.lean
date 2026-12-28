import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.TraceLayer
open SmoothManifolds HandleData Set
universe u

def absorbType : Prop :=
  ∀ {d : ℕ} {W Y : Body.{u} (d+1)} {L : Closed.{u} d} [CompactSpace W.X]
    (step : Layer W Y L), ∃ e : W.X → Y.X, IsDiffeomorphism W.smooth Y.smooth e ∧
      ∀ x ∈ boundary W.smooth, x ∉ range (Subtype.val ∘ step.foot) → e x = step.old x

end JointTopology.TraceLayer
