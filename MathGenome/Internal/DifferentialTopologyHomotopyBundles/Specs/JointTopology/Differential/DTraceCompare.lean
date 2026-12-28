import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.TraceCompare
open HandleData SmoothManifolds Set
universe u

def compareType : Prop :=
  ∀ {d k q : ℕ} {W Y Z : Body.{u} (d+1)}, CompactSpace W.X →
    ∀ (B : Set W.X), B ⊆ boundary W.smooth →
    IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B) →
    ∀ {a : Wall k q → W.X} (S : Attachment W Y a) (T : Attachment W Z a),
    Disjoint B (range a) →
    Disjoint (S.old '' B) S.rounding.zone →
    Disjoint (T.old '' B) T.rounding.zone →
    ∃ e : Y.X → Z.X, IsDiffeomorphism Y.smooth Z.smooth e ∧
      e '' (S.old '' B) = T.old '' B

end JointTopology.TraceCompare
