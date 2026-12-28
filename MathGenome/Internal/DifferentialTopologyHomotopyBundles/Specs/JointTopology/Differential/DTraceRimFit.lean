import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceReduction

namespace JointTopology.TraceCompare.Resolution
open HandleData SmoothManifolds Set
universe u

def rimFitType : Prop :=
  ∀ {d k q : ℕ} {W Y Z : Body.{u} (d+1)} [CompactSpace W.X]
    (B : Set W.X), B ⊆ boundary W.smooth →
    IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B) →
    ∀ {a : Wall k q → W.X} (S : Attachment W Y a) (U : Attachment W Z a),
    Disjoint B (range a) →
    Disjoint (S.old '' B) S.rounding.zone →
    Disjoint (U.old '' B) U.rounding.zone →
    0 < k → 0 < q →
    ∃ A : Pieces W a, A.base '' B = B ∧ ∃ δ > 0, FitsRim S U A δ

end JointTopology.TraceCompare.Resolution
