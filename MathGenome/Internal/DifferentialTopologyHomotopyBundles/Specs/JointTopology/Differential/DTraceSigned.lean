import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceReduction

namespace JointTopology.TraceCompare.Resolution
open HandleData SmoothManifolds Set Topology
universe u

def signedCorrectionsType : Prop :=
  ∀ {d k q : ℕ} {W Y Z : Body.{u} (d+1)} [CompactSpace W.X] {B : Set W.X},
    B ⊆ boundary W.smooth →
    IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B) →
    ∀ {a : Wall k q → W.X} (S : Attachment W Y a) (U : Attachment W Z a),
    Disjoint B (range a) →
    Disjoint (S.old '' B) S.rounding.zone →
    Disjoint (U.old '' B) U.rounding.zone →
    0 < k → ∀ A : Pieces W a, A.base '' B = B →
    ∀ {δ : ℝ}, 0 < δ → FitsRim S U A δ →
    ∃ β > 0, β < δ ∧ ∀ z ∈ remaining S δ,
      ∃ V ∈ 𝓝 z, Corrects S U A.handle.foot B β V

end JointTopology.TraceCompare.Resolution
