import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBands

namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set Classical
universe u

def singleLocalPieceType : Prop :=
  diskModelType.{u} →
  ∀ (W Y : Body.{u} 2) (a : Wall 1 1 → W.X) (A : Attachment W Y a),
    Annuli W 1 → Same (W := W) a →
    ∃ (D : Input.{u} 1) (e : Y.X ≃ₜ D.M.X),
      IsDiffeomorphism Y.smooth D.M.smooth e ∧
      range D.F.map = boundary D.M.smooth \ e '' (A.old '' {x | x ∈ boundary W.smooth ∧
        ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧ x ∈ s ∧ (s ∩ range a).Nonempty}) ∧
      Disks D.N (if Untwisted (W := W) a then 2 else 1) ∧ range D.G.map = boundary D.N.smooth ∧
      ∃ (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y),
        IsSmoothEmbedding D.M.smooth S Z.i ∧ IsSmoothEmbedding D.N.smooth S Z.j ∧
        openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Z.seam ∧
        boundary S = Z.i '' (boundary D.M.smooth \ range D.F.map) ∧
        if Untwisted (W := W) a then Disks ⟨Z.Y,k,S⟩ 1
        else ∃ (I : Input.{u} 1) (N : Joined I), Full I ∧
          I.M = (⟨Z.Y,k,S⟩ : Body 2) ∧ Disks I.N 1 ∧ RP (resultBody N)

end JointTopology.Bands
