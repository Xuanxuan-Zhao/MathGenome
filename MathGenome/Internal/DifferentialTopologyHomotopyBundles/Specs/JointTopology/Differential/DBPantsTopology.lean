import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandPants

noncomputable section
namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set Topology
open Bundles.Projective hiding Sphere
universe u

def pantsTopologyType : Prop :=
  ∀ (W Y : Body.{u} 2) (a : Wall 1 1 → W.X) (A : Attachment W Y a),
    Annuli W 2 → (¬ ∃ s, IsPreconnected s ∧ range a ⊆ s) →
    ∃ (D : Input.{u} 1) (e : Y.X ≃ₜ D.M.X),
      IsDiffeomorphism Y.smooth D.M.smooth e ∧
      range D.F.map = boundary D.M.smooth \ e '' (A.old '' {x | x ∈ boundary W.smooth ∧
        ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧ x ∈ s ∧ (s ∩ range a).Nonempty}) ∧
      Disks D.N 1 ∧ range D.G.map = boundary D.N.smooth ∧
      ∃ (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y),
        IsSmoothEmbedding D.M.smooth S Z.i ∧ IsSmoothEmbedding D.N.smooth S Z.j ∧
        openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Z.seam ∧
        boundary S = Z.i '' (boundary D.M.smooth \ range D.F.map) ∧
        Nonempty ((HandleData.Sphere 2 × unitInterval) ≃ₜ Z.Y)

end JointTopology.Bands
