import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCapCompare

namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set Classical
universe u

def localizeBandType : Prop :=
  ∀ (W Y : Body.{u} 2) (a : Wall 1 1 → W.X), Attachment W Y a →
    (∀ x ∈ boundary W.smooth, ∃ s, IsPreconnected s ∧ s ⊆ boundary W.smooth ∧
      x ∈ s ∧ (s ∩ range a).Nonempty) →
    ∀ (C : Input.{u} 1) (_ : Joined C), C.M = W → Full C →
    Disks C.N (if Same (W := W) a then 1 else 2) →
    ∀ (E : Input.{u} 1) (Q : Joined E), E.M = Y → Caps E →
    ∃ (W₀ Y₀ : Body.{u} 2) (b : Wall 1 1 → W₀.X) (B : Attachment W₀ Y₀ b),
      Annuli W₀ (if Same (W := W) a then 1 else 2) ∧
      (Same (W := W₀) b ↔ Same (W := W) a) ∧
      (Untwisted (W := W₀) b ↔ Untwisted (W := W) a) ∧
      (¬ Same (W := W) a → ¬ ∃ s, IsPreconnected s ∧ range b ⊆ s) ∧
      ∀ (D : Input.{u} 1) (e : Y₀.X ≃ₜ D.M.X),
        IsDiffeomorphism Y₀.smooth D.M.smooth e →
        range D.F.map = boundary D.M.smooth \ e '' (B.old '' {x | x ∈ boundary W₀.smooth ∧
          ¬ ∃ s, IsPreconnected s ∧ s ⊆ boundary W₀.smooth ∧ x ∈ s ∧ (s ∩ range b).Nonempty}) →
        ∀ (Z : Space D) (k : ModelKind) (S : Manifold 2 k Z.Y), PartialCap D Z S →
        ∃ (J : Input.{u} 1) (M : Joined J), Full J ∧ J.M = W ∧ J.N = ⟨Z.Y,k,S⟩ ∧
          Unchanged (resultBody Q) (resultBody M)

end JointTopology.Bands
