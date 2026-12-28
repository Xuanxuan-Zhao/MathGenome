import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandCapCompare

namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set
universe u

def disksOfClopenType : Prop :=
  ∀ (W : Body.{u} 2) (n : ℕ), Disks W n →
    ∀ (s : Set W.X), IsClopen s → ∀ {k : ModelKind} (T : Manifold 2 k s),
      (∀ x, matchesAt (charts T) (charts W.smooth) Subtype.val x) →
      boundary T = Subtype.val ⁻¹' boundary W.smooth →
      ∃ m, Disks ⟨s,k,T⟩ m

def capInStagesType : Prop :=
  ∀ (D : Input.{u} 1) (P : Joined D), Caps D →
    ∀ (I : Input.{u} 1) (Z : Space I) {k : ModelKind} (S : Manifold 2 k Z.Y),
      I.M = D.M → PartialCap I Z S →
      ∃ (E : Input.{u} 1) (N : Joined E), E.M = (⟨Z.Y,k,S⟩ : Body 2) ∧
        Caps E ∧ Unchanged (resultBody P) (resultBody N)

end JointTopology.Bands
