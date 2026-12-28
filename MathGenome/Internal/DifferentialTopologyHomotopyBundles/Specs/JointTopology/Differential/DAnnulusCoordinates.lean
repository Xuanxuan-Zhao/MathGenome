import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusPassage

namespace JointTopology.Bands.Annulus.Planar
open HandleData
universe u

def coordinatesType : Prop :=
  ∀ (T : Body.{u} 2) (f : (Sphere 2 × unitInterval) ≃ₜ T.X) (F : Action),
    Collared f → Deck F → Ends F → Passes F → Tube f F →
      ∃ g : (Sphere 2 × unitInterval) ≃ₜ T.X,
        ∀ p, matchesAt (pair (ambient Subtype.val) (ambient Subtype.val)) (charts T.smooth) g p

end JointTopology.Bands.Annulus.Planar
