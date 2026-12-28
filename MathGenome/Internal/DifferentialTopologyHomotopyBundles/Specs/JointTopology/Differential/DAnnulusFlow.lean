import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusArc

namespace JointTopology.Bands.Annulus.Planar
open HandleData
universe u

def spanningFlowType : Prop :=
  ∀ (T : Body.{u} 2) (f : (Sphere 2 × unitInterval) ≃ₜ T.X)
    (a : unitInterval → Sphere 2 × unitInterval),
    Collared (T := T) f → Spanning (T := T) f a →
    ∃ F : Action, Boxes F ∧ Deck F ∧ Ends F ∧ Bridge F ∧ Tube (T := T) f F

end JointTopology.Bands.Annulus.Planar
