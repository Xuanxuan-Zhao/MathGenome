import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandPants

namespace JointTopology.Bands
open HandleData
universe u

def smoothAnnulusType : Prop :=
  ∀ T : Body.{u} 2, Nonempty ((Sphere 2 × unitInterval) ≃ₜ T.X) → Annuli T 1

end JointTopology.Bands
