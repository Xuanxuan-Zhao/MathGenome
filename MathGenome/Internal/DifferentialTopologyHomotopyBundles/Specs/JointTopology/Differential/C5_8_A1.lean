import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse

namespace JointTopology.Contracts
open SmoothManifolds ModelData HandleData MorseData Set
universe u

/-- TOP02-5.8-A1. The dimension of the cobordism is d+1.
The real-valued representative has image in the unit interval. -/
def relativeMorseWithoutMinimaType : Prop :=
  ∀ {d : ℕ} {A B : Closed.{u} d} (C : Cobordism A B), 1 ≤ d →
    (∀ x : C.W.X, ∃ a : A.X, C.incoming.map a ∈ connectedComponent x) →
    ∃ f : C.W.X → ℝ, IsMorse C.W.smooth f ∧
      (∀ x, ¬ HasIndex C.W.smooth f x 0) ∧
      MapsTo f univ (Icc 0 1) ∧ MapsTo f (boundary C.W.smooth)ᶜ (Ioo 0 1) ∧
      level f 0 = range C.incoming.map ∧ level f 1 = range C.outgoing.map ∧
      IsRegularLevel C.W.smooth f 0 ∧ IsRegularLevel C.W.smooth f 1

end JointTopology.Contracts
