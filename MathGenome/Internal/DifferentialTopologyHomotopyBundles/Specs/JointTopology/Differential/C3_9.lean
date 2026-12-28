import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.Contracts.HandleDecomposition
open HandleData
universe u

def finiteRelativeType : Prop :=
  ∀ {n : ℕ} {A B : Closed.{u} n} {C : Cobordism A B} (J : Collared C),
    ∃ ks, relativePresentation J ks

def finiteClosedType : Prop :=
  ∀ {n : ℕ} (W : Closed.{u} n), ∃ ks, closedPresentation W ks

end JointTopology.Contracts.HandleDecomposition
