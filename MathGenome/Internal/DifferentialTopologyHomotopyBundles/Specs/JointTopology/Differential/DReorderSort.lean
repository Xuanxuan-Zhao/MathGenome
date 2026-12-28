import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorder

namespace JointTopology.Reorder
open HandleData
universe u

def sortLowType : Prop :=
  moveType.{u} → shrinkType.{u} → pullType.{u} →
  ∀ {d : ℕ} {A B : Closed.{u} d} {C : Cobordism A B} (D : Collared C)
    (ks : List ℕ), 1 ≤ d → relativePresentation D ks →
    relativePresentation D
      (List.replicate (ks.count 0) 0 ++ List.replicate (ks.count 1) 1 ++ ks.filter (2 ≤ ·))

end JointTopology.Reorder
