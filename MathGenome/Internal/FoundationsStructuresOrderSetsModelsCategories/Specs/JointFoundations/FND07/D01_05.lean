import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottSober
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C06_03
import Mathlib.Topology.Separation.Hausdorff

namespace Specs.JointFoundations.FND07

universe u

def scottLocalCompactSober : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P →
    letI := Topology.scott P Set.univ
    (∀ U : Set P, IsOpen U → ∀ x ∈ U, ∃ V K : Set P,
      IsOpen V ∧ IsCompact K ∧ x ∈ V ∧ V ⊆ K ∧ K ⊆ U) ∧ sober P

def lawsonHausdorff : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P → @T2Space P (Topology.lawson P)

def lawsonCompactHausdorff : Prop :=
  BPI.{u} → ∀ (L : Type u) [CompleteLattice L], IsContinuousDcpo L →
    @CompactSpace L (Topology.lawson L) ∧ @T2Space L (Topology.lawson L)

end Specs.JointFoundations.FND07
