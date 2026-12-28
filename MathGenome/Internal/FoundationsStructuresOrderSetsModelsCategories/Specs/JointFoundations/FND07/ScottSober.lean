import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Sobriety
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow

namespace Specs.JointFoundations.FND07

universe u

def scottIrreducibleJoin : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P →
    ∀ F : Set P, @irreducibleClosed P (Topology.scott P Set.univ) F →
      let D := {a : P | ∃ y ∈ F, a ∈ wayBelowSet y}
      Dir D ∧ D ⊆ F ∧ ∃ z ∈ F, IsJoin D z ∧ F = principalLower z

def scottSober : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsContinuousDcpo P →
    @sober P (Topology.scott P Set.univ)

end Specs.JointFoundations.FND07
