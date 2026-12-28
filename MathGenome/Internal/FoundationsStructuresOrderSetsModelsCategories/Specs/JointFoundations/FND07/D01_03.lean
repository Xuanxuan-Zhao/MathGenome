import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.IdealCompletion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C06_02

namespace Specs.JointFoundations.FND07

universe u v
open Order.Ideal

def idealExtensionType : Prop :=
  ∀ {P : Type u} {E : Type v} [PartialOrder P] [PartialOrder E],
    IsDcpo E → ∀ f : P → E, Monotone f →
    ∃ h : OrderIdeal P → E,
      @Continuous _ _ (Topology.scott (OrderIdeal P) Set.univ) (Topology.scott E Set.univ) h ∧
      (∀ p, h (principal p) = f p) ∧
      (∀ I : OrderIdeal P, IsJoin (f '' (I : Set P)) (h I)) ∧
      ∀ g : OrderIdeal P → E,
        @Continuous _ _ (Topology.scott (OrderIdeal P) Set.univ) (Topology.scott E Set.univ) g →
        (∀ p, g (principal p) = f p) → g = h

end Specs.JointFoundations.FND07
