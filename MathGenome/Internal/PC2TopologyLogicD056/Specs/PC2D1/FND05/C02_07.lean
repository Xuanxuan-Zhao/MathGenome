import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.C02_07.Spec
open Enumeration

def creativeIffComplete : Prop :=
  ∀ A : Set ℕ, CE A → (Creative A ↔ ManyOneComplete A)

end PC2D1.FND05.C02_07.Spec
