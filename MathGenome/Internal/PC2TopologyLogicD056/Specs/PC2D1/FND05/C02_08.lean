import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.C02_08.Spec
open Enumeration

def simpleSet : Prop :=
  (∃ S : Set ℕ, Simple S) ∧
  ∀ S : Set ℕ, Simple S → ¬ DecidableSet S ∧ ¬ ManyOneComplete S

end PC2D1.FND05.C02_08.Spec
