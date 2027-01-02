import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixMachine

namespace PC2D1.FND05.UniversalMachine
open BinaryTrees PrefixMachine
open scoped ENat

def Spec : Prop :=
  ∃ U : Machine,
    (∀ (M : Machine) (e : ℕ),
      (∀ p, Register.phi e (code p) = Part.map code (M.val p)) →
      ∀ p, U.val (List.replicate e true ++ [false] ++ p) = M.val p) ∧
    Universal U ∧
    (∀ M : Machine, ∃ c : ℕ, ∀ u, complexity U u ≤ complexity M u + (c : ℕ∞)) ∧
    ∀ u, complexity U u < ⊤

end PC2D1.FND05.UniversalMachine
