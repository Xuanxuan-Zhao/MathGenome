import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.AdditionReader
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MultiplicationReader

namespace PC2D1.FND05.C04_11.Spec
open FND04 Arithmetic NonstandardSeparator

/-- Domain elements are names. Nonstandardness means some element is
outside the range of the interpreted numerals. -/
def obstructions : Prop :=
  ∀ [s : (lang []).Structure ℕ], Hilbert.Models PA ℕ →
    (∃ b : ℕ, ∀ n, b ≠ num n) →
    (¬ Computable₂ AdditionReader.plus) ∧ (¬ Computable₂ MultiplicationReader.times)

end PC2D1.FND05.C04_11.Spec
