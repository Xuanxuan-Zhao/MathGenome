import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedFromE

namespace OrdinaryV89.BalancedCycleSpec

/-- The equivalences in the single-function tests of Corollary 1.4, with the
positive even-order formulation for functions real on positive integers. -/
def balancedCycleStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (E b ↔ BalancedCorrelations b) ∧
    (BalancedCorrelations b ↔ B b) ∧
    (B b ↔ U b) ∧
    (U b ↔ C b) ∧
    ((∀ n : ℕ, 0 < n → (b n).im = 0) → (E b ↔ EvenOrderCorrelations b))

end OrdinaryV89.BalancedCycleSpec
