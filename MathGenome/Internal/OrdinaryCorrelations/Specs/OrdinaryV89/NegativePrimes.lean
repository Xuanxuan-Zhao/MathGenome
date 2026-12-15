import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

namespace OrdinaryV89.NegativePrimesSpec

/-- Theorem 25.3, with no restrictions on the values away from the primes. -/
def negativePrimesStatement : Prop :=
  ∀ b : ArithmeticSequence, (∀ p : ℕ, p.Prime → b p = -1) →
    ∀ A : ℝ, 0 < A → DAtHeight A b

def liouvilleStatement : Prop :=
  ∀ A : ℝ, 0 < A → DAtHeight A liouville

def moebiusStatement : Prop :=
  ∀ A : ℝ, 0 < A → DAtHeight A moebius

end OrdinaryV89.NegativePrimesSpec
