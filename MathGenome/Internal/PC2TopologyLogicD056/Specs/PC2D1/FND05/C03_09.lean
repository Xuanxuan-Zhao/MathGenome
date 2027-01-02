import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DegreeOrder

namespace PC2D1.FND05.C03_09.Expected
open Oracle

/-- The order is specified on all representatives. Its canonical instance
is constructed in the upstream DegreeOrder implementation. -/
def exactPairsAndFailureOfMeets : Prop :=
  ∀ [_o : PartialOrder SetDegree], (∀ A B, degree A ≤ degree B ↔ turingLE A B) →
    (∀ a : ℕ → SetDegree, Monotone a →
      ∃ b c : SetDegree, ∀ d, d ≤ b ∧ d ≤ c ↔ ∃ n, d ≤ a n) ∧
    (∃ b c : SetDegree, ¬ ∃ m, m ≤ b ∧ m ≤ c ∧
      ∀ d, d ≤ b → d ≤ c → d ≤ m)

end PC2D1.FND05.C03_09.Expected
