import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PRScheme
import Mathlib.Computability.Ackermann
import Mathlib.Data.Finset.Lattice.Fold

namespace PC2D1.FND05

/-- The row and iteration count are uniform over the inputs of the expression.
For arity zero the supremum is zero, so the initial argument is two. -/
def Spec.ackBound : Prop :=
  ∀ {n : ℕ} (s : FND04.PRScheme n), ∃ j c : ℕ, 2 ≤ j ∧ 1 ≤ c ∧
    ∀ x : Fin n → ℕ, s.eval x ≤ (ack j)^[c] (max 2 (Finset.univ.sup x))

end PC2D1.FND05
