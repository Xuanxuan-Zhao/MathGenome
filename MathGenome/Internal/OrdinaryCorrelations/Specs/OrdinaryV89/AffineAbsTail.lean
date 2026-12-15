import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import Mathlib.Topology.Algebra.InfiniteSum.Order

open scoped BigOperators

namespace OrdinaryV89

/-- The absolute divisor tail (F_D) from the convolution argument, on positive inputs. -/
noncomputable def absoluteDivisorTail (w : ArithmeticSequence) (D u : ℕ) : ℝ :=
  ∑ d ∈ u.divisors.filter (fun d => D < d), ‖w d‖

namespace AffineAbsTailSpec

def absoluteDivisorTailType := ArithmeticSequence → ℕ → ℕ → ℝ

/-- The summand at (d=0) in the summability hypothesis is zero by real division. -/
def sumAbsoluteDivisorTailStatement : Prop :=
  ∀ (w : ArithmeticSequence), Summable (fun d : ℕ => ‖w d‖ / (d : ℝ)) →
    ∀ (D : ℕ), 1 ≤ D → ∀ (y : ℝ), 0 ≤ y →
      (∑ u ∈ prefixIndices y, absoluteDivisorTail w D u) =
        (∑' d : ℕ, if D < d then ‖w d‖ * (Nat.floor (y / (d : ℝ)) : ℝ) else 0) ∧
      (∑' d : ℕ, if D < d then ‖w d‖ * (Nat.floor (y / (d : ℝ)) : ℝ) else 0) ≤
        y * (∑' d : ℕ, if D < d then ‖w d‖ / (d : ℝ) else 0)

end AffineAbsTailSpec
end OrdinaryV89
