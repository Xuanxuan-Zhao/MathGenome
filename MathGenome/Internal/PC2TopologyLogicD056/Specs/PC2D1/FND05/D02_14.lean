import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixMachine
import Mathlib.Data.ENat.Monoid

namespace PC2D1.FND05.D02_14.Expected
open PrefixMachine SequenceTrees
open scoped ENat

def levinSchnorr : Prop :=
  ∀ U : Machine, Universal U → ∀ x : Cantor, Random x ↔
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ complexity U (initial x n) + (c : ℕ∞)

end PC2D1.FND05.D02_14.Expected
