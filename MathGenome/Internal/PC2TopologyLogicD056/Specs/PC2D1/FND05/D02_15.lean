import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaDegree
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_14

namespace PC2D1.FND05.D02_15.Expected
open PrefixMachine OmegaDegree BinaryTrees WordWeight
open scoped ENNReal

def omegaRandom : Prop :=
  ∀ U : Machine, Universal U →
    Enumeration.CE (RealOperations.lower (probability U)) ∧
    ∃ a : SequenceTrees.Cantor, Expansion (probability U) a ∧
      Oracle.turingEquiv (asSet a) Oracle.K ∧ Random a

def unrestricted : Prop :=
  (∀ n, ∑ p ∈ (level n).toFinset, wordWeight p = 1) ∧
  (∑' p : BitWord, wordWeight p) = ∞

end PC2D1.FND05.D02_15.Expected
