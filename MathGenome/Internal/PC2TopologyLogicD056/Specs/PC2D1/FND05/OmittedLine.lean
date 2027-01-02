import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaComputable
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_09
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLineEnumeration

namespace PC2D1.FND05.OmittedLine
open FND04 TwoSort RM RMVector RMSubspace RMLineEnumeration OmegaComputable OmegaIdeal
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard

def principle := close (.imp (.conj rationalField givenSpace) (.exSet 6 multiples))

/-- Number slots 2, 3, 4 give vector zero and the independent pair.
The presentation occupies set slots 0 through 5. -/
def Expected : Prop :=
  Ideal REC ∧ (∀ [Nonempty REC], Models REC RCA0 ∧ ¬ Models REC RMTrees.WKL0 ∧
    ∃ (r : ℕ → ℕ) (s : ℕ → REC) (G : REC),
      rationalField.Realize REC r s ∧ givenSpace.Realize REC r s ∧ r 3 ≠ r 2 ∧
      ¬ (Formula.exSet 6 nonzeroProper).Realize REC r s ∧
      exactGraph.Realize REC r (Function.update s 7 G) ∧
      correct.Realize REC r (Function.update s 7 G) ∧
      (∀ i, ∃! x, pairN i x ∈ G.val) ∧
      (∀ x, (∃ i, pairN i x ∈ G.val) ↔
        ∃ a, a ∈ (s 0).val ∧ pairN (pairN a (r 3)) x ∈ (s 5).val) ∧
      ¬ ∃ Y ∈ REC, ∀ x, x ∈ Y ↔ ∃ i, pairN i x ∈ G.val) ∧
  ¬ Proves RCA0 principle
end PC2D1.FND05.OmittedLine
