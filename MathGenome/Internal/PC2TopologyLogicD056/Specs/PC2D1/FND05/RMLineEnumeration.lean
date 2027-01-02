import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMVector

namespace PC2D1.FND05.RMLineEnumeration
open PC2D1.FND04 TwoSort RM RMRecords RMVector
open Arithmetic (zero)

/- G is set 7, Y is set 6. Numbers 3 and 4 are v and w.
   The binders in vectorSpace and subspace are local to those formulas. -/
def hypothesis := Formula.conj vectorSpace (.conj (holds 1 3) (sameCode 3 2).neg)
def output := Formula.disj (.conj (holds 0 5) (op 5 5 3 6))
  (.conj (holds 0 5).neg (sameCode 6 2))
def test := boundedEx false 5 (v 8) (boundedEx false 6 (v 8)
  (.conj (.equal (v 8) (pair (v 5) (v 6))) output))
def exactGraph := Formula.all 8 (.iff (holds 7 8) test)
def atPair := graphAt 7 (v 5) (v 6)
def projected := Formula.ex 5 atPair
def multiple := Formula.conj (holds 1 6) (witness 5 (holds 0 5) (op 5 5 3 6))
def rangeLaw := Formula.all 6 (.iff projected multiple)
def correct := Formula.conj (functionOn 7 5 (.equal zero zero))
  (.conj (.all 5 (.all 6 (.iff atPair output)))
    (.conj (.all 5 (.all 6 (.imp atPair (holds 1 6)))) rangeLaw))
def isRange := Formula.all 6 (.iff (holds 6 6) projected)
def properties := Formula.conj subspace (.conj (holds 6 3)
  (.imp independentPair (.conj (holds 6 4).neg nonzeroProper)))

namespace Expected
def enumeration : Prop :=
  Delta0 test ∧ Derives RCA0 (.exSet 7 exactGraph) ∧
  Derives RCA0 (.imp hypothesis (.imp exactGraph correct))
def conditional : Prop :=
  Derives RCA0 (.imp hypothesis (.imp rangeLaw (.imp isRange properties)))
end Expected
end PC2D1.FND05.RMLineEnumeration
