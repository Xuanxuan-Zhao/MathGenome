import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMVector
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMSubspace
open PC2D1.FND04 TwoSort RM RMRecords RMVector RMTrees

def givenSpace := Formula.conj infiniteField (.conj vectorSpace independentPair)

def separates := Formula.conj nonzeroProper (.conj (holds 6 3) (holds 6 4).neg)

def multiples := Formula.all 8 (.iff (holds 6 8) (witness 5 (holds 0 5) (op 5 5 3 8)))

def singletonBasis := Formula.ex 6 (.conj finiteBasis
  (.ex 9 (.conj (.equal (v 9) one) (.conj (lengthIs 6 9)
    (.ex 10 (.conj (.equal (v 10) Arithmetic.zero) (entry 6 10 3)))))))

namespace Expected
def binary : Prop := Derives WKL0 (.imp givenSpace (.exSet 6 separates))
def line : Prop := Derives ACA0 (.imp givenSpace
  (.exSet 6 (.conj separates (.conj multiples singletonBasis))))
end Expected
end PC2D1.FND05.RMSubspace
