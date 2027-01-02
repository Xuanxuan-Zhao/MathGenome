import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMArithmetic

/-! FND05 D03. Object formulas for presentations. Set slots 0,1 are
K,V and 2,3,4,5 are +K, *K, +V, scalar action. Set 6 is W.
Number slots 0,1,2 are zero, unit and vector zero. Slots 3,4,5 are
arguments, 6 a list, 7 coefficients and 8 a combination result.
All these slots can be bound by the surrounding object statement. -/
namespace PC2D1.FND05.RMVector
open PC2D1.FND04 TwoSort RM RMRecords D03 RMArithmetic
open Arithmetic (zero succ)

def holds (s i : Nat) := Formula.mem (v i) s
def op (g i j k : Nat) := graphAt g (pair (v i) (v j)) (v k)
def sameCode (i j : Nat) := Formula.equal (v i) (v j)
def within (s i : Nat) (a : Formula) := Formula.all i (.imp (holds s i) a)
def bothIn (s t : Nat) (a : Formula) := within s 3 (within t 4 a)
def tripleIn (s t u : Nat) (a : Formula) := bothIn s t (within u 5 a)
def witness (i : Nat) (a b : Formula) := Formula.ex i (.conj a b)

/-- Ignore graph entries off the stated input domain. Uniqueness on
the domain compares with every possible number output. -/
def binaryGraph (g s t u : Nat) := bothIn s t
  (witness 5 (op g 3 4 5) (.conj (holds u 5)
    (.all 6 (.imp (op g 3 4 6) (sameCode 5 6)))))

def commutative (s g : Nat) := bothIn s s
  (.all 5 (.imp (op g 3 4 5) (op g 4 3 5)))

/-- (x g y) h z = x h (y h z), for products or a left action. -/
def associative (s t g h : Nat) := tripleIn s s t
  (witness 6 (op g 3 4 6) (witness 7 (op h 4 5 7)
    (witness 8 (op h 6 5 8) (op h 3 7 8))))

def additiveGroup (s g e : Nat) : Formula :=
  .conj (binaryGraph g s s s) (.conj (holds s e)
    (.conj (commutative s g) (.conj (associative s s g g)
      (within s 3 (.conj (op g 3 e 3) (witness 4 (holds s 4) (op g 3 4 e)))))))

def distributes (t p a : Nat) := tripleIn 0 t t
  (witness 6 (op a 4 5 6) (witness 7 (op p 3 4 7)
    (witness 8 (op p 3 5 8) (witness 9 (op p 3 6 9) (op a 7 8 9)))))

def fieldPresentation : Formula :=
  .conj (additiveGroup 0 2 0) (.conj (binaryGraph 3 0 0 0)
    (.conj (holds 0 1) (.conj (sameCode 0 1).neg
    (.conj (commutative 0 3) (.conj (associative 0 0 3 3)
    (.conj (distributes 0 3 2)
      (within 0 3 (.conj (op 3 3 1 3) (.imp (sameCode 3 0).neg
        (witness 4 (holds 0 4) (op 3 3 4 1)))))))))))

def infiniteField : Formula :=
  .conj fieldPresentation (.all 3 (witness 4 (holds 0 4) (lt (v 3) (v 4))))

def vectorSpace : Formula :=
  .conj fieldPresentation (.conj (additiveGroup 1 4 2)
    (.conj (binaryGraph 5 0 1 1) (.conj (within 1 3 (op 5 1 3 3))
    (.conj (associative 0 1 3 5) (.conj (distributes 1 5 4)
      (tripleIn 0 0 1 (witness 6 (op 2 3 4 6) (witness 7 (op 5 3 5 7)
        (witness 8 (op 5 4 5 8) (witness 9 (op 5 6 5 9) (op 4 7 8 9)))))))))))

def closedUnder (g s : Nat) := bothIn s 6 (.all 5 (.imp (op g 3 4 5) (holds 6 5)))
/-- Relative to vectorSpace. -/
def subspace : Formula :=
  .conj (within 6 3 (holds 1 3)) (.conj (holds 6 2)
    (.conj (closedUnder 4 6) (closedUnder 5 0)))

def nonzeroProper : Formula :=
  .conj subspace (.conj (witness 3 (holds 6 3) (sameCode 3 2).neg)
    (witness 4 (holds 1 4) (holds 6 4).neg))

def independentPair : Formula :=
  .conj (holds 1 3) (.conj (holds 1 4)
    (within 0 5 (within 0 6 (.all 7 (.all 8
      (.imp (op 5 5 3 7) (.imp (op 5 6 4 8) (.imp (op 4 7 8 2)
        (.conj (sameCode 5 0) (sameCode 6 0))))))))))

/- Strings are D03 shifted pairs, including the empty string.
Arguments to the next two macros use slots below 16. -/
def lengthIs (l n : Nat) := Formula.ex 17 (.ex 18 (pack false n 17 18 l))
def entry (l i x : Nat) := Formula.ex 16 (.ex 17 (.ex 18
  (.conj (pack false 16 17 18 l) (.conj (lt (v i) (v 16)) (read (v 17) (v 18) (v i) (v x))))))

/-- List and length use slots below 10. -/
def listIn (s l n : Nat) := Formula.conj (lengthIs l n)
  (boundedAll true 10 (v n) (witness 11 (entry l 10 11) (holds s 11)))

/-- Partial sums in beta record (12,13), starting with vector zero. -/
def sumStep : Formula :=
  witness 3 (entry 6 10 3) (witness 4 (entry 7 10 4)
    (witness 5 (op 5 4 3 5) (witness 14 (read (v 12) (v 13) (v 10) (v 14))
      (witness 15 (op 4 14 5 15) (read (v 12) (v 13) (succ (v 10)) (v 15))))))

def combination : Formula :=
  witness 9 (listIn 1 6 9) (.conj (listIn 0 7 9) (.conj (holds 1 8)
    (.ex 12 (.ex 13 (.conj (read (v 12) (v 13) zero (v 2))
      (.conj (boundedAll true 10 (v 9) sumStep) (read (v 12) (v 13) (v 9) (v 8))))))))

def independent : Formula :=
  .conj (.ex 9 (listIn 1 6 9)) (.all 7 (.all 8
    (.imp combination (.imp (sameCode 8 2)
      (.all 10 (.all 11 (.imp (entry 7 10 11) (sameCode 11 0))))))))

def inSpan := Formula.ex 7 combination
def spans : Formula := .conj (.ex 9 (listIn 6 6 9)) (within 6 8 inSpan)
def finiteBasis := Formula.conj subspace (.conj independent spans)
def hasFiniteBasis := Formula.ex 6 finiteBasis

/- Canonical rational names use the least triangular code from
RMArithmetic. Arguments of rationalOp are slots below 20. -/
def rationalOp (product : Bool) (i j k : Nat) :=
  unpack i 50 (unpack j 60 (names true k
    ((if product then times else plus) (raw true 50) (raw true 60))))

def rationalField : Formula :=
  .conj fieldPresentation (.conj (names true 0 Z) (.conj (names true 1 U)
    (.conj (.all 3 (.iff (holds 0 3) (domain true 3)))
      (bothIn 0 0 (.all 5 (.conj (.iff (op 2 3 4 5) (rationalOp false 3 4 5))
        (.iff (op 3 3 4 5) (rationalOp true 3 4 5))))))))

/-- Row argument below 9. The empty string represents zero. A nonempty
string ends in a nonzero rational, with no restriction on internal zeros. -/
def row (l : Nat) := witness 9 (lengthIs l 9)
  (boundedAll true 10 (v 9) (witness 11 (entry l 10 11)
    (.conj (domain true 11) (.imp (.equal (succ (v 10)) (v 9)) (names true 11 Z).neg))))

/-- Row, index and result slots below 16. -/
def coordinate (l i x : Nat) := Formula.disj (entry l i x)
  (witness 16 (lengthIs l 16) (.conj (le (v 16) (v i)) (names true x Z)))

/-- Both arguments use slots below 9. -/
def supportBelow (l h : Nat) :=
  Formula.conj (row l) (witness 9 (lengthIs l 9) (le (v 9) (v h)))

/-- Generator e_3 (index in slot 3), row in slot 5. -/
def generator : Formula :=
  .conj (row 5) (.all 12 (witness 13 (coordinate 5 12 13)
    (.conj (.imp (sameCode 12 3) (names true 13 U))
      (.imp (sameCode 12 3).neg (names true 13 Z)))))

/-- Inputs 3,4 and output 5. With product=true input 3 is a scalar. -/
def rowOperation (product : Bool) : Formula :=
  .conj (if product then domain true 3 else row 3) (.conj (row 4) (.conj (row 5)
    (.all 12 (witness 13 (if product then sameCode 3 13 else coordinate 3 12 13)
      (witness 14 (coordinate 4 12 14) (witness 15 (coordinate 5 12 15)
        (rationalOp product 13 14 15)))))))

def rowSum := rowOperation false
def rowScale := rowOperation true

def freeRationalSpace : Formula :=
  .conj rationalField (.conj vectorSpace (.conj (lengthIsZero)
    (.conj (.all 3 (.iff (holds 1 3) (row 3)))
      (.conj (bothIn 1 1 (.all 5 (.iff (op 4 3 4 5) rowSum)))
        (bothIn 0 1 (.all 5 (.iff (op 5 3 4 5) rowScale)))))))
  where lengthIsZero := witness 9 (lengthIs 2 9) (.equal (v 9) zero)

/-- Set g enumerates all rows. Surjectivity allows repeated values. -/
def enumeratesRows (g : Nat) : Formula :=
  .conj (functionOn g 3 (.equal zero zero))
    (.conj (.all 3 (.all 4 (.imp (graphAt g (v 3) (v 4)) (row 4))))
      (.all 4 (.imp (row 4) (.ex 3 (graphAt g (v 3) (v 4))))))

namespace Expected
def holdsType := Nat → Nat → Formula
def opType := Nat → Nat → Nat → Nat → Formula
def sameCodeType := Nat → Nat → Formula
def withinType := Nat → Nat → Formula → Formula
def bothInType := Nat → Nat → Formula → Formula
def tripleInType := Nat → Nat → Nat → Formula → Formula
def witnessType := Nat → Formula → Formula → Formula
def binaryGraphType := Nat → Nat → Nat → Nat → Formula
def commutativeType := Nat → Nat → Formula
def associativeType := Nat → Nat → Nat → Nat → Formula
def additiveGroupType := Nat → Nat → Nat → Formula
def distributesType := Nat → Nat → Nat → Formula
def fieldPresentationType := Formula
def infiniteFieldType := Formula
def vectorSpaceType := Formula
def closedUnderType := Nat → Nat → Formula
def subspaceType := Formula
def nonzeroProperType := Formula
def independentPairType := Formula
def lengthIsType := Nat → Nat → Formula
def entryType := Nat → Nat → Nat → Formula
/-- List and length use slots below 10. -/
def listInType := Nat → Nat → Nat → Formula
def sumStepType := Formula
def combinationType := Formula
def independentType := Formula
def inSpanType := Formula
def spansType := Formula
def finiteBasisType := Formula
def hasFiniteBasisType := Formula
def rationalOpType := Bool → Nat → Nat → Nat → Formula
def rationalFieldType := Formula
def rowType := Nat → Formula
def coordinateType := Nat → Nat → Nat → Formula
/-- Both arguments use slots below 9. -/
def supportBelowType := Nat → Nat → Formula
def generatorType := Formula
def rowOperationType := Bool → Formula
def rowSumType := Formula
def rowScaleType := Formula
def freeRationalSpaceType := Formula
def enumeratesRowsType := Nat → Formula
end Expected
end PC2D1.FND05.RMVector
