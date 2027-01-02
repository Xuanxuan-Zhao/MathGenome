import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_05

namespace PC2D1.FND05.RMKleeneBrouwer
open PC2D1.FND04 TwoSort RM RMRecords RMTrees

/-- Slots 1–3 and 4–6 contain the two records. The right record
may end precisely at the comparison position. -/
def before : Formula :=
  let smaller := Formula.ex 8 (.ex 9 (.conj (read (v 2) (v 3) (v 7) (v 8))
    (.conj (read (v 5) (v 6) (v 7) (v 9)) (lt (v 8) (v 9)))))
  .ex 7 (.conj (lt (v 7) (v 1))
    (.conj (agrees (v 7) (v 2) (v 3) (v 5) (v 6))
      (.disj (.equal (v 7) (v 4)) (.conj (lt (v 7) (v 4)) smaller))))

/-- Membership test at slot zero, excluding all nonpairs. -/
def comparison (T : Nat) : Formula :=
  let s := recordCode (v 1) (v 2) (v 3)
  let t := recordCode (v 4) (v 5) (v 6)
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6
    (.conj (.equal (v 0) (pair s t)) (.conj (.mem s T) (.conj (.mem t T) before))))))))

def kb (T R : Nat) : Formula :=
  .all 0 (.iff (.mem (v 0) R) (comparison T))

namespace Expected
def beforeType := Formula
def comparisonType := Nat → Formula
def kbType := Nat → Nat → Formula
def linearization : Prop :=
  Derives ACA0 (.exSet 1 (kb 0 1)) ∧
  Derives ACA0 (.imp (tree 0) (.imp (kb 0 1)
    (.conj (linearOrder 0 1)
      (.conj (.iff (.exSet 2 (path 0 2)) (.exSet 2 (descending 0 1 2)))
        (.iff (wellOrder 0 1) (Formula.exSet 2 (path 0 2)).neg)))))
end Expected
end PC2D1.FND05.RMKleeneBrouwer
