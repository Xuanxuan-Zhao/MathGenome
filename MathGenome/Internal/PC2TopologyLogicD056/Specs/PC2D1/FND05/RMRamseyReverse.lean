import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_01

namespace PC2D1.FND05.RamseyReverse
open PC2D1.FND04 TwoSort RM RMRecords
open Arithmetic (zero succ)

/-- The tail following the point in slot i has code in i+1.
Set 2 is the homogeneous set when restricted. -/
def tail (restricted : Bool) : Nat → Nat → Formula
  | 0, i => .equal (v (i+1)) zero
  | n+1, i => .ex (i+2) (.ex (i+3)
      (.conj (.equal (v (i+1)) (pair (v (i+2)) (v (i+3))))
        (.conj (lt (v i) (v (i+2)))
          (.conj (if restricted then .mem (v (i+2)) 2 else .equal zero zero)
            (tail restricted n (i+2))))))

def tuple := pair (v 1) (pair (v 2) (pair (v 3) (v 4)))
def onTuples (n : Nat) (restricted : Bool) (p : Formula) : Formula :=
  .all 1 (.all 2 (.all 3 (.all 4
    (.imp (lt (v 1) (v 2)) (.imp (lt (v 2) (v 3))
      (.imp (if restricted then .conj (.mem (v 1) 2)
        (.conj (.mem (v 2) 2) (.mem (v 3) 2)) else .equal zero zero)
        (.imp (tail restricted n 3) p)))))))

def num : Nat → Tm
  | 0 => zero
  | n+1 => succ (num n)

def coloring (n k : Nat) := onTuples n false
  (.ex 5 (.conj (lt (v 5) (num (k+2))) (.conj (graphAt 1 tuple (v 5))
    (.all 6 (.imp (graphAt 1 tuple (v 6)) (.equal (v 6) (v 5)))))))

def solution (n : Nat) := Formula.conj
  (.all 0 (.ex 1 (.conj (lt (v 0) (v 1)) (.mem (v 1) 2))))
  (.ex 5 (onTuples n true (graphAt 1 tuple (v 5))))

/-- Arity n+3 and k+2 colors. -/
def ramsey (n k : Nat) := Formula.allSet 1 (.imp (coloring n k) (.exSet 2 (solution n)))

def injection := Formula.conj (functionOn 0 0 (.equal zero zero))
  (.all 1 (.all 2 (.all 0 (.imp (graphAt 0 (v 1) (v 0))
    (.imp (graphAt 0 (v 2) (v 0)) (.equal (v 1) (v 2)))))))
def hit := Formula.ex 1 (graphAt 0 (v 1) (v 0))
def rangeBody := Formula.all 0 (.iff (.mem (v 0) 3) hit)
def ranges := Formula.allSet 0 (.imp injection (.exSet 3 rangeBody))

def Expected.reverse : Prop := ∀ n k : Nat, Derives RCA0 (.imp (ramsey n k) ranges)
end PC2D1.FND05.RamseyReverse
