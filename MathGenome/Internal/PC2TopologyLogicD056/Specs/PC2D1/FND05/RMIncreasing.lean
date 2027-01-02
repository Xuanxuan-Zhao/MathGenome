import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMReals
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_05

namespace PC2D1.FND05.RMIncreasing
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs D03 RMArithmetic RMReals

/-- Membership in the strict lower cut, with rational code in slot 5. -/
def cut (x : Nat) := unpack 5 10 (.ex 6 (.ex 7 (.conj (graphAt x (v 6) (v 7))
  (unpack 7 20 (ltF (raw true 10) (raw true 20))))))

def increasing (x : Nat) := Formula.conj (function false (graphAt x (v 0) (v 3)))
  (.all 4 (.all 5 (.all 6 (.all 7 (.imp (le (v 4) (v 6))
    (.imp (graphAt x (v 4) (v 5)) (.imp (graphAt x (v 6) (v 7))
      (compareF true true 7 5).neg)))))))

/-- The supplied rational upper bound has digits in slots 30–32. -/
def bounded (x : Nat) := Formula.all 6 (.all 7 (.imp (graphAt x (v 6) (v 7))
  (unpack 7 20 (ltF (raw true 30) (raw true 20))).neg))

def eventuallySide (x : Nat) (left : Bool) := Formula.ex 4 (.all 6 (.all 7
  (.imp (le (v 4) (v 6)) (.imp (graphAt x (v 6) (v 7))
    (unpack 7 20 (if left then ltF (raw true 20) (raw true 30)
      else ltF (raw true 30) (raw true 20)))))))

/-- Eventually in each open rational half-line containing the named real. -/
def converges (x y : Nat) := Formula.all 30 (.all 31 (.all 32
  (.conj (.imp (gap true y) (eventuallySide x true))
    (.imp (gap false y) (eventuallySide x false)))))

def principle := close (.imp (increasing 0) (.imp (bounded 0)
  (.exSet 1 (.conj (fast 1) (converges 0 1)))))

namespace Expected
def lowerCut : Prop := Proves ACA0 (comprehension 5 1 (cut 0))
def monotoneLimit : Prop := Proves ACA0 principle
end Expected
end PC2D1.FND05.RMIncreasing
