import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMArithmetic

namespace PC2D1.FND05.RMReals
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs D03 RMArithmetic
open Arithmetic (zero succ)
local notation "D" => Derives RCA0

/-- Local slots a through a+6 hold index, code, power, pair and three digits. -/
def entryAt (x a : Nat) := Formula.ex 0 (.ex 3
  (.conj (.equal (v 0) (v a)) (.conj (.equal (v 3) (v (a+1))) (graphAt x (v 0) (v 3)))))
def dyadic (a : Nat) := Formula.ex 0 (.ex 7 (.ex 3
  (.conj (.equal (v 0) zero) (.conj (.equal (v 7) (v a))
    (.conj (.equal (v 3) (v (a+2))) power)))))
def sample (x a : Nat) (body : Formula) :=
  Formula.ex a (.ex (a+1) (.ex (a+2) (.ex (a+3) (.ex (a+4) (.ex (a+5) (.ex (a+6)
    (.conj (entryAt x a) (.conj (dyadic a)
      (.conj (tri (v (a+3)) (v (a+6)) (v (a+1)))
        (.conj (tri (v (a+4)) (v (a+5)) (v (a+3))) body))))))))))
def upper (a : Nat) := plus (raw true (a+4)) ⟨one,zero,v (a+2)⟩
def lower (a : Nat) := plus (raw true (a+4)) ⟨zero,one,v (a+2)⟩
def separated (x y : Nat) := sample x 10 (sample y 20 (ltF (upper 10) (lower 20)))
def agree (x y : Nat) := Formula.conj (separated x y).neg (separated y x).neg
def fast (x : Nat) := Formula.conj (function false (graphAt x (v 0) (v 3))) (agree x x)
/-- Rational parameter in slots 30,31,32. -/
def gap (left : Bool) (x : Nat) := sample x 10
  (if left then ltF (upper 10) (raw true 30) else ltF (raw true 30) (lower 10))
def constantName (x : Nat) := (sample x 10 (eqF (raw true 14) (raw true 30)).neg).neg

namespace Expected
def equality : Prop := ∀ x y z,
  D (.imp (fast x) (agree x x)) ∧ D (.iff (agree x y) (agree y x)) ∧
  D (.imp (fast y) (.imp (agree x y) (.imp (agree y z) (agree x z))))
def replacement : Prop := ∀ x y u v',
  D (.imp (fast x) (.imp (fast y) (.imp (fast u) (.imp (fast v')
    (.imp (agree x u) (.imp (agree y v')
      (.conj (.iff (agree x y) (agree u v')) (.iff (separated x y) (separated u v')))))))))
def searches : Prop := (∀ x y, normalized (separated x y)) ∧
  ∀ x y b, normalized (gap b x) ∧
    D (.imp (fast x) (.imp (fast y) (.imp (agree x y) (.iff (gap b x) (gap b y))))) ∧
    D (.imp (fast y) (.imp (constantName y)
      (.iff (gap b x) (if b then separated x y else separated y x))))
end Expected
end PC2D1.FND05.RMReals
