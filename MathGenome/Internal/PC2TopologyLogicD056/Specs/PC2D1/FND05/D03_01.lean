import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTables
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMGraphs

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs
open Arithmetic (zero succ add mul)
local notation "D" => Derives RCA0

/-- Twice the triangular pairing equation, avoiding division. -/
def tri (x y z : Tm) : Formula :=
  .equal (add z z) (add (mul (add x y) (succ (add x y))) (add y y))

/-- At the last position of a tuple the current suffix is the member.
All other tuple positions use unshifted pairing. Strings use shifted pairing. -/
def node (tuple : Bool) (i l x y z : Tm) : Formula :=
  if tuple then
    .disj (.conj (.equal (succ i) l) (.conj (.equal z x) (.equal y zero)))
      (.conj (Formula.equal (succ i) l).neg (tri x y z))
  else .equal (add z z) (add (add (mul (add x y) (succ (add x y))) (add y y)) (add one one))

/-- A forward trace of suffix codes in record (25,26). Data come from
(21,22) starting at 23. Slot 20 counts steps, 24 gives the tuple end. -/
def segment (t : Bool) :=
  boundedAll true 27 (v 20) (.ex 28 (.ex 29 (.ex 30
    (.conj (read (v 21) (v 22) (add (v 23) (v 27)) (v 28))
      (.conj (read (v 25) (v 26) (succ (v 27)) (v 29))
        (.conj (read (v 25) (v 26) (v 27) (v 30))
          (node t (v 27) (v 24) (v 28) (v 29) (v 30))))))))

/-- Arguments use slots below 20. -/
def pack (t : Bool) (l b d u : Nat) : Formula :=
  .ex 20 (.conj (.equal (v 20) (v l))
  (.ex 21 (.conj (.equal (v 21) (v b))
  (.ex 22 (.conj (.equal (v 22) (v d))
  (.ex 23 (.conj (.equal (v 23) zero)
  (.ex 24 (.conj (.equal (v 24) (v 20))
  (.ex 25 (.ex 26 (.conj (segment t)
    (.conj (read (v 25) (v 26) zero (v u)) (read (v 25) (v 26) (v 20) zero))))))))))))))

def same : Formula :=
  boundedAll true 14 (v 5) (.ex 15 (.conj (read (v 1) (v 2) (v 14) (v 15))
    (read (v 6) (v 8) (v 14) (v 15))))

def len : Formula := .ex 1 (.ex 2 (pack false 3 1 2 0))
def lookup : Formula :=
  .ex 5 (.ex 1 (.ex 2 (.conj (pack false 5 1 2 0)
    (.disj (.conj (lt (v 7) (v 5)) (read (v 1) (v 2) (v 7) (v 3)))
      (.conj (le (v 5) (v 7)) (.equal (v 3) zero))))))

def edit : Formula :=
  .disj (.conj (.equal (v 14) (v 7)) (.equal (v 15) (v 10)))
    (.conj (Formula.equal (v 14) (v 7)).neg (read (v 1) (v 2) (v 14) (v 15)))
def joinEntry : Formula :=
  .disj (.conj (lt (v 14) (v 5)) (read (v 1) (v 2) (v 14) (v 15)))
    (.ex 16 (.conj (.equal (add (v 5) (v 16)) (v 14))
      (read (v 6) (v 8) (v 16) (v 15))))

def tab (a : Formula) :=
  boundedAll true 14 (v 11) (.ex 15 (.conj (read (v 12) (v 13) (v 14) (v 15)) a))

def rebuild (a : Formula) : Formula :=
  .ex 12 (.ex 13 (.conj (tab a) (pack false 11 12 13 3)))
def replace : Formula :=
  .ex 11 (.ex 1 (.ex 2 (.conj (pack false 11 1 2 0) (rebuild edit))))
def concat : Formula :=
  .ex 5 (.ex 1 (.ex 2 (.ex 17 (.ex 6 (.ex 8 (.ex 11
    (.conj (pack false 5 1 2 0) (.conj (pack false 17 6 8 7)
      (.conj (.equal (v 11) (add (v 5) (v 17))) (rebuild joinEntry))))))))))

def computed (binary : Bool) (a : Formula) := Pos a ∧ graph binary (.equal zero zero) a
namespace Expected
def base : Prop :=
  RMRecords.Expected.tests ∧ RMRecords.Expected.append ∧ RMRecords.Expected.pairing ∧
  RMTables.Expected.collection ∧ RMTables.Expected.tables ∧
  RMGraphs.Expected.sigma ∧ RMGraphs.Expected.normal ∧ RMGraphs.Expected.primitives ∧
  RMGraphs.Expected.composition ∧ RMGraphs.Expected.recursion ∧ RMGraphs.Expected.runs ∧
  RMGraphs.Expected.searches ∧ RMGraphs.Expected.decisions ∧ RMGraphs.Expected.graphs

def pairing : Prop :=
  (∀ x y z, Delta0 (tri x y z)) ∧ computed true (tri (v 0) (v 7) (v 3)) ∧
  D (.ex 1 (.ex 2 (tri (v 1) (v 2) (v 0)))) ∧
  D (.imp (tri (v 1) (v 2) (v 0))
    (.conj (.conj (le (v 1) (v 0)) (le (v 2) (v 0)))
      (.imp (tri (v 6) (v 8) (v 0)) (.conj (.equal (v 1) (v 6)) (.equal (v 2) (v 8))))))

def translations : Prop := ∀ t : Bool,
  computed true (pack t 5 0 7 3) ∧
  D (.imp (pack t 5 1 2 0) (.imp (pack t 5 6 8 7)
    (.iff (.equal (v 0) (v 7)) same))) ∧
  D (.imp (if t then .disj (lt zero (v 5)) (.equal (v 0) zero) else .equal zero zero)
    (if t then .ex 1 (.ex 2 (pack t 5 1 2 0))
     else .ex 5 (.ex 1 (.ex 2 (.conj (le (v 5) (v 0)) (pack t 5 1 2 0))))))

def strings : Prop := computed false len ∧ computed true lookup ∧ computed true replace ∧
  computed true concat ∧ D (.imp (pack false 5 1 2 0) (.imp (le (v 5) (v 7))
    (.imp replace (.equal (v 3) (v 0)))))
def externalCodes : Prop := StringCodes.Spec.pairing ∧ StringCodes.Spec.boundedOperations ∧
  StringCodes.Spec.stringPR ∧ StringCodes.Spec.tabulation ∧ StringCodes.Spec.inverse ∧
  StringCodes.Spec.access ∧ StringCodes.Spec.edits ∧
  (∀ x y z : Nat, z+z = (x+y)*(x+y+1)+(y+y) ↔ z = PairData.pairT x y)
end Expected
end PC2D1.FND05.D03
