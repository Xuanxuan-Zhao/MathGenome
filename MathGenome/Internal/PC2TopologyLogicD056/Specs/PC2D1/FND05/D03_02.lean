import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMExtension

namespace PC2D1.FND05.IVT
open PC2D1.FND04 TwoSort RM RMRecords RMGraphs D03 RMArithmetic RMReals RMExtension

/-- A witnessed strict sign of the row at the code in slot a. -/
def signF (f a : Nat) (neg : Bool) :=
  Formula.ex 10 (.ex 11 (.ex 12 (.conj (readF (row f a) (v 10) (v 11))
    (.conj (powF (v 10) (v 12)) (unpack 11 14
      (if neg then ltF (upper 10) Z else ltF Z (lower 10)))))))
def ends (f : Nat) (b : Bool) :=
  Formula.ex 8 (.ex 9 (.conj (names true 8 Z) (.conj (names true 9 U)
    (.conj (signF f 8 b) (signF f 9 (!b))))))
/-- Every output error interval of the extension contains zero. -/
def root (f m x : Nat) := Formula.conj (point x)
  (.all 0 (.all 3 (.imp (evaluate f m x)
    (.ex 10 (.ex 11 (.ex 12 (.conj (.equal (v 10) (v 0))
      (.conj (.equal (v 11) (v 3)) (.conj (powF (v 10) (v 12))
        (unpack 11 14 (.conj (leF (lower 10) Z) (leF Z (upper 10)))))))))))))
namespace Expected
def intermediate : Prop := RMExtension.Expected.extension ∧
  ∀ (f m : Nat) (b : Bool), ∃ x, x ≠ f ∧ x ≠ m ∧
    Derives RCA0 (.imp (dataF f m) (.imp (ends f b) (.exSet x (root f m x))))
end Expected
end PC2D1.FND05.IVT
