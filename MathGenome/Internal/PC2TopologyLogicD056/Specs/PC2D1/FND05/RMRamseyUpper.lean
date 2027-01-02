import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_05

namespace PC2D1.FND05.Ramsey
open PC2D1.FND04 TwoSort RM RMRecords

/-- Slot i contains a tuple code, starting at 0 for the empty tuple
and pairing the prefix with the last entry at each step. When bounded,
the preceding slot holds a strict upper bound. None allows all numbers. -/
def tuple (H : Option Nat) : Nat → Nat → Bool → Formula
  | 0, i, _ => .equal (v i) Arithmetic.zero
  | r+1, i, bounded =>
    .ex (i+1) (.ex (i+2)
      (.conj (.equal (v i) (pair (v (i+2)) (v (i+1))))
        (.conj (if bounded then lt (v (i+1)) (v (i-1)) else .equal (v i) (v i))
          (.conj (match H with
            | none => .equal (v i) (v i)
            | some h => .mem (v (i+1)) h)
            (tuple H r (i+2) true)))))

def coloring (r k c : Nat) : Formula :=
  .all 0 (.imp (tuple none r 0 false)
    (.ex 1 (.conj (lt (v 1) (Arithmetic.numeral k))
      (.conj (graphAt c (v 0) (v 1))
        (.all 2 (.imp (graphAt c (v 0) (v 2)) (.equal (v 2) (v 1))))))))

def homogeneous (r k c h : Nat) : Formula :=
  .conj (.all 0 (.ex 1 (.conj (lt (v 0) (v 1)) (.mem (v 1) h))))
    (.ex 1 (.conj (lt (v 1) (Arithmetic.numeral k))
      (.all 0 (.imp (tuple (some h) r 0 false) (graphAt c (v 0) (v 1))))))

def assertion (r k c h : Nat) : Formula :=
  .imp (coloring r k c) (.exSet h (homogeneous r k c h))

def provable (T : Theory) (r k : Nat) : Prop :=
  ∀ c h, c ≠ h → Derives T (assertion r k c h)

def Expected.step : Prop :=
  ∀ r k : Nat, 1 ≤ r → 0 < k → provable ACA0 r k → provable ACA0 (r+1) k
end PC2D1.FND05.Ramsey
