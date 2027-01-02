import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RM

namespace PC2D1.FND05.RMSingletonRamsey
open PC2D1.FND04 TwoSort RM
open Arithmetic (numeral)
def member : Formula := (Formula.mem (.var 0) 1)

/-- Set parameter 0 codes the graph. Every number codes its own singleton. -/
def edge : Formula := graphAt 0 (.var 0) (.var 1)

def coloring (k : Nat) : Formula :=
  .all 0 (.ex 1 (.conj (lt (.var 1) (numeral k))
    (.conj edge (.all 2 (.imp (graphAt 0 (.var 0) (.var 2)) (.equal (.var 2) (.var 1)))))))

def unbounded (p : Formula) : Formula :=
  .all 3 (.ex 0 (.conj (lt (.var 3) (.var 0)) p))

def classSet : Formula := .all 0 (.iff member edge)

def solution (k : Nat) : Formula :=
  .ex 1 (.conj (lt (.var 1) (numeral k)) (.exSet 1 (.conj (unbounded member) classSet)))

namespace Expected
def singleton : Prop := ∀ k : Nat, 0 < k →
  Derives RCA0 (.allSet 0 (.imp (coloring k) (solution k)))
end Expected
end PC2D1.FND05.RMSingletonRamsey
