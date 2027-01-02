import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HA

namespace PC2D1.FND04.HAEquality.Expected
open Arithmetic HA Deductions FOL

def alternative : Prop := ∀ (P : List Nat), derives (P := P) false ∅
  (.all 0 (.disj (.equal rfl (.var 0) zero)
    (.ex 1 (.equal rfl (.var 0) (succ (.var 1))))))

def predecessor : Prop := ∀ (P : List Nat), derives (P := P) false ∅
  (.all 0 (.imp (.neg (.equal rfl (.var 0) zero))
    (.ex 1 (.equal rfl (.var 0) (succ (.var 1))))))

def equalityDecision : Prop := ∀ (P : List Nat), derives (P := P) false ∅
  (.all 0 (.all 1 (.disj (.equal rfl (.var 0) (.var 1))
    (.neg (.equal rfl (.var 0) (.var 1))))))

def stable : Prop := ∀ {P : List Nat} (s t : Tm P),
  let A : Form P := .equal rfl s t
  derives false ∅ (.imp A.neg.neg A)

universe u v
def excludedMiddle : Prop := ∀ {L : FirstOrder.Language.{u,v}} {e : Bool}
  (A : Formula L e), Derives true ∅ (.disj A A.neg)

def reductio : Prop := ∀ {L : FirstOrder.Language.{u,v}} {e : Bool}
  (A : Formula L e), Derives false ∅ (.imp (.disj A A.neg) (.imp A.neg.neg A))

end PC2D1.FND04.HAEquality.Expected
