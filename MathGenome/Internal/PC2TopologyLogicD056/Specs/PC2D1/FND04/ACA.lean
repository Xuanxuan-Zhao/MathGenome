import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TwoSort

namespace PC2D1.FND04.TwoSort
universe w

def inductionFormula (x : Nat) (a : Formula) : Formula :=
  .imp (.conj (a.inst x Arithmetic.zero)
    (.all x (.imp a (a.inst x (Arithmetic.succ (.var x)))))) (.all x a)

namespace Expected
def inductionFormulaType := Nat → Formula → Formula

def sound : Prop :=
  ∀ {M : Type w} [(Arithmetic.lang []).Structure M] [Nonempty M]
    (S : Set (Set M)) [Nonempty S] {T : Theory} {a : Formula},
    Models S T → Derives T a → Valid S a

def parameterInduction : Prop :=
  ∀ (x : Nat) (a : Formula), a.IsArithmetic →
    Proves ACA (close (inductionFormula x a))
end Expected
end PC2D1.FND04.TwoSort
