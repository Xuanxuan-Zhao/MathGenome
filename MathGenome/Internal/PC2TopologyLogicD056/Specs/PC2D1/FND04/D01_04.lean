import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Realizability

namespace PC2D1.FND04.Realizability
open Arithmetic FOL

def provableDisjunctExpected : Prop :=
  ∀ B C : HA.Form [], (Formula.disj B C).fv = ∅ →
    HA.HA ∅ (.disj B C) → HA.HA ∅ B ∨ HA.HA ∅ C

def provableNumeralExpected : Prop :=
  ∀ (y : Nat) (A : HA.Form []), (Formula.ex y A).fv = ∅ →
    HA.HA ∅ (.ex y A) → ∃ m, HA.HA ∅ (A.inst y (numeral m))

/-- Simultaneous numeral substitution. The inner binder takes precedence
even if the same variable name is used twice. -/
def recursiveWitnessExpected : Prop :=
  ∀ (x y : Nat) (A : HA.Form []), (Formula.all x (.ex y A)).fv = ∅ →
    HA.HA ∅ (.all x (.ex y A)) →
    ∃ f : Nat → Nat, Computable f ∧ ∀ n, HA.HA ∅
      (A.subst (Function.update (single x (numeral n)) y (numeral (f n))))

end PC2D1.FND04.Realizability
