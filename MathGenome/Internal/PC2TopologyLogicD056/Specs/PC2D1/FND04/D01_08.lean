import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Realizability
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TwoChoice

namespace PC2D1.FND04.D01_08
open Realizability PairData
universe u v

/-- The external functions return the two projections of the actual run.
The updates interpret the matrix with all other parameters fixed. -/
def selector : Prop :=
  ∀ (p : Bool) (ρ : Nat → Nat) (e x y : Nat) (B : HA.Form []),
    realizes p ρ e (.all x (.ex y B)) →
    ∃ f g : Nat → Nat, Computable f ∧ Computable g ∧
      ∀ n, (∃ w ∈ Kleene.app e n, f n = fstT w ∧ g n = sndT w) ∧
        realizes p (Function.update (Function.update ρ x n) y (f n)) (g n) B

/-- The second conjunct is a separate intuitionistic derivation for
each separation formula and each of the two forms of extensional choice. -/
def Expected : Prop := selector ∧ TwoChoice.Expected.{u,v}

end PC2D1.FND04.D01_08
