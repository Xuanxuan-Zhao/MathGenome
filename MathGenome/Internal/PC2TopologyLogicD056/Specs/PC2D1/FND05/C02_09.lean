import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Tape
import Mathlib.Computability.Partrec
import Mathlib.Order.Lattice.Nat

namespace PC2D1.FND05.C02_09
open Tape

def scores (n : ℕ) : Set ℕ :=
  {y | y = 0 ∨ ∃ m : Machine, m.n ≤ n ∧ y ∈ eval m 0}

noncomputable def busyBeaver (n : ℕ) : ℕ := sSup (scores n)

namespace Spec
def maximum : Prop := ∀ n, IsGreatest (scores n) (busyBeaver n)
def uncomputable : Prop := ¬ Computable busyBeaver
end Spec
end PC2D1.FND05.C02_09
