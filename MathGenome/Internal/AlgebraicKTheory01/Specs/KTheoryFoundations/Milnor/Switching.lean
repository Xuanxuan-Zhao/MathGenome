import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra
import Mathlib.Algebra.Ring.Units

/-! The diagonal and switching identities and the graded sign for Milnor (K)-theory. -/

namespace Specs.KTheoryFoundations.Milnor.Switching

universe u

def symbolDiagonal : Prop :=
  ∀ (F : Type u) [Field F] (a : Fˣ),
    symbol F (n := 2) (Fin.cons a (fun _ => a)) =
      symbol F (n := 2) (Fin.cons a (fun _ => -1))

def symbolNegRight : Prop :=
  ∀ (F : Type u) [Field F] (a : Fˣ),
    symbol F (n := 2) (Fin.cons a (fun _ => -a)) = 0

def symbolSwitch : Prop :=
  ∀ (F : Type u) [Field F] (a b : Fˣ),
    symbol F (n := 2) (Fin.cons a (fun _ => b)) =
      -symbol F (n := 2) (Fin.cons b (fun _ => a))

def mulGradedComm : Prop :=
  ∀ (F : Type u) [Field F] {r s : ℕ} (x : group F r) (y : group F s),
    mul F r s x y =
      ((-1 : ℤ) ^ (r * s)) • (Nat.add_comm s r ▸ mul F s r y x : group F (r + s))

end Specs.KTheoryFoundations.Milnor.Switching
