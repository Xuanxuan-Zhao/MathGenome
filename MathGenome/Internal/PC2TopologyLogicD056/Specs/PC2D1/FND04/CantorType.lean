import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorCodes
import Mathlib.SetTheory.Ordinal.Veblen

namespace PC2D1.FND04.Cantor
open Pack Ordinal

def Spec.orderType : Prop :=
  ∃ v : ℕ → Ordinal.{0},
    (∀ xs, Sorted xs → v (payload xs) = xs.foldr (fun x s => ω ^ v x + s) 0) ∧
    Set.BijOn v {x | Term x} (Set.Iio ε₀) ∧
    ∀ x y, Term x → Term y → (Lt x y ↔ v x < v y)

def Spec.towers : Prop :=
  ∀ ξ : Ordinal.{0}, ξ < ε₀ ↔ ∃ n : ℕ, ξ < (fun a : Ordinal.{0} => ω ^ a)^[n] 1

end PC2D1.FND04.Cantor
