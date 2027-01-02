import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorCodes
import Mathlib.SetTheory.Ordinal.Veblen

namespace PC2D1.FND04.Cantor
open Pack Ordinal

def Spec.surjection : Prop :=
  ∀ v : ℕ → Ordinal.{0},
    (∀ xs, Sorted xs → v (payload xs) = xs.foldr (fun x s => ω ^ v x + s) 0) →
    Set.InjOn v {x | Term x} →
    (∀ x y, Term x → Term y → (Lt x y ↔ v x < v y)) →
    Set.SurjOn v {x | Term x} (Set.Iio ε₀)

end PC2D1.FND04.Cantor
