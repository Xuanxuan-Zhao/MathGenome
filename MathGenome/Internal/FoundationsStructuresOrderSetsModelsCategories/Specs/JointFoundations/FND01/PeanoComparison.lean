import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Peano
import Mathlib.Basic.ExistsUnique
import Mathlib.Logic.Equiv.Defs

namespace Specs.JointFoundations.FND01

universe u

def peanoComparison : Prop :=
  ∀ (P : Type u) (z : P) (s : P → P), Peano P z s →
    ∃! e : Nat ≃ P, e 0 = z ∧ ∀ n, e (n + 1) = s (e n)

def peanoComparisonInverse : Prop :=
  ∀ (P : Type u) (z : P) (s : P → P) (e : Nat ≃ P),
    e 0 = z → (∀ n, e (n + 1) = s (e n)) →
    e.symm z = 0 ∧ ∀ x, e.symm (s x) = e.symm x + 1

end Specs.JointFoundations.FND01
