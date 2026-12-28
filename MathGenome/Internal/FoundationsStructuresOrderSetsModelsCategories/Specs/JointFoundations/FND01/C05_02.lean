import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.IntegerPairs
import Mathlib.Basic.ExistsUnique

open JointFoundations.FND01.IntegerPairs

namespace Specs.JointFoundations.FND01.C05_02

universe u

def additive_extension : Prop :=
  ∀ {G : Type u} [AddCommGroup G] (h : ℕ →+ G),
    ∃! f : Z →+ G, ∀ n : ℕ, f (j n) = h n

def ring_extension : Prop :=
  ∀ {R : Type u} [CommRing R] (h : ℕ →+* R),
    ∃! f : Z →+* R, ∀ n : ℕ, f (j n) = h n

end Specs.JointFoundations.FND01.C05_02
