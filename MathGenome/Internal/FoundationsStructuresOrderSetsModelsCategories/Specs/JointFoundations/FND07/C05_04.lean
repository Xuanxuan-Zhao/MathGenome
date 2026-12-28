import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FractionOrder

namespace Specs.JointFoundations.FND07.C05_04
open _root_.JointFoundations.FND07.FractionOrder
universe u v w

def ordered_fraction_field : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (_prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K],
    (∃! o : LinearOrder K, Extends R K o) ∧
    ∀ o : LinearOrder K, Extends R K o → ∀ a b c d : R, 0 < b → 0 < d →
      (o.le (algebraMap R K a / algebraMap R K b) (algebraMap R K c / algebraMap R K d) ↔
        a * d ≤ c * b)

def unique_extension : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (o : LinearOrder K), Extends R K o →
    ∀ (L : Type w) [Field L] [LinearOrder L] [IsStrictOrderedRing L]
      (f : R →+* L), (∀ a b, f a ≤ f b ↔ a ≤ b) →
      ∃! g : K →+* L, (∀ a, g (algebraMap R K a) = f a) ∧
        Function.Injective g ∧ ∀ x y, g x ≤ g y ↔ o.le x y

end Specs.JointFoundations.FND07.C05_04
