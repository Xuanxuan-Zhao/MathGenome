import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PositiveFractions
import Mathlib.Algebra.Order.Field.Basic

namespace JointFoundations.FND07.FractionOrder
open PositiveFractions
universe u v
variable (R : Type u) [CommRing R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K]

def Extends (o : LinearOrder K) : Prop :=
  letI := o
  IsStrictOrderedRing K ∧ ∀ a b : R, algebraMap R K a ≤ algebraMap R K b ↔ a ≤ b

def crossLE (x y : K) : Prop :=
  ∃ p q : Pair R, evalPair K p = x ∧ evalPair K q = y ∧ p.1 * q.2.val ≤ q.1 * p.2.val

end JointFoundations.FND07.FractionOrder

namespace Specs.JointFoundations.FND07.FractionOrder
open _root_.JointFoundations.FND07.PositiveFractions
open _root_.JointFoundations.FND07.FractionOrder
universe u v

def comparison : Prop :=
  ∀ (R : Type u) [CommRing R] [LinearOrder R] (K : Type v) [Field K] [Algebra R K]
    (o : LinearOrder K), Extends R K o → ∀ p q : Pair R,
      o.le (evalPair K p) (evalPair K q) ↔ p.1 * q.2.val ≤ q.1 * p.2.val

def unique_order : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (_prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K],
    ∃! o : LinearOrder K, Extends R K o

def crossLE_iff : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (_prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K] (p q : Pair R),
    crossLE R K (evalPair K p) (evalPair K q) ↔ p.1 * q.2.val ≤ q.1 * p.2.val

def canonical_order : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (_prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b),
    ∃ o : LinearOrder (FractionRing R), Extends R (FractionRing R) o ∧
      ∀ x y, o.le x y ↔ crossLE R (FractionRing R) x y

end Specs.JointFoundations.FND07.FractionOrder
