import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import Mathlib.RingTheory.LaurentSeries

noncomputable section
namespace JointFoundations.FND03.Valued.Laurent
universe u

abbrev ringOfIntegers (k : Type u) [Field k] : ValuationSubring (LaurentSeries k) :=
  (_root_.Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).valuationSubring

def t (k : Type u) [Field k] : LaurentSeries k := HahnSeries.single 1 1

def angular {k : Type u} [Field k] (x : LaurentSeries k) : Residue (ringOfIntegers k) :=
  residue (ringOfIntegers k) (x / t k ^ x.order)

namespace Laws

def orders : Prop :=
  ∀ (k : Type u) [Field k], ∃ e : Gamma (ringOfIntegers k) ≃+o ℤ,
    (∀ x : (LaurentSeries k)ˣ, e (finiteValue (ringOfIntegers k) x) =
      (x : LaurentSeries k).order) ∧ t k ≠ 0 ∧ (t k).order = 1

def constants : Prop :=
  ∀ (k : Type u) [Field k], ∃ e : Residue (ringOfIntegers k) ≃+* k,
    ∀ x : ringOfIntegers k, e (IsLocalRing.residue _ x) = (x : LaurentSeries k).coeff 0

def complete : Prop :=
  ∀ (k : Type u) [Field k], CompleteSpace (LaurentSeries k)

def component : Prop :=
  ∀ (k : Type u) [Field k], IsAngularComponent (ringOfIntegers k) angular

end Laws
end JointFoundations.FND03.Valued.Laurent
