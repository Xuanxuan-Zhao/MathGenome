import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Characters
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section
namespace GeoVolumeTwo.Toric
universe u v
variable {k : Type u} [Field k] {M : Type v} [AddCommGroup M]

def HasWeightOrder (w : M →+ ℤ) (f : Laurent k M) (a : ℤ) : Prop :=
  (∃ m, f.coeff m ≠ 0 ∧ w m = a) ∧ ∀ m, f.coeff m ≠ 0 → a ≤ w m

open Classical in
def weightPart (w : M →+ ℤ) (f : Laurent k M) (a : ℤ) : Laurent k M :=
  .ofCoeff (f.coeff.filter fun m => w m = a)
end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.LaurentTypes
open Toric
universe u v t

def inverse : Prop := ∀ (k : Type u) [Field k] {M : Type v} [AddCommGroup M] (m : M),
  IsUnit (chi k m) ∧ chi k m * chi k (-m) = 1 ∧ chi k (-m) * chi k m = 1

def chart : Prop := ∀ (k : Type u) [Field k] {M : Type v} [AddCommGroup M] (S : AddSubmonoid M),
  Function.Injective (inclusion k S) ∧
  LinearMap.range (inclusion k S).toLinearMap =
    Submodule.span k (Set.range fun m : S => chi k (m : M))

def factorial : Prop := ∀ (k : Type u) [Field k] (M : Type v) [AddCommGroup M],
  IsLattice M → IsDomain (Laurent k M) ∧ UniqueFactorizationMonoid (Laurent k M)

def units : Prop := ∀ {k : Type u} [Field k] {M : Type v} [AddCommGroup M],
  IsLattice M → ∀ f : Laurent k M, IsUnit f ↔ ∃ (c : kˣ) (m : M), f = (c : k) • chi k m

def orderMul : Prop := ∀ {k : Type u} [Field k] {M : Type v} [AddCommGroup M],
  IsLattice M → ∀ (w : M →+ ℤ) (f g : Laurent k M) (a b : ℤ),
    HasWeightOrder w f a → HasWeightOrder w g b →
    weightPart w (f * g) (a+b) = weightPart w f a * weightPart w g b ∧
    HasWeightOrder w (f * g) (a+b)

/-- In multiplicative valuation notation exp(-a) encodes additive order a. -/
def valuation : Prop := ∀ (k : Type u) [Field k] (M : Type v) [AddCommGroup M],
  IsLattice M → ∀ (w : M →+ ℤ) (K : Type t) [Field K] [Algebra (Laurent k M) K]
    [IsFractionRing (Laurent k M) K],
    ∃ V : Valuation K (WithZero (Multiplicative ℤ)), ∀ f : Laurent k M, f ≠ 0 →
      ∃ a : ℤ, HasWeightOrder w f a ∧ V (algebraMap _ K f) = WithZero.exp (-a)
end GeoVolumeTwo.LaurentTypes
