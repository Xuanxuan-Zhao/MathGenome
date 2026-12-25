import MathGenome.Internal.AdvancedCommutativeAlgebra.Specs.AdvCommAlg.CohenMacaulay.Definitions
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-! Cohen–Macaulayness and codimension for the regular cuts in GEO02-D03-A02.
The list is a proper regular sequence on the ring in which the cuts are made.
This also applies in the localization at the powers of the chart coordinate. -/

universe u

namespace JointGeometry.Specs

open AdvCommAlg.CohenMacaulay.Specs

def polynomialCohenMacaulayType : Prop :=
  ∀ (K : Type u) [Field K] (m : ℕ),
    CohenMacaulayRingValue (MvPolynomial (Fin m) K)

def localizationCohenMacaulayType : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [IsNoetherianRing R]
    [Algebra R A] (T : Submonoid R) [IsLocalization T A],
    letI : IsNoetherianRing A := IsLocalization.isNoetherianRing T A inferInstance
    CohenMacaulayRingValue R → CohenMacaulayRingValue A

def regularSequenceHeightType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R],
    CohenMacaulayRingValue R → ∀ (xs : List R),
    RingTheory.Sequence.IsRegular R xs →
      (Ideal.ofList xs).height = (xs.length : ℕ∞)

def regularQuotientCohenMacaulayType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R],
    CohenMacaulayRingValue R → ∀ (xs : List R),
    RingTheory.Sequence.IsRegular R xs →
      CohenMacaulayRingValue (R ⧸ Ideal.ofList xs)

def regularCutAssociatedHeightType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R],
    CohenMacaulayRingValue R → ∀ (xs : List R),
    RingTheory.Sequence.IsRegular R xs →
    ∀ p : Ideal R, p ∈ associatedPrimes R (R ⧸ Ideal.ofList xs) →
      p ∈ (Ideal.ofList xs).minimalPrimes ∧ p.height = (xs.length : ℕ∞)

def regularCutAwayAssociatedHeightType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R],
    CohenMacaulayRingValue R → ∀ (t : R) (xs : List R),
    let A := Localization.Away t
    let f := algebraMap R A
    RingTheory.Sequence.IsRegular A (xs.map f) →
    ∀ q : Ideal A, q ∈ associatedPrimes A (A ⧸ (Ideal.ofList xs).map f) →
      q ∈ ((Ideal.ofList xs).map f).minimalPrimes ∧
        (q.comap f).height = (xs.length : ℕ∞)

end JointGeometry.Specs
