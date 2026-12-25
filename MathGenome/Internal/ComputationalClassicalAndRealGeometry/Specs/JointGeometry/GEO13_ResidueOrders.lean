import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.FractionRing

namespace Specs.JointGeometry.GEO13

variable {A : Type*} [CommRing A]

/-- A prime ideal with a field order on the fraction field of its quotient. -/
structure ResidueOrder (A : Type*) [CommRing A] where
  ideal : Ideal A
  isPrime : ideal.IsPrime
  order : LinearOrder (FractionRing (A ⧸ ideal))
  ordered : letI := order; IsStrictOrderedRing (FractionRing (A ⧸ ideal))

set_option linter.checkUnivs false in
def nonnegativePullbackType :=
  ∀ {A : Type*} [CommRing A] {K : Type*} [CommRing K] [LE K], (A →+* K) → Set A

def nonnegativePullback {K : Type*} [CommRing K] [LE K] (f : A →+* K) : Set A :=
  {a | 0 ≤ f a}

def residueEvaluationType :=
  ∀ {A : Type*} [CommRing A] (p : Ideal A), A →+* FractionRing (A ⧸ p)

/-- The quotient map followed by the canonical map into the fraction ring. -/
def residueEvaluation (p : Ideal A) : A →+* FractionRing (A ⧸ p) :=
  (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)

def residuePullbackType :=
  ∀ {A : Type*} [CommRing A], ResidueOrder A → Set A

def residuePullback (o : ResidueOrder A) : Set A :=
  letI := o.order
  nonnegativePullback (residueEvaluation o.ideal)

def nonnegativePullback_prime_and_support : Prop :=
  ∀ {A : Type*} [CommRing A] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : A →+* K), IsPrimeCone (nonnegativePullback f) ∧
      (RingHom.ker f : Set A) = coneSupport (nonnegativePullback f)

def residuePullback_support : Prop :=
  ∀ {A : Type*} [CommRing A] (o : ResidueOrder A),
    (o.ideal : Set A) = coneSupport (residuePullback o)

def residuePullback_bijOn : Prop :=
  ∀ {A : Type*} [CommRing A],
    Set.BijOn (residuePullback (A := A)) Set.univ {P | IsPrimeCone P}

def residueQuotient_nonnegative : Prop :=
  ∀ {A : Type*} [CommRing A] (o : ResidueOrder A),
    letI := o.order
    (Ideal.Quotient.mk o.ideal) '' residuePullback o =
      {q : A ⧸ o.ideal | 0 ≤ algebraMap _ (FractionRing (A ⧸ o.ideal)) q}

def residueFraction_sign : Prop :=
  ∀ {A : Type*} [CommRing A] (o : ResidueOrder A) (a b : A), b ∉ o.ideal →
    letI := o.isPrime
    letI := o.order
    let f := residueEvaluation o.ideal
    let P := residuePullback o
    (0 ≤ f a / f b ↔ a * b ∈ P) ∧
    (0 < f a / f b ↔ a * b ∈ P ∧ -(a * b) ∉ P) ∧
    (f a / f b = 0 ↔ a ∈ o.ideal) ∧
    (f a / f b < 0 ↔ -(a * b) ∈ P ∧ a * b ∉ P)

end Specs.JointGeometry.GEO13
