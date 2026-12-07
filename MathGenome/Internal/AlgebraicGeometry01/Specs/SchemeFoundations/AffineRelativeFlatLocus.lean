import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace SchemeFoundations.Specs

universe u v w

/-- The module at a prime of the source, with its scalars restricted along
the canonical homomorphism from the local ring of the base at the contracted prime. -/
def relativeFlatAt {A : Type u} {B : Type v} (M : Type w)
    [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
    (q : PrimeSpectrum B) : Prop :=
  let p := q.asIdeal.under A
  letI : p.IsPrime := inferInstanceAs (q.asIdeal.under A).IsPrime
  letI := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
  let N := LocalizedModule q.asIdeal.primeCompl M
  letI := Module.restrictScalars (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) N
  Module.Flat (Localization.AtPrime p) N

/-- LOC12, affine form. The relative flat locus of a finite module over a
finite-type algebra over a Noetherian ring is open in the source spectrum. -/
def localFlatLocusAffine : Prop :=
  ∀ (A : Type u) (B : Type v) (M : Type w)
    [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    [AddCommGroup M] [Module B M] [Module.Finite B M],
    IsOpen {q : PrimeSpectrum B | relativeFlatAt (A := A) M q}

end SchemeFoundations.Specs
