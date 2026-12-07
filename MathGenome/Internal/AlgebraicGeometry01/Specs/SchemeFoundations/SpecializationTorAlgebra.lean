import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.Intersection.OneSpecialFibreTor

open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open CommutativeAlgebraNotes.Intersection.OneSpecialFibreTor.Specs (SpecialFibre reducedTor)

universe u

namespace Specs.SchemeFoundations.SpecializationTorAlgebra

/-- A parameter regular on both the local ring and the coefficient module
has no positive Tor with that module. -/
def torParameterVanishes : Prop :=
  ∀ {R : Type u} [CommRing R] [IsLocalRing R] (t : R),
    IsSMulRegular R t → t ∈ IsLocalRing.maximalIdeal R →
    ∀ (N : ModuleCat.{u} R), IsSMulRegular N t →
    ∀ (j : ℕ), 0 < j → Subsingleton (Tor (ModuleCat.of R (R ⧸ Ideal.span {t})) N j)

/-- Tor lengths agree after restriction along an isomorphism of rings. -/
def torLengthOfBijectiveAlgebraMap : Prop :=
  ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra R S],
    Function.Bijective (algebraMap R S) → ∀ (M N : ModuleCat.{u} S) (j : ℕ),
    Module.length R (Tor ((ModuleCat.restrictScalars (algebraMap R S)).obj M)
      ((ModuleCat.restrictScalars (algebraMap R S)).obj N) j) = Module.length S (Tor M N j)

/-- A parameter that kills the first module and is regular on the second
allows the Tor length to be computed over the parameter quotient. -/
def torLengthEqFiber : Prop :=
  ∀ {R : Type u} [CommRing R] [IsRegularLocalRing R] (t : R),
    IsSMulRegular R t → ∀ (M N : ModuleCat.{u} R) [Module.Finite R N]
    (hM : Module.IsTorsionBy R M t), IsSMulRegular N t → ∀ (j : ℕ),
    Module.length R (Tor M N j) = Module.length (SpecialFibre t) (reducedTor hM N j)

/-- The Tor length for the two quotient modules agrees with the corresponding
length in the fibre in every degree, including degree zero. -/
def torLengthQuotientParameter : Prop :=
  ∀ {R S : Type u} [CommRing R] [IsRegularLocalRing R] [CommRing S] [Algebra R S]
    (t : R), IsSMulRegular R t → Function.Surjective (algebraMap R S) →
    RingHom.ker (algebraMap R S) = Ideal.span {t} →
    ∀ (I J : Ideal R), t ∈ I → IsSMulRegular (R ⧸ J) t → ∀ (j : ℕ),
    Module.length R (Tor (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ J)) j) =
    Module.length S (Tor (ModuleCat.of S (S ⧸ I.map (algebraMap R S)))
      (ModuleCat.of S (S ⧸ J.map (algebraMap R S))) j)

end Specs.SchemeFoundations.SpecializationTorAlgebra
