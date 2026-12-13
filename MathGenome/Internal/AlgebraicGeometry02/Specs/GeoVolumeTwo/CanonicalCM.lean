import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.DualizingComplexHomothety
import MathGenome.Internal.AdvancedCommutativeAlgebra.Specs.AdvCommAlg.Gorenstein.CanonicalQuotient
import Mathlib.RingTheory.Localization.AtPrime.Basic

open CategoryTheory CochainComplex HomComplex
open Specs.CommutativeAlgebraNotes.RegularCoverDualizingModel
open Specs.CommutativeAlgebraNotes.DualizingComplexHomothety
open AdvCommAlg.Gorenstein.CanonicalQuotient AdvCommAlg.Gorenstein.ConcentratedChangeOfRings
open AdvCommAlg.Gorenstein.Specs AdvCommAlg.CohenMacaulay.Specs

namespace Specs.GeoVolumeTwo.CanonicalCM
universe u

def properties : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [IsRegularLocalRing S]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra S R],
    Function.Surjective (algebraMap S R) → LocalCohenMacaulayValue R R →
    ∀ n d : ℕ, ringKrullDim S = (n : WithBot ℕ∞) → ringKrullDim R = (d : WithBot ℕ∞) →
    let W := omega S R n d
    d ≤ n ∧ Concentrated (algebraMap S R) (ModuleCat.of S S) (n-d) ∧
    (∃ h : Module.Finite R W, letI := h
       IsCanonicalModuleValue R W ∧ injectiveDimension W = (d : WithBot ℕ∞)) ∧
    (∃ e : R ≃ₐ[R] Module.End R W, ∀ r w, e r w = r • w) ∧
    (LocalGorensteinValue R ↔ Nonempty (W ≃ₗ[R] R)) ∧
    ∀ (T : Type u) [CommRing T] [IsRegularLocalRing T] [Algebra T R],
      Function.Surjective (algebraMap T R) → ∀ t : ℕ, ringKrullDim T = (t : WithBot ℕ∞) →
      Nonempty (W ≃ₗ[R] omega T R t d)

def dualizing : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [IsRegularLocalRing S]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra S R],
    Function.Surjective (algebraMap S R) → LocalCohenMacaulayValue R R →
    ∀ n d : ℕ, ringKrullDim S = (n : WithBot ℕ∞) → ringKrullDim R = (d : WithBot ℕ∞) →
    (∃ J : ShiftedRingResolution S n, J.lower = -(n : ℤ) ∧ J.upper = 0) ∧
    ∀ J : ShiftedRingResolution S n,
      let D := dualizingComplex (algebraMap S R) J.complex
      (∀ i, Injective (D.X i)) ∧ D.IsStrictlyGE J.lower ∧ D.IsStrictlyLE J.upper ∧
      D.IsKInjective ∧ QuasiIso (homothety (algebraMap S R) J.complex) ∧
      (∀ i : ℤ, i ≠ -(d : ℤ) → Limits.IsZero (D.homology i)) ∧
      Nonempty (D.homology (-(d : ℤ)) ≅ omega S R n d) ∧
      (∀ i, Module.Finite R (D.homology i)) ∧
      let k := ModuleCat.of R (IsLocalRing.ResidueField R)
      let H := linearHomComplex R (stalk R 0 k) D
      (∀ i : ℤ, i ≠ 0 → Limits.IsZero (H.homology i)) ∧ Nonempty (H.homology 0 ≅ k)

def localization : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [IsRegularLocalRing S]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra S R],
    Function.Surjective (algebraMap S R) → LocalCohenMacaulayValue R R →
    ∀ n d : ℕ, ringKrullDim S = (n : WithBot ℕ∞) → ringKrullDim R = (d : WithBot ℕ∞) →
    ∀ (p : Ideal R) [p.IsPrime],
      let q := p.comap (algebraMap S R)
      letI := (Localization.localRingHom q p (algebraMap S R) rfl).toAlgebra
      ∃ a b e : ℕ, ringKrullDim (Localization.AtPrime q) = (a : WithBot ℕ∞) ∧
        ringKrullDim (Localization.AtPrime p) = (b : WithBot ℕ∞) ∧
        ringKrullDim (R ⧸ p) = (e : WithBot ℕ∞) ∧ n = a + e ∧ d = b + e ∧
        Nonempty (LocalizedModule p.primeCompl (omega S R n d) ≃ₗ[Localization.AtPrime p]
          omega (Localization.AtPrime q) (Localization.AtPrime p) a b)

def domain : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [IsRegularLocalRing S]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra S R] [IsDomain R],
    Function.Surjective (algebraMap S R) → LocalCohenMacaulayValue R R →
    ∀ n d : ℕ, ringKrullDim S = (n : WithBot ℕ∞) → ringKrullDim R = (d : WithBot ℕ∞) →
    let W := omega S R n d
    (∀ r : R, r ≠ 0 → ∀ x : W, r • x = 0 → x = 0) ∧
    Nonempty (LocalizedModule (⊥ : Ideal R).primeCompl W ≃ₗ[Localization.AtPrime (⊥ : Ideal R)]
      Localization.AtPrime (⊥ : Ideal R))

universe w

def derived : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [IsRegularLocalRing S]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra S R],
    Function.Surjective (algebraMap S R) → LocalCohenMacaulayValue R R →
    ∀ n d : ℕ, ringKrullDim S = (n : WithBot ℕ∞) → ringKrullDim R = (d : WithBot ℕ∞) →
    ∀ [HasDerivedCategory.{w} (ModuleCat.{u} R)] (J : ShiftedRingResolution S n),
      let D := dualizingComplex (algebraMap S R) J.complex
      let k := ModuleCat.of R (IsLocalRing.ResidueField R)
      let single := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
      IsIso (derivedHomothety (algebraMap S R) J) ∧
      Nonempty (DerivedCategory.Q.obj D ≅ (single.obj (omega S R n d))⟦(d : ℤ)⟧) ∧
      Nonempty (DerivedCategory.Q.obj (linearHomComplex R (stalk R 0 k) D) ≅ single.obj k)

end Specs.GeoVolumeTwo.CanonicalCM
