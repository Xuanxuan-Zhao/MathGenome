import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Spectrum.Maximal.Localization

open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.EtaHensel

def etaleSection : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Etale f]
    (p : Spec (.of (ResidueField R)) ⟶ X),
    p ≫ f = Spec.map (CommRingCat.ofHom (residue R)) →
    ∃! s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom (residue R)) ≫ s = p

def smoothSection : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (p : Spec (.of (ResidueField R)) ⟶ X),
    p ≫ f = Spec.map (CommRingCat.ofHom (residue R)) →
    (∃ U : X.Opens, p (closedPoint (ResidueField R)) ∈ U ∧ Smooth (U.ι ≫ f)) →
    ∃ s : Spec (.of R) ⟶ X, s ≫ f = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom (residue R)) ≫ s = p

def idempotents : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R]
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B],
    let I := (maximalIdeal R).map (algebraMap R B)
    ∀ e : B ⧸ I, IsIdempotentElem e →
      ∃! b : B, IsIdempotentElem b ∧ Ideal.Quotient.mk I b = e

def decomposition : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R]
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B],
    Finite (MaximalSpectrum B) ∧ Function.Bijective (MaximalSpectrum.toPiLocalization B) ∧
    ∀ m : MaximalSpectrum B, HenselianLocalRing (Localization.AtPrime m.asIdeal) ∧
      (IsSepClosed (ResidueField R) →
        IsSepClosed (ResidueField (Localization.AtPrime m.asIdeal)))

end Specs.GeoVolumeTwo.EtaHensel
