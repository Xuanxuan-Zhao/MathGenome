import Mathlib.AlgebraicGeometry.StructureSheaf

/-! S05: the canonical structure sheaf of the spectrum of a commutative ring. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open PrimeSpectrum (basicOpen)

universe u

namespace Specs.SchemeFoundations.AffineStructureSheaf

def structureSheafType :=
  ∀ (A : Type u) [CommRing A], TopCat.Sheaf CommRingCat.{u} (PrimeSpectrum.Top A)

noncomputable def structureSheaf : structureSheafType :=
  fun A _ => Spec.structureSheaf A

def basicOpenIsoType :=
  ∀ (A : Type u) [CommRing A] (f : A),
    Localization.Away f ≃ₐ[A] ((Spec.structureSheaf A).presheaf.obj (op (basicOpen f)))

/-- Both sides are localizations of the given structural map from A. -/
noncomputable def basicOpenIso : basicOpenIsoType :=
  fun _ _ f => IsLocalization.algEquiv (Submonoid.powers f) _ _

def stalkIsoType :=
  ∀ (A : Type u) [CommRing A] (p : PrimeSpectrum A),
    Localization.AtPrime p.asIdeal ≃ₐ[A] ((Spec.structureSheaf A).presheaf.stalk p)

noncomputable def stalkIso : stalkIsoType :=
  fun _ _ p => IsLocalization.algEquiv p.asIdeal.primeCompl _ _

def globalSectionsIsoType :=
  ∀ (A : Type u) [CommRing A], CommRingCat.of A ≅ (Spec.structureSheaf A).presheaf.obj (op ⊤)

/-- The forward isomorphism takes each element to its constant section. -/
noncomputable def globalSectionsIso : globalSectionsIsoType :=
  fun A _ => StructureSheaf.globalSectionsIso A

/-- Under the section and stalk identifications, the germ is the localization map
that inverts f in the localization at p. -/
def germ_eq_localization : Prop :=
  ∀ (A : Type u) [CommRing A] (f : A) (p : PrimeSpectrum A) (hp : p ∈ basicOpen f),
    (((Spec.structureSheaf A).presheaf.germ (basicOpen f) p hp).hom).comp
        (basicOpenIso A f).toRingEquiv.toRingHom =
      (stalkIso A p).toRingEquiv.toRingHom.comp
        (IsLocalization.Away.lift f
          (g := algebraMap A (Localization.AtPrime p.asIdeal))
          (IsLocalization.map_units (Localization.AtPrime p.asIdeal)
            (⟨f, (PrimeSpectrum.mem_basicOpen f p).mp hp⟩ : p.asIdeal.primeCompl)))

/-- Restriction to a smaller principal open is induced by inverting the original
denominator in the localization for the smaller open. -/
def restriction_eq_localization : Prop :=
  ∀ (A : Type u) [CommRing A] (f g : A) (h : basicOpen g ≤ basicOpen f),
    (((Spec.structureSheaf A).presheaf.map (homOfLE h).op).hom).comp
        (basicOpenIso A f).toRingEquiv.toRingHom =
      (basicOpenIso A g).toRingEquiv.toRingHom.comp
        (IsLocalization.Away.lift f (g := algebraMap A (Localization.Away g))
          ((PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
            (S := Localization.Away g)).mp h))

def stalk_isLocalRing : Prop :=
  ∀ (A : Type u) [CommRing A] (p : PrimeSpectrum A),
    IsLocalRing ((Spec.structureSheaf A).presheaf.stalk p)

/-- The stalk's unique maximal ideal is the extension of p along the canonical
map from A to the stalk. -/
def stalk_maximal_ideal : Prop :=
  ∀ (A : Type u) [CommRing A] (p : PrimeSpectrum A),
    letI := IsLocalization.AtPrime.isLocalRing ((Spec.structureSheaf A).presheaf.stalk p) p.asIdeal
    IsLocalRing.maximalIdeal ((Spec.structureSheaf A).presheaf.stalk p) =
      p.asIdeal.map (algebraMap A ((Spec.structureSheaf A).presheaf.stalk p))

end Specs.SchemeFoundations.AffineStructureSheaf
