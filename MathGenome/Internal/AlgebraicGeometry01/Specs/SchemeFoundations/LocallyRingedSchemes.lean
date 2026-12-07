import Mathlib.AlgebraicGeometry.AffineScheme
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineStructureSheaf

/-!
S06 and open subspaces of schemes. The categories are Mathlib's `RingedSpace`,
`LocallyRingedSpace`, and `Scheme`. Their morphisms use the underlying continuous map
and the natural transformation into the pushforward of the source presheaf.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open PrimeSpectrum (basicOpen)

universe u

namespace Specs.SchemeFoundations.LocallyRingedSchemes

def local_hom_iff_maximal_ideal : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (f : R →+* S),
    IsLocalHom f ↔ (IsLocalRing.maximalIdeal S).comap f = IsLocalRing.maximalIdeal R

def stalk_map_locality : Prop :=
  ∀ (X Y : LocallyRingedSpace.{u}) (f : X ⟶ Y) (x : X),
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (f.stalkMap x).hom =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.toHom.base x))

def spectrum_structure_sheaf : Prop :=
  ∀ (R : CommRingCat.{u}),
    (Spec R).presheaf = (AffineStructureSheaf.structureSheaf R).presheaf

def affine_iff_spectrum : Prop :=
  ∀ (X : Scheme.{u}), IsAffine X ↔ ∃ (R : CommRingCat.{u}), Nonempty (X ≅ Spec R)

def principalOpenIsoType :=
  ∀ (R : CommRingCat.{u}) (f : R),
    Spec (CommRingCat.of (Localization.Away f)) ≅
      Scheme.Opens.toScheme (X := Spec R) (basicOpen f)

noncomputable def principalOpenIso : principalOpenIsoType :=
  fun _ f => (basicOpenIsoSpecAway f).symm

/-- Over the ambient spectrum the comparison is the map induced by localization. -/
def principal_open_over_spectrum : Prop :=
  ∀ (R : CommRingCat.{u}) (f : R),
    (principalOpenIso R f).hom ≫ Scheme.Opens.ι (X := Spec R) (basicOpen f) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))

/-- In particular the underlying point map is contraction of prime ideals. -/
def principal_open_contraction : Prop :=
  ∀ (R : CommRingCat.{u}) (f : R) (q : PrimeSpectrum (Localization.Away f)),
    ((principalOpenIso R f).hom q).val = PrimeSpectrum.comap (algebraMap R _) q

def successiveLocalizationIsoType :=
  ∀ (R : CommRingCat.{u}) (f g : R),
    Localization.Away (f * g) ≃ₐ[R] Localization.Away (algebraMap R (Localization.Away f) g)

/-- The unique comparison over R between inverting fg and inverting f, then g/1. -/
noncomputable def successiveLocalizationIso : successiveLocalizationIsoType :=
  fun _ f g => IsLocalization.algEquiv (Submonoid.powers (f * g)) _ _

/-- The inverse image of D(fg) is D(g/1). The pullback of sections along the
comparison over the ambient spectrum, using the canonical S05 coordinates,
is the successive-localization isomorphism. -/
def principal_open_sections : Prop :=
  ∀ (R : CommRingCat.{u}) (f g : R),
    let B := CommRingCat.of (Localization.Away f)
    let φ := (principalOpenIso R f).hom ≫ Scheme.Opens.ι (X := Spec R) (basicOpen f)
    let V := basicOpen (algebraMap R B g)
    ∃ h : V = φ ⁻¹ᵁ basicOpen (f * g),
      (φ.appLE (basicOpen (f * g)) V h.le).hom.comp
          (AffineStructureSheaf.basicOpenIso R (f * g)).toRingEquiv.toRingHom =
        (AffineStructureSheaf.basicOpenIso B (algebraMap R B g)).toRingEquiv.toRingHom.comp
          (successiveLocalizationIso R f g).toRingEquiv.toRingHom

/-- Restriction evaluates the ambient sheaf on the images of opens and uses its
restriction maps on the images of inclusions. -/
def open_restriction_presheaf : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens),
    U.toScheme.presheaf = U.ι.opensFunctor.op ⋙ X.presheaf

def openStalkIsoType :=
  ∀ (X : Scheme.{u}) (U : X.Opens) (x : U),
    U.toScheme.presheaf.stalk x ≅ X.presheaf.stalk x.val

noncomputable def openStalkIso : openStalkIsoType :=
  fun _ U x => U.stalkIso x

/-- The stalk identification is induced by the inclusion of the open subspace. -/
def open_stalk_iso_inv : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens) (x : U),
    (openStalkIso X U x).inv = U.ι.stalkMap x

/-- Every point of the open subspace, with this restricted sheaf, has an affine
open neighborhood in the subspace. -/
def open_subset_has_affine_neighborhood : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens) (x : U),
    ∃ V : U.toScheme.Opens, x ∈ V ∧ ∃ R : CommRingCat.{u}, Nonempty (V.toScheme ≅ Spec R)

end Specs.SchemeFoundations.LocallyRingedSchemes
