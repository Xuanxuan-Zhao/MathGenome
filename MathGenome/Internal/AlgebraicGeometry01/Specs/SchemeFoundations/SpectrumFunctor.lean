import Mathlib.AlgebraicGeometry.Scheme
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineStructureSheaf

/-! S07: the contravariant spectrum map and its localization formulas. -/

open AlgebraicGeometry CategoryTheory
open PrimeSpectrum (basicOpen)

universe u

namespace Specs.SchemeFoundations.SpectrumFunctor

/-- The point underlying the canonical morphism is the contracted prime. -/
def point_contraction : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (q : PrimeSpectrum B),
    (Spec.map f q : PrimeSpectrum A).asIdeal = q.asIdeal.comap f.hom

/-- The preimage of the principal open of a is the principal open of f(a). -/
def preimage_basic_open : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (a : A),
    Spec.map f ⁻¹ᵁ basicOpen a = basicOpen (f a)

/-- The map on principal-open sections is induced by f on the localizations,
under the canonical section identifications. -/
def basic_open_map_eq_localization : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (a : A),
    ((Spec.map f).appLE (basicOpen a) (basicOpen (f a))
        (SpecMap_preimage_basicOpen f a).symm.le).hom.comp
      (AffineStructureSheaf.basicOpenIso A a).toRingEquiv.toRingHom =
    (AffineStructureSheaf.basicOpenIso B (f a)).toRingEquiv.toRingHom.comp
      (IsLocalization.Away.map (Localization.Away a) (Localization.Away (f a)) f.hom a)

/-- The map on stalks is induced by f on the prime localizations, under the
canonical stalk identifications. -/
def stalk_map_eq_localization : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (q : PrimeSpectrum B),
    ((Spec.map f).stalkMap q).hom.comp
      (AffineStructureSheaf.stalkIso A (PrimeSpectrum.comap f.hom q)).toRingEquiv.toRingHom =
    (AffineStructureSheaf.stalkIso B q).toRingEquiv.toRingHom.comp
      (Localization.localRingHom (PrimeSpectrum.comap f.hom q).asIdeal q.asIdeal f.hom rfl)

/-- The pullback of the extended prime of B_q is the extended contracted
prime of A_p. These are the maximal ideals of the two localizations. -/
def localized_stalk_map_comap : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (q : PrimeSpectrum B),
    let p := PrimeSpectrum.comap f.hom q
    (q.asIdeal.map (algebraMap B (Localization.AtPrime q.asIdeal))).comap
      (Localization.localRingHom p.asIdeal q.asIdeal f.hom rfl) =
    p.asIdeal.map (algebraMap A (Localization.AtPrime p.asIdeal))

/-- The identity of a ring induces the identity scheme morphism. -/
def map_identity : Prop :=
  ∀ (A : CommRingCat.{u}), Spec.map (𝟙 A) = 𝟙 (Spec A)

/-- Ring-map composition induces scheme-map composition in reverse order. -/
def map_composition : Prop :=
  ∀ {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C),
    Spec.map (f ≫ g) = Spec.map g ≫ Spec.map f

end Specs.SchemeFoundations.SpectrumFunctor
