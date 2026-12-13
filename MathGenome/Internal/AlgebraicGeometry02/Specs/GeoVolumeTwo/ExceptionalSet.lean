import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Modification
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)
open GeoVolumeTwo

universe u
namespace Specs.GeoVolumeTwo.ExceptionalSet

def pushforward : Prop :=
  ∀ {Y X : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X), IsModification f →
    isNormal X → ∀ U : X.Opens, IsIso (f.app U)

def exceptional : Prop :=
  ∀ {Y X : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X), IsModification f →
    isNormal X → schemeDimension X = 2 →
    ((isomorphismLocusValue f)ᶜ).Finite ∧
    (∀ x ∉ isomorphismLocusValue f, IsClosed ({x} : Set X) ∧ Order.coheight x = 2) ∧
    (∀ x : X, Finite (f.fiber x) ↔ x ∈ isomorphismLocusValue f) ∧
    (∀ U : X.Opens, (U : Set X) ⊆ isomorphismLocusValue f → IsIso (f ∣_ U))

/-- Curves are indexed by their generic points of dimension one. -/
def contracted : Prop :=
  ∀ {Y X : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X), IsModification f →
    isNormal X → schemeDimension X = 2 → schemeDimension Y = 2 →
    let C := {y : Y | Order.height y = 1 ∧ IsClosed ({f y} : Set X)}
    C.Finite ∧ f '' C = (isomorphismLocusValue f)ᶜ

def punctured : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A], ringDimension A = 2 →
    ∀ {Y : Scheme.{u}} (f : Y ⟶ Spec A), IsModification f →
      IsIso f.appTop ∧ ∀ U : (Spec A).Opens, IsLocalRing.closedPoint A ∉ U →
        IsIso (f ∣_ U) ∧ IsIso (f.app U)

end Specs.GeoVolumeTwo.ExceptionalSet
