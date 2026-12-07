import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Yoneda

/-! S09: field-valued points and the functor of points on schemes. -/

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite

universe u

namespace Specs.SchemeFoundations.FieldValuedPoints

/-- The residue field in the dependent pair is the stalk modulo its maximal ideal. -/
def fieldPointEquivType :=
  ∀ (K : Type u) [Field K] (X : Scheme.{u}),
    (Spec (CommRingCat.of K) ⟶ X) ≃ Σ x : X, X.residueField x ⟶ CommRingCat.of K

noncomputable def fieldPointEquiv : fieldPointEquivType :=
  fun K _ X => Scheme.SpecToEquivOfField K X

def field_point_image : Prop :=
  ∀ (K : Type u) [Field K] (X : Scheme.{u}) (f : Spec (CommRingCat.of K) ⟶ X),
    (fieldPointEquiv K X f).1 = f (closedPoint K)

/-- The field map is the map descended from the stalk map to K. -/
def field_point_residue_map : Prop :=
  ∀ (K : Type u) [Field K] (X : Scheme.{u}) (f : Spec (CommRingCat.of K) ⟶ X),
    X.residue (fieldPointEquiv K X f).1 ≫ (fieldPointEquiv K X f).2 =
      Scheme.stalkClosedPointTo f

def field_point_of_residue_map : Prop :=
  ∀ (K : Type u) [Field K] (X : Scheme.{u}) (x : X) (ι : X.residueField x ⟶ CommRingCat.of K),
    (fieldPointEquiv K X).symm ⟨x, ι⟩ = Spec.map ι ≫ X.fromSpecResidueField x

def canonical_residue_field_point : Prop :=
  ∀ (X : Scheme.{u}) (x : X),
    (fieldPointEquiv (X.residueField x) X).symm ⟨x, 𝟙 (X.residueField x)⟩ =
      X.fromSpecResidueField x

def functorOfPointsHomEquivType :=
  ∀ (X Y : Scheme.{u}), (X ⟶ Y) ≃ (yoneda.obj X ⟶ yoneda.obj Y)

def functorOfPointsHomEquiv : functorOfPointsHomEquivType :=
  fun _ _ => Yoneda.fullyFaithful.homEquiv

def functor_of_points_postcompose : Prop :=
  ∀ (X Y T : Scheme.{u}) (v : X ⟶ Y) (t : T ⟶ X),
    (functorOfPointsHomEquiv X Y v).app (op T) t = t ≫ v

def functor_of_points_evaluate_identity : Prop :=
  ∀ (X Y : Scheme.{u}) (α : yoneda.obj X ⟶ yoneda.obj Y),
    (functorOfPointsHomEquiv X Y).symm α = α.app (op X) (𝟙 X)

def functorOfPointsIsoEquivType :=
  ∀ (X Y : Scheme.{u}), (X ≅ Y) ≃ (yoneda.obj X ≅ yoneda.obj Y)

def functorOfPointsIsoEquiv : functorOfPointsIsoEquivType :=
  fun _ _ => Yoneda.fullyFaithful.isoEquiv

def functor_of_points_map_iso : Prop :=
  ∀ (X Y : Scheme.{u}) (e : X ≅ Y),
    functorOfPointsIsoEquiv X Y e = yoneda.mapIso e

end Specs.SchemeFoundations.FieldValuedPoints
