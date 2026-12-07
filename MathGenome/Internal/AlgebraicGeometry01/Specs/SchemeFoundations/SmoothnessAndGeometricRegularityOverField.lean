import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.ExcellenceDefinitions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations

def geometricallyRegularOverFieldType : Type (u + 1) :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}}, (X ⟶ Spec (.of k)) → Prop

/-- Every finite scalar extension has regular local rings at all points. -/
def geometricallyRegularOverFieldValue : geometricallyRegularOverFieldType.{u} :=
  fun {k} _ {X} f =>
    ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L],
      ∀ x : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))),
        IsRegularLocalRing ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).presheaf.stalk x)

def smoothIffGeometricallyRegularOverField : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f], Smooth f ↔ geometricallyRegularOverFieldValue f

def regularStalksAfterFieldExtensionOfSmooth : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [Smooth f] (L : Type u) [Field L] [Algebra k L],
      ∀ x : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))),
        IsRegularLocalRing ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))).presheaf.stalk x)

def geometricallyRegularOverFieldSpecMapIff : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A],
    geometricallyRegularOverFieldValue (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      CommutativeAlgebraNotes.Excellence.Specs.GeometricallyRegularValue k A

end Specs.SchemeFoundations
