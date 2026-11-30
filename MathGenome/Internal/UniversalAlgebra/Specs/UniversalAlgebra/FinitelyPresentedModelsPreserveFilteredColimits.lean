import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.NonemptyEquationalFilteredColimits

universe s a f x u v w z t

namespace UniversalAlgebra.FinitePresentationFilteredColimitSpec

open CategoryTheory CategoryTheory.Limits
open IdentitySemanticsSpec (contextualIdentityValue)
open NonemptyEquationalModelSpec
  (objectValue categoryValue freeModelValue presentsValue hasFinitePresentationValue liftValue)
open NonemptyEquationalFilteredColimitSpec
  (carrierDiagram AlgebraLegs homDiagramValue homCoconeValue)

local instance (S : Signature.{s}) (E : Set (contextualIdentityValue S)) :
    Category.{u} (objectValue.{s, u} S E) :=
  categoryValue S E

/-- A finite marked presentation makes the comparison formed from the original
hom sets bijective, with independent levels for the free model, presented model,
diagram stages, colimiting carrier, and index category. -/
def FilteredHomComparisonType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {A : objectValue.{s, a} S E} {X : Type x}
    {F : freeModelValue.{s, x, f} S E X}
    {R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)}
    {mark : X → A.val.val.Carrier},
    Finite X → R.Finite → presentsValue F R A mark →
    ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
      (D : J ⥤ objectValue.{s, u} S E)
      (c : (carrierDiagram D).CoconeTypes.{z}), c.IsColimit →
    ∀ (M : Algebra S c.pt) (hM : AlgebraLegs D c M),
      Function.Bijective ((homDiagramValue D A).descColimitType (homCoconeValue D A c M hM))

/-- Ordinary covariant hom preserves filtered colimits when the index objects
are small in the working carrier level. -/
def PreservesFilteredColimitsType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {A : objectValue.{s, a} S E}, hasFinitePresentationValue A →
    ∀ {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{a} J],
      PreservesColimitsOfShape J (coyoneda.obj (Opposite.op A))

/-- Enlarging the carrier of the original model gives preservation in any
common ambient level containing the model and the shape. -/
def PreservesAmbientFilteredColimitsType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {A : objectValue.{s, a} S E}, hasFinitePresentationValue A →
    ∀ {J : Type v} [Category.{w} J] [IsFiltered J],
      PreservesColimitsOfShape J
        (coyoneda.obj (Opposite.op (liftValue.{s, a, max v w t} A)))

end UniversalAlgebra.FinitePresentationFilteredColimitSpec
