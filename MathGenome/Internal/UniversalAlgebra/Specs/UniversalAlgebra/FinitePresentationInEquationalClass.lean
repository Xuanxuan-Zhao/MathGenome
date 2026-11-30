import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.NonemptyEquationalFilteredColimits

universe s a b u v w z

namespace UniversalAlgebra.FinitePresentationInEquationalClassSpec

open CategoryTheory CategoryTheory.Limits
open IdentitySemanticsSpec (contextualIdentityValue)
open NonemptyEquationalModelSpec (objectValue categoryValue hasFinitePresentationValue liftValue)
open NonemptyEquationalFilteredColimitSpec
  (carrierDiagram AlgebraLegs homDiagramValue homCoconeValue liftFunctorValue)

local instance (S : Signature.{s}) (E : Set (contextualIdentityValue S)) :
    Category.{u} (objectValue.{s, u} S E) :=
  categoryValue S E

/-- Finite presentation of the original model is equivalent to preservation
of small filtered colimits by the hom functor of its copy at any common
working level. -/
def FinitePresentationIffType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    (A : objectValue.{s, a} S E),
    hasFinitePresentationValue A ↔
      PreservesFilteredColimitsOfSize.{max s a b, max s a b}
        (coyoneda.obj (Opposite.op (liftValue.{s, a, max s b} A)))

/-- The comparison for an original filtered diagram is bijective exactly
when the hom functor preserves the transported colimit in a common level. -/
def FilteredHomComparisonIffType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    (A : objectValue.{s, a} S E)
    {J : Type v} [Category.{w} J] [IsFiltered J]
    (D : J ⥤ objectValue.{s, u} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}), c.IsColimit →
    ∀ (M : Algebra S c.pt) (hM : AlgebraLegs D c M),
      Function.Bijective ((homDiagramValue D A).descColimitType (homCoconeValue D A c M hM)) ↔
        PreservesColimit (D ⋙ liftFunctorValue.{s, u, max s a v w z b} S E)
          (coyoneda.obj (Opposite.op (liftValue.{s, a, max s u a v w z b} A)))

/-- A finite presentation implies bijectivity on the original hom sets at
independent sizes for the stages, shape, and carrier colimit. -/
def FilteredHomComparisonType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {A : objectValue.{s, a} S E}, hasFinitePresentationValue A →
    ∀ {J : Type v} [Category.{w} J] [IsFiltered J]
      (D : J ⥤ objectValue.{s, u} S E)
      (c : (carrierDiagram D).CoconeTypes.{z}), c.IsColimit →
    ∀ (M : Algebra S c.pt) (hM : AlgebraLegs D c M),
      Function.Bijective ((homDiagramValue D A).descColimitType (homCoconeValue D A c M hM))

end UniversalAlgebra.FinitePresentationInEquationalClassSpec
