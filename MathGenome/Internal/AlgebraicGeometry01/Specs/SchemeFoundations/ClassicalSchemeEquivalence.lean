import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalComparisonMorphisms
import Mathlib.CategoryTheory.Equivalence

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.ClassicalComparisonMorphisms
open Specs.SchemeFoundations.FiniteTypeClosedPoints

namespace Specs.SchemeFoundations.ClassicalSchemeEquivalence

universe u

/-- The equivalence over an algebraically closed field is the closed-point comparison,
with the restricted structure sheaf and with its comparison on every open subscheme. -/
def ClassicalSchemeEquivalence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    ∃ (E : ReducedFiniteType k ≌ Prevariety k)
      (α : ∀ X, (E.functor.obj X).space.toPresheafedSpace ≅ closedSpace X),
      (∀ ⦃X Y⦄ (f : X ⟶ Y),
        IsComparisonMap ⟨E.functor.obj X, α X⟩ ⟨E.functor.obj Y, α Y⟩ f (E.functor.map f)) ∧
      ∀ (X : ReducedFiniteType k) (U : X.obj.left.Opens),
        ∃ (hr : IsReduced U.toScheme)
          (ht : Specs.SchemeFoundations.FiniteTypeMorphisms.isOfFiniteTypeValue (U.ι ≫ X.obj.hom))
          (e : (E.functor.obj (openObject X U hr ht)).space.toPresheafedSpace ≅
            (closedSpace X).restrict
              (Opens.isOpenEmbedding (restrictOpenToClosedPoints X.obj.left U)))
          (t : LocalMorphism (E.functor.obj (openObject X U hr ht)) (E.functor.obj X)),
          t.val.base = (E.functor.map (openInclusion X U hr ht)).val ∧
          e.hom ≫ (closedSpace X).ofRestrict
              (Opens.isOpenEmbedding (restrictOpenToClosedPoints X.obj.left U)) =
            t.val ≫ (α X).hom

end Specs.SchemeFoundations.ClassicalSchemeEquivalence
