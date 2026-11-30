import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Monad.Adjunction
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredColimitsOfEquationalAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FreeEquationalSetAlgebra

universe u

namespace UniversalAlgebra.EquationalSetAlgebra

open CategoryTheory CategoryTheory.Limits

variable (S : Signature.{u}) (E : Set (ContextualIdentity S))

/-- The term monad induced by the free–forgetful adjunction of the presentation. -/
def termMonad : Monad (Type u) :=
  (freeAdjunction S E).toMonad

theorem termMonad_toFunctor : (termMonad S E).toFunctor = free S E ⋙ forget S E :=
  rfl

variable (X : Type u)

theorem termMonad_obj : (termMonad S E).obj X = ContextualTerms S E X :=
  rfl

/-- The map of term classes relabels the variables. -/
@[simp]
theorem termMonad_map_mk (Y : Type u) (f : X ⟶ Y) (t : Term S X) :
    ((termMonad S E).map f).hom.toFun (Quotient.mk (contextualCongruence S E X).toSetoid t) =
      Quotient.mk (contextualCongruence S E Y).toSetoid (t.rename f.hom.toFun) :=
  free_map_mk S E X Y f t

/-- The unit sends a variable to the class of its variable term. -/
@[simp]
theorem termMonad_unit_apply (x : X) :
    ((termMonad S E).η.app X).hom.toFun x = freeGenerator S E X x :=
  freeAdjunction_unit_apply S E X x

/-- Multiplication underlies the unique homomorphism extending the identity on term classes. -/
theorem termMonad_mul_eq_freeLift :
    (termMonad S E).μ.app X =
      (forget S E).map (freeLift S E (ContextualTerms S E X) (freeObject S E X) id) :=
  rfl

/-- Flattening a term of term classes evaluates it in the free model. -/
@[simp]
theorem termMonad_mul_mk (t : Term S (ContextualTerms S E X)) :
    ((termMonad S E).μ.app X).hom.toFun
        (Quotient.mk (contextualCongruence S E (ContextualTerms S E X)).toSetoid t) =
      t.eval (freeObject S E X).algebra id :=
  freeAdjunction_counit_mk S E (freeObject S E X) t

/-- The free functor preserves colimits by adjunction, and forgetting the operations
preserves small filtered colimits by their creation on the underlying sets. -/
instance termMonad_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{u, u} (termMonad S E).toFunctor where
  preserves_filtered_colimits := by
    intro J _ _
    let : PreservesColimitsOfSize.{u, u} (free S E) :=
      (freeAdjunction S E).leftAdjoint_preservesColimits
    let : PreservesColimitsOfShape J (forget S E) := forgetPreservesFilteredColimitsOfShape
    exact comp_preservesColimitsOfShape (J := J) (free S E) (forget S E)

end UniversalAlgebra.EquationalSetAlgebra
