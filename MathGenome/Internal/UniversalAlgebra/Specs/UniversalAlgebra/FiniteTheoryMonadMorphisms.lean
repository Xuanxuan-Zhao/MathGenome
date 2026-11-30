import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FiniteKleisliLawvereTheory
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-! Specifications for the action of the finite Kleisli construction on monad morphisms. -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra

/-- The finitary monads are those whose underlying endofunctors preserve filtered colimits. -/
def finitarySetMonadProperty : ObjectProperty (Monad (Type u)) :=
  fun T => PreservesFilteredColimits (T : Type u ⥤ Type u)

/-- Finitary set monads with all monad morphisms between them. -/
abbrev FinitarySetMonad := finitarySetMonadProperty.{u}.FullSubcategory

end UniversalAlgebra

namespace Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms

open _root_.UniversalAlgebra
open _root_.UniversalAlgebra.FiniteKleisliLawvereTheory
open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (ofMonad)

local instance : Category.{u} LawvereTheory.{u} := Specs.UniversalAlgebra.LawvereTheory.category

def ToTheoryHomType :=
  ∀ {T U : Monad (Type u)}, (T ⟶ U) → (ofMonad T).Morphism (ofMonad U)

private theorem map_kleisli {T U : Monad (Type u)} (p : T ⟶ U)
    {X Y : Type u} (t : X ⟶ T.obj Y) :
    (T.map t ≫ T.μ.app Y) ≫ p.app Y =
      (p.app X ≫ U.map (t ≫ p.app Y)) ≫ U.μ.app Y := by
  simp only [Category.assoc, MonadHom.app_μ]
  rw [← Category.assoc (T.map t), ← Functor.map_comp,
    p.toNatTrans.naturality_assoc]

/-- Apply the monad morphism to each component of the finite Kleisli tuple. -/
def toTheoryHom : ToTheoryHomType.{u} := fun p =>
  { map := fun {n _} f i => p.app (Arity n) (f i)
    map_id := fun n => funext fun i => types_congr_hom (p.app_η (Arity n)) (ULift.up i)
    map_comp := fun f g => funext fun i => types_congr_hom (map_kleisli p (componentsEquiv f)) (g i)
    map_pure := fun {n _} f => funext fun i =>
      types_congr_hom (p.app_η (Arity n)) (ULift.up (f i)) }

def TheoryFunctorType := FinitarySetMonad.{u} ⥤ LawvereTheory.{u}

/-- The functor takes a monad to its finite Kleisli theory. -/
def theoryFunctor : TheoryFunctorType.{u} where
  obj T := ofMonad T.obj
  map p := toTheoryHom p.hom
  map_id _ := _root_.UniversalAlgebra.LawvereTheory.Morphism.ext rfl
  map_comp _ _ := _root_.UniversalAlgebra.LawvereTheory.Morphism.ext rfl

def ToTheoryHomBijective : Prop :=
  ∀ (T U : Monad (Type u))
    [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    [PreservesFilteredColimits (U : Type u ⥤ Type u)],
    Function.Bijective (toTheoryHom (T := T) (U := U))

/-- The unique lift of a theory map has the indicated value on every finite-arity presentation. -/
def ExistsUniqueLift : Prop :=
  ∀ (T U : Monad (Type u))
    [PreservesFilteredColimits (T : Type u ⥤ Type u)]
    [PreservesFilteredColimits (U : Type u ⥤ Type u)]
    (Q : (ofMonad T).Morphism (ofMonad U)),
    ∃! p : T ⟶ U, toTheoryHom p = Q ∧
      ∀ {X : Type u} {n : Nat} (j : Arity.{u} n ⟶ X) (s : T.obj (Arity n)),
        p.app X (T.map j s) = U.map j (Q.map (n := n) (m := 1) (fun _ => s) 0)

def TheoryFunctorFullyFaithful : Prop := theoryFunctor.{u}.Full ∧ theoryFunctor.{u}.Faithful

end Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms
