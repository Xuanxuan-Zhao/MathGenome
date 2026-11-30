import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FiniteKleisliLawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitaryFunctorSupports
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereModelCoordinates

/-! The finite-operation characterization of the algebra reconstructed from a model. -/

universe u

open CategoryTheory CategoryTheory.Limits
open _root_.UniversalAlgebra.FiniteKleisliLawvereTheory

namespace Specs.UniversalAlgebra.ReconstructFinitaryMonadAction

open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (ofMonad operationEquiv)
open Specs.UniversalAlgebra.LawvereModelCoordinates (Model Carrier coordinates)

abbrev MonadModel (T : Monad (Type u)) := Model.{u, u} (ofMonad T)

/-- The operation indexed by `s` is evaluated by applying the action to
the image of `s` under the tuple. The tuple is read by the specified projections. -/
def Evaluates {T : Monad (Type u)} (M : MonadModel T)
    (a : T.obj (Carrier M) ⟶ Carrier M) : Prop :=
  ∀ (n : Nat) (s : T.obj (Arity n)) (x : M.obj.obj ((ofMonad T).obj n)),
    a (T.map (componentsEquiv (coordinates M n x)) s) =
      (M.obj.map (show (ofMonad T).obj n ⟶ (ofMonad T).obj 1 from
        (operationEquiv T n).symm s)) x

/-- The finite-operation formula determines a unique action on the actual carrier. -/
def ActionExistsUnique : Prop :=
  ∀ (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor] (M : MonadModel T),
    ∃! a : T.obj (Carrier M) ⟶ Carrier M, Evaluates M a

/-- This action satisfies the Eilenberg–Moore unit and multiplication laws. -/
def ActionLaws : Prop :=
  ∀ (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor] (M : MonadModel T)
    (a : T.obj (Carrier M) ⟶ Carrier M), Evaluates M a →
    T.η.app (Carrier M) ≫ a = 𝟙 (Carrier M) ∧
      T.μ.app (Carrier M) ≫ a = T.map a ≫ a

/-- The carrier map of every model morphism is an algebra morphism for the actions
specified by the finite-operation formula. -/
def MorphismCompatibility : Prop :=
  ∀ (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor]
    {M N : MonadModel T} (f : M ⟶ N)
    (a : T.obj (Carrier M) ⟶ Carrier M) (b : T.obj (Carrier N) ⟶ Carrier N),
    Evaluates M a → Evaluates N b →
      T.map (f.hom.app ((ofMonad T).obj 1)) ≫ b = a ≫ f.hom.app ((ofMonad T).obj 1)

end Specs.UniversalAlgebra.ReconstructFinitaryMonadAction
