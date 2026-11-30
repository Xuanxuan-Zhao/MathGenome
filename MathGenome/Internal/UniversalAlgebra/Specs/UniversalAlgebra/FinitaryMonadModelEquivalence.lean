import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ReconstructFinitaryMonadAction

/-! Independent specifications for the model equivalence of a finitary set monad. -/

universe u

open CategoryTheory CategoryTheory.Limits
open _root_.UniversalAlgebra.FiniteKleisliLawvereTheory

namespace Specs.UniversalAlgebra.FinitaryMonadModelEquivalence

open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (homEquiv ofMonad)
open Specs.UniversalAlgebra.LawvereModelCoordinates (Carrier chosenPower chosenPowerEquiv coordinates)
open Specs.UniversalAlgebra.ReconstructFinitaryMonadAction (Evaluates MonadModel)

def EvaluateType :=
  ∀ {T : Monad (Type u)} (A : T.Algebra) {n : Nat},
    T.obj (Arity n) → (Fin n → A.A) → A.A

/-- The operation on an algebra indexed by a finite element of the monad. -/
def evaluate : EvaluateType.{u} :=
  fun {T} A _ s x => A.a (T.map (componentsEquiv x) s)

def Projection : Prop :=
  ∀ {T : Monad (Type u)} (A : T.Algebra) {n : Nat} (i : Fin n) (x : Fin n → A.A),
    evaluate A (T.η.app (Arity n) (ULift.up i)) x = x i

def Substitution : Prop :=
  ∀ {T : Monad (Type u)} (A : T.Algebra) {n m : Nat}
    (t : Fin m → T.obj (Arity n)) (s : T.obj (Arity m)) (x : Fin n → A.A),
    evaluate A (T.μ.app (Arity n) (T.map (componentsEquiv t) s)) x =
      evaluate A s (fun i => evaluate A (t i) x)

def PreservesOperations : Prop :=
  ∀ {T : Monad (Type u)} {A B : T.Algebra} (f : A ⟶ B) {n : Nat}
    (s : T.obj (Arity n)) (x : Fin n → A.A),
    f.f (evaluate A s x) = evaluate B s (fun i => f.f (x i))

/-- The equivalence acts by finite-operation evaluation and reconstruction on the
actual algebra and model categories, with their existing carrier functors. -/
structure IsComparison {T : Monad (Type u)} (e : T.Algebra ≌ MonadModel T) : Prop where
  forward_overSet :
    e.functor ⋙ Specs.UniversalAlgebra.LawvereTheory.underlying (ofMonad T) = T.forget
  inverse_overSet :
    e.inverse ⋙ T.forget = Specs.UniversalAlgebra.LawvereTheory.underlying (ofMonad T)
  powers (A : T.Algebra) (n : Nat) :
    (e.functor.obj A).obj.obj ((ofMonad T).obj n) = chosenPower A.A n
  arrows (A : T.Algebra) {n m : Nat} (f : (ofMonad T).Hom n m) :
    HEq ((e.functor.obj A).obj.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f)
      (↾fun x : chosenPower A.A n =>
        chosenPowerEquiv A.A m (fun i =>
          evaluate A (homEquiv T n m f i) ((chosenPowerEquiv A.A n).symm x)))
  morphisms {A B : T.Algebra} (f : A ⟶ B) (n : Nat) :
    HEq ((e.functor.map f).hom.app ((ofMonad T).obj n))
      (↾fun x : chosenPower A.A n =>
        chosenPowerEquiv B.A n (fun i => f.f ((chosenPowerEquiv A.A n).symm x i)))
  reconstructed_action (M : MonadModel T) :
    ∃ a : T.obj (Carrier M) ⟶ Carrier M, Evaluates M a ∧ HEq (e.inverse.obj M).a a
  algebra_round_trip (A : T.Algebra) : e.inverse.obj (e.functor.obj A) = A
  model_round_trip (M : MonadModel T) (n : Nat) :
    HEq ((e.counitIso.inv.app M).hom.app ((ofMonad T).obj n))
      (↾fun x => chosenPowerEquiv (Carrier M) n (coordinates M n x))

def ComparisonExists : Prop :=
  ∀ (T : Monad (Type u)) [PreservesFilteredColimits T.toFunctor],
    ∃ e : T.Algebra ≌ MonadModel T, IsComparison e

end Specs.UniversalAlgebra.FinitaryMonadModelEquivalence
