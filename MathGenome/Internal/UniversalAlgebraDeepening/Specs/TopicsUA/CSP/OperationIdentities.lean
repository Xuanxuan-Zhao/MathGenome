import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TaylorIdentity

/-! Specifications for CS05 and the special WNU identity used in CS16. -/

namespace TopicsUA.CSP.OperationIdentitiesSpec

open UniversalAlgebra

universe u

variable {A : Type u} {n : Nat}

def operationPredicateType := ∀ {A : Type u} {n : Nat}, ((Fin n → A) → A) → Prop

def taylor : operationPredicateType.{u} := @Tame.TaylorIdentitySpec.cspTaylorOperation

def oneExceptionType := ∀ {A : Type u} {n : Nat}, Fin n → A → A → Fin n → A

def oneException : oneExceptionType.{u} :=
  fun {_ _} i x y j => if j = i then y else x

def wnu (f : (Fin n → A) → A) : Prop :=
  2 ≤ n ∧ (0 < n ∧ ∀ x, f (fun _ => x) = x) ∧
    ∀ (x y : A) (i j : Fin n), f (oneException i x y) = f (oneException j x y)

def cyclic (f : (Fin n → A) → A) : Prop :=
  2 ≤ n ∧ (0 < n ∧ ∀ x, f (fun _ => x) = x) ∧
    ∀ a : Fin n → A, f (fun i => a (finRotate n i)) = f a

def siggersType := ∀ {A : Type u}, ((Fin 4 → A) → A) → Prop

def siggers (s : (Fin 4 → A) → A) : Prop :=
  (0 < 4 ∧ ∀ x, s (fun _ => x) = x) ∧
    ∀ x y z : A, s ![y, x, y, z] = s ![x, y, z, x]

def specialWNU (w : (Fin n → A) → A) : Prop :=
  wnu w ∧ ∀ (i : Fin n) (x y : A),
    w (oneException i x (w (oneException i x y))) = w (oneException i x y)

def specialWNUIffAt : Prop :=
  ∀ {A : Type u} {n : Nat} (w : (Fin n → A) → A) (i : Fin n),
    specialWNU w ↔ wnu w ∧ ∀ x y : A,
      w (oneException i x (w (oneException i x y))) = w (oneException i x y)

def signatureType := Nat → Signature.{0}

def signature : signatureType :=
  fun n => { Symbol := Unit, arity := fun _ => n }

def algebraType :=
  ∀ {A : Type u} {n : Nat}, ((Fin n → A) → A) → Algebra (signature n) A

def algebra : algebraType.{u} := fun f => { op := fun _ a => f a }

def algebraOp : Prop :=
  ∀ {A : Type u} {n : Nat} (f : (Fin n → A) → A)
    (s : (signature n).Symbol) (a : Fin n → A), (algebra f).op s a = f a

end TopicsUA.CSP.OperationIdentitiesSpec
