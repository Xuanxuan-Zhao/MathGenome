import Mathlib.Order.BooleanAlgebra.Basic
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Signatures

universe u

namespace UniversalAlgebra

/-- The primitive operation symbols of the Boolean signature. -/
inductive BooleanSymbol where
  | inf | sup | compl | bot | top
  deriving DecidableEq

def BooleanSymbol.arity : BooleanSymbol → Nat
  | .inf | .sup => 2
  | .compl => 1
  | .bot | .top => 0

namespace BooleanSignatureSpec

def SignatureType := Signature.{0}

def signatureValue : SignatureType := ⟨BooleanSymbol, BooleanSymbol.arity⟩

def AlgebraType := (A : Type u) → [BooleanAlgebra A] → Algebra signatureValue A

def algebraValue : AlgebraType.{u} := fun _ _ =>
  ⟨fun
    | .inf, x => x (0 : Fin 2) ⊓ x (1 : Fin 2)
    | .sup, x => x (0 : Fin 2) ⊔ x (1 : Fin 2)
    | .compl, x => (x (0 : Fin 1))ᶜ
    | .bot, _ => ⊥
    | .top, _ => ⊤⟩

def NonemptyAlgebraType :=
  (A : Type u) → [BooleanAlgebra A] → NonemptyAlg.{0, u} signatureValue

def nonemptyAlgebraValue : NonemptyAlgebraType.{u} :=
  fun A _ => ⟨⟨A, algebraValue A⟩, ⟨(⊥ : A)⟩⟩

def BoolAlgebraType := Algebra signatureValue Bool

def boolAlgebraValue : BoolAlgebraType :=
  ⟨fun
    | .inf, x => x (0 : Fin 2) && x (1 : Fin 2)
    | .sup, x => x (0 : Fin 2) || x (1 : Fin 2)
    | .compl, x => !(x (0 : Fin 1))
    | .bot, _ => false
    | .top, _ => true⟩

def LiftedBoolAlgebraType := Algebra signatureValue (ULift.{u} Bool)

def liftedBoolAlgebraValue : LiftedBoolAlgebraType.{u} :=
  ⟨fun σ x => ULift.up (boolAlgebraValue.op σ (fun i => (x i).down))⟩

def LiftedBoolAlgebraEqType : Prop :=
  liftedBoolAlgebraValue.{u} =
    @algebraValue (ULift.{u} Bool) (Equiv.ulift : ULift.{u} Bool ≃ Bool).booleanAlgebra

end BooleanSignatureSpec
end UniversalAlgebra
