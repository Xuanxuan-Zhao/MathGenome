import Mathlib.Order.SetNotation
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Signatures

universe s x u

namespace UniversalAlgebra

/-- Finite terms on variables of type `X`, with ordered children at each operation symbol. -/
inductive Term (S : Signature.{s}) (X : Type x) : Type (max s x) where
  | var : X → Term S X
  | app : (σ : S.Symbol) → (Fin (S.arity σ) → Term S X) → Term S X

namespace TermSyntaxSpec

variable {S : Signature.{s}} {X : Type x} {A : Type u}

def EvalType :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u}, Algebra S A → (X → A) → Term S X → A

def evalValue (M : Algebra S A) (v : X → A) : Term S X → A
  | .var a => v a
  | .app σ children => M.op σ (fun i => evalValue M v (children i))

def SupportType := ∀ {S : Signature.{s}} {X : Type x}, Term S X → Set X

def supportValue : Term S X → Set X
  | .var v => {v}
  | .app _ children => ⋃ i, supportValue (children i)

def IsClosedType := ∀ {S : Signature.{s}} {X : Type x}, Term S X → Prop

def isClosedValue : IsClosedType.{s, x} := fun t => supportValue t = ∅

def VarNeAppType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (v : X) (σ : S.Symbol)
    (children : Fin (S.arity σ) → Term S X), Term.var v ≠ Term.app σ children

def SupportAppOfArityZeroType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (σ : S.Symbol)
    (children : Fin (S.arity σ) → Term S X),
    S.arity σ = 0 → supportValue (Term.app σ children) = ∅

end TermSyntaxSpec
end UniversalAlgebra
