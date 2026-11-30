import Mathlib.Logic.Function.Defs

universe s u

namespace UniversalAlgebra

structure Signature where
  Symbol : Type s
  arity : Symbol → Nat

structure Algebra (S : Signature.{s}) (A : Type u) where
  op : (σ : S.Symbol) → (Fin (S.arity σ) → A) → A

structure Alg (S : Signature.{s}) where
  Carrier : Type u
  algebra : Algebra S Carrier

instance {S : Signature.{s}} : CoeSort (Alg.{s, u} S) (Type u) where
  coe := Alg.Carrier

abbrev NonemptyAlg (S : Signature.{s}) := {A : Alg.{s, u} S // Nonempty A.Carrier}

namespace SignatureSpec

def SignatureType := (symbols : Type s) → (symbols → Nat) → Signature.{s}

def signatureValue : SignatureType.{s} :=
  fun symbols arity => { Symbol := symbols, arity := arity }

def AlgebraType :=
  (S : Signature.{s}) → (A : Type u) →
    ((σ : S.Symbol) → (Fin (S.arity σ) → A) → A) → Algebra S A

def algebraValue : AlgebraType.{s, u} := fun _ _ op => { op := op }

def BundledAlgebraType :=
  (S : Signature.{s}) → (A : Type u) → Algebra S A → Alg.{s, u} S

def bundledAlgebraValue : BundledAlgebraType.{s, u} :=
  fun _ A algebra => { Carrier := A, algebra := algebra }

def NullaryInterpretationType : Prop :=
  ∀ {A : Type u}, Function.Bijective (fun f : (Fin 0 → A) → A => f Fin.elim0)

end SignatureSpec
end UniversalAlgebra
