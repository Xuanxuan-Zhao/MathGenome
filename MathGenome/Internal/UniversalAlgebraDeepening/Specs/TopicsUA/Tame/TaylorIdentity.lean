import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.IdentityModelOperators

/-! Specifications for the Taylor system of DA02 and its arity convention in CS05. -/

namespace TopicsUA.Tame.TaylorIdentitySpec

open UniversalAlgebra

universe s u w

def operationPredicateType := ∀ {A : Type u} {n : Nat}, ((Fin n → A) → A) → Prop

def termPredicateType :=
  ∀ {A : Type u} {S : Signature.{s}} {n : Nat}, Algebra S A → Term S (Fin n) → Prop

def classTermPredicateType :=
  ∀ {S : Signature.{s}} {n : Nat}, SetAlgClass.{s, w} S → Term S (Fin n) → Prop

variable {A : Type u} {S : Signature.{s}} {n : Nat}

def idempotentOperation (f : (Fin n → A) → A) : Prop :=
  0 < n ∧ ∀ a : A, f (fun _ => a) = a

def taylorOperation (f : (Fin n → A) → A) : Prop :=
  (0 < n ∧ ∀ a : A, f (fun _ => a) = a) ∧
    ∀ i : Fin n, ∃ left right : Fin n → Bool, left i ≠ right i ∧
      ∀ assignment : Bool → A, f (fun j => assignment (left j)) = f (fun j => assignment (right j))

def cspTaylorOperation (f : (Fin n → A) → A) : Prop :=
  2 ≤ n ∧ taylorOperation f

def idempotentTerm (M : Algebra S A) (t : Term S (Fin n)) : Prop :=
  0 < n ∧ M.SatisfiesIdentity (t.rename (fun _ : Fin n => ())) (.var ())

def taylorTerm (M : Algebra S A) (t : Term S (Fin n)) : Prop :=
  idempotentTerm M t ∧
    ∀ i : Fin n, ∃ left right : Fin n → Bool,
      left i ≠ right i ∧ M.SatisfiesIdentity (t.rename left) (t.rename right)

def idempotentTermIn (K : SetAlgClass.{s, w} S) (t : Term S (Fin n)) : Prop :=
  0 < n ∧ K.SatisfiesIdentity (t.rename (fun _ : Fin n => ())) (.var ())

def taylorTermIn (K : SetAlgClass.{s, w} S) (t : Term S (Fin n)) : Prop :=
  idempotentTermIn K t ∧
    ∀ i : Fin n, ∃ left right : Fin n → Bool,
      left i ≠ right i ∧ K.SatisfiesIdentity (t.rename left) (t.rename right)

def idempotentTermIffEval : Prop :=
  ∀ {A : Type u} {S : Signature.{s}} {n : Nat} (M : Algebra S A) (t : Term S (Fin n)),
    idempotentTerm M t ↔ idempotentOperation (fun inputs => t.eval M inputs)

def taylorTermIffEval : Prop :=
  ∀ {A : Type u} {S : Signature.{s}} {n : Nat} (M : Algebra S A) (t : Term S (Fin n)),
    taylorTerm M t ↔ taylorOperation (fun inputs => t.eval M inputs)

def taylorTermInMember : Prop :=
  ∀ {S : Signature.{s}} {n : Nat} {K : SetAlgClass.{s, w} S} {t : Term S (Fin n)},
    taylorTermIn K t → ∀ {B : SetAlg.{s, w} S}, K B → taylorTerm B.algebra t

def unaryTaylorOperationSubsingleton : Prop :=
  ∀ {A : Type u} {f : (Fin 1 → A) → A}, taylorOperation f → Subsingleton A

def taylorOperationOfSubsingleton : Prop :=
  ∀ {A : Type u} {n : Nat} [Subsingleton A] (f : (Fin n → A) → A),
    0 < n → taylorOperation f

def unaryTaylorTermSubsingleton : Prop :=
  ∀ {A : Type u} {S : Signature.{s}} {M : Algebra S A} {t : Term S (Fin 1)},
    taylorTerm M t → Subsingleton A

def binaryProjectionOfUnaryTaylorTerm : Prop :=
  ∀ {A : Type u} {S : Signature.{s}} {M : Algebra S A} {t : Term S (Fin 1)},
    taylorTerm M t → taylorTerm M (.var (0 : Fin 2))

def unaryTaylorTermInSubsingleton : Prop :=
  ∀ {S : Signature.{s}} {K : SetAlgClass.{s, w} S} {t : Term S (Fin 1)},
    taylorTermIn K t → ∀ {B : SetAlg.{s, w} S}, K B → Subsingleton B.Carrier

def binaryProjectionOfUnaryTaylorTermIn : Prop :=
  ∀ {S : Signature.{s}} {K : SetAlgClass.{s, w} S} {t : Term S (Fin 1)},
    taylorTermIn K t → taylorTermIn K (.var (0 : Fin 2))

def existsCSPTaylorTermIff : Prop :=
  ∀ {A : Type u} {S : Signature.{s}} (M : Algebra S A),
    (∃ (n : Nat) (t : Term S (Fin n)), cspTaylorOperation (fun inputs => t.eval M inputs)) ↔
      ∃ (n : Nat) (t : Term S (Fin n)), taylorTerm M t

def existsTaylorTermInArityGeTwoIff : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S),
    (∃ (n : Nat) (t : Term S (Fin n)), 2 ≤ n ∧ taylorTermIn K t) ↔
      ∃ (n : Nat) (t : Term S (Fin n)), taylorTermIn K t

end TopicsUA.Tame.TaylorIdentitySpec
