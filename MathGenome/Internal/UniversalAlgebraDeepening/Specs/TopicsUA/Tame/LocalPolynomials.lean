import Mathlib.Data.Set.Basic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains

/-! Independent specifications for DA01, local polynomial operations and induced algebras. -/

-- The expected type aliases quantify over independent universes in their bodies.
set_option linter.checkUnivs false

universe s t u v

namespace TopicsUA.Tame.LocalPolynomialsSpec

open UniversalAlgebra

variable {S : Signature.{s}} {T : Signature.{t}} {A : Type u} {B : Type v}

def IsPolynomialType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → {n : Nat} → ((Fin n → A) → A) → Prop

/-- Left variables are the inputs and right variables are fixed parameters. -/
def isPolynomialValue (M : Algebra S A) {n : Nat} (f : (Fin n → A) → A) : Prop :=
  ∃ (m : Nat) (term : Term S (Fin n ⊕ Fin m)) (params : Fin m → A),
    ∀ x, f x = term.eval M (Sum.elim x params)

def IsLocalPolynomialType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → (X : Set A) → {n : Nat} →
    ((Fin n → X) → X) → Prop

/-- The subtype-valued operation agrees with an ambient polynomial on every tuple in `X`. -/
def isLocalPolynomialValue (M : Algebra S A) (X : Set A) {n : Nat}
    (f : (Fin n → X) → X) : Prop :=
  ∃ p : (Fin n → A) → A, isPolynomialValue M p ∧
    ∀ x : Fin n → X, (f x : A) = p (fun i => (x i : A))

def InducedSignatureType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Set A → Signature.{u}

def inducedSignatureValue (M : Algebra S A) (X : Set A) : Signature.{u} where
  Symbol := Σ n : Nat, {f : (Fin n → X) → X // isLocalPolynomialValue M X f}
  arity := Sigma.fst

def InducedAlgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (X : Set A),
    Algebra (inducedSignatureValue M X) X

def inducedAlgebraValue (M : Algebra S A) (X : Set A) :
    Algebra (inducedSignatureValue M X) X where
  op σ := σ.2.val

def TransportOperationType :=
  ∀ {A : Type u} {B : Type v}, (A ≃ B) → {n : Nat} →
    ((Fin n → A) → A) → ((Fin n → B) → B)

def transportOperationValue (e : A ≃ B) {n : Nat}
    (f : (Fin n → A) → A) (y : Fin n → B) : B :=
  e (f (fun i => e.symm (y i)))

def PolynomiallyEquivalentType :=
  ∀ {S : Signature.{s}} {T : Signature.{t}} {A : Type u} {B : Type v},
    Algebra S A → Algebra T B → (A ≃ B) → Prop

def polynomiallyEquivalentValue (M : Algebra S A) (N : Algebra T B) (e : A ≃ B) : Prop :=
  ∀ n : Nat, transportOperationValue e '' {f : (Fin n → A) → A | isPolynomialValue M f} =
    {g : (Fin n → B) → B | isPolynomialValue N g}

def IsPolynomialUnaryIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (p : A → A),
    isPolynomialValue M (fun x : Fin 1 → A => p (x 0)) ↔ IsUnaryPolynomial M p

def IsPolynomialProjType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) {n : Nat} (i : Fin n),
    isPolynomialValue M (fun x : Fin n → A => x i)

def IsPolynomialConstType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) {n : Nat} (a : A),
    isPolynomialValue M (fun _ : Fin n → A => a)

def IsPolynomialOpType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (σ : S.Symbol),
    isPolynomialValue M (M.op σ)

def IsPolynomialCompType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {k n : Nat}
    {f : (Fin k → A) → A} {g : Fin k → (Fin n → A) → A},
    isPolynomialValue M f → (∀ i, isPolynomialValue M (g i)) →
    isPolynomialValue M (fun x => f (fun i => g i x))

def IsLocalPolynomialProjType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (X : Set A) {n : Nat} (i : Fin n),
    isLocalPolynomialValue M X (fun x : Fin n → X => x i)

def IsLocalPolynomialConstType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (X : Set A) {n : Nat} (a : X),
    isLocalPolynomialValue M X (fun _ : Fin n → X => a)

def IsLocalPolynomialCompType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {X : Set A} {k n : Nat}
    {f : (Fin k → X) → X} {g : Fin k → (Fin n → X) → X},
    isLocalPolynomialValue M X f → (∀ i, isLocalPolynomialValue M X (g i)) →
    isLocalPolynomialValue M X (fun x => f (fun i => g i x))

def InducedPolynomialIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (X : Set A) {n : Nat}
    (f : (Fin n → X) → X),
    isPolynomialValue (inducedAlgebraValue M X) f ↔ isLocalPolynomialValue M X f

def InducedPolynomialOperationsType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (X : Set A) (n : Nat),
    {f : (Fin n → X) → X | isPolynomialValue (inducedAlgebraValue M X) f} =
      {f : (Fin n → X) → X | isLocalPolynomialValue M X f}

end TopicsUA.Tame.LocalPolynomialsSpec
