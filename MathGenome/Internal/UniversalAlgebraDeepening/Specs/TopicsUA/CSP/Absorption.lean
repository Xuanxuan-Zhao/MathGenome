import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Equiv.Fin.Basic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BinaryProducts
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TaylorIdentity

/-! Independent specifications for DB02 and the idempotent algebra convention. -/

namespace TopicsUA.CSP.AbsorptionSpec

open UniversalAlgebra

universe s u v x

variable {S : Signature.{s}} {A : Type u} {B : Type v} {X : Type x} {m n : Nat}

def idempotentAlgebraType := ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Prop

def idempotentAlgebra (M : Algebra S A) : Prop :=
  ∀ σ : S.Symbol, 0 < S.arity σ ∧ ∀ a : A, M.op σ (fun _ => a) = a

def evalDiagonal : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {X : Type x} {M : Algebra S A},
    idempotentAlgebra M → ∀ (t : Term S X) (a : A), t.eval M (fun _ => a) = a

def termIdempotent : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {n : Nat} {M : Algebra S A},
    idempotentAlgebra M → ∀ (t : Term S (Fin n)), 0 < n →
      Tame.TaylorIdentitySpec.idempotentTerm M t

def identitySubuniverse : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {X : Type x}
    {M : Algebra S A} {U : Set A} (hU : IsSubuniverse M U) {p q : Term S X},
      M.SatisfiesIdentity p q → hU.algebra.SatisfiesIdentity p q

def identityQuotient : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {X : Type x}
    {M : Algebra S A} (θ : Congruence M) {p q : Term S X},
      M.SatisfiesIdentity p q → θ.quotientAlgebra.SatisfiesIdentity p q

def commonTaylorType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}, Algebra S A → Algebra S B → Prop

def commonTaylor (M : Algebra S A) (N : Algebra S B) : Prop :=
  ∃ (n : Nat) (t : Term S (Fin n)),
    Tame.TaylorIdentitySpec.idempotentTerm M t ∧ Tame.TaylorIdentitySpec.idempotentTerm N t ∧
      ∀ i : Fin n, ∃ l r : Fin n → Bool, l i ≠ r i ∧
        M.SatisfiesIdentity (t.rename l) (t.rename r) ∧
          N.SatisfiesIdentity (t.rename l) (t.rename r)

def absorbsWithType :=
  ∀ {S : Signature.{s}} {A : Type u} {n : Nat}, Algebra S A → Set A → Term S (Fin n) → Prop

def absorbsWith (M : Algebra S A) (U : Set A) (t : Term S (Fin n)) : Prop :=
  0 < n ∧
    ∀ (i : Fin n) (a : Fin n → A), (∀ j : Fin n, j ≠ i → a j ∈ U) → t.eval M a ∈ U

def absorberType := ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Set A → Prop

def absorbs (M : Algebra S A) (U : Set A) : Prop :=
  IsSubuniverse M U ∧ U.Nonempty ∧ ∃ (n : Nat) (t : Term S (Fin n)), absorbsWith M U t

def minimalAbsorber (M : Algebra S A) (U : Set A) : Prop :=
  absorbs M U ∧ ∀ V : Set A, V ⊆ U → absorbs M V → U ⊆ V

def absorbsUniv : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A] (M : Algebra S A), absorbs M Set.univ

def blockOperationType :=
  ∀ {A : Type u} {m n : Nat},
    ((Fin m → A) → A) → ((Fin n → A) → A) → (Fin (m * n) → A) → A

def blockOperation (f : (Fin m → A) → A) (g : (Fin n → A) → A)
    (a : Fin (m * n) → A) : A :=
  f (fun i => g (fun j => a (finProdFinEquiv (i, j))))

def blockTermType :=
  ∀ {S : Signature.{s}} {m n : Nat},
    Term S (Fin m) → Term S (Fin n) → Term S (Fin (m * n))

def blockTerm (p : Term S (Fin m)) (q : Term S (Fin n)) : Term S (Fin (m * n)) :=
  p.subst (fun i => q.rename (fun j => finProdFinEquiv (i, j)))

def evalBlockTerm : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {m n : Nat} (M : Algebra S A)
    (p : Term S (Fin m)) (q : Term S (Fin n)) (a : Fin (m * n) → A),
      (blockTerm p q).eval M a = blockOperation (fun x => p.eval M x) (fun y => q.eval M y) a

def minorType :=
  ∀ {A : Type u} {m n : Nat}, ((Fin m → A) → A) → ((Fin n → A) → A) → Prop

def minor (f : (Fin m → A) → A) (g : (Fin n → A) → A) : Prop :=
  ∃ σ : Fin n → Fin m, ∀ a : Fin m → A, f a = g (fun i => a (σ i))

def outerMinor : Prop :=
  ∀ {A : Type u} {m n : Nat} (f : (Fin m → A) → A) {g : (Fin n → A) → A},
    Tame.TaylorIdentitySpec.idempotentOperation g → minor f (blockOperation f g)

def innerMinor : Prop :=
  ∀ {A : Type u} {m n : Nat} {f : (Fin m → A) → A} (g : (Fin n → A) → A),
    Tame.TaylorIdentitySpec.idempotentOperation f → minor g (blockOperation f g)

def compatibilityType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v},
    Algebra S A → Algebra S B → Set (A × B) → Prop

def compatible (M : Algebra S A) (N : Algebra S B) (R : Set (A × B)) : Prop :=
  IsSubuniverse (M.prod N) R

def rightNeighborsType := ∀ {A : Type u} {B : Type v}, Set (A × B) → Set A → Set B

def rightNeighbors (R : Set (A × B)) (U : Set A) : Set B :=
  {b | ∃ a ∈ U, (a, b) ∈ R}

def leftNeighborsType := ∀ {A : Type u} {B : Type v}, Set (A × B) → Set B → Set A

def leftNeighbors (R : Set (A × B)) (V : Set B) : Set A :=
  {a | ∃ b ∈ V, (a, b) ∈ R}

def relationPredicateType := ∀ {A : Type u} {B : Type v}, Set (A × B) → Prop

def subdirect (R : Set (A × B)) : Prop :=
  Function.Surjective (fun z : R => z.val.1) ∧ Function.Surjective (fun z : R => z.val.2)

def subdirectIff : Prop :=
  ∀ {A : Type u} {B : Type v} (R : Set (A × B)), subdirect R ↔
    (∀ a : A, ∃ b : B, (a, b) ∈ R) ∧ (∀ b : B, ∃ a : A, (a, b) ∈ R)

def bipartiteGraphType := ∀ {A : Type u} {B : Type v}, Set (A × B) → SimpleGraph (A ⊕ B)

def bipartiteGraph (R : Set (A × B)) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b => (a, b) ∈ R
    | .inr b, .inl a => (a, b) ∈ R
    | _, _ => False
  symm := ⟨by
    intro a b
    cases a <;> cases b <;> exact id⟩
  loopless := ⟨by
    intro a
    cases a <;> exact id⟩

def linked (R : Set (A × B)) : Prop :=
  (bipartiteGraph R).Connected

end TopicsUA.CSP.AbsorptionSpec
