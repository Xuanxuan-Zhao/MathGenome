import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TaylorIdentity
import Mathlib.Data.Quot
import Mathlib.Data.Finset.Defs

namespace TopicsUA.Tame

open UniversalAlgebra

universe s w u

variable {S : Signature.{s}} (K : SetAlgClass.{s, w} S)

/-- Representatives of the positive-arity idempotent term operations of a class. -/
def IdempotentTerm (n : Nat) :=
  {t : Term S (Fin n) // TaylorIdentitySpec.idempotentTermIn K t}

/-- Representatives are equivalent exactly when their terms agree in every member. -/
def idempotentTermSetoid (n : Nat) : Setoid (IdempotentTerm K n) where
  r t u := K.SatisfiesIdentity t.val u.val
  iseqv :=
    ⟨fun _ _ _ _ => rfl,
      fun h B hB a => (h B hB a).symm,
      fun h₁ h₂ B hB a => (h₁ B hB a).trans (h₂ B hB a)⟩

/-- One operation class for each common term operation at the declared arity. -/
def IdempotentTermClass (n : Nat) := Quotient (idempotentTermSetoid K n)

/-- The symbols are the equational classes of positive-arity idempotent terms. -/
def idempotentTermSignature : Signature.{s} where
  Symbol := Σ n : Nat, IdempotentTermClass K n
  arity := Sigma.fst

/-- The expansion by the common idempotent term operations, interpreted in an algebra.
In members of the class the evaluation is independent of the representative. -/
noncomputable def idempotentTermAlgebra {A : Type u} (M : Algebra S A) :
    Algebra (idempotentTermSignature K) A where
  op σ a := (Quotient.out σ.2).val.eval M a

/-- The designated symbol for projection to a given coordinate. -/
def idempotentProjection {n : Nat} (i : Fin n) : IdempotentTermClass K n :=
  Quotient.mk (idempotentTermSetoid K n)
    ⟨.var i, ⟨Nat.zero_lt_of_lt i.isLt, fun _ _ _ => rfl⟩⟩

/-- An interpretation by projections selects a coordinate for every symbol. -/
def ProjectionAssignment := ∀ (n : Nat), IdempotentTermClass K n → Fin n

/-- The algebra on the two-element set determined by a projection assignment. -/
def projectionAlgebra (pick : ProjectionAssignment K) :
    Algebra (idempotentTermSignature K) Bool where
  op σ a := a (pick σ.1 σ.2)

/-- An equation between idempotent term-operation symbols is valid if its
interpretations agree in each member of the original class. -/
def ValidIdempotentIdentity (e : ContextualIdentity (idempotentTermSignature K)) : Prop :=
  ∀ B, K B → (idempotentTermAlgebra K B.algebra).SatisfiesContextualIdentity e

namespace FiniteProjectionAssignmentsSpec

/-- The finite-family part of TC11. It applies to any class without a Taylor term.
The returned assignment fixes every original projection and satisfies the full
equations, with arbitrary compositions of symbols on either side. -/
def finiteProjectionAssignments : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S),
    (¬ ∃ (n : Nat) (t : Term S (Fin n)), TaylorIdentitySpec.taylorTermIn K t) →
    ∀ E : Finset (ContextualIdentity (idempotentTermSignature K)),
      (∀ e ∈ E, ValidIdempotentIdentity K e) →
      ∃ pick : ProjectionAssignment K,
        (∀ (n : Nat) (i : Fin n), pick n (idempotentProjection K i) = i) ∧
        ∀ e ∈ E, (projectionAlgebra K pick).SatisfiesContextualIdentity e

end FiniteProjectionAssignmentsSpec
end TopicsUA.Tame
