import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! Independent specifications for CS10. -/

namespace TopicsUA.CSP.FullOutputTermsSpec

open UniversalAlgebra

universe s u v

def fullOutputType :=
  ∀ {S : Signature.{s}} {A : Type u} {n : Nat}, Algebra S A → Term S (Fin n) → Prop

def fullOutput {S : Signature.{s}} {A : Type u} {n : Nat}
    (M : Algebra S A) (t : Term S (Fin n)) : Prop :=
  0 < n ∧ ∀ (i : Fin n) (a b : A), ∃ x : Fin n → A, x i = a ∧ t.eval M x = b

def existsFullOutputTerm : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] (M : Algebra S A),
    AbsorptionSpec.idempotentAlgebra M →
    (∃ (n : Nat) (t : Term S (Fin n)), Tame.TaylorIdentitySpec.taylorTerm M t) →
    (∀ U : Set A, AbsorptionSpec.absorbs M U → U = Set.univ) →
    ∃ (n : Nat) (t : Term S (Fin n)), fullOutput M t

def existsCommonFullOutputTerm : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (M : Algebra S A) (N : Algebra S B),
    AbsorptionSpec.idempotentAlgebra M → AbsorptionSpec.idempotentAlgebra N →
    AbsorptionSpec.commonTaylor M N →
    (∀ U : Set A, AbsorptionSpec.absorbs M U → U = Set.univ) →
    (∀ V : Set B, AbsorptionSpec.absorbs N V → V = Set.univ) →
    ∃ (n : Nat) (t : Term S (Fin n)), fullOutput M t ∧ fullOutput N t

end TopicsUA.CSP.FullOutputTermsSpec
