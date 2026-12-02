import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SmoothWalks

namespace TopicsUA.CSP.CompatibleLoopSpec

open UniversalAlgebra SmoothWalks.Spec

universe s u

/-- A weak component with a closed walk of algebraic length one contains a loop. -/
def loopInComponent : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A}
    {E : A → A → Prop}, AbsorptionSpec.idempotentAlgebra M →
      (∃ (n : ℕ) (t : Term S (Fin n)), Tame.TaylorIdentitySpec.taylorTerm M t) →
      AbsorptionSpec.compatible M M {p | E p.1 p.2} → smooth E →
      ∀ {a : A} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
        ∃ x ∈ weakComponent E a, E x x

/-- If the component contains an absorber, a loop can be found in a minimal
absorber of the ambient algebra contained in that component. -/
def loopInMinimalAbsorber : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A}
    {E : A → A → Prop}, AbsorptionSpec.idempotentAlgebra M →
      (∃ (n : ℕ) (t : Term S (Fin n)), Tame.TaylorIdentitySpec.taylorTerm M t) →
      AbsorptionSpec.compatible M M {p | E p.1 p.2} → smooth E →
      ∀ {a : A} {q : Word}, algebraicLength q = 1 → wordWalk E q a a →
      ∀ {I : Set A}, AbsorptionSpec.absorbs M I → I ⊆ weakComponent E a →
        ∃ J : Set A, AbsorptionSpec.minimalAbsorber M J ∧ J ⊆ weakComponent E a ∧
          ∃ x ∈ J, E x x

end TopicsUA.CSP.CompatibleLoopSpec
