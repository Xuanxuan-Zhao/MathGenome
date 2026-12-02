import Mathlib.Data.Nat.Prime.Defs
import Mathlib.SetTheory.Cardinal.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

namespace TopicsUA.CSP.FinitePrimeCyclicTermsSpec

open UniversalAlgebra

universe s u

/-- The prime-arity assertion of CS15. The basic operations have positive
arity as in the section on absorption and cyclic terms. -/
def existsCyclicTermOfPrimeArity : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
    (M : Algebra S A) {p : ℕ},
    AbsorptionSpec.idempotentAlgebra M →
    (∃ (n : ℕ) (t : Term S (Fin n)), Tame.TaylorIdentitySpec.taylorTerm M t) →
    p.Prime → Nat.card A < p →
    ∃ c : Term S (Fin p), OperationIdentitiesSpec.cyclic (fun a => c.eval M a)

end TopicsUA.CSP.FinitePrimeCyclicTermsSpec
