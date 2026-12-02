import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicEndpointRelations

namespace TopicsUA.CSP.CyclicOverlapLoopSpec

open UniversalAlgebra CyclicObstructionSpec

universe s u

/-- The overlap step of CS15 propagates the diagonal minimal-absorber invariant. -/
def diagonalInvariantNext : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {p n : ℕ}
    {M : Algebra S A} {R : Set (Fin p → A)} (hR : Obstruction M R),
    M.IsSimple →
    (∃ k : ℕ, ∃ t : Term S (Fin k), Tame.TaylorIdentitySpec.taylorTerm M t) →
    0 < n → ∀ (h : n + 1 ≤ p),
      diagonalInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h) →
      rectangleInvariant hR.subuniverse (Nat.le_trans (Nat.le_succ n) h) →
      rectangleInvariant hR.subuniverse h →
      diagonalInvariant hR.subuniverse h

end TopicsUA.CSP.CyclicOverlapLoopSpec
