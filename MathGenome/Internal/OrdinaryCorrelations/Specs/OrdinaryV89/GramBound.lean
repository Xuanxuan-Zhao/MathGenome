import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs

open scoped BigOperators

namespace OrdinaryV89.GramBoundSpec

/-- The unrestricted list estimate in (primegram). The coefficient norm only
uses the primes up to (3P), which contain the support of the vectors. -/
def primeGramStatement : Prop :=
  ∀ Φ : ℝ → ℝ, GramCutoff Φ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (P V : ℝ) (J : ℕ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) (a : ℕ → ℂ),
        2 ≤ P → TwistList V χ t →
        (∑ j, ‖primeInner P a (primeVector Φ P (χ j) (t j))‖ ^ 2) ≤
          C * (P + (J : ℝ) * kernelError P q V) *
            (∑ p ∈ LocalUniformity.primesUpTo (3 * P), ‖a p‖ ^ 2)

end OrdinaryV89.GramBoundSpec
