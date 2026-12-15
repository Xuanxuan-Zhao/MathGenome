import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.GramBound

open scoped BigOperators

namespace OrdinaryV89.PrimeListSpec

/-- The unrestricted bound (primegram) of Theorem 28.1. -/
abbrev primeGramStatement : Prop := GramBoundSpec.primeGramStatement

/-- The normalized list bound (rr-table), uniform in the modulus, scale, height,
list, endpoints, and the single coefficient vector shared by every twist. -/
def sparsePrimeListStatement : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ 2 ≤ P₀ ∧
    ∀ (q : ℕ) [NeZero q] (P V : ℝ) (J : ℕ)
      (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ),
      P₀ ≤ P → TwistList V χ t → SparseTwistList P q J V →
        (J : ℝ) * kernelError P q V ≤ P ∧
        ∀ (left right : Bool) (c : ℕ → ℂ),
          (∀ p ∈ primeBand P left right, ‖c p‖ ≤ 1) →
          (∑ j, ‖bandAverage P left right c (χ j) (t j)‖ ^ 2) ≤ C

end OrdinaryV89.PrimeListSpec
