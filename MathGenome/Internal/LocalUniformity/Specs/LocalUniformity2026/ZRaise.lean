import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LocalUniformity.Eisenstein.ZRaiseSpec

open SieveNormSpec

/-- An enlargement of the row scale at least a fixed power of (2MN) and at
most polynomial in (2MN) controls the original squared operator bound.
The comparison interval has fixed positive endpoints relative to the new
scale. The witness (L) gives the maximum-bound formulation up to the
constant in the inequality. -/
def raiseStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
    ValidExclusions moduli S →
    ∀ (η C : ℝ), 0 < η →
      ∃ R : CompactRatios, ∃ K : ℝ, 0 < K ∧
        ∀ M N M' : ℝ, 1 ≤ M → 1 ≤ N →
          M * (2 * M * N) ^ η ≤ M' → M' ≤ (2 * M * N) ^ C →
          ∃ L : ℝ, 1 ≤ L ∧ InCompactBand R M' L ∧
            sieveBoundValue S M N ≤ K * sieveBoundValue S L N

end LocalUniformity.Eisenstein.ZRaiseSpec
