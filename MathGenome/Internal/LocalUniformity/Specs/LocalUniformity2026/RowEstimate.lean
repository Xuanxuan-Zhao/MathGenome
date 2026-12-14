import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rows

namespace LocalUniformity.Eisenstein.RowEstimateSpec

open RowsSpec FixedSpec

/-- The row-energy estimate with an arbitrary positive loss exponent.
The derivative order is chosen using only the gap and the scale exponent. -/
def rowEstimateStatement : Prop :=
  ∀ (κ C₀ : ℝ), 0 < κ → 1 ≤ C₀ →
    ∃ j : ℕ, ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer))
      (S : Set (Ideal Integer)) (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      ValidExclusions moduli S → AdmissibleModulus moduli S M →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (ξ : Character M hm) (W : ℝ → ℂ), smoothSupported I W →
        ∀ (B D H X F : ℝ), 0 ≤ B → HasCjBound j Set.univ W B →
          2 ≤ D → 1 ≤ H → 1 ≤ X → 1 ≤ F →
          X * F ≤ D ^ C₀ → H ≤ X * F * D ^ (-κ) →
          energyValue S ξ W I.upper H X F ≤ C * D ^ ε * (X * F) * B ^ 2

end LocalUniformity.Eisenstein.RowEstimateSpec
