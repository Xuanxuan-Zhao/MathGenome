import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStepExpansion
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStepBandEstimate

namespace LocalUniformity.Eisenstein.SieveStepErrorSumSpec

open SieveKernelSpec SieveNormSpec SieveStepExpansionSpec SieveStepBandEstimateSpec

/-- Summed off-diagonal estimate in a single residue class after the small
squarefree parts have been removed from the weighted row sum. -/
def offDiagonalBoundStatement : Prop :=
  ∀ (W : ℝ → ℝ), IsWeight W →
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
    ValidExclusions moduli S → ∀ β : ℝ, 1 < β → β ≤ 2 → InductionBound S β →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {M N : ℝ}, 1 ≤ N → N ≤ M → 1 ≤ squarefreeCutoff M N →
    ∀ (cols : Finset (Band S N)) (z : Band S N → ℂ),
      (∀ i ∈ cols, ∀ j ∈ cols, QuadraticSpec.residue 4 (normalizedGenerator i.val) =
        QuadraticSpec.residue 4 (normalizedGenerator j.val)) →
      ‖offDiagonal W M N cols z‖ ≤
        C * (2 * M * N) ^ ε * (M + Real.sqrt M * (squarefreeCutoff M N) ^ (β - 1 / 2)) *
          ∑ i ∈ cols, ‖z i‖ ^ 2

end LocalUniformity.Eisenstein.SieveStepErrorSumSpec
