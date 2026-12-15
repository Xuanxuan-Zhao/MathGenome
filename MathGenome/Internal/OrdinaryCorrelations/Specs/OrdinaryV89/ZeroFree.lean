import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LContinuation
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LDisc

namespace OrdinaryV89.ZeroFreeSpec

/-- Theorem 1.14: a uniform strip for all positive levels, the principal pole,
and the larger explicit disc for the specified primitive pairs. -/
def zeroFreeStrip : Prop :=
  (∃ Δ : ℝ, 0 < Δ ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 - Δ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0) ∧
  LContinuationSpec.principalPole ∧
  LDiscSpec.discNonvanishing

end OrdinaryV89.ZeroFreeSpec
