import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace OrdinaryV89.LCompactSpec

/-- A common zero-free width at bounded height for the two exceptional
primitive characters. The level-one pole is excluded. -/
def exceptionalZeroFreeStrip : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (s : ℂ),
      sexticExceptional ψ s.im → 1 - δ < s.re →
      (q ≠ 1 ∨ s ≠ 1) → ψ.LFunction s ≠ 0

end OrdinaryV89.LCompactSpec
