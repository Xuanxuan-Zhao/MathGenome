import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Width

namespace LocalUniformity.ResultZSpec

/-- The L-function continues the Dirichlet series and is holomorphic off its possible pole. -/
def continuationStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ s : ℂ, 1 < s.re → χ.LFunction s = LSeries (χ ·) s) ∧
    (∀ s : ℂ, 0 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DifferentiableAt ℂ χ.LFunction s)

/-- Result Z at the common width (1/48), including modulus one. -/
def nonvanishingStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 - WidthSpec.delta < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      χ.LFunction s ≠ 0

/-- The same zero-free assertion at every smaller positive width. -/
def nonvanishingOfWidthStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, 1 - Δ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- Positivity of the prime-kernel parameter and its value at the full width. -/
def widthParametersStatement : Prop :=
  (∀ Δ : ℝ, 0 < Δ → 0 < WidthSpec.rho0 Δ) ∧
    WidthSpec.rho0 WidthSpec.delta = 1 / 96

end LocalUniformity.ResultZSpec
