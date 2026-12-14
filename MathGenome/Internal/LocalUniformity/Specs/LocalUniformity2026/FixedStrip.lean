import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace LocalUniformity.Eisenstein.FixedStripSpec

/-- Every primitive Dirichlet L-function is nonzero in the common open strip,
away from its possible pole. -/
def nonvanishingStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, (47 / 48 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      χ.LFunction s ≠ 0

end LocalUniformity.Eisenstein.FixedStripSpec
