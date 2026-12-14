import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCompleted
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.Finprod

namespace LocalUniformity.Eisenstein.CompletedSquareSpec

open CompletedSpec

noncomputable section

/-- Nonzero elements in the closed norm range, with all unit associates counted. -/
abbrev Rows (H : ℝ) := {k : NonzeroElement // normSquared (embedding k.val) ≤ H}

def mass {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (f : GoodIdeal S) {R : CompactRatios} (V : Test R) (X : PositiveScale) (H : ℝ) : ℝ :=
  ∑ᶠ k : Rows H, ‖tValue D ξ k.val f V X‖ ^ 2

/-- Lemma L.1 with the test bound made homogeneous. The interval and the character
are fixed while the row bound, scale and good twisting ideal vary. -/
def completedSquareStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (R : CompactRatios) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (f : GoodIdeal S) (H : ℝ), 1 ≤ H →
      ∀ (X : PositiveScale) (V : Test R) (K : ℝ), 0 ≤ K →
        (∀ j : ℕ, j ≤ 40 → ∀ x : ℝ, ‖iteratedDeriv j V.val x‖ ≤ K) →
        mass D ξ f V X H ≤
          C * (2 + X.val + X.val⁻¹ + H + (idealNorm f.val : ℝ)) ^ ε *
            (H + H ^ 2 * (idealNorm f.val : ℝ) / X.val) * K ^ 2

end
end LocalUniformity.Eisenstein.CompletedSquareSpec
