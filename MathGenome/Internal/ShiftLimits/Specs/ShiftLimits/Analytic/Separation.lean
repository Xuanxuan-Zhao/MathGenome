import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model

open Filter LocalUniformity
open scoped BigOperators

namespace ShiftLimits.Analytic.SeparationSpec

/-- Lemma 36.2 and the close-pair consequence. The cutoff in `X` is uniform
over the primitive twists and the common one-bounded input. -/
def separationStatement : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 100 ∧
    ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair,
      ModelSpec.AdmissiblePair X a → ModelSpec.AdmissiblePair X b →
      ((a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) →
        20 * γ * modelLogLog X ≤
          roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
            b.xi.character b.tau) ∧
      (∀ f : ArithmeticSequence, OneBounded f →
        roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ 2 * γ * modelLogLog X →
        roughDistanceSq X (modelCutoff X) f b.xi.character b.tau ≤ 2 * γ * modelLogLog X →
        roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
          b.xi.character b.tau ≤ 8 * γ * modelLogLog X ∧
        a.xi = b.xi ∧ |a.tau - b.tau| < 1)

/-- The upper bound for the full prime reciprocal correlation at low relative height. -/
def primeCorrelationBoundStatement : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair,
    ModelSpec.AdmissiblePair X a → ModelSpec.AdmissiblePair X b →
    (a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) →
    |a.tau - b.tau| ≤ Real.exp (modelLog X ^ (1 / 3 : ℝ)) →
    (∑ p ∈ primesUpTo X,
      (characterSequence a.xi.character p * conjugate (characterSequence b.xi.character p) *
        archimedeanTwist (a.tau - b.tau) p).re / (p : ℝ)) ≤
      (1 / 3 : ℝ) * modelLogLog X + C

end ShiftLimits.Analytic.SeparationSpec
