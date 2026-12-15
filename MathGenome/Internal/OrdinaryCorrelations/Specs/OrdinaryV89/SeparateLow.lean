import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs

open Filter LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.SeparateLowSpec

noncomputable section

/-- The prime correlation in the low-frequency part of the separation argument. -/
def primeCorrelation (X : ℝ) (a b : ModelPair) : ℝ :=
  ∑ p ∈ primesUpTo X,
    (characterSequence a.xi.character p * conjugate (characterSequence b.xi.character p) *
      archimedeanTwist (a.tau - b.tau) p).re / (p : ℝ)

def IsLowSeparatedPair (X : ℝ) (a b : ModelPair) : Prop :=
  ModelSpec.AdmissiblePair X a ∧ ModelSpec.AdmissiblePair X b ∧
    (a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) ∧
    |a.tau - b.tau| ≤ Real.exp (modelLog X ^ (1 / 3 : ℝ))

def primeCorrelationBound : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair, IsLowSeparatedPair X a b →
    primeCorrelation X a b ≤ (1 / 3 : ℝ) * modelLogLog X + C

def separation : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 100 ∧
    ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair, IsLowSeparatedPair X a b →
      20 * γ * modelLogLog X ≤
        roughDistanceSq X (modelCutoff X) (characterTwist a.xi.character a.tau)
          b.xi.character b.tau

end

end OrdinaryV89.SeparateLowSpec
