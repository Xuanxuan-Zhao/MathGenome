import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BandDetection

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace ArithmeticShiftLaws.DetectSlopeSpec

open CoreSpec BinExperimentSpec FrequencySetSpec BandDetectionSpec BalancedColour.Specs

noncomputable section

/-- Squared prime distance in a single colour. -/
def primeDistanceSq (Q : Finset ℕ) (y : ℕ → ℝ) (t v : ℝ) : ℝ :=
  ∑ p ∈ Q, ‖Complex.exp ((t * y p - v * Real.log p : ℝ) * Complex.I) - 1‖ ^ 2 / (p : ℝ)

abbrev primeDistanceSqType := type_of% primeDistanceSq

/-- Bounded frequency detection on a set of frequencies of measure proportional to the small-ball probability. -/
def detectSlopeStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (w : ℝ → ℝ), IsBinWindow w →
    ∀ (δ : ℝ), 0 < δ → ∀ (k : ℕ), 0 < k →
    ∀ (α R C : ℝ), 0 < α → α < 1 / 4 → 0 ≤ C →
    ∃ T K : ℝ, 0 < T ∧ 0 < K ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ (D : Finset ℕ),
      (∀ p ∈ D, p.Prime ∧ p ≤ N) → bandMass D ≤ R →
      ∀ (colour : primePool N α D → Fin k),
      (∀ (i : Fin k) (x : ℝ), 1 ≤ x →
        |ColourBlock.Specs.discrepancy colour i (ColourBlock.Specs.initialWeight x)| ≤ C) →
      ∀ (i : Fin k) (d : ℕ) (labels : ℕ → EuclideanSpace ℝ (Fin d))
        (u : EuclideanSpace ℝ (Fin d)) (η : ℝ), 0 < η →
      let P := primePool N α D
      let Q := colourPrimes colour i
      let Y := scaledContribution P labels u η
      let y (p : ℕ) := ⟪u, labels p⟫_ℝ / η
      ENNReal.ofReal δ ≤ smallBall Q w Y →
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (-1) 1 ∧
        ENNReal.ofReal (c * δ) ≤ volume E ∧
        ∀ t ∈ E, c * δ ≤ phaseEnergy Q w Y t ∧
          ∃ v : ℝ, |v| ≤ T ∧ 0 < ‖jointCharacteristic Q Y t v‖ ∧
            primeDistanceSq Q y t v ≤ -2 * Real.log ‖jointCharacteristic Q Y t v‖ ∧
            -2 * Real.log ‖jointCharacteristic Q Y t v‖ ≤ K

end
end ArithmeticShiftLaws.DetectSlopeSpec
