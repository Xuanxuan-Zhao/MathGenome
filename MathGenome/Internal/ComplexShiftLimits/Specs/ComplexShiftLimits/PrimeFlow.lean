import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.PrimeFlow

open MeasureTheory Set
open scoped ENNReal

namespace ComplexShiftLimits.PrimeFlowSpec

/-- For a fixed open box, the same positive lower fraction and interval length
work for all independent rotations of its sides and all starting times. -/
def uniformBoxFraction : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ (U : P → Set Circle), (∀ p, IsOpen (U p)) → (∀ p, (U p).Nonempty) →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ (A L : ℝ), L₀ ≤ L → ∀ z : P → Circle,
          ENNReal.ofReal (c * L) ≤
            volume {t ∈ Ioo A (A + L) | ∀ p : P,
              z p * ShiftLimits.PrimeFlowSpec.curve P t p ∈ U p}

/-- Every nonempty open box is visited within each sufficiently long interval. -/
def visitsBox : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∀ (U : P → Set Circle), (∀ p, IsOpen (U p)) → (∀ p, (U p).Nonempty) →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (A L : ℝ), L₀ ≤ L →
        ∃ t ∈ Ioo A (A + L), ∀ p : P, ShiftLimits.PrimeFlowSpec.curve P t p ∈ U p

end ComplexShiftLimits.PrimeFlowSpec
