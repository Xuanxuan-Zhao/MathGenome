import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AArrayData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates

namespace ArithmeticShiftLaws.A2InverseSpec

open AArrayDataSpec APhaseEstimatesSpec CharacterPhaseSpec CoreSpec

/-- Corollary MA.2 for zero-extended phases at the original cutoff.
The bounds are uniform over the rows and all weights of the prescribed period. -/
def weightedInverseStatement : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℤ) (d : ℕ+) (δ : ℝ),
    1 ≤ k → Function.Injective h → 0 < δ →
    ∃ (C : ℝ) (N₀ : ℕ+), 0 < C ∧
      ∀ (N : ℕ) (ψ : PeriodicWeight d) (f : Fin k → CompletePhase),
        (N₀ : ℕ) ≤ N →
        δ ≤ ‖weightedCorrelation N ψ h (fun i n => (f i n : ℂ))‖ →
        ∀ i : Fin k, ∃ (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ)) (t : ℝ),
          IsPrimitiveCharacter χ ∧ ((q : ℕ) : ℝ) ≤ C ∧
          |t| ≤ C * (N : ℝ) ^ (max 2 k) ∧
          primeDistance N (fun n => f i n) (fun n => (characterStar χ * twist t) n) ≤ C

/-- Estimate (I) for the circle extension and arbitrary one-bounded periodic weights. -/
def phaseInverseStatement : Prop := PhaseInverseEstimate

end ArithmeticShiftLaws.A2InverseSpec
