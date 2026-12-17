import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Approximation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TwistLimits

open Filter
open scoped Topology

namespace ComplexShiftLimits.PrimeExtractionSpec

open ShiftSpec ResidueSpec ApproximationSpec PolynomialSpec

/-- A convergent bounded frequency gives exact pretence at the limiting frequency.
The deterministic centre is extracted using that frequency. -/
def fixedStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter) (t : ℕ → ℝ) (s : ℝ),
    IsFixedCharacterApproximation v N χ t → Tendsto t atTop (𝓝 s) →
    ∃ (w : Phase) (η : Circle) (σ : ℕ → ℕ),
      StrictMono σ ∧ IsExactPretence v χ w s ∧
      Tendsto (fun j => centreRotation w (N (σ j) : ℕ) * twist s (N (σ j) : ℕ))
        atTop (𝓝 η)

/-- The prime ratios have a common subsequence. Their multiplicative extension is
admissible and removing it leaves both residual prime conditions.
Any already established frequency scale is preserved by the subsequence. -/
def ratioStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter) (t : ℕ → ℝ),
    IsFixedCharacterApproximation v N χ t →
    ∃ (w : Phase) (η : Circle) (σ : ℕ → ℕ),
      StrictMono σ ∧ AdmissiblePhase w ∧
      (∀ p : Nat.Primes, Tendsto
        (fun j => v p.val / (characterStar χ p.val * twist (t (σ j)) p.val))
        atTop (𝓝 (w p.val))) ∧
      ShiftLimits.Phase.RowConditions (fun j => (N (σ j) : ℕ))
        (movingResidual v χ w (t ∘ σ)) ∧
      Tendsto (fun j => centreRotation w (N (σ j) : ℕ)) atTop (𝓝 η)

/-- The bounded and moving alternatives for any approximated fixed phase. -/
def extractionStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter) (t : ℕ → ℝ),
    IsFixedCharacterApproximation v N χ t →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsFixedCharacterApproximation v (N ∘ σ) χ (t ∘ σ) ∧
      ((∃ (s : ℝ) (w : Phase) (η : Circle),
        Tendsto (t ∘ σ) atTop (𝓝 s) ∧ IsExactPretence v χ w s ∧
        Tendsto (fun j => centreRotation w (N (σ j) : ℕ) * twist s (N (σ j) : ℕ))
          atTop (𝓝 η)) ∨
      (∃ (d : Positive) (β : ℝ) (w : Phase) (η : Circle),
        HasPolynomialScale d β (N ∘ σ) (t ∘ σ) ∧ AdmissiblePhase w ∧
        (∀ p : Nat.Primes, Tendsto
          (fun j => v p.val / (characterStar χ p.val * twist (t (σ j)) p.val))
          atTop (𝓝 (w p.val))) ∧
        ShiftLimits.Phase.RowConditions (fun j => (N (σ j) : ℕ))
          (movingResidual v χ w (t ∘ σ)) ∧
        Tendsto (fun j => centreRotation w (N (σ j) : ℕ)) atTop (𝓝 η)))

end ComplexShiftLimits.PrimeExtractionSpec
