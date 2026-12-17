import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.OldPrimes
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointPartitions
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TwistLimits

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.MovingStageSpec

open ShiftSpec ResidueSpec PolynomialSpec NoiseSpec LargeFactorsSpec
open ShiftLimits.ProcessSpec (iid)

noncomputable section

/-- The completely multiplicative ideal assignment, before restoring the old primes. -/
def idealPhase (K : PartSize → Circle) (χ : ModelCharacter) (w : Phase)
    (N : Positive) (t : ℝ) : Phase :=
  characterStar χ * w * twist t * stepPhase K N

/-- The noise word is independent of the whole polynomial and residue sample. -/
def modelInput (K : PartSize → Circle) (d : Positive) (β : ℝ) :
    ProbabilityMeasure (Path Circle × TwistLimitsSpec.Observation) :=
  ⟨((iid (stepNoiseLaw K)) : Measure (Path Circle)).prod
      (TwistLimitsSpec.withResidues (polynomialPhasePositionLaw d β) : Measure _),
    inferInstance⟩

/-- A sample consists of the initial residue, the position used in the leading
phase coefficient, and the product of the local, polynomial and noise words. -/
def modelLaw (K : PartSize → Circle) (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) : MarkedLaw Circle :=
  (modelInput K d β).map fun x =>
    (x.2.2, x.2.1.1, fun h =>
      ResidueSpec.localFactorPath χ w x.2.2 h * x.2.1.2 h * x.1 h)

abbrev idealPhaseType := type_of% @idealPhase
abbrev modelInputType := type_of% @modelInput
abbrev modelLawType := type_of% @modelLaw

def rotationStatement : Prop :=
  ∀ (K : PartSize → Circle) (χ : ModelCharacter) (w : Phase) (d : Positive)
    (β : ℝ) (c : Circle),
    (modelLaw K χ w d β).map (fun x => (x.1, x.2.1, fun h => c * x.2.2 h)) =
      modelLaw K χ w d β

def convergenceStatement : Prop :=
  ∀ (K : PartSize → Circle), IsIntervalStepMark K →
    ∀ (χ : ModelCharacter) (w : Phase), ResidueSpec.AdmissiblePhase w →
      ∀ (d : Positive) (β : ℝ) (N : ℕ → Positive) (t : ℕ → ℝ),
        TwistLimitsSpec.CutoffsDiverge N →
        HasPolynomialScale d β N t →
        IsMarkedShiftLimitAlong (fun j => (idealPhase K χ w (N j) (t j)).circleExtend)
          N (modelLaw K χ w d β)

/-- The finite tests may use the full initial residue and position. The
condition in the word variable includes the mixed character tests with
bounded continuous weights in those two marks. -/
def restorationStatement : Prop :=
  ∀ (K : PartSize → Circle), IsIntervalStepMark K →
    ∀ (χ : ModelCharacter) (w : Phase), ResidueSpec.AdmissiblePhase w →
      ∀ (d : Positive) (β : ℝ) (B : ℕ) (old : ℕ → Circle)
        (H : Finset ℤ) (m : ℕ)
        (g : Fin m → BoundedContinuousFunction (ProfiniteInt × ℝ × Path Circle) ℝ)
        (A : ℝ), 0 ≤ A →
        (∀ i z u x y, |g i (z, u, x) - g i (z, u, y)| ≤
          A * ∑ h ∈ H, ‖(x h : ℂ) - (y h : ℂ)‖) →
        ∀ ε η : ℝ, 0 < ε → 0 < η →
          ∃ τ L : ℝ, 0 < τ ∧ τ ≤ η ∧ 0 < L ∧
            ∀ᶠ N : Positive in atTop, B ≤ (N : ℕ) ∧
              ∃ t : ℝ, OldPrimesSpec.targetTime d β (1 / 2) N - L < t ∧
                t ≤ OldPrimesSpec.targetTime d β (1 / 2) N ∧
                OldPrimesSpec.discrepancy B old
                  (fun p => characterStar χ p * w p * twist t p) < τ ∧
                ∀ future : ℕ → Circle, ∃ actual : Phase,
                  (∀ p : ℕ, p.Prime → p ≤ B → actual p = old p) ∧
                  (∀ p : ℕ, p.Prime → B < p → p ≤ (N : ℕ) →
                    actual p = idealPhase K χ w N t p) ∧
                  (∀ p : ℕ, p.Prime → N.val < p → actual p = future p) ∧
                  ∀ i, |(∫ x, g i x ∂(markedEmpiricalLaw actual.circleExtend N : Measure _)) -
                    ∫ x, g i x ∂(modelLaw K χ w d β : Measure _)| < ε

end
end ComplexShiftLimits.MovingStageSpec
