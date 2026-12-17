import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FourierTests

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.WindowIndependenceSpec

noncomputable section

abbrev haarWindow (H : Finset ℤ) : Measure (H → Circle) :=
  Measure.pi (fun _ : H => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle))

abbrev markedHaarWindow (H : Finset ℤ) : Measure (ResidueSpec.ProfiniteInt × ℝ × (H → Circle)) :=
  ResidueSpec.residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
    (haarWindow H))

def polynomialWindow : Prop :=
  ∀ (d : ShiftSpec.Positive) (β u : ℝ) (H : Finset ℤ), H.card ≤ (d : ℕ) →
    (PolynomialSpec.lowerAngleLaw d : Measure _).map
      (fun θ => H.restrict (PolynomialSpec.polynomialPhasePath d β u θ)) = haarWindow H

def poweredWindow : Prop :=
  ∀ χ w (d : ShiftSpec.Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle)
    (H : Finset ℤ), H.card ≤ (d : ℕ) →
    (PhaseModelSpec.poweredPhaseMarkedLaw χ w
      (PolynomialSpec.polynomialPhasePositionLaw d β) ρ : Measure _).map
      (fun x : PhaseModelSpec.MarkedPhaseSample => (x.1, x.2.1, H.restrict x.2.2)) = markedHaarWindow H

def movingWindow : Prop :=
  ∀ r χ w (d : ShiftSpec.Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle)
    (H : Finset ℤ), H.card ≤ (d : ℕ) →
    (PhaseModelSpec.phaseModelMarkedLaw (.moving r χ w d β ρ) : Measure _).map
      (fun x : PhaseModelSpec.MarkedPhaseSample => (x.1, x.2.1, H.restrict x.2.2)) = markedHaarWindow H

def movingConvergence : Prop :=
  ∀ (r : ℕ → ShiftSpec.Positive) (χ : ℕ → ResidueSpec.ModelCharacter)
    (w : ℕ → ShiftSpec.Phase) (d : ℕ → ShiftSpec.Positive) (β : ℕ → ℝ)
    (ρ : ℕ → ProbabilityMeasure Circle),
    Tendsto (fun j => (d j : ℕ)) atTop atTop →
    Tendsto (fun j => PhaseModelSpec.phaseModelLaw (.moving (r j) (χ j) (w j)
      (d j) (β j) (ρ j))) atTop (𝓝 (PhaseModelSpec.phaseModelLaw .haar))

end
end ComplexShiftLimits.WindowIndependenceSpec
