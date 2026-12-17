import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeExtraction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkedLimit

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ComplexShiftLimits.PoweredWordSpec

open ShiftSpec ResidueSpec ApproximationSpec PolynomialSpec PhaseModelSpec
open MarkedLimitSpec MarkExtractionSpec NoiseDataSpec
open NoiseSpec (PartSize)

/-- A fixed exact decomposition retains the actual residue and rescaled position
at every prescribed limit of the complete deterministic centre. -/
def fixedStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ) (η : Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    IsExactPretence v χ w t →
    Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η) →
    IsMarkedShiftLimitAlong (fun _ => extend (fun n => v (n : ℕ))) N
      (poweredPhaseMarkedLaw χ w (fixedPhasePositionLaw t η)
        ⟨Measure.dirac 1, inferInstance⟩)

/-- Under convergent moving-scale prime data, the residual noise is iid
and independent of the actual residue, position and polynomial phase. -/
def movingStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter) (w : Phase) (t : ℕ → ℝ)
    (d : Positive) (β : ℝ),
    IsFixedCharacterApproximation v N χ t →
    HasPolynomialScale d β N t →
    AdmissiblePhase w →
    ShiftLimits.Phase.RowConditions (fun j => (N j : ℕ)) (movingResidual v χ w t) →
    ∀ (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle),
      PrescribedMarkLimits (fun j => primeMarkMeasure (N j) (movingResidual v χ w t j)) μ B γ →
      ∀ (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
        (Q : MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
        IsNoiseDisintegration μ κ → IsCompensatedPartitionSum μ 1 κ Q → IsJumpLaw B J →
        IsMarkedShiftLimitAlong (fun _ => extend (fun n => v (n : ℕ))) N
          (poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) (rotatedNoiseLaw γ J κ Q))

/-- The prescribed prime limits alone supply a represented noise law and the
marked word limit. The kernel and compensated sum are constructed from the
intensity, and the jump law is constructed from the boundary measure. -/
def movingExistsStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter) (w : Phase) (t : ℕ → ℝ)
    (d : Positive) (β : ℝ),
    IsFixedCharacterApproximation v N χ t →
    HasPolynomialScale d β N t →
    AdmissiblePhase w →
    ShiftLimits.Phase.RowConditions (fun j => (N j : ℕ)) (movingResidual v χ w t) →
    ∀ (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle),
      PrescribedMarkLimits (fun j => primeMarkMeasure (N j) (movingResidual v χ w t j)) μ B γ →
      ∃ (κ : Kernel PartSize Angle) (hκ : IsMarkovKernel κ),
        letI := hκ
        ∃ (Q : MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
          IsNoiseDisintegration μ κ ∧ IsCompensatedPartitionSum μ 1 κ Q ∧ IsJumpLaw B J ∧
          IsMarkedShiftLimitAlong (fun _ => extend (fun n => v (n : ℕ))) N
            (poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) (rotatedNoiseLaw γ J κ Q))

end ComplexShiftLimits.PoweredWordSpec
