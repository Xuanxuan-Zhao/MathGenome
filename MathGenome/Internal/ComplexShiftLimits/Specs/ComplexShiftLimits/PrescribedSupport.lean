import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrescribedKernel

open MeasureTheory ProbabilityTheory Set

namespace ComplexShiftLimits.PrescribedSupportSpec

open NoiseSpec NoiseDataSpec PrescribedKernelSpec

/-- The representation with the jump measure fixed to zero. -/
def IsRepresentedWithoutJumps (ρ : ProbabilityMeasure Circle) : Prop :=
  ∃ (μ : Measure MarkedPart) (γ : Circle)
    (κ : Kernel PartSize Angle) (_ : IsMarkovKernel κ)
    (Q : MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
    IsNoiseIntensity μ ∧ IsNoiseDisintegration μ κ ∧ IsCompensatedPartitionSum μ 1 κ Q ∧
    IsJumpLaw (0 : JumpMeasure) J ∧ ρ = rotatedNoiseLaw γ J κ Q

def prescribedMomentsStatement : Prop :=
  ∀ c : ℤ → ℂ, Admissible c →
    ∃ ρ : ProbabilityMeasure Circle, IsRepresentedWithoutJumps ρ ∧ ρ ∈ circleNoise ∧
      ∀ b : ℤ, fourierMoment ρ b = c b * (Real.exp (-6 * (b : ℝ) ^ 2) : ℂ)

def haarNoiseStatement : Prop :=
  ∃ ρ : ProbabilityMeasure Circle, (ρ : Measure Circle) = circleHaar ∧
    IsRepresentedWithoutJumps ρ ∧ ρ ∈ circleNoise

def prescribedStabilizerStatement : Prop :=
  ∀ H : Subgroup Circle, IsClosed (H : Set Circle) →
    ∃ ρ : ProbabilityMeasure Circle, IsRepresentedWithoutJumps ρ ∧ ρ ∈ circleNoise ∧
      stabilizer ρ = H

def prescribedSupportStatement : Prop :=
  ∀ S : Set ℤ, 0 ∈ S → (∀ b : ℤ, -b ∈ S ↔ b ∈ S) →
    ∃ ρ : ProbabilityMeasure Circle, IsRepresentedWithoutJumps ρ ∧ ρ ∈ circleNoise ∧
      {b | fourierMoment ρ b ≠ 0} = S

end ComplexShiftLimits.PrescribedSupportSpec
