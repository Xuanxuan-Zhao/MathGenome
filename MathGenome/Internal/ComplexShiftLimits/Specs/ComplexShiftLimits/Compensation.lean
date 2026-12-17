import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkKernel

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ComplexShiftLimits.CompensationSpec

open NoiseDataSpec
open NoiseSpec (PartSize)
open ShiftLimits.ListsSpec (LengthSequence)

noncomputable section

/-- The marks and deterministic compensation use the actual sizes after scaling. -/
def angleStrip (a b : ℝ) : Set MarkedPart :=
  {u | (u.1 : ℝ) ∈ Ioc a b}

def stripAngleSum (s a b : ℝ) (p : MarkedPartition) : ℝ :=
  ∑ᶠ i : ℕ, if s * p.1 i ∈ Ioc a b then (p.2 i : ℝ) else 0

def stripEnergy (μ : Measure MarkedPart) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in angleStrip a b, ENNReal.ofReal ((u.2 : ℝ) ^ 2) ∂μ

def markedSampleStatement : Prop :=
  ∀ (μ : Measure MarkedPart), IsNoiseIntensity μ →
    ∃ (κ : Kernel PartSize Angle) (_ : IsMarkovKernel κ),
      μ = sizeIntensity ⊗ₘ κ ∧ IsNoiseDisintegration μ κ ∧
      ∀ (s : ℝ) (t : LengthSequence),
        partitionMarkKernel s κ t =
          Measure.infinitePi (fun i : ℕ => MarkKernelSpec.angleAtSize κ (s * t i))

def stripMomentsStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ],
    IsNoiseIntensity μ → IsNoiseDisintegration μ κ →
    ∀ (s a b : ℝ), 0 < s → s ≤ 1 → 0 < a → a ≤ b → b < s / 2 →
      let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
      let m := angleCentre (μ.restrict (angleStrip a b))
      MemLp (stripAngleSum s a b) 2 ν ∧
      (∫ p, stripAngleSum s a b p ∂ν) = m ∧
      (∫ p, (stripAngleSum s a b p - m) ^ 2 ∂ν) = (stripEnergy μ a b).toReal

/-- Both cutoffs retain the original centering, even when the mass is less than one. -/
def cutoffDifferenceStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ],
    IsNoiseIntensity μ → IsNoiseDisintegration μ κ →
    ∀ (s a b : ℝ), 0 < s → s ≤ 1 → 0 < a → a ≤ b → b < s / 2 →
      let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
      eLpNorm (fun p => centredAngleSum μ s a p - centredAngleSum μ s b p) 2 ν =
        (stripEnergy μ a b) ^ (1 / 2 : ℝ)

def compensatedSumStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ],
    IsNoiseIntensity μ → IsNoiseDisintegration μ κ →
    ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∃ Q : MarkedPartition → ℝ, IsCompensatedPartitionSum μ s κ Q

def compensatedSumVersionStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (κ η : Kernel PartSize Angle) [IsMarkovKernel κ] [IsMarkovKernel η],
    IsNoiseDisintegration μ κ → IsNoiseDisintegration μ η →
    ∀ (s : ℝ) (Q R : MarkedPartition → ℝ), 0 < s → s ≤ 1 →
      IsCompensatedPartitionSum μ s κ Q → IsCompensatedPartitionSum μ s η R →
      markedPartitionLaw s κ = markedPartitionLaw s η ∧
      Q =ᵐ[(markedPartitionLaw s κ : Measure MarkedPartition)] R

end

end ComplexShiftLimits.CompensationSpec
