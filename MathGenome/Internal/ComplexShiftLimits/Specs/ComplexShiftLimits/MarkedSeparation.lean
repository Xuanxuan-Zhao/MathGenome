import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SmallFourier
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkedLarge

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.MarkedSeparationSpec

open NoiseDataSpec MarkedLargeSpec SmallPrimeMomentsSpec SmallPartMomentsSpec
open NoiseSpec (PartSize IsIntervalStepMark poissonDirichletOne fourierMoment)
open PrimeSimplexSpec (markedPrimeMeasure)
open ShiftLimits.BinIntensitySpec (WeakLimit)

noncomputable section

/-- The single-sample centered sum over small distinct prime divisors. -/
def primeSmallAngleSum (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (d : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ smallPrimes N d, primeAngle g p *
    ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹)

def primeSeparationStatement : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (d : ℕ → ℝ) (B : JumpMeasure) (J : ProbabilityMeasure Circle)
    (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ],
    Tendsto N atTop atTop →
    (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) →
    (∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C) →
    Antitone d → (∀ j, 0 < d j) → Tendsto d atTop (𝓝 0) →
    Tendsto (fun j => smallPrimeEnergy (N j) (g j) (d j)) atTop (𝓝 B) →
    IsJumpLaw B J →
    μ.map Prod.fst = sizeIntensity → μ = sizeIntensity ⊗ₘ κ →
    WeakLimit (fun j => markedPrimeMeasure ε (N j) (fun p => principalAngle (g j p)))
      (ambientStrip ε μ) →
    ∀ b : ℤ,
    Tendsto (fun j => ∫ n, character b (primeSmallAngleSum (N j) (g j) (d j) n) *
      character b (primeLargeAngleSum ε (N j) (g j) n -
        angleCentre ((primeMarkMeasure (N j) (g j)).restrict (markStrip ε)))
      ∂(ShiftSpec.uniformPrefix (N j) : Measure ℕ)) atTop
      (𝓝 (fourierMoment J b * ∫ a, character b (centredAngleSum μ 1 ε a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)))

def stepSeparationStatement : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
  ∀ (K : ℕ → PartSize → Circle) (d : ℕ → ℝ)
    (B : JumpMeasure) (J : ProbabilityMeasure Circle)
    (μ : Measure MarkedPart) (κ : Kernel PartSize Angle) [IsMarkovKernel κ],
    (∀ j, IsIntervalStepMark (K j)) →
    Antitone d → (∀ j, 0 < d j) → Tendsto d atTop (𝓝 0) →
    Tendsto (fun j => smallEnergy (K j) (d j)) atTop (𝓝 B) →
    IsJumpLaw B J →
    μ.map Prod.fst = sizeIntensity → μ = sizeIntensity ⊗ₘ κ →
    WeakLimit (fun j => ambientStrip ε (stepMarkMeasure (K j))) (ambientStrip ε μ) →
    ∀ b : ℤ,
    Tendsto (fun j => ∫ a,
      character b (smallSum (K j) (d j) 1 a - angleCentre (smallIntensity (K j) (d j))) *
      character b (stepLargeAngleSum ε (K j) a -
        angleCentre ((stepMarkMeasure (K j)).restrict (markStrip ε)))
      ∂(poissonDirichletOne : Measure ShiftLimits.ListsSpec.LengthSequence)) atTop
      (𝓝 (fourierMoment J b * ∫ a, character b (centredAngleSum μ 1 ε a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)))

end

end ComplexShiftLimits.MarkedSeparationSpec
