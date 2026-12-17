import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

open MeasureTheory
open ShiftLimits.StructureSpec

namespace ComplexShiftLimits.ObservablePowersSpec

def observableExponents : Prop :=
  ∀ {W A : ShiftSpec.ProcessLaw Circle} {ρ : ProbabilityMeasure Circle},
    IsNoiseRepresentation W A ρ → ∀ b : ℤ, b ≠ 0 →
      (b ∈ PowerIndexSpec.momentExponents W ↔ NoiseSpec.fourierMoment ρ b ≠ 0)

def observablePowerIndex : Prop :=
  ∀ {W A : ShiftSpec.ProcessLaw Circle} {ρ : ProbabilityMeasure Circle},
    IsNoiseRepresentation W A ρ → NoiseSpec.stabilizer ρ = {1} →
      PowerIndexSpec.powerIndex W = 1

/-- For the chosen noise representative, the observed path decodes both original
paths almost surely on the independent product realization. -/
def observablePhaseRecovery : Prop :=
  ∀ {W A : ShiftSpec.ProcessLaw Circle} {ρ : ProbabilityMeasure Circle},
    IsNoiseRepresentation W A ρ → NoiseSpec.stabilizer ρ = {1} →
    ∃ decodeA decodeG : ShiftSpec.Path Circle → ShiftSpec.Path Circle,
      Measurable decodeA ∧ Measurable decodeG ∧
      ∀ᵐ p ∂(productRealization A ρ).toMeasure,
        decodeA (multiplyPaths p) = p.1 ∧ decodeG (multiplyPaths p) = p.2

end ComplexShiftLimits.ObservablePowersSpec
