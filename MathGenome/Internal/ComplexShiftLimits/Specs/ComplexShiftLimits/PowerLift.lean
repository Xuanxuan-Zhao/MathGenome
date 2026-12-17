import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Probability.Kernel.CondDistrib

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.PowerLiftSpec

noncomputable section

def powerPath (b : ℕ) (x : ShiftSpec.Path Circle) : ShiftSpec.Path Circle :=
  fun h => x h ^ b

def powerLaw (b : ℕ) (X : ShiftSpec.ProcessLaw Circle) : ShiftSpec.ProcessLaw Circle :=
  X.map (powerPath b)

def rootTags (b : ℕ+) (x : ShiftSpec.Path Circle) : ShiftSpec.Path Circle :=
  fun h => x h / ShiftLimits.LiftingSpec.rootSection b (powerPath b x h)

abbrev powerPathType := type_of% powerPath
abbrev powerLawType := type_of% powerLaw
abbrev rootTagsType := type_of% rootTags

def indexZeroIidHaar : Prop :=
  ∀ X : ShiftSpec.ProcessLaw Circle, PowerIndexSpec.powerIndex X = 0 ↔
    X = ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar

def finiteGcdWitness : Prop :=
  ∀ X : ShiftSpec.ProcessLaw Circle, 0 < PowerIndexSpec.powerIndex X →
    ∃ (B : Finset ℤ) (c : ℤ → ℤ), B.Nonempty ∧
      (↑B : Set ℤ) ⊆ PowerIndexSpec.momentExponents X ∧
      B.gcd Int.natAbs = PowerIndexSpec.powerIndex X ∧
      ∑ b ∈ B, c b * b = (PowerIndexSpec.powerIndex X : ℤ)

def liftOfDivisibleExponents : Prop :=
  ∀ (X : ShiftSpec.ProcessLaw Circle) (b : ℕ+),
    (∀ a ∈ PowerIndexSpec.momentExponents X, (b : ℤ) ∣ a) →
    X = NoiseSpec.liftProcessLaw b (powerLaw (b : ℕ) X)

def liftAtPowerIndex : Prop :=
  ∀ (X : ShiftSpec.ProcessLaw Circle) (r : ℕ+),
    (r : ℕ) = PowerIndexSpec.powerIndex X →
    PowerIndexSpec.powerIndex (powerLaw (r : ℕ) X) = 1 ∧
      X = NoiseSpec.liftProcessLaw r (powerLaw (r : ℕ) X)

universe u

def conditionalRootLaw : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ShiftSpec.Path Circle) (hX : Measurable X) (b : ℕ+),
    (∀ a ∈ PowerIndexSpec.momentExponents
      (ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) X), (b : ℤ) ∣ a) →
    let W := powerPath (b : ℕ) ∘ X
    condDistrib X W μ =ᵐ[μ.map W] NoiseSpec.rootProcessKernel b

def independentRootTags : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ShiftSpec.Path Circle) (hX : Measurable X) (b : ℕ+),
    (∀ a ∈ PowerIndexSpec.momentExponents
      (ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) X), (b : ℤ) ∣ a) →
    let W := powerPath (b : ℕ) ∘ X
    let C := rootTags b ∘ X
    Measurable C ∧ (∀ ω h, C ω h ^ (b : ℕ) = 1) ∧
      μ.map (fun ω => (W ω, C ω)) =
        (μ.map W).prod
          (ShiftLimits.ProcessSpec.iid (ShiftLimits.LiftingSpec.uniformRoots b) :
            Measure (ShiftSpec.Path Circle))

end

end ComplexShiftLimits.PowerLiftSpec
