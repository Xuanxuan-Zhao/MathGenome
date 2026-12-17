import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PairSupport

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ComplexShiftLimits.ProgressionsSpec

open NoiseSpec NoiseDataSpec PairSupportSpec
open ShiftLimits.ListsSpec (LengthSequence)

noncomputable section

/-- The product of the phase marks at sizes at least the cutoff. -/
def largePartProduct (a : ℝ) (p : MarkedPartition) : Circle :=
  ∏ᶠ i : ℕ, if a ≤ p.1 i then Circle.exp (p.2 i : ℝ) else 1

private theorem principalAngle_measurable : Measurable principalAngle :=
  (Complex.measurable_arg.comp continuous_subtype_val.measurable).subtype_mk

/-- Sample the ranked partition and independently sample a mark at each size
from the given probability kernel. Principal angles encode the circle marks. -/
def largePartLaw (a : ℝ) (K : Kernel PartSize Circle) [IsMarkovKernel K] :
    ProbabilityMeasure Circle :=
  letI := Kernel.IsMarkovKernel.map K principalAngle_measurable
  (markedPartitionLaw 1 (K.map principalAngle)).map (largePartProduct a)

def progressionsStatement : Prop :=
  ∀ (F : Set Circle) (k : ℕ) (ρ : ProbabilityMeasure Circle),
    IsClosed F → 2 ≤ k → NoProgression F k →
    (∀ᵐ z ∂(ρ : Measure Circle), z ∈ F) →
    (ρ ∈ circleNoise ↔
      ∃ (γ : Circle) (K : Kernel PartSize Circle) (_ : IsMarkovKernel K),
        ρ = rotateLaw γ (largePartLaw (1 / (k : ℝ)) K))

def largePartCountStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∀ᵐ t ∂(poissonDirichletOne : Measure LengthSequence),
      ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ 1 / (k : ℝ) ≤ t i) ∧ S.card ≤ k - 1

end
end ComplexShiftLimits.ProgressionsSpec
