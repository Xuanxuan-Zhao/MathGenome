import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueErgodic
import Mathlib.Probability.Distributions.Bernoulli

open MeasureTheory ProbabilityTheory ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open scoped ENNReal unitInterval

namespace ArithmeticShiftLaws.CoinExamplesSpec

noncomputable section

def coin (p : I) : ProbabilityMeasure Bool :=
  ⟨bernoulliMeasure true false p, inferInstance⟩

def parityKernel (a b : I) (z : ResidueSpecs.profiniteIntValue) : ProbabilityMeasure Bool :=
  if ResidueSpecs.residueValue 2 z = 0 then coin a else coin b

/-- The completed field of the fair two-point rotation. -/
def HasOrderTwoPinsker (ν : ProcessLaw Bool) : Prop :=
  ∃ q : Path Bool → ZMod 2, Measurable q ∧
    (∀ r : ZMod 2, (ν : Measure (Path Bool)) (q ⁻¹' {r}) = 1 / 2) ∧
    (∀ᵐ x ∂(ν : Measure (Path Bool)), q (shift x) = q x + 1) ∧
    IsPinskerField ν inferInstance
      (completedField (ν : Measure (Path Bool)) (MeasurableSpace.comap q inferInstance))

def HasTrivialPinsker (ν : ProcessLaw Bool) : Prop :=
  IsPinskerField ν inferInstance (completedField (ν : Measure (Path Bool)) ⊥)

def ParityCoinExample : Prop :=
  ∀ a b : I,
    (∃ joint, ModelSpec.isResidueModelJoint (parityKernel a b) joint) ∧
    ∀ joint, ModelSpec.isResidueModelJoint (parityKernel a b) joint →
      let ν := ModelSpec.observationLaw joint
      ConditionalLawSpec.isErgodicValue ν ∧
      processEntropy ν =
        ENNReal.ofReal ((ShiftLimits.EntropySpec.binaryEntropy a +
          ShiftLimits.EntropySpec.binaryEntropy b) / 2) ∧
      (a ≠ b → HasOrderTwoPinsker ν) ∧ (a = b → HasTrivialPinsker ν)

def positionConstantLaw : ProcessLaw ℝ :=
  ProbabilityMeasure.map (⟨ResidueSpecs.positionMeasureValue, ⟨by simp [ResidueSpecs.positionMeasureValue]⟩⟩ :
    ProbabilityMeasure ℝ) (fun u (_ : ℤ) => u)

def PositionConstantExample : Prop :=
  ModelSpec.isModelLaw.{0, 0} positionConstantLaw ∧ Stationary positionConstantLaw ∧
  processEntropy positionConstantLaw = 0 ∧
  ¬ ConditionalLawSpec.isErgodicValue positionConstantLaw

end
end ArithmeticShiftLaws.CoinExamplesSpec
