import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotationLimit
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalLaw
import Mathlib.Probability.Kernel.CondDistrib

open MeasureTheory ProbabilityTheory
open ShiftLimits.ProcessSpec

namespace ArithmeticShiftLaws.IrrationalComponentsSpec

noncomputable section

/-- The circle-valued ratio of coordinates one and zero, with inversion equal to conjugation. -/
def increment (x : Path Circle) : Circle := x 1 * (x 0)⁻¹

def angle (u : ℝ) : Circle := Circle.exp (1 / u)

def rotationPath (a w : Circle) : Path Circle := fun h => w * a ^ h

def rotationLaw (a : Circle) : ProcessLaw Circle :=
  ProbabilityMeasure.map (⟨BackgroundFourierSpec.uniformCircle, by
    unfold BackgroundFourierSpec.uniformCircle
    exact ⟨by rw [Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩ : ProbabilityMeasure Circle) (rotationPath a)

def InfiniteOrder (a : Circle) : Prop := ∀ n : ℕ, 0 < n → a ^ n ≠ 1

def incrementStatement : Prop :=
  let μ : Measure (Path Circle) := RotationLimitSpec.law
  increment ∘ shift =ᵐ[μ] increment ∧
  μ.map increment = ResidueSpecs.positionMeasureValue.map angle ∧
  (∀ a : Circle, (μ.map increment) {a} = 0) ∧
  ∀ᵐ x ∂μ, InfiniteOrder (increment x)

/-- Every irrational rotation, observed through its circle-valued coordinate, is ergodic. -/
def ergodicRotationStatement : Prop :=
  ∀ a : Circle, InfiniteOrder a → ConditionalLawSpec.isErgodicValue (rotationLaw a)

/-- The regular conditional laws given the invariant increment are supported on
its fibres and are ergodic for almost every increment. -/
def decompositionStatement : Prop :=
  let μ : Measure (Path Circle) := RotationLimitSpec.law
  ∀ᵐ a ∂(μ.map increment),
    condDistrib id increment μ a = (rotationLaw a : Measure (Path Circle)) ∧
    (∀ᵐ x ∂(rotationLaw a : Measure (Path Circle)), increment x = a) ∧
    InfiniteOrder a ∧ ConditionalLawSpec.isErgodicValue (rotationLaw a)


def outsideModelStatement.{v} : Prop :=
  ∀ a : Circle, InfiniteOrder a → ¬ ModelSpec.isModelLaw.{0,v} (rotationLaw a)

end

end ArithmeticShiftLaws.IrrationalComponentsSpec
