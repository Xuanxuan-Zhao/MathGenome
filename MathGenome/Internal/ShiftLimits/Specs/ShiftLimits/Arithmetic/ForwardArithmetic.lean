import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

open Filter MeasureTheory

namespace ShiftLimits.ForwardArithmeticSpec

open ArcSpec PowerDataSpec ProcessSpec StructureSpec

/-- The two universal limit conditions imply the fixed-word arithmetic entropy bound
for every choice of least-power data, including the absence of an admissible power. -/
def arithmeticEntropyCriterionOfConditionsStatement : Prop :=
  MomentInverseCondition → RowIndependenceCondition →
  ∀ α : ℝ, IsArcLength α → ArithmeticEntropyCriterion α

/-- Along every subsequence with both limits, the computed noise law gives the arc
entropy rate and is the common one-site law in the independent noise representation. -/
def arithmeticEntropyLimitOfConditionsStatement : Prop :=
  MomentInverseCondition → RowIndependenceCondition →
  ∀ α : ℝ, IsArcLength α →
  ∀ {f : Phase} {N : ℕ → ℕ+} (data : PowerData f N)
    (s : ℕ → ℕ) (X : ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → StrictMono s →
    IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs data ∘ s) X →
    WeakConverges atTop (fun j => powerNoiseLaw data (s j)) ν →
    arcEntropyRate α X = arcEntropy α ν ∧
      ∃ Y : ProcessLaw Circle, IsNoiseRepresentation X Y ν

end ShiftLimits.ForwardArithmeticSpec
