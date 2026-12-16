import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

open Filter MeasureTheory

namespace ShiftLimits.ArithmeticCriterionSpec

open ArcSpec PowerDataSpec ProcessSpec StructureSpec

/-- The universal arithmetic entropy criterion is equivalent to the two
limit conditions of Theorem 4.1. -/
def equivalenceStatement : Prop :=
  ∀ α : ℝ, IsArcLength α →
    (ArithmeticEntropyCriterion α ↔ MomentInverseCondition ∧ RowIndependenceCondition)

/-- The fixed-word lower bound holds for every choice of least-power data. -/
def boundStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ArithmeticEntropyCriterion α

/-- Every joint subsequential limit has the asserted entropy rate and a
representation in the original coordinates with the prescribed noise law. -/
def limitStatement : Prop :=
  ∀ α : ℝ, IsArcLength α →
  ∀ {f : Phase} {N : ℕ → ℕ+} (data : PowerData f N)
    (s : ℕ → ℕ) (X : ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → StrictMono s →
    IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs data ∘ s) X →
    WeakConverges atTop (fun j => powerNoiseLaw data (s j)) ν →
    arcEntropyRate α X = arcEntropy α ν ∧
      ∃ Y : ProcessLaw Circle, IsNoiseRepresentation X Y ν

end ShiftLimits.ArithmeticCriterionSpec
