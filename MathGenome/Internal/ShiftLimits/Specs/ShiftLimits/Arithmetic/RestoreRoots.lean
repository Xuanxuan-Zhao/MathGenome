import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

open Filter MeasureTheory

namespace ShiftLimits.RestoreRootsSpec

open ProcessSpec PowerDataSpec StructureSpec

/-- Recover the representation on any subsequence with a process limit and a
limit of the computed noise laws, using the two universal limit assertions.
If there is no admissible positive power, the process itself is iid Haar. -/
def restoreRootsStatement : Prop :=
  MomentInverseCondition → RowIndependenceCondition →
  ∀ {f : Phase} {N : ℕ → ℕ+} (data : PowerData f N)
    (s : ℕ → ℕ) (X : ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → StrictMono s →
    IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs data ∘ s) X →
    WeakConverges atTop (fun j => powerNoiseLaw data (s j)) ν →
    (∃ Y : ProcessLaw Circle, IsNoiseRepresentation X Y ν) ∧
      (selectedPower data = 0 → X = iid circleHaar)

end ShiftLimits.RestoreRootsSpec
