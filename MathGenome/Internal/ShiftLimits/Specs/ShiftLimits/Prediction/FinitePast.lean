import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.Erasure
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.SelectedTests

open MeasureTheory
open scoped ComplexConjugate

namespace ShiftLimits.FinitePastSpec

open ProcessSpec

/-- The sharp supremum of correlations with continuous unit-bounded past-word tests. -/
def predictionSupremumStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle},
    StructureSpec.IsNoiseRepresentation X Y ν → ∀ a : ℤ,
      sSup {r : ℝ | ∃ (m : ℕ) (P : C((Fin m → Circle), ℂ)),
        1 ≤ m ∧ (∀ z, ‖P z‖ ≤ 1) ∧
        r = ‖∫ x : Path Circle, (x 0 : ℂ) ^ a * conj (P (SelectedTestsSpec.pastWord m x))
          ∂(X : Measure (Path Circle))‖} =
        ‖MomentsSpec.fourierMoment ν a‖

end ShiftLimits.FinitePastSpec
