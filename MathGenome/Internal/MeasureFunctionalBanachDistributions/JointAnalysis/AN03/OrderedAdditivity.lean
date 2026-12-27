import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.OrderedAdditivity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Variation

open MeasureTheory

universe u v
namespace JointAnalysis.AN03.OrderedAdditivity

/-- A zero-extended set function is ordered countably additive exactly when
a unique vector measure agrees with it on every set. -/
theorem ordered_iff_existsUnique {X : Type u} [MeasurableSpace X] {E : Type v}
    [NormedAddCommGroup E] [CompleteSpace E] (m : Set X → E)
    (hzero : ∀ A, ¬MeasurableSet A → m A = 0) :
    Variation.OrderedAdditive m ↔ ∃! ν : VectorMeasure X E, ∀ A, ν A = m A := by
  rw [Variation.ordered_iff]
  apply existsUnique_congr
  intro ν
  constructor
  · intro h A
    by_cases ha : MeasurableSet A
    · exact h A ha
    · exact (Variation.off_measurable ν A ha).trans (hzero A ha).symm
  · exact fun h A _ => h A

end JointAnalysis.AN03.OrderedAdditivity
