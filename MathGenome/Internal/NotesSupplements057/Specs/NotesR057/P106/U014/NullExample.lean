import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace Specs.NotesR057.P106.U014

/-- R057-P1-06-014. Measurability for the Lebesgue completion can hold
even when the original Borel measurability requirement fails. -/
def nullExample : Prop :=
  ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)), NullMeasurableSet Ω volume ∧
    ¬ MeasurableSet Ω ∧ volume Ω = 0 ∧ volume.restrict Ω = 0

end Specs.NotesR057.P106.U014
