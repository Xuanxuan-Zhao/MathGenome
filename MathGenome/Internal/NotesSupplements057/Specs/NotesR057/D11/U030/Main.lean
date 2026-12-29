import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U030.Translates

/-! R057-D11-030. Failure of reverse measurability at scale zero. -/
open Set MeasureTheory D11.Ch03
open Specs.D11.Ch03.LebesgueMeasures

namespace Specs.NotesR057.D11.U030
open _root_.NotesR057.D11.U030

def zeroDilationCounterexample : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ E : Set (Point d),
    E.Nonempty ∧ E ⊆ cube d ∧
    ¬ MeasurableSet[lebesgueSpace_value d] E ∧
    ¬ MeasurableSet[borel (Point d)] E ∧
    ∀ a : Point d,
      let F := (fun x => a + (0 : ℝ) • x) '' E
      F = {a} ∧ MeasurableSet[borel (Point d)] F ∧
      MeasurableSet[lebesgueSpace_value d] F ∧
      coveringOuter d F = 0 ∧ borelMeasure_value d F = 0 ∧ lebesgue_value d F = 0

end Specs.NotesR057.D11.U030
