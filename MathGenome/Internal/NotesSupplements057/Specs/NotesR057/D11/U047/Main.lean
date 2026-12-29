import MathGenome.Internal.RealAnalysis.Specs.D11.Ch02.Completion
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch04.AeCommonException
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory

namespace Specs.NotesR057.D11.U047

/-- R057-D11-047. A finite version need only agree away from an original
measurable null set, whereas an upper bound must hold at every input. -/
def finiteVersionWithoutMajorant : Prop :=
  letI m : MeasurableSpace ℕ := ⊥
  let μ : Measure ℕ := 0
  let mc := Specs.D11.Ch02.Completion.completedSpace_value μ
  let f : ℕ → ℝ := fun n => n
  let z : ℕ → ℝ := fun _ => 0
  (∀ s : Set ℕ, MeasurableSet[mc] s) ∧
  @Measurable ℕ ℝ mc (borel ℝ) f ∧
  @Measurable ℕ ℝ m (borel ℝ) z ∧
  @Specs.D11.Ch04.AeCommonException.aeEq_value ℕ ℝ m μ z f ∧
  (∀ h : ℕ → ℝ, @Measurable ℕ ℝ m (borel ℝ) h → ∀ i j, h i = h j) ∧
  ¬ ∃ h : ℕ → ℝ, @Measurable ℕ ℝ m (borel ℝ) h ∧ ∀ n, f n ≤ h n

end Specs.NotesR057.D11.U047
