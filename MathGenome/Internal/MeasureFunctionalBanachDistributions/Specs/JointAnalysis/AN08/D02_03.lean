import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory
open scoped ENNReal symmDiff

namespace Specs.JointAnalysis.AN08

/-- AN08-D02-03, approximation in measure by a generating algebra. -/
def measureApproximation : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {𝒜 : Set (Set Ω)}, IsSetAlgebra 𝒜 → mΩ = MeasurableSpace.generateFrom 𝒜 →
    ∀ {A : Set Ω}, MeasurableSet A → ∀ {ε : ℝ≥0∞}, 0 < ε →
      ∃ B ∈ 𝒜, μ (A ∆ B) < ε

end Specs.JointAnalysis.AN08
