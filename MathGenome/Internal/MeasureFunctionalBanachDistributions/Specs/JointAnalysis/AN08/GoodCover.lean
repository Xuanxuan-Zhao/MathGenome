import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory

namespace Specs.JointAnalysis.AN08

/-- The disjoint covering step of AN08-D02-06, including null spaces. -/
def goodCover : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : Set (Set Ω)),
    (∀ F ∈ G, MeasurableSet F ∧ 0 < μ F) →
    (∀ E : Set Ω, MeasurableSet E → 0 < μ E → ∃ F ∈ G, F ⊆ E) →
    ∃ D ⊆ G, D.Countable ∧ D.Pairwise Disjoint ∧ μ (⋃₀ D)ᶜ = 0

end Specs.JointAnalysis.AN08
