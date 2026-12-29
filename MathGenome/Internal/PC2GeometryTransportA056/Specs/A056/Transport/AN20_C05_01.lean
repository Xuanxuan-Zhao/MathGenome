import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory TopologicalSpace
namespace A056.Transport

/-- AN-20, Lemma 2.2.1. Null measurability uses the completion for ξ. -/
def selectionStatement : Prop :=
  ∀ {A B : Type*} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
    (F : Set (A × B)), IsClosed F → (∀ a, ∃ b, (a,b) ∈ F) →
    ∀ (ξ : Measure A) [IsProbabilityMeasure ξ],
      ∃ b : A → B, NullMeasurable b ξ ∧ ∀ᵐ a ∂ξ, (a,b a) ∈ F

end A056.Transport
