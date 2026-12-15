import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory

namespace Specs.Geo05

/-- A probability concentrated on the image of a continuous map between compact
metric spaces is the pushforward of a probability on its domain. -/
def exists_probabilityMeasure_map_eq_of_concentrated : Prop :=
  ∀ {A B : Type*} [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [CompactSpace A] [CompactSpace B] {F : A → B}, Continuous F →
    ∀ q : ProbabilityMeasure B, q.toMeasure (Set.range F)ᶜ = 0 →
      ∃ P : ProbabilityMeasure A, P.map F = q

end Specs.Geo05
