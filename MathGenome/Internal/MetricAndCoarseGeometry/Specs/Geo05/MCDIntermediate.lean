import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD

open MeasureTheory unitInterval

namespace Specs.Geo05.MCDIntermediate

universe u

/-- Every interior marginal of a plan witnessing the finite-dimensional
entropy inequalities for absolutely continuous endpoints is absolutely continuous. -/
def isCDPlan_absolutelyContinuous : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (m μ₀ μ₁ : ProbabilityMeasure X)
    (plan : _root_.Geo05.Specs.MPaths.dynamicalPlanValue X),
    μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
    _root_.Geo05.Specs.MCD.isCDPlanValue K N m μ₀ μ₁ plan →
    ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
      (_root_.Geo05.Specs.MPaths.timeMarginalValue t plan).toMeasure ≪ m.toMeasure

end Specs.Geo05.MCDIntermediate
