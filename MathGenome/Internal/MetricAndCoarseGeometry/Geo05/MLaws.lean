import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MLaws

open Filter MeasureTheory
open scoped Topology

namespace Geo05

universe u

abbrev HasFullSupport : Specs.Geo05.HasFullSupportType.{u} :=
  @Specs.Geo05.HasFullSupport

abbrev NarrowConverges : Specs.Geo05.NarrowConvergesType.{u} :=
  @Specs.Geo05.NarrowConverges

abbrev HasCommonMeasuredRealization : Specs.Geo05.MeasuredGHCriterionType.{u} :=
  @Specs.Geo05.HasCommonMeasuredRealization

abbrev HasMeasuredApproximationMaps : Specs.Geo05.MeasuredGHCriterionType.{u} :=
  @Specs.Geo05.HasMeasuredApproximationMaps

theorem narrowConverges_iff_integral_tendsto
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {mₙ : ℕ → ProbabilityMeasure X} {m : ProbabilityMeasure X} :
    NarrowConverges mₙ m ↔ ∀ g : C(X, ℝ),
      Tendsto (fun n => ∫ x, g x ∂(mₙ n).toMeasure) atTop (𝓝 (∫ x, g x ∂m.toMeasure)) := by
  change Tendsto mₙ atTop (𝓝 m) ↔ _
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h g
    exact h (BoundedContinuousFunction.mkOfCompact g)
  · intro h g
    exact h g.toContinuousMap

end Geo05
