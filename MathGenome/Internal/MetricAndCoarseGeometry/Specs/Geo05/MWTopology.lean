import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings
import Mathlib.Topology.Homeomorph.Defs

/-! The convergence clause of D03.02 and its topological consequences. -/

open Filter MeasureTheory
open scoped Topology

universe u

namespace Geo05.Specs.MWTopology

open MCouplings

/-- On a compact Borel metric space, narrow convergence of laws is equivalent to
convergence in quadratic Wasserstein distance. -/
def tendstoIffW2Type : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X),
    Tendsto μs atTop (𝓝 μ) ↔ Tendsto (fun j => w2Value (μs j) μ) atTop (𝓝 0)

/-- For a metric realizing the quadratic transport distance on the shared copy of
the laws, the canonical identification with the narrowly topologized laws is a
homeomorphism. -/
def isHomeomorphType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m : MetricSpace (wassersteinSpaceValue X)),
    (∀ a b : wassersteinSpaceValue X, @dist _ m.toPseudoMetricSpace.toDist a b =
      w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) →
    @IsHomeomorph _ _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance (wassersteinEquivValue X)

/-- The shared copy of the laws is compact for any metric realizing the quadratic
transport distance. -/
def compactSpaceType : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m : MetricSpace (wassersteinSpaceValue X)),
    (∀ a b : wassersteinSpaceValue X, @dist _ m.toPseudoMetricSpace.toDist a b =
      w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) →
    @CompactSpace _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

end Geo05.Specs.MWTopology
