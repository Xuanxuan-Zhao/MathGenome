import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLiftDistance
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSmallBalls
import Mathlib.Topology.Covering.Basic

/-! The local metric of a topological covering of a locally CAT(0) length space. -/

open Set Bundle
open scoped ENNReal

namespace Specs.Geo05.KLiftLocal

universe u v w

variable {E : Type u} {Y : Type v} [TopologicalSpace E] [MetricSpace Y]

/-- A sheet over a subset of the base of a trivialization with discrete fiber. -/
def sheet {p : E → Y} {F : Type w} [TopologicalSpace F]
    (t : Trivialization F p) (U : Set Y) (i : F) : Set E :=
  {a | p a ∈ U ∧ (t a).2 = i}

def LiftedDistanceLaws : Prop :=
  ∀ {E : Type u} {Y : Type v} [TopologicalSpace E] [MetricSpace Y]
    (p : E → Y), Continuous p →
    (∀ a, KLiftDistance.liftedDistanceValue p a a = 0) ∧
    (∀ a b, KLiftDistance.liftedDistanceValue p a b = KLiftDistance.liftedDistanceValue p b a) ∧
    (∀ a b c, KLiftDistance.liftedDistanceValue p a c ≤
      KLiftDistance.liftedDistanceValue p a b + KLiftDistance.liftedDistanceValue p b c) ∧
    (∀ a b, edist (p a) (p b) ≤ KLiftDistance.liftedDistanceValue p a b)

def LiftedBallCharts : Prop :=
  ∀ {E : Type u} {Y : Type v} [TopologicalSpace E] [MetricSpace Y]
    (p : E → Y), IsCoveringMap p → Function.Surjective p →
    Intrinsic.lengthSpaceValue Y → _root_.Geo05.LocalUpperSpec.locallyCATZero Y →
    ∀ y : Y, DiscreteTopology (p ⁻¹' {y}) ∧
      ∃ t : Trivialization (p ⁻¹' {y}) p, ∃ R > 0,
        ∀ r, 0 < r → r < R →
          Metric.ball y r ⊆ t.baseSet ∧
          _root_.Geo05.ComparisonSpec.cat 0 (Metric.ball y r) ∧
          _root_.Geo05.SegmentSpec.GeodesicConvex (Metric.ball y r)

def LiftedDistanceOnSheet : Prop :=
  ∀ {E : Type u} {Y : Type v} {F : Type w}
    [TopologicalSpace E] [MetricSpace Y] [TopologicalSpace F] {p : E → Y},
    Continuous p → ∀ (t : Trivialization F p) (y : Y) (R : ℝ),
      Metric.ball y R ⊆ t.baseSet → _root_.Geo05.ComparisonSpec.cat 0 (Metric.ball y R) →
      ∀ (i : F) (a b : E), a ∈ sheet t (Metric.ball y R) i →
        b ∈ sheet t (Metric.ball y R) i →
        KLiftDistance.liftedDistanceValue p a b = edist (p a) (p b)

def LiftedDistanceToSheetComplement : Prop :=
  ∀ {E : Type u} {Y : Type v} {F : Type w}
    [TopologicalSpace E] [MetricSpace Y] [TopologicalSpace F] [DiscreteTopology F]
    {p : E → Y} (t : Trivialization F p) (y : Y) (R : ℝ),
      Metric.ball y R ⊆ t.baseSet →
      ∀ (i : F) (a b : E), a ∈ sheet t (Metric.ball y R) i →
        b ∉ sheet t (Metric.ball y R) i →
        ENNReal.ofReal (R - dist (p a) y) ≤ KLiftDistance.liftedDistanceValue p a b

/-- Path connectedness suffices for the total space, in particular for a simply
connected cover. The base need not be complete. -/
def LiftedMetric : Prop :=
  ∀ {E : Type u} {Y : Type v} [τ : TopologicalSpace E] [PathConnectedSpace E] [MetricSpace Y]
    (p : E → Y), IsCoveringMap p → Function.Surjective p →
    Intrinsic.lengthSpaceValue Y → _root_.Geo05.LocalUpperSpec.locallyCATZero Y →
    (∀ a b, KLiftDistance.liftedDistanceValue p a b < ⊤) ∧
    ∃ m : MetricSpace E, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = τ ∧
      ∀ a b, m.toEDist.edist a b = KLiftDistance.liftedDistanceValue p a b

end Specs.Geo05.KLiftLocal
