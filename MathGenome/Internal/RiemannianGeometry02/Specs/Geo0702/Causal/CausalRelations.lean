import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AffineGeodesics
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Chronology
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PushUp

set_option autoImplicit false

namespace Specs.Geo0702.Causal.CausalRelations

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData P202.SecondVariationData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Set

universe u

/-- Openness in the product and both chronological and causal compositions. -/
def ChronologicalRelationsType : Prop :=
  Chronology.ChronologicalOpenType.{u} ∧
    PushUp.ChronologicalThenCausalType.{u} ∧ PushUp.CausalThenChronologicalType.{u}

/-- Every causal connector of distinct nonchronological endpoints follows one
future null geodesic in the original order, allowing pauses in its clock.
The given connector itself witnesses causal reachability of the endpoints. -/
def NullGeodesicOfNotChronologicalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {p q : M}, p ≠ q → ¬ Chronological X p q →
    ∀ {c : ℝ → M} {a b : ℝ},
      IsFutureCausalOn X.timeOrientation c a b → c a = p → c b = q →
      ∃ (C : Connection (tangentBundle S)) (T : ℝ) (γ : ℝ → M) (ρ : ℝ → ℝ),
        IsLeviCivita X.metric.toPseudoMetric C ∧
        0 < T ∧ IsAffineGeodesicSegment C γ 0 T ∧
        IsFutureCausalOn X.timeOrientation γ 0 T ∧ γ 0 = p ∧ γ T = q ∧
        (∀ t ∈ Icc 0 T,
          IsNull X.metric.toPseudoMetric (segmentTangent S γ 0 T t) ∧
          segmentTangent S γ 0 T t ∈ X.timeOrientation.futureCausal (γ t)) ∧
        AbsolutelyContinuousOnInterval ρ a b ∧ MonotoneOn ρ (Icc a b) ∧
        ρ a = 0 ∧ ρ b = T ∧ EqOn c (γ ∘ ρ) (Icc a b)

end Specs.Geo0702.Causal.CausalRelations
