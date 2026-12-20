import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SecondVariation

set_option autoImplicit false

namespace Specs.Geo0702.Causal.AvezSeifert

open SmoothManifolds.AtlasData (SmoothManifold)
open P202.ConnectionData (Connection tangentBundle)
open P202.SecondVariationData (IsAffineGeodesicSegment segmentTangent)
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity
open Set

universe u

/-- D02.10: finite time separation and a maximizing future affine geodesic
between distinct causally related points, of the type dictated by chronology. -/
def AvezSeifertType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    (∀ p q : M, timeSeparation X p q < ⊤) ∧
    (∀ p : M, timeSeparation X p p = 0) ∧
    ∀ p q : M, p ≠ q → CausalReachable X p q →
      ∃ (C : Connection (tangentBundle S)) (T : ℝ) (γ : ℝ → M),
        IsLeviCivita X.metric.toPseudoMetric C ∧
        0 < T ∧ IsAffineGeodesicSegment C γ 0 T ∧
        IsFutureCausalOn X.timeOrientation γ 0 T ∧ γ 0 = p ∧ γ T = q ∧
        (∀ t ∈ Icc 0 T, segmentTangent S γ 0 T t ∈ X.timeOrientation.futureCausal (γ t)) ∧
        ENNReal.ofReal (lorentzianLength X.metric.toPseudoMetric γ 0 T) = timeSeparation X p q ∧
        (Chronological X p q → ∀ t ∈ Icc 0 T,
          IsTimelike X.metric.toPseudoMetric (segmentTangent S γ 0 T t)) ∧
        (¬ Chronological X p q → ∀ t ∈ Icc 0 T,
          IsNull X.metric.toPseudoMetric (segmentTangent S γ 0 T t))

end Specs.Geo0702.Causal.AvezSeifert
