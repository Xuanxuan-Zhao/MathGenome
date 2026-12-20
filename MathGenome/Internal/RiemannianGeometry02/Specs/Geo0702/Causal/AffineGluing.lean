import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ArcLength
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LocalMaximum
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AffineGeodesics

set_option autoImplicit false

namespace Specs.Geo0702.Causal.AffineGluing

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.SecondVariationData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.ArcLength
open Specs.Geo0702.Causal.NormalData
open Set
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- At every arclength time, a positive-length closed subarc containing a relative
neighborhood of that time attains the radial maximum in a convex normal time
neighborhood. At an interior time the subarc tests both sides together. -/
def LocallyMaximizesRadialLength (X : Spacetime S) (h : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (d : ℝ → M) (L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧ r ≤ L ∧ Icc l r ∈ 𝓝[Icc 0 L] t ∧
    ∃ (U : Set M) (F : CurveFamily (Phase S)) (N : ConvexNormalNeighborhood C F U),
      IsInTimeChart X.timeOrientation h U ∧ MapsTo d (Icc l r) U ∧
      lorentzianLength X.metric.toPseudoMetric d l r =
        Real.sqrt (-N.logEnergy X.metric.toPseudoMetric (d l) (d r))

/-- One affine future causal segment with the original ordered trace and length.
The new parameter is allowed to be constant during any pause in the original curve. -/
def AffineGluingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita X.metric.toPseudoMetric C →
    ∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn X.timeOrientation c a b →
    ¬ EqOn c (fun _ => c a) (Icc a b) →
    (∃ d : ℝ → M, FactorsThroughLength h c d a b ∧
      LocallyMaximizesRadialLength X h C d (accumulatedLength h c a b)) →
    ∃ (T : ℝ) (γ : ℝ → M) (ρ : ℝ → ℝ),
      0 < T ∧ IsAffineGeodesicSegment C γ 0 T ∧ IsFutureCausalOn X.timeOrientation γ 0 T ∧
      (∀ t ∈ Icc 0 T, segmentTangent S γ 0 T t ∈ X.timeOrientation.futureCausal (γ t)) ∧
      AbsolutelyContinuousOnInterval ρ a b ∧ MonotoneOn ρ (Icc a b) ∧
      ρ a = 0 ∧ ρ b = T ∧ EqOn c (γ ∘ ρ) (Icc a b) ∧
      lorentzianLength X.metric.toPseudoMetric γ 0 T = lorentzianLength X.metric.toPseudoMetric c a b

end Specs.Geo0702.Causal.AffineGluing
