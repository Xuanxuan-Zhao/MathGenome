import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LipschitzCalculus
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Distance

set_option autoImplicit false

namespace Specs.Geo0702.Causal.AuxiliaryLength

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.MetricData P202.CurveData P202.CompleteExponentialData P202.CurveConnectionData
open Specs.Geo0702.Causal.Conventions Set MeasureTheory

universe u

def ChartsIffDistanceLipschitz : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (h : RiemannianMetric S)
    (c : ℝ → M) (a b : ℝ),
    LocallyLipschitzInChartsOn S c (Icc a b) ↔
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, lengthDistance h (c u) (c v) ≤ K * |u - v|

def DistanceLeIntegralSpeed : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (h : RiemannianMetric S)
    {c : ℝ → M} {a b : ℝ}, LocallyLipschitzInChartsOn S c (Icc a b) →
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      lengthDistance h (c u) (c v) ≤ ∫ t in u..v, speed h c t

def DistanceLipschitzOfSpeedBound : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (h : RiemannianMetric S)
    {c : ℝ → M} {a b : ℝ}, LocallyLipschitzInChartsOn S c (Icc a b) →
    ∀ K : ℝ, 0 ≤ K → (∀ᵐ t ∂volume.restrict (Ioo a b), speed h c t ≤ K) →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, lengthDistance h (c u) (c v) ≤ K * |u - v|

def SpeedLeDistanceLipschitz : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (h : RiemannianMetric S)
    (c : ℝ → M) {a b : ℝ}, a < b →
    ∀ K : ℝ, 0 ≤ K →
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, lengthDistance h (c u) (c v) ≤ K * |u - v|) →
      ∀ t ∈ Icc a b, ∀ w : TangentSpace S (c t),
        HasVelocityWithinAt S c (Icc a b) t w → tangentNorm h (c t) w ≤ K

end Specs.Geo0702.Causal.AuxiliaryLength
