import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LengthDistance
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurveCovariantDerivative
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CompleteExponentialMinimizers

set_option autoImplicit false

namespace Specs.Geo0702.Core.Distance

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData
open P202.MetricData P202.CurveData P202.DistanceData P202.CompleteExponentialData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Lengths of connectors from the shared piecewise smooth path class. -/
def smoothPathLengths (g : RiemannianMetric S) (p q : M) : Set ℝ :=
  {L | ∃ a b : ℝ, ∃ c : Geo0702.BasedPath S a b p q,
    L = ∫ t in a..b, speed g (IccExtend c.val.ordered c.val.toFun) t}

/-- Used only for points in a common connected component. -/
noncomputable def smoothDistance (g : RiemannianMetric S) (p q : M) : ℝ :=
  sInf (smoothPathLengths g p q)

/-- The norm of a coordinate vector in the metric frozen at the chart point. -/
noncomputable def fixedNorm (g : RiemannianMetric S) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (x : M) (hx : x ∈ e.source) (w : Euclidean n) : ℝ :=
  tangentNorm g x ((tangentStructure S).fiberCoordinates.equiv e he x hx |>.symm w)

def ComponentDistanceEq : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (o : M) (p q : connectedComponent o),
    smoothDistance g p.val q.val = componentDistance g o p q

def LengthDistanceEq : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (p q : M),
    smoothDistance g p q = lengthDistance g p q

def ComponentMetric : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (o : M),
    (∀ p q : connectedComponent o, (smoothPathLengths g p.val q.val).Nonempty ∧
      BddBelow (smoothPathLengths g p.val q.val)) ∧
    ∃ d : MetricSpace (connectedComponent o),
      d.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (connectedComponent o)) ∧
      ∀ p q, @dist _ d.toDist p q = smoothDistance g p.val q.val

def LocalComparison : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (x : M) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (hx : x ∈ e.source)
    (ε : ℝ), 0 < ε → ε < 1 →
    let N := fixedNorm g e he x hx
    ∃ R : ℝ, 0 < R ∧
      {w : ModelSpace n .euclidean | N (w.val - (e x).val) ≤ R} ⊆ e.target ∧
      ∀ y ∈ e.source, ∀ z ∈ e.source,
        N ((e y).val - (e x).val) < R / 4 →
        N ((e z).val - (e x).val) < R / 4 →
        (1 - ε) * N ((e z).val - (e y).val) ≤ smoothDistance g y z ∧
          smoothDistance g y z ≤ (1 + ε) * N ((e z).val - (e y).val)

def InfinitesimalSpeedBound : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (o : M) (c : ℝ → M) {a b : ℝ}, a < b →
    MapsTo c (Icc a b) (connectedComponent o) →
    ∀ L : ℝ, 0 ≤ L →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, smoothDistance g (c s) (c t) ≤ L * |s - t|) →
      ∀ t ∈ Icc a b, ∀ v : TangentSpace S (c t),
        P202.CurveConnectionData.HasVelocityWithinAt S c (Icc a b) t v → tangentNorm g (c t) v ≤ L

end Specs.Geo0702.Core.Distance
