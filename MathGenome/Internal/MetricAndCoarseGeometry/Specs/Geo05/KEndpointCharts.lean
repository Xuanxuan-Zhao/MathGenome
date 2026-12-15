import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartMesh
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartTuples

/-! The constant-speed interpolants and isometric endpoint charts of C04.05. -/

open Set unitInterval
open scoped ENNReal

namespace Geo05.EndpointChartSpec

open ChartGridSpec (Grid)
open ChartMeshSpec (meshTime)
open LocalSegmentSpec (LocalGeodesic)
open LocalSegmentSpec.LocalGeodesic (endpoint)

universe u

variable {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}

/-- The path is the normalized joining segment on each grid interval. -/
def Interpolates (p : Fin (n + 1) → X) (c : LocalGeodesic o) : Prop :=
  ∀ i : Fin n, ∃ s : SegmentSpec.GeodesicSegment (p i.castSucc) (p i.succ),
    ∀ t : I, c.val (Icc.convexComb (meshTime i.castSucc) (meshTime i.succ) t) = s.val t

/-- The grid samples the center path, with each subarc shorter than the chart radius. -/
def Samples (G : Grid o δ n) (c : LocalGeodesic o) : Prop :=
  (∀ i, G.vertices i = c.val (meshTime i)) ∧
  ∀ i : Fin n,
    Specs.Geo05.PathOps.lengthValue
      ((⟨c.val, c.property.1, rfl⟩ : Path o (c.val 1)).subpath
        (meshTime i.castSucc) (meshTime i.succ)) < ENNReal.ofReal δ

/-- On the specified sets the endpoint map is bijective and preserves distances. -/
def IsEndpointChart (A : Set (LocalGeodesic o)) (B : Set X) : Prop :=
  BijOn endpoint A B ∧ ∀ c ∈ A, ∀ d ∈ A, dist c d = dist (endpoint c) (endpoint d)

/-- An isometric endpoint chart on both balls of the same radius. -/
def ChartsAt (c : LocalGeodesic o) (δ : ℝ) : Prop :=
  IsEndpointChart (Metric.closedBall c δ) (Metric.closedBall (endpoint c) δ) ∧
  IsEndpointChart (Metric.ball c δ) (Metric.ball (endpoint c) δ)

def interpolate : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {y : X} {p : Fin (n + 1) → X},
    G.MidpointEquations y p → ∃! c : LocalGeodesic o, Interpolates p c

def interpolantDist : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {y y' : X} {p p' : Fin (n + 1) → X}
    {c c' : LocalGeodesic o},
    G.MidpointEquations y p → G.MidpointEquations y' p' →
    Interpolates p c → Interpolates p' c' →
    ∀ t : I, dist (c.val t) (c'.val t) ≤ (t : ℝ) * dist y y'

def recoverTuple : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {c : LocalGeodesic o}, Samples G c →
    ∀ d : LocalGeodesic o, dist d c ≤ δ →
    let p := fun i => d.val (meshTime i)
    G.MidpointEquations (endpoint d) p ∧ Interpolates p d

def endpointCharts : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {c : LocalGeodesic o}, Samples G c → ChartsAt c δ

def existsEndpointCharts : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    ∀ {o : X} (c : LocalGeodesic o), ∃ δ > 0, ChartsAt c δ

end Geo05.EndpointChartSpec
