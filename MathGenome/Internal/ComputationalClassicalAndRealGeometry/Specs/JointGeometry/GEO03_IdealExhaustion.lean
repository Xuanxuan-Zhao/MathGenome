import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_KleinTriangle
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ModelPolarDomains

/-! Exhaustion of a Klein triangle by finite triangles with the same barycenter. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.IdealExhaustionSpecs

open Set Filter
open scoped Topology
open SmoothManifolds.AtlasData (SmoothManifold)
open P202.MetricData (RiemannianMetric)
open P202.ModelPolarData (HasProjectionChart)
open SpaceFormSpecs (Hyperboloid IsInducedHyperboloidMetric)
open KleinTriangleSpecs (Triangle openDisk diskRegion project area)

def hull (T : Triangle) := convexHull ℝ (range T.vertex)

def barycenter (T : Triangle) := Finset.univ.centroid ℝ T.vertex

def factor (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

def contractedVertex (T : Triangle) (n : ℕ) (i : Fin 3) :=
  AffineMap.lineMap (barycenter T) (T.vertex i) (factor n)

def finiteExhaustionType : Prop :=
  ∀ T : Triangle, ∃ F : ℕ → Triangle,
    (∀ n i, (F n).vertex i = contractedVertex T n i) ∧
    (∀ n i, (F n).vertex i ∈ openDisk) ∧
    (∀ n, diskRegion (F n) = hull (F n)) ∧
    Monotone (fun n => hull (F n)) ∧
    (⋃ n, hull (F n)) = interior (hull T) ∧
    Tendsto factor atTop (𝓝 1)

def boundaryNullType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S), HasProjectionChart S → IsInducedHyperboloidMetric g →
    ∀ T : Triangle,
      P202.CutNullData.volume g (project ⁻¹' (diskRegion T \ interior (hull T))) = 0

def areaExhaustionType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (hg : IsInducedHyperboloidMetric g),
    HasProjectionChart S → ∀ (T : Triangle) (F : ℕ → Triangle),
    (∀ n i, (F n).vertex i = contractedVertex T n i) →
    Tendsto (fun n => area g hg (F n)) atTop (𝓝 (area g hg T))

end JointGeometry.IdealExhaustionSpecs
