import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Hypersurfaces
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration

noncomputable section
open scoped Manifold ContDiff CompactlySupported Topology
open Filter P202.GreenData
namespace IndexGeometry.GEO12.FirstVariation
open Geometry
variable {S N : Manifold} {g : RiemannianMetric N}

/-- Area computed directly from a map, requiring no choice of normals at later times. -/
def mapArea (g : RiemannianMetric N) (P : ChartPartition S) (F : S → N) :=
  Integration.chartSum P fun a x =>
    let e := fun i => mfderiv S.model N.model F x (chartFrame a x i)
    Real.sqrt (Matrix.of fun i j => g.g (F x) (e i) (e j)).det

structure Variation (A : Hypersurface S N g) where
  map : ℝ → S → N
  initial : map 0 = A.F
  smooth : ∀ x : S, ContMDiffAt ((𝓘(ℝ, ℝ)).prod S.model) N.model ∞
    (Function.uncurry map) (0, x)
  immersions : ∀ᶠ t in 𝓝 (0 : ℝ), Immersion S N (map t)

variable {A : Hypersurface S N g}
def Variation.speed (V : Variation A) (x : S) : Tangent N (A.F x) :=
  (congrFun V.initial x) ▸ mfderiv 𝓘(ℝ, ℝ) N.model (fun t => V.map t x) 0 (1 : ℝ)

def Variation.Fixed (V : Variation A) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ S.model.boundary S, V.map t x = A.F x

def Stationary (A : Hypersurface S N g) (P : ChartPartition S) : Prop :=
  ∀ V : Variation A, V.Fixed → HasDerivAt (fun t => mapArea g P (V.map t)) 0 0

def Flux (A : Hypersurface S N g) (X : TangentField S) (r : ℝ) : Prop :=
  ∀ (G : P202.MetricData.RiemannianMetric S.presentation),
    Integration.SameMetric A.induced G → ∀ b : BoundaryGeometry G,
    ∃ Q : C_c(SmoothManifolds.BoundaryData.intrinsicBoundary S.presentation, ℝ),
      (∀ p, Q p = A.induced.g p.val (X p.val) ((Atlas.tangentEquiv S p.val).symm (b.normal p))) ∧
      r = P202.VolumeData.integral b.metric Q

end IndexGeometry.GEO12.FirstVariation

namespace Specs.IndexGeometry.GEO12.C0401
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.FirstVariation

def formula : Prop :=
  ∀ (S N : Manifold) [CompactSpace S] (g : RiemannianMetric N)
    (A : Hypersurface S N g) (P : ChartPartition S) (V : Variation A)
    (X : TangentField S) (f : S → ℝ), VectorFieldOn S Set.univ X → ScalarOn S Set.univ f →
    (∀ x, V.speed x = mfderiv S.model N.model A.F x (X x) + f x • A.nu x) →
    ∃ r, Flux A X r ∧ HasDerivAt (fun t => mapArea g P (V.map t))
      (A.integrate P (fun x => f x * A.meanCurvature x) + r) 0

/-- The ambient manifold has no boundary, as in the unrestricted ambient
exponential variations of C04.01. The source may have boundary. -/
def euler : Prop :=
  ∀ (S N : Manifold) [CompactSpace S], N.model.boundary N = ∅ →
    ∀ (g : RiemannianMetric N) (A : Hypersurface S N g) (P : ChartPartition S),
      Stationary A P ↔ A.minimal
end Specs.IndexGeometry.GEO12.C0401
