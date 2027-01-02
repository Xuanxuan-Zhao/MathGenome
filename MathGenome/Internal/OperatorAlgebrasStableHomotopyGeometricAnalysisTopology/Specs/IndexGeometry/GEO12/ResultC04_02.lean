import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_01

noncomputable section
open scoped Manifold
namespace Specs.IndexGeometry.GEO12.C0402
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.FirstVariation

/-- Test imposes zero trace on the entire boundary, vacuous in the closed case. -/
def secondVariation : Prop :=
  ∀ (S N : Manifold) [CompactSpace S] (g : RiemannianMetric N)
    (A : Hypersurface S N g) (P : ChartPartition S), A.minimal →
    ∀ (f : Hypersurface.Test S) (V : Variation A), V.Fixed →
    (∀ x, V.speed x = f.val x • A.nu x) →
    HasDerivAt (deriv (fun t => mapArea g P (V.map t))) (A.smoothQ P f f) 0

def polarization : Prop :=
  ∀ (S N : Manifold) [CompactSpace S] (g : RiemannianMetric N)
    (A : Hypersurface S N g) (P : ChartPartition S), A.minimal →
    ∀ f k : Hypersurface.Test S,
      A.smoothQ P f k = A.integrate P (fun x => -f.val x * A.jacobi k.val x)
end Specs.IndexGeometry.GEO12.C0402
