import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImage

open IndexGeometry.GEO12
namespace IndexGeometry.TOP05.DirectImageIndependenceSpec
open DirectImageSpec IndexNormalSpec

def result : Prop :=
  ∀ {M : Manifold} (g : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)], Closed M →
    ∀ {n : ℕ} (i : M → V n), Embedded i →
    ∀ C D, Splitting i C → Splitting i D →
    ∀ (T : Tube i C) (U : Tube i D), DiskBase T →
    ∀ (B B' : Theory) (h : RiemannianMetric M) f,
      Computes B g g T f → Computes B' g h U f

end IndexGeometry.TOP05.DirectImageIndependenceSpec
