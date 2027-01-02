import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanBounds

open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.MeanBounds
namespace Specs.IndexGeometry.GEO12.MeanSpatialCommutation

def spatial : Prop :=
  ∀ {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m}
    {g : ℝ → RiemannianMetric M}, smoothMCF I F → normalParametrization I F →
    Induced F I g → ∀ t ∈ I, ∀ x N, LocalNormal F I t x N →
    let f := F t
    let n := N t
    let q := g t
    let h := flowSecondForm f x (n x)
    let H := fun y => scalarMean f y (n y)
    let A := fun j => sharp q x (fun w => h w j)
    let C := fun i j => h i (A j)
    let P := fun i j u v => jet q f n 2 x ![i,j,u,v]
    (∀ i j u v, P i j u v = P i u j v) ∧
    (∀ i j u v, P i j u v = P i v j u) ∧
    (∀ i u j v, P i u j v - P u i j v =
      -(h u j * C i v) + h i j * C u v - h u v * C j i + h i v * C j u) ∧
    ∀ u v, traceMetric q x (P u v) =
      d (fun y => d H y (extend x v y)) x u - d H x (leviCivita q (extend x v) x u)

end Specs.IndexGeometry.GEO12.MeanSpatialCommutation
