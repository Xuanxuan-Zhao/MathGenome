import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic

namespace Specs.IndexGeometry.GEO12.Parabolic
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Parabolic

def complexHeatExistsType : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K},
    0 < M.dim → 0 < E.rank → ∀ (G : Systems.Background E)
      (F : SmoothBundle M ℂ), F.patch = E.patch →
    ∀ (σ : Fin E.rank ≃ Fin F.rank)
      (inc : Sobolev.Field E → Sobolev.Field F)
      (pr : Sobolev.Field F →+ Sobolev.Field E),
    (∀ u a x i, F.coord a x (inc u x) (σ i) = Sobolev.complexify (E.coord a x (u x) i)) →
    (∀ w a x i, E.coord a x (pr w x) i =
      (↑(F.coord a x (w x) (σ i)).re : K) +
      (↑(F.coord a x (w x) (σ i)).im : K) * RCLike.I) →
    ∃ (D : E.Connection) (B : Heat.Data F), B.g = G.metric ∧
      ∀ w : Sobolev.Field F, F.SectionOn Set.univ w →
        pr (Heat.L B w) = Geometry.roughLaplacian G.metric D (pr w)

end Specs.IndexGeometry.GEO12.Parabolic
