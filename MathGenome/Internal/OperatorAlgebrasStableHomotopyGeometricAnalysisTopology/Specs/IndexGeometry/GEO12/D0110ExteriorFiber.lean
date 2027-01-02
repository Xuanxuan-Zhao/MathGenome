import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupertraceDensity

namespace Specs.IndexGeometry.GEO12.D0110ExteriorFiber
open _root_.IndexGeometry.GEO12
open Geometry Forms Spin Kahler C0504.Direct.Local Getzler D01_10
open scoped Kronecker

def exteriorFiber : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W)
    (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
    Represents H D (fun a => form A (gramH H h a)) →
    ∀ (T : CanonicalExterior A g h D) (E : Adapted A g), 0 < A.n → 0 < W.rank →
    ∀ y ∈ E.U, ∀ B : W.fiber y ≃ₗ[ℂ] (Fin W.rank → ℂ),
    (∀ v w, h.h y v w = ∑ k, B v k * star (B w k)) →
    ∃ F : T.E.fiber y ≃ₗ[ℂ] SupertraceDensity.Fiber (2*A.n) W.rank,
      (∀ u k, F u (∅,k) = B (Total.component 0 y (T.identify y u) 0) k) ∧
      (∀ a u, F (T.K.c y (E.b y ((finCongr A.dimension).symm a)) u) =
        (generator (2*A.n) a ⊗ₖ (1 : Coef W.rank)).mulVec (F u)) ∧
      (∀ v w, T.K.h.h y v w = ∑ i, F v i * star (F w i)) ∧
      (∀ u, F (T.G.gamma y u) =
        (volumeMatrix (2*A.n) ⊗ₖ (1 : Coef W.rank)).mulVec (F u))

end Specs.IndexGeometry.GEO12.D0110ExteriorFiber
