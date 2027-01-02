import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Todd

namespace Specs.IndexGeometry.GEO12.D0110Radial
open _root_.IndexGeometry.GEO12
open Forms Geometry Kahler _root_.IndexGeometry.GEO12.D01_10

def canonicalLocalSpin : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W)
    (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
    Represents H D (fun a => form A (gramH H h a)) →
    ∀ (T : CanonicalExterior A g h D) (x : M),
      ∃ B : SupertraceDensity.LocalSpin T.G A.n W.rank x,
        B.s = (fun _ => true) ∧ CanonicalCurvature A g D x B.Q

end Specs.IndexGeometry.GEO12.D0110Radial
