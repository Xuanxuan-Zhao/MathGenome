import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD01_01

namespace IndexGeometry.GEO12.OrderSymbolClass
open IndexGeometry.TOP05 RelativeKSpec SymbolSpec

def comparison : Prop := ∀ {M : Manifold}, Closed M →
  ∃ g : RiemannianMetric M, ∀ (C : SymbolSpec.Model M) {D T : SmoothBundle M ℂ}
    (r : ℝ) (σ : Psi.Symbol D T) (t : Triple (A C)), D01_01.Clutches C σ t →
      ∃ w, Rel t w ∧ D01_01.Clutches C
        (fun x ξ => (σ x ξ).comp (OrderChange.radial g D r x ξ)) w

end IndexGeometry.GEO12.OrderSymbolClass
