import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_03

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 Heat Heat.Radial

def normalExistsType : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E),
    ∃ ρ : ℝ, Nonempty (Normal A.g ρ)

end Specs.IndexGeometry.GEO12
