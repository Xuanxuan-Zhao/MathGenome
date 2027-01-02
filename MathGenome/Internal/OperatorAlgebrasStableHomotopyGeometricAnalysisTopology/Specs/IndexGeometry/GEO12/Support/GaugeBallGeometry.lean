import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeSpaces

open P102.U4 P102.Sobolev
open IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeBallGeometry

def ballGeometry : Prop :=
  ∀ (c : X) (R : ℝ), 0 < R →
    ∃ e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X,
      Geometry.IsLipschitzOpen
        (Extension.geometricOpen e ⟨Metric.ball c R, Metric.isOpen_ball⟩ :
          Set (GraphPieces.Ambient 3))

end Specs.IndexGeometry.GEO12.GaugeBallGeometry
