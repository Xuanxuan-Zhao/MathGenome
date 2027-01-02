import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeBallGeometry
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskRellich

open P102.U4 P102.Sobolev
open IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeBallGeometry

/-- The disk charts use the same orthonormal coordinates as the preimage
in the Sobolev extension interface. -/
theorem ballGeometry (c : X) (R : ℝ) (hR : 0 < R) :
    ∃ e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X,
      P102.Sobolev.Geometry.IsLipschitzOpen
        (Extension.geometricOpen e ⟨Metric.ball c R, Metric.isOpen_ball⟩ :
          Set (GraphPieces.Ambient 3)) := by
  exact ⟨P102.Fractional.geometryCoordinates 3,
    A056.Disk.isBoundedLipschitzOpen (n := 3) ⟨by decide, c, R, hR⟩⟩

end IndexGeometry.GEO12.GaugeBallGeometry
