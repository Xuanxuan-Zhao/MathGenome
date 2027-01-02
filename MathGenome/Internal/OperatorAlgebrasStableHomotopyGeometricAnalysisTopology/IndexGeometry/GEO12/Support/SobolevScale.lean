import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleIntegers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleRegularity

namespace IndexGeometry.GEO12.Sobolev.Scale

theorem comparison : Specs.IndexGeometry.GEO12.SobolevScale.comparison :=
  coreComparison

theorem norms : Specs.IndexGeometry.GEO12.SobolevScale.norms :=
  coreNorms

theorem integers : Specs.IndexGeometry.GEO12.SobolevScale.integers :=
  provedIntegers

theorem inclusion : Specs.IndexGeometry.GEO12.SobolevScale.inclusion :=
  coreInclusion

theorem realization : Specs.IndexGeometry.GEO12.SobolevScale.realization :=
  provedRealization

theorem regularity : Specs.IndexGeometry.GEO12.SobolevScale.regularity :=
  provedRegularity

theorem transport : Specs.IndexGeometry.GEO12.SobolevScale.transport :=
  coreTransport

end IndexGeometry.GEO12.Sobolev.Scale
