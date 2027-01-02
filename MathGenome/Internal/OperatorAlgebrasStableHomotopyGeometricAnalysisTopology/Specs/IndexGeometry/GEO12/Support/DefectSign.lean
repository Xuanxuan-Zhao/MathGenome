import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TerminalEntropy

open Set
namespace IndexGeometry.GEO12.DefectSign
open RicciFlow TerminalEntropy

def signType : Prop := ForKernels fun {M g} _ a b _ u =>
  ∀ t ∈ Ico a b, ∀ x : M, defect (g t) (b-t) (potential (b-t) (u t)) x ≤ 0

end IndexGeometry.GEO12.DefectSign
