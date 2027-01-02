import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideMorse

namespace IndexGeometry.TOP08.SideMorse
universe u

def decomposeType : Prop :=
  ∀ {d : ℕ} (C : Region.{u} d) (_H : Height C),
    ∃ (K : Height C) (xs : List Group), Presents K xs

end IndexGeometry.TOP08.SideMorse
