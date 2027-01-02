import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfShuffleData

namespace IndexGeometry.TOP05.HopfSeries.Columns
open HopfRestrictionSpec

def shuffleKernelSpec : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ U V, Extension A U V →
    ∀ (G : Generator A U V) (L : Readers p I), Reads G L → ShuffleKernel G L

end IndexGeometry.TOP05.HopfSeries.Columns
