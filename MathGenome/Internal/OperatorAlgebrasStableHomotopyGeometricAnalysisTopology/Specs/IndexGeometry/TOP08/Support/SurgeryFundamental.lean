import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1

namespace IndexGeometry.TOP08.Surgery.Fundamental
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec NormalMapSpec

def existsFundamentalType : Prop :=
  ∀ {n d : ℕ} (M : Manifold) (_ : CompactSpace M) (o : GEO12.Orientation M)
    (u : M → V d), Embedded M u → 2 ≤ n → ∀ hn : M.dim = n,
    ∃ z : PDSpec.H (X := space M) (bd M) n, NormalMapSpec.Fundamental M o u hn z

end IndexGeometry.TOP08.Surgery.Fundamental
