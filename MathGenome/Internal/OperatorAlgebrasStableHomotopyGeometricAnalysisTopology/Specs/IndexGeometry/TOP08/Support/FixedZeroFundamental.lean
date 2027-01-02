import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1

open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.FixedZeroFundamentalSpec
open NormalMapSpec PDSpec

def fundamentalExistsType : Prop :=
  ∀ (M : Manifold) (_ : Closed M) (o : GEO12.Orientation M) {n d : ℕ}
    (hn : M.dim = n) (u : M → V d), Embedded M u →
    ∃ z : H (X := space M) (bd M) n, Fundamental M o u hn z

end IndexGeometry.TOP08.FixedZeroFundamentalSpec
