import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_2

namespace IndexGeometry.TOP08.Puncture
open Geometry Set

def geometryStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ M : Space, IsHomotopySphere n M → SimplyConnectedSpace M →
    ∀ D E : Disk n M, Disjoint D.body E.body →
      ∃ (B : IncomingManifold) (C : MarkedCobordism B) (j : C.W → M), Realizes D E C j

end IndexGeometry.TOP08.Puncture
