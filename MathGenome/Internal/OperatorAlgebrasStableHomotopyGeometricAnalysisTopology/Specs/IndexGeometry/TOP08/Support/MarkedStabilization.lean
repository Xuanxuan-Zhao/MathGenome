import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_A1

namespace IndexGeometry.TOP08.MarkedStabilizationSpec
open P202Specs.Topology Geometry JointTopology.Homotopy KTheoryFoundations TwoLevelSpec

def birthType : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim →
  ∀ (x : B.M) (n : ℕ) (A : FiniteGL (BandSpec.RingOf (Pi1 B.M x)) n),
    exhibits D x ⟨n,A⟩ false →
    exhibits D x ⟨n+1,blockGL (Nat.le_succ n) A⟩ false

end IndexGeometry.TOP08.MarkedStabilizationSpec
