import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapFlagFactor

namespace IndexGeometry.TOP08.CapFlagSubdivision
open SmoothPDSpec JointTopology.Homotopy P202.Cellular P202Specs.Topology DeckSpec SimpleMaps CapFlagFactorSpec

def statement : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ (b : M) (T : Subcomplex M), T.carrier = (connectedComponent b)ᶜ →
    ∀ (D : Chains (Pi1 M b)) (Q : Model T b D) (J : Presentation P.h b)
      (r : SimpleMaps.Map J.Y D), J.Reads Q r → SimpleMaps.torsion r 0

end IndexGeometry.TOP08.CapFlagSubdivision
