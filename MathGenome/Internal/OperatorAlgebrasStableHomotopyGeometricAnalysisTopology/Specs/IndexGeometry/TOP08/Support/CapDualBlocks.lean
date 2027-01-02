import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapFlagFactor

noncomputable section
namespace IndexGeometry.TOP08.CapDualBlocksSpec
open SmoothPDSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps
open DualCells Structures JointTopology.Homotopy CapFlagFactorSpec

def statement : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ z : PDSpec.cycles (X := TopCat.of M) P.sub.carrier M.dim,
    fundamental (M.model.boundary M) z.val →
    ∀ (b : M) (R : Subcomplex M),
    R.carrier = P.sub.carrier ∪ (connectedComponent b)ᶜ →
    ∀ (C U : Chains (Pi1 M b)) (P₁ : Model R b C) (E : Dual M.dim C U)
      (J : Presentation P.h b) (y : ZChain M M.dim)
      (l : ∀ s : S M M.dim, ¬inside R.carrier s → S (IdSpace b) M.dim)
      (a : SimpleMaps.Map U J.Y),
      (∀ s ∈ y.support, flag P.h s) →
      relCycle (M.model.boundary M) y → relZero (M.model.boundary M) (y-z.val) →
      (∀ s : S M M.dim, flag P.h s → ¬inside R.carrier s → y s = 1 ∨ y s = -1) →
      (∀ s u, post (down b) (l s u) = s) →
      J.Blocks P₁ l y E a → SimpleMaps.torsion a 0

end IndexGeometry.TOP08.CapDualBlocksSpec
