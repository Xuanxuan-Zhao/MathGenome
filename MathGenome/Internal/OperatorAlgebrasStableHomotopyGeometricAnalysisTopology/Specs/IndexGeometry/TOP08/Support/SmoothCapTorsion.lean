import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD

noncomputable section
namespace IndexGeometry.TOP08.SmoothCapTorsionSpec
open P202.Cellular P202Specs.Topology DeckSpec SimpleMaps SmoothPDSpec DualCells

def statement : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (P : SimpleSpec.SmoothPair M (M.model.boundary M)),
    letI := P.cw
    ∀ z : PDSpec.cycles (X := TopCat.of M) P.sub.carrier M.dim,
    fundamental (M.model.boundary M) z.val →
    ∀ (b : M) (R T : Subcomplex M),
    R.carrier = P.sub.carrier ∪ (connectedComponent b)ᶜ →
    T.carrier = (connectedComponent b)ᶜ →
    ∀ (C D U : Chains (Pi1 M b)) (P₁ : Model R b C) (P₂ : Model T b D)
      (E : Dual M.dim C U) (f : SimpleMaps.Map U D) (w : ZChain (IdSpace b) M.dim),
    supported (connectedComponent b)ᶜ
      (z.val - (show ZChain M M.dim from push (⟨projection (ContinuousMap.id M) b,
        continuous_fst.comp continuous_subtype_val⟩ : C(IdSpace b,M)) M.dim w)) →
    capMatrix false P₁ P₂ w E f → SimpleMaps.torsion f 0

end IndexGeometry.TOP08.SmoothCapTorsionSpec
