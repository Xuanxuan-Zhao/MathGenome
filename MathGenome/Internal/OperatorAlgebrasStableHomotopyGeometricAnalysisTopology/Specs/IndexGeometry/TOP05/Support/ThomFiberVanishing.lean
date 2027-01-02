import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberControl

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Independent consequence with the exhaustion and the induced endomorphism
chosen before any edge or control data. -/
def connectedEdgeVanishingSpec : Prop :=
  ∀ {B : BU} (_F : BottSystem B) (M : Realization B) (_w : M.Invariance),
    ∃ E : Exhaustion B, ∀ a : Operation M E,
    ∃ v : ∀ P : Base B, M.T P ⟶ M.T P,
      (∀ P, v P = 𝟙 _ ↔ (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)) ∧
      (∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ v Q = v P ≫ M.arrow u) ∧
      ∀ [Preadditive H] (S : H ≌ H) (_α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
        (G : Exhaustion B), (∀ i, E.sets i ⊆ G.sets i) →
        (∀ Q : Base B, ConnectedTest Q → ∀ i, PathConnectedSpace (part G Q i).X) →
        ∀ y, EdgeConditions M E a G y → ∀ z, ControlTestsFor (E := E) S z v →
        ∀ P : Base B, ConnectedTest P →
          ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
