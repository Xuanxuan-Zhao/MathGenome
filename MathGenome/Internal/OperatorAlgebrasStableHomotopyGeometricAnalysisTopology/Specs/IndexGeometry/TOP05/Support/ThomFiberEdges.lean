import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberRigidity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def connectedEnlargementSpec : Prop :=
  ∀ {B : BU} (_F : BottSystem B) (E : Exhaustion B),
    ∃ G : Exhaustion B, (∀ i, E.sets i ⊆ G.sets i) ∧
      ∀ (P : Base B), ConnectedTest P → ∀ i, PathConnectedSpace (part G P i).X

namespace Realized
variable {B : BU} {P Q : Base B}

abbrev suspendedArrow (M : Realization B) (u : Over P Q) :=
  (suspensionFunctor ⋙ L).map (M.map u)

abbrev suspendedParts (M : Realization B) (G : Exhaustion B) (P : Base B) :=
  filtered M G P ⋙ suspensionFunctor ⋙ L

def EdgeConditions [Preadditive H] (M : Realization B) (E : Exhaustion B)
    (a : Operation M E) (G : Exhaustion B)
    (y : ∀ (P : Base B) i, (suspendedParts M G P).obj i ⟶ M.T P) : Prop :=
  (∀ P, (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P) ↔
    ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T P) x = y P) ∧
  ∀ {P Q : Base B} (u : Over P Q),
    ∃ x, TelescopeSpec.delta (suspendedParts M G P) (M.T Q) x =
      fun i => (show (suspendedParts M G P).obj i ⟶ M.T Q from
        suspendedArrow M (Filtration.push G u i) ≫ y Q i) - y P i ≫ M.arrow u

def naturalEdgesSpec : Prop :=
  ∀ {B : BU} {M : Realization B} {E : Exhaustion B} (_D : DayModel)
    (a : Operation M E) [Preadditive H] (G : Exhaustion B) (_w : M.Invariance),
    ∃ y, EdgeConditions M E a G y

def naturalValueSpec : Prop :=
  ∀ {B : BU} {M : Realization B} {E : Exhaustion B} (_D : DayModel) (a : Operation M E),
    ∃ v : ∀ P : Base B, M.T P ⟶ M.T P,
      (∀ P, v P = 𝟙 _ ↔ (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)) ∧
      ∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ v Q = v P ≫ M.arrow u

end Realized
end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence
