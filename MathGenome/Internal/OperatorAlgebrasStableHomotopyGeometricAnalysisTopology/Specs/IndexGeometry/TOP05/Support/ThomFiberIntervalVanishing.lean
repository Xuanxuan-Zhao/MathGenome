import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberNaturalControl

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : BU} (M : Realization B) (E : Exhaustion B) [Preadditive H]
  (S : H ≌ H) (z : ControlFamily M E S)

/-- Sum of the transported edges from i up to but excluding j. -/
def intervalSum (P : Base B) {i j : Index} (h : i ≤ j) :
    (filtered M E P ⋙ L ⋙ S.functor).obj i ⟶ M.T (part E P j) :=
  Nat.decreasingInduction (n := j.down)
    (motive := fun k _ => (filtered M E P ⋙ L ⋙ S.functor).obj ⟨k⟩ ⟶ M.T (part E P j))
    (fun k hk x =>
      z P ⟨k⟩ ≫ M.arrow (grow E P (i := ⟨k+1⟩) (j := j) hk) +
      (filtered M E P ⋙ L ⋙ S.functor).map (TelescopeSpec.step ⟨k⟩) ≫ x)
    0 (show i.down ≤ j.down from h)

def IntervalTests : Prop :=
  ∀ (P : Base B) {i j : Index} (h : i ≤ j) (Z : H) (w : M.T (part E P j) ⟶ Z),
    M.arrow (grow E P h) ≫ w = 0 →
    ∃ b : (filtered M E P ⋙ L ⋙ S.functor).obj j ⟶ Z,
      intervalSum M E S z P h ≫ w = S.functor.map (M.arrow (grow E P h)) ≫ b

def intervalVanishingSpec : Prop :=
  ∀ {B : BU} (_F : BottSystem B) (M : Realization B) (_w : M.Invariance),
    ∃ E : Exhaustion B, ∀ a : Operation M E,
    ∃ v : ∀ P : Base B, M.T P ⟶ M.T P,
      (∀ P, v P = 𝟙 _ ↔ (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)) ∧
      (∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ v Q = v P ≫ M.arrow u) ∧
      ∀ [Preadditive H] (S : H ≌ H) (_α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor)
        (z : ControlFamily M E S), ControlTestsFor S z v → Extension.NaturalControl S z →
        IntervalTests M E S z → ∀ G : Exhaustion B, (∀ i, E.sets i ⊆ G.sets i) →
        (∀ Q : Base B, ConnectedTest Q → ∀ i, PathConnectedSpace (part G Q i).X) →
        ∀ P : Base B, ConnectedTest P →
          ∃ x, TelescopeSpec.delta (filtered M E P ⋙ L ⋙ S.functor) (M.T P) x =
            fun i => z P i ≫ M.arrow (inc E P (TelescopeSpec.next i))

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
