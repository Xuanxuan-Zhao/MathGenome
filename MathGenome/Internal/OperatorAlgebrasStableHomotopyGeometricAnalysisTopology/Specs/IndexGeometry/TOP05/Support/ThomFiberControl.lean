import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberEdges

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
variable {B : BU} {M : Realization B} {E : Exhaustion B}

abbrev ControlFamily (M : Realization B) (E : Exhaustion B) (S : H ≌ H) :=
  ∀ (P : Base B) i, (filtered M E P ⋙ L ⋙ S.functor).obj i ⟶
    M.T (part E P (TelescopeSpec.next i))

/-- The value is supplied explicitly because its construction lives in the
implementation of ThomFiberEdges. -/
def ControlTestsFor [Preadditive H] (S : H ≌ H) (z : ControlFamily M E S)
    (value : ∀ P : Base B, M.T P ⟶ M.T P) : Prop :=
  ∀ (P : Base B) (Z : H) (v : M.T P ⟶ Z), value P ≫ v = v ↔
    ∃ x, TelescopeSpec.delta (filtered M E P ⋙ L ⋙ S.functor) Z x =
      fun i => z P i ≫ M.arrow (inc E P (TelescopeSpec.next i)) ≫ v

def controlledValueSpec : Prop :=
  ∀ {B : BU} {M : Realization B} {E : Exhaustion B} (_D : DayModel)
    (a : Operation M E) [Preadditive H] (S : H ≌ H)
    (_α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor),
    ∃ (v : ∀ P : Base B, M.T P ⟶ M.T P) (z : ControlFamily M E S),
      (∀ P, v P = 𝟙 _ ↔ (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)) ∧
      (∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ v Q = v P ≫ M.arrow u) ∧
      ControlTestsFor S z v

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized
