import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomConnectedDetection

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} (M : Realization B) (E : Exhaustion B)

abbrev SW := Spans.WD OrderedSmash.W

abbrev filtered (P : Base B) : Index ⥤ OrthogonalSpec.Seq.{0} where
  obj i := (M.obj (part E P i)).E
  map f := M.map (grow E P (leOfHom f))
  map_id i := M.identity (part E P i)
  map_comp f g := M.compose (grow E P (leOfHom f)) (grow E P (leOfHom g))

def legs (P : Base B) : filtered M E P ⟶ (Functor.const Index).obj (M.obj P).E where
  app i := M.map (inc E P i)
  naturality i j f := by
    change M.map (grow E P (leOfHom f)) ≫ M.map (inc E P j) = M.map (inc E P i) ≫ 𝟙 _
    rw [Category.comp_id,← M.compose]
    rfl

def onBase {P Q : Base B} (u : Over P Q) : filtered M E P ⟶ filtered M E Q where
  app i := M.map (Filtration.push E u i)
  naturality := by
    intro i j f
    change M.map (grow E P (leOfHom f)) ≫ M.map (Filtration.push E u j) =
      M.map (Filtration.push E u i) ≫ M.map (grow E Q (leOfHom f))
    rw [← M.compose,← M.compose]
    rfl

/-- Only sequential spectra and the given filtration occur here. -/
structure Operation where
  iso : ∀ P, SW.Q.obj (filtered M E P) ≅ SW.Q.obj (filtered M E P)
  natural : ∀ {P Q : Base B} (u : Over P Q),
    SW.Q.map (onBase M E u) ≫ (iso Q).hom = (iso P).hom ≫ SW.Q.map (onBase M E u)
  node : ∀ P n, (Spans.evalD OrderedSmash.W n).map (iso P).hom = 𝟙 _

def fiberRigiditySpec : Prop :=
  ∀ {B : BU} (_F : BottSystem B) (M : Realization B) (_w : M.Invariance),
    ∃ E : Exhaustion B, ∀ (a : Operation M E) (P : Base B), ConnectedTest P →
      (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence
