import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberVanishing

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Extension
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Filtration
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TelescopeSpec (next)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Edges (A B : Index ⥤ ThomFunctorSpec.H) := ∀ i, A.obj i ⟶ B.obj (next i)

/-- Comparison in the group of extensions of two diagrams that split at
each vertex. The correction at vertex i still lands at vertex i. -/
def Compatible [Preadditive ThomFunctorSpec.H] {A B C D : Index ⥤ ThomFunctorSpec.H}
    (b : Edges A B) (c : Edges C D) (s : A ⟶ C) (t : B ⟶ D) : Prop :=
  ∃ x : ∀ i, A.obj i ⟶ D.obj i, ∀ i,
    b i ≫ t.app (next i) - s.app i ≫ c i =
      x i ≫ D.map (TelescopeSpec.step i) - A.map (TelescopeSpec.step i) ≫ x (next i)

variable {B : BU} {M : Realization B} {E : Exhaustion B}

abbrev act (M : Realization B) (E : Exhaustion B) {P Q : Base B} (u : Over P Q) :=
  Functor.whiskerRight (onBase M E u) L

variable [Preadditive H]
def NaturalControl (S : ThomFunctorSpec.H ≌ ThomFunctorSpec.H) (z : ControlFamily M E S) : Prop :=
  ∀ {P Q : Base B} (u : Over P Q), Compatible
    (A := filtered M E P ⋙ L ⋙ S.functor) (B := filtered M E P ⋙ L)
    (C := filtered M E Q ⋙ L ⋙ S.functor) (D := filtered M E Q ⋙ L)
    (z P) (z Q) (Functor.whiskerRight (act M E u) S.functor) (act M E u)

/-- One induced endomorphism family works for every suspension comparison.
The same next-stage representatives give both tests and naturality. -/
def naturalControlSpec : Prop :=
  ∀ {B : BU} {M : Realization B} {E : Exhaustion B} (_D : DayModel)
    (a : Operation M E), ∃ v : ∀ P : Base B, M.T P ⟶ M.T P,
      (∀ P, v P = 𝟙 _ ↔ (a.iso P).hom ≫ SW.Q.map (legs M E P) = SW.Q.map (legs M E P)) ∧
      (∀ {P Q : Base B} (u : Over P Q), M.arrow u ≫ v Q = v P ≫ M.arrow u) ∧
      ∀ [Preadditive H] (S : H ≌ H) (_α : suspensionFunctor ⋙ L ≅ L ⋙ S.functor),
        ∃ z : ControlFamily M E S, ControlTestsFor S z v ∧ NaturalControl S z

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Extension
