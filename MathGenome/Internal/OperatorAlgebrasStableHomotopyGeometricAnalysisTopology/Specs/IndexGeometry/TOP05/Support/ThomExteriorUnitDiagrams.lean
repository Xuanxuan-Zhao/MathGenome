import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec

/-- The compact set and the homotopy can vary independently on each path component. -/
def componentCompact {B : BU} (P : Base B) : Prop :=
  ∀ i : ZerothHomotopy P.X, ∃ (K : Set B.Space)
      (g : C({x : P.X // ZerothHomotopy.mk x = i}, B.Space)),
    IsCompact K ∧ (∀ x, g x ∈ K) ∧
    g.Homotopic ⟨fun x => P.f x.val,P.f.continuous.comp continuous_subtype_val⟩

def componentUnitsModelSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
    ∃ A : BinaryModel F M,
      letI := A.day.derivedTensor
      (∀ P : Base B, componentCompact P → ∀ (a : M.T (pathBase (leftPath F P)) ⟶ M.T P),
        M.arrow (face (leftPath F P) 1) ≫ a = M.arrow (leftEnd F P) →
        (A.u.hom ▷ Tobj M A.day P) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (leftStart F P) ≫ a) =
          (λ_ _).hom) ∧
      (∀ P : Base B, componentCompact P → ∀ (a : M.T (pathBase (rightPath F P)) ⟶ M.T P),
        M.arrow (face (rightPath F P) 1) ≫ a = M.arrow (rightEnd F P) →
        (Tobj M A.day P ◁ A.u.hom) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (rightStart F P) ≫ a) =
          (ρ_ _).hom)

end IndexGeometry.TOP05.ThomFunctor.Exterior
