import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec

def PresentedFaces {B : BU} (F : BottSystem B) (M : Realization B) (A : BinaryModel F M) : Prop :=
  letI := A.day.derivedTensor
  (∀ P, (∃ r, Block.Presented P r) → ∀ (a : M.T (pathBase (leftPath F P)) ⟶ M.T P),
    M.arrow (face (leftPath F P) 1) ≫ a = M.arrow (leftEnd F P) →
    (A.u.hom ▷ Tobj M A.day P) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (leftStart F P) ≫ a) =
      (λ_ _).hom) ∧
  (∀ P, (∃ r, Block.Presented P r) → ∀ (a : M.T (pathBase (rightPath F P)) ⟶ M.T P),
    M.arrow (face (rightPath F P) 1) ≫ a = M.arrow (rightEnd F P) →
    (Tobj M A.day P ◁ A.u.hom) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (rightStart F P) ≫ a) =
      (ρ_ _).hom) ∧
  ∀ P Q R, (∃ r, Block.Presented P r) → (∃ s, Block.Presented Q s) →
    (∃ t, Block.Presented R t) →
    ((A.ext P Q).hom ▷ Tobj M A.day R) ≫ (A.ext _ _).hom ≫ A.day.e.functor.map (M.arrow (assocLeft F P Q R)) =
    (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q R).hom) ≫ (A.ext _ _).hom ≫
      A.day.e.functor.map (M.arrow (assocRight F P Q R))

def presentedModelSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
    ∃ A : BinaryModel F M, PresentedFaces F M A

end IndexGeometry.TOP05.ThomFunctor.Exterior
