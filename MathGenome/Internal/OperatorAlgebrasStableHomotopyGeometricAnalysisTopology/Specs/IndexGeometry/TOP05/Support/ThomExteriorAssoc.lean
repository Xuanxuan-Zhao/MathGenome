import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec

def AssocFace {B : BU} (F : BottSystem B) (M : Realization B) (A : BinaryModel F M) : Prop :=
  letI := A.day.derivedTensor
  ∀ P Q U,
    ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U))

def assocModelSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
    ∃ A : BinaryModel F M, AssocFace F M A

end IndexGeometry.TOP05.ThomFunctor.Exterior
