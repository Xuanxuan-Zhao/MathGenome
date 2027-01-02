import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PushoutProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_8

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HomotopicalAlgebra
open MonoidalCategory
namespace IndexGeometry.TOP05.OrthogonalMonoidAxiomSpec
open ConvolutionSpec OrthogonalSpec LevelSpec OrthogonalComparison
universe u

abbrev TowerIndex := Cardinal.aleph0.{u}.ord.ToType

def saturation [MonoidalCategory Sp.{u}] (A : Sp.{u}) (T : MorphismProperty Sp.{u}) :=
  (ofHoms (fun t : T.toSet => (tensorLeft A).map (T.homFamily t))).rlp.llp

def compactAlong (T K : MorphismProperty Sp.{u}) : Prop :=
  IsSmall.{u} T ∧ ∀ {X Y : Sp.{u}} (i : X ⟶ Y), T i →
    ∀ (D : TowerIndex.{u} ⥤ Sp.{u}) (c : Cocone D), IsColimit c →
      (∀ j, K (c.ι.app j)) → PreservesColimit D (coyoneda.obj (Opposite.op X))

def naturalDay [MonoidalCategory Sp.{u}] (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)) : Prop :=
  ∀ (A B C D : Sp.{u}) (f : Map A C) (g : Map B D) a b x y,
    (show Map _ _ from (show A ⟶ C from f) ⊗ₘ (show B ⟶ D from g)).level _ ((d A B).p a b x y) =
      (d C D).p a b (f.level a x) (g.level b y)

def transferInputs : Prop :=
  ∀ [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}],
    weakEquivalences Sp.{u} = orthWeak → cofibrations Sp.{u} = cof orth →
    ∀ d, naturalDay.{u} d → ∀ A : Sp.{u}, ∃ P Q : MorphismProperty Sp.{u},
      P.rlp = trivialFibrations Sp.{u} ∧ Q.rlp = fibrations Sp.{u} ∧
      compactAlong P (saturation A P) ∧ compactAlong Q (saturation A Q) ∧
      saturation A Q ≤ orthWeak

end IndexGeometry.TOP05.OrthogonalMonoidAxiomSpec
