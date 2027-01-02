import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Adams

open CategoryTheory HomotopicalAlgebra
namespace IndexGeometry.TOP05.RealizationFiberSpec
open TheoriesSpec OrthogonalComparison OrthogonalSpec LevelSpec ConvolutionSpec
universe u

def quotient : Prop :=
  ∀ (P : Presentation.{u}), letI := P.model
    ∀ {F Y Z A B C : Sp.{u}} {j : F ⟶ Y} {p : Y ⟶ Z} {i : A ⟶ B} {q : B ⟶ C},
      SmashSpec.fiber j p → SmashSpec.cofiber i q →
      ∀ (a : A ⟶ F) (b : B ⟶ Y), trivialFibrations Sp a → trivialFibrations Sp b →
      i ≫ b = a ≫ j → ∃ c : C ⟶ Z, q ≫ c = b ≫ p ∧ orthWeak c

def identify : Prop :=
  ∀ (P : Presentation.{u}), letI := P.model
    ∀ {F Y Z : Sp.{u}} {j : F ⟶ Y} {p : Y ⟶ Z}, SmashSpec.fiber j p →
    ∀ {U V W : Ho.{u}} {f : U ⟶ V} {g : V ⟶ W}, AdamsSpec.Triangle P f g →
    ∀ (y : orthQ.obj Y ≅ V) (z : orthQ.obj Z ≅ W),
      orthQ.map p ≫ z.hom = y.hom ≫ g →
      ∃ x : orthQ.obj F ≅ U, orthQ.map j ≫ y.hom = x.hom ≫ f

end IndexGeometry.TOP05.RealizationFiberSpec
