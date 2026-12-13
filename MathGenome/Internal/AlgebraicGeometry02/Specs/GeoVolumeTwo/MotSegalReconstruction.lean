import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalStrictEquivalence

open CategoryTheory SSet SSet.HomotopyCategory
open GeoVolumeTwo.MotCategoriesComparison
universe u
namespace GeoVolumeTwo.Mot.SegalModel.Expected

def reconstruction : Prop :=
  ∀ (S : SSet.{u}ᵒᵖ ⥤ SSet.{u}) (w : Vertex simplicialSpaces.{u}),
    CompleteModel S → Realizes S w →
    ∃ z : Vertex simplicialSpaces.{u}, IsGamma (zeroRow.obj (stdSimplex.op ⋙ S)) z ∧
      Nonempty (mk w ≅ mk z)

end GeoVolumeTwo.Mot.SegalModel.Expected
