import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationSquares
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationCube
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationInverse
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRotationRows

open CategoryTheory
open scoped Simplicial
universe u

namespace GeoVolumeTwo.MotRotation
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Rotation

/-- In a pointed finitely complete and cocomplete quasicategory, invertibility
of suspension gives inverse cofiber and fiber rotations and identifies
pushout squares with pullback squares. -/
theorem criterion {C : SSet.{u}} [C.Quasicategory] (hc : FiniteComplete C)
    (z : Vertex C) (hz : Rotation.Zero z) (S : C ⟶ C) (hs : Suspension z S)
    (he : CategoricalEquivalence S) : Calculation z S ∧ Stable C :=
  criterionOfRotationLaws hc hz he
    (rotationCube hc z hz S hs he)
    (rotationInverse hc z hz S hs he)
    (Rows.push hc z hz S hs he)
    (Rows.pull hc z hz S hs he)

/-- For any choices of the two rotations, the double suspension of the
fiber of the map of row fibers agrees naturally with the cofiber of the
map of row cofibers. -/
theorem iteratedRows {C : SSet.{u}} [C.Quasicategory] (hc : FiniteComplete C)
    {z : Vertex C} (hz : Rotation.Zero z) {S : C ⟶ C} (hs : Suspension z S)
    (he : CategoricalEquivalence S) {R F : Arr C ⟶ Arr C}
    (hr : CofiberRotation z R) (hf : FiberRotation z F) :
    NaturallyEquivalent
      ((ihom Δ[1]).map (F ≫ src C) ≫ F ≫ src C ≫ S ≫ S)
      ((ihom Δ[1]).map (R ≫ tgt C) ≫ R ≫ tgt C) := by
  have cube := rotationCube hc z hz S hs he R hr
  have inv := rotationInverse hc z hz S hs he R F hr hf (rotationEquivalence cube he)
  exact iterated cube (desuspend hr cube inv)

end GeoVolumeTwo.MotRotation
