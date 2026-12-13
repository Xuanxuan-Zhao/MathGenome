import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaDescent

open CategoryTheory MonoidalCategory
universe u v
namespace GeoVolumeTwo.MotYonedaFree.PointEvaluationSpec
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion Transport

/-- Evaluation at a one-point space preserves each small colimit in raised Spaces. -/
def pointPreservation : Prop :=
  ∀ (pt : Vertex Spaces.{u}), Diagram.objectSpace pt = 𝟙_ SSet →
    ∀ (J : SSet.{max (u+1) v}), Small.{u} J.N →
    ∀ (g : J ⟶ raise.{u+1,v}.obj Spaces.{u}) (d : Vertex (Mot.cocones g)),
      IsColimit g d → PreservesAt (ULift.up pt) g d

end GeoVolumeTwo.MotYonedaFree.PointEvaluationSpec
