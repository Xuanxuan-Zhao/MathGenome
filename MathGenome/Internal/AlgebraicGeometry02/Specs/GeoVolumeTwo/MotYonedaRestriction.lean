import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaInterchange

open CategoryTheory
universe u v
namespace GeoVolumeTwo.MotYonedaFree.Expected
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion Transport

def restrictionTest : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
    ∀ E : SSet.{max (u+1) v}, E.Quasicategory → HasSmallColimits.{max (u+1) v,u} E →
    ∀ p : raise.{u+1,v}.obj (presheaves B) ⟶ E, PointwiseExtension (inclusion.{u,v} j) p →
      ∀ J : SSet.{max (u+1) v}, Small.{u} J.N →
      ∀ (f : J ⟶ raise.{u+1,v}.obj (presheaves B)) (c : Vertex (Mot.cocones f)),
        IsColimit f c → ∀ D : Interchange.ComparisonData (inclusion.{u,v} j) f c,
        Interchange.Expected.RestrictionTest D.restrict
          ((objects (inclusion.{u,v} j) c.val.1 ≫ inclusion.{u,v} j) ≫ p)

end GeoVolumeTwo.MotYonedaFree.Expected
