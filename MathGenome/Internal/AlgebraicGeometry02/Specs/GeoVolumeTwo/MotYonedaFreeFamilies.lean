import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory
universe u v
namespace GeoVolumeTwo.MotYonedaFree.Expected
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion Diagram

def families : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
    ∀ E : SSet.{max (u+1) v}, E.Quasicategory → HasSmallColimits.{max (u+1) v,u} E →
    KanFamilies (inclusion.{u,v} j) E

end GeoVolumeTwo.MotYonedaFree.Expected
