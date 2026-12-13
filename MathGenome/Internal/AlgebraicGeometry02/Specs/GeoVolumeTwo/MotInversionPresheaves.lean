import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYoneda
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory
universe u

namespace GeoVolumeTwo.Mot.InversionPresheaves.Expected

def presheaves : Prop :=
  ∀ (B H : SSet.{u+1}) [B.Quasicategory] [H.Quasicategory],
    Small.{u} B.N → HasSmallColimits.{u+1,u} H →
    ∀ p : B ⟶ Yoneda.presheaves B, Yoneda.represents p → Yoneda.fullyFaithful p →
    Yoneda.dense.{u,u+1} p →
    ∀ q : Yoneda.presheaves B ⟶ H, CategoricalEquivalence q →
    ∀ h : B ⟶ H, NaturallyEquivalent h (p ≫ q) →
    Presentable.{u+1,u} H ∧ Yoneda.free.{u,u+1} h

end GeoVolumeTwo.Mot.InversionPresheaves.Expected
