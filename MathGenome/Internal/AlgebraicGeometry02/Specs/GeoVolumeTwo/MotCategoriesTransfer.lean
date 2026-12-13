import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory
universe u
namespace GeoVolumeTwo.Mot.Transfer.Expected

def presentable : Prop :=
  ∀ (C D : SSet.{u+1}), C.Quasicategory → D.Quasicategory →
    ∀ e : C ⟶ D, CategoricalEquivalence e →
      Presentable.{u+1,u} D → Presentable.{u+1,u} C

end GeoVolumeTwo.Mot.Transfer.Expected
