import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteSite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresSections

open CategoryTheory Limits AlgebraicGeometry Opposite GeoVolumeTwo.Etale
universe u
namespace Specs.GeoVolumeTwo.EtaPresMaps
set_option maxHeartbeats 1000000
def maps : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c → ∀ (R : Type u) [CommRing R],
  ∀ (i : I) (F G : ModSheaf (D.obj i) R), IsFinitelyPresentable.{u} F →
    (∀ (d : continuousChange.{u}) (adj : Adjoints (ModuleCat.{u} R) d)
      (f : (inverseImage (ModuleCat.{u} R) (c.π.app i)).obj F ⟶ (inverseImage (ModuleCat.{u} R) (c.π.app i)).obj G),
      ∃ (j : I) (a : j ⟶ i) (g : (inverseImage (ModuleCat.{u} R) (D.map a)).obj F ⟶ (inverseImage (ModuleCat.{u} R) (D.map a)).obj G),
        let e := inverseComp (c := d) adj _ _ _ (c.w a).symm
        f ≫ e.hom.app G = e.hom.app F ≫ (inverseImage (ModuleCat.{u} R) (c.π.app j)).map g) ∧
    ∀ (f g : F ⟶ G), (inverseImage (ModuleCat.{u} R) (c.π.app i)).map f = (inverseImage (ModuleCat.{u} R) (c.π.app i)).map g →
      ∃ (j : I) (a : j ⟶ i), (inverseImage (ModuleCat.{u} R) (D.map a)).map f = (inverseImage (ModuleCat.{u} R) (D.map a)).map g

end Specs.GeoVolumeTwo.EtaPresMaps
