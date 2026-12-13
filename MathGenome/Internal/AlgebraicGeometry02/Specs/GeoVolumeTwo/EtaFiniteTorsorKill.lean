import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.EtaTorsor
universe u
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.EtaFiniteTorsorKill
def TorsorEffacement : Prop :=
  ∀ (R : Type u) [CommRing R] (c : continuousChange.{u}) (a : Adjoints (ModuleCat.{u} R) c)
    (X : Scheme.{u}) (M : ModuleCat.{u} R) [Finite M]
    (F : ModSheaf X R) (_ : F ≅ (constantMod X R).obj M)
    (x : (H (ModuleCat.{u} R) X 1).obj F),
    ∃ (T : X.Etale) (b : Multiplicative M → (T ⟶ T)), SchemeTorsor T b ∧
      (H (ModuleCat.{u} R) X 1).map ((a T.hom).unit.app F) x = 0
end Specs.GeoVolumeTwo.EtaFiniteTorsorKill
