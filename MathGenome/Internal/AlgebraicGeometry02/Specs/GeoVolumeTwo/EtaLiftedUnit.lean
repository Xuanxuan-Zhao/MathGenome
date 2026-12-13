import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatLift
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresent

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Presentation
open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaFlatLift
universe u

namespace Specs.GeoVolumeTwo.EtaLiftedUnit

def LiftedUnit : Prop :=
  ∀ (R : Type u) [CommRing R] (c : continuousChange.{u}) (a : Adjoints (ModuleCat.{u} R) c)
    {X Y : Scheme.{u}} (p : X ⟶ Y) (F : ModSheaf Y R)
    (M : Type u) [Group M] [Finite M] (T : X.Etale) (b : M → (T ⟶ T)),
    SchemeTorsor T b → Lifts p T b →
    ∃ (N : ModSheaf Y R) (m : F ⟶ N), Mono m ∧
      ∃ h : (direct (ModuleCat.{u} R) c T.hom).obj
          ((pull R T.hom).obj ((pull R p).obj F)) ⟶ (pull R p).obj N,
        (pull R p).map m = (a T.hom).unit.app ((pull R p).obj F) ≫ h

end Specs.GeoVolumeTwo.EtaLiftedUnit
