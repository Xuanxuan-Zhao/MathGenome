import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHenselStages
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.EtaHenselStages
universe u
noncomputable section
namespace GeoVolumeTwo.HenselianSections
set_option backward.isDefEq.respectTransparency false
variable {C : Type (u+1)} [Category.{u} C] [HasColimitsOfSize.{u,u} C]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology C]
  {c : continuousChange.{u}} {X Y : Scheme.{u}}

/-- The unit on the final object followed by the canonical identification
of its pullback with the final object. -/
def restriction (a : Adjoints C c) (i : Y ⟶ X) (F : Sh X C) :
    F.obj.obj (op (identityObject X)) ⟶
      ((inverseImage C i).obj F).obj.obj (op (identityObject Y)) :=
  ((a i).unit.app F).hom.app (op (identityObject X)) ≫
    ((inverseImage C i).obj F).obj.map (overIdentity i).inv.op

abbrev inclusion (A : Type u) [CommRing A] [HenselianLocalRing A] :=
  pullback.fst (line A).hom (closed A)

end GeoVolumeTwo.HenselianSections

namespace Specs.GeoVolumeTwo.ETAA07
open _root_.GeoVolumeTwo.HenselianSections

def sections : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A]
    (F : AbSheaf (line A).left), torsionAb F →
    ∀ (c : continuousChange.{u}) (a : Adjoints AddCommGrpCat.{u} c),
      IsIso (restriction (c := c) a (_root_.GeoVolumeTwo.HenselianSections.inclusion A) F)

end Specs.GeoVolumeTwo.ETAA07
