import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Units
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Zariski
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open SchemeFoundations.LineBundleSpecs (sectionMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Specs.GeoVolumeTwo.MOD06Frames
open _root_.GeoVolumeTwo.LiftGeometry
def statement : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    (A : UnitSheaf Y) (B : UnitSheaf X) inc red, UnitSequence i h A B inc red →
    ∀ (L : LineBundle X) (P : Torsor B.group), Frames B L P →
      ((∃ R, Change red R P) ↔ Nonempty (MarkedLineLift i h L))

end Specs.GeoVolumeTwo.MOD06Frames
