import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Units
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Zariski
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open SchemeFoundations.LineBundleSpecs (sectionMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Specs.GeoVolumeTwo.MOD06Autos
open _root_.GeoVolumeTwo.LiftGeometry
def statement : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥),
    ∃ e : ∀ (L : LineBundle X) (A : MarkedLineLift i h L),
        Multiplicative (Sec (thickeningIdeal i h) ⊤) ≃* CategoryTheory.Aut A,
      ∀ L A a U (s : Γ(A.line.val,up i h U)),
        (e L A a).asIso.hom.val.hom.app (up i h U) s =
          (1 + value i h U ((thickeningIdeal i h).obj.map
            (homOfLE (show U ≤ ⊤ from le_top)).op a.toAdd)) • s

end Specs.GeoVolumeTwo.MOD06Autos
