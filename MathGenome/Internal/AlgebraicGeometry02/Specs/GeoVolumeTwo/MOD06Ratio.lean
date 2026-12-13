import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Units
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Zariski
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open SchemeFoundations.LineBundleSpecs (sectionMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Specs.GeoVolumeTwo.MOD06Ratio
open _root_.GeoVolumeTwo.LiftGeometry
def statement : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    (c : ∀ F : Ab X, Torsor F → (H X ⊤ 1).obj F),
    (∀ F, Function.Surjective (c F)) →
    (∀ F P Q, c F P = c F Q ↔ Isomorphic P Q) →
    (∀ (F G : Ab X) (f : F ⟶ G) P Q, (H X ⊤ 1).map f (c F P) = c G Q ↔ Change f P Q) →
    (∀ F P Q R, c F P + c F Q = c F R ↔ Product P Q R) →
    ∃ d : ∀ L : LineBundle X, MarkedLineLift i h L → MarkedLineLift i h L →
        (H X ⊤ 1).obj (thickeningIdeal i h),
      ∀ L (A B : MarkedLineLift i h L),
        (∀ P, d L A B = c (thickeningIdeal i h) P ↔ Ratio A B P) ∧
        (d L A B = 0 ↔ Nonempty (A ⟶ B)) ∧
        (∀ C, d L A B + d L B C = d L A C) ∧
        Function.Surjective (d L A)

end Specs.GeoVolumeTwo.MOD06Ratio
