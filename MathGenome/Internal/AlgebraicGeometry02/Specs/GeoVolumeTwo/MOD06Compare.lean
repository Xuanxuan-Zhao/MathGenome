import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD06Units
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Zariski
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open SchemeFoundations.LineBundleSpecs (sectionMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Specs.GeoVolumeTwo.MOD06Compare
open _root_.GeoVolumeTwo.LiftGeometry
def statement : Prop :=
  ∀ {X Y Z T : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (h : i.ker ^ 2 = ⊥)
    (j : Z ⟶ T) [IsClosedImmersion j] (k : j.ker ^ 2 = ⊥)
    (f : Z ⟶ X) (g : T ⟶ Y) (w : j ≫ g = f ≫ i)
    (v : ∀ U, up j k (f ⁻¹ᵁ U) ≤ g ⁻¹ᵁ up i h U)
    (A : UnitSheaf Y) (B : UnitSheaf X) (A' : UnitSheaf T) (B' : UnitSheaf Z)
    inc red inc' red', UnitSequence i h A B inc red → UnitSequence j k A' B' inc' red' →
    ∃ (a : thickeningIdeal i h ⟶ (direct f).obj (thickeningIdeal j k))
      (b : (transport i h).obj A.group ⟶ (direct f).obj ((transport j k).obj A'.group))
      (c : B.group ⟶ (direct f).obj B'.group),
      inc ≫ b = a ≫ (direct f).map inc' ∧
      red ≫ c = b ≫ (direct f).map red' ∧
      (∀ U x, value j k _ (a.hom.app (op U) x) =
        g.appLE _ _ (v U) (value i h U x)) ∧
      ∀ U x, (B'.units _ (c.hom.app (op U) x)).toMul.val =
        f.app U (B.units U x).toMul.val

end Specs.GeoVolumeTwo.MOD06Compare
