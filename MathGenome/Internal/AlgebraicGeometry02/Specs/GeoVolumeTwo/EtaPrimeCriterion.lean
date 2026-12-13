import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Coefficients
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace Specs.GeoVolumeTwo.EtaPrimeCriterion

def criterion : Prop :=
  ∀ (d : continuousChange.{u}) (s : System AddCommGrpCat.{u} d)
    {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [QuasiCompact f] [QuasiSeparated f] (h : IsPullback p q f g),
    (∀ (l : ℕ), l.Prime → ∀ (I : ModSheaf X (cyclicCoefficients X l)) [Injective I],
      IsIso ((s.bc h.w).app (Low.one ((drop _ X).obj I)))) →
    ∀ F : AbSheaf X, torsionAb F → IsIso ((s.bc h.w).app (Low.one F))

/-- Applies in particular to the inclusion of the closed fibre over a strict local base.
Evaluations at identity objects are global cohomology as in ETA01. -/
def fibre : Prop :=
  ∀ (d : continuousChange.{u}) (a : Adjoints AddCommGrpCat.{u} d)
    (P : Pull AddCommGrpCat.{u} d) {X Y : Scheme.{u}} (i : Y ⟶ X)
    (R : Type u) [CommRing R],
    (∀ (I : ModSheaf X R) [Injective I],
      let F := (drop R X).obj I
      let G := (inverseImage AddCommGrpCat.{u} i).obj F
      IsIso (((a i).unit.app F).hom.app (op (identityObject X)) ≫
        G.obj.map (overIdentity i).inv.op) ∧
      ∀ n : ℕ, 0 < n → IsZero (groupAt G (identityObject Y) n)) →
    ∀ (M : ModSheaf X R) (n : ℕ),
      IsIso (along P ((a i).unit.app ((drop R X).obj M))
        (identityObject X) (overIdentity i).inv n)

end Specs.GeoVolumeTwo.EtaPrimeCriterion
