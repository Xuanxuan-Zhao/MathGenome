import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice

open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
universe u
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Specs.GeoVolumeTwo.EtaPullComposition

def composition : Prop :=
  ∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c) {X Y Z : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ Z) (a : X ⟶ Z) (w : a = p ≫ q)
    (hp : IsIso (comparison (sectionsIso AddCommGrpCat.{u} c p)))
    (hq : IsIso (comparison (sectionsIso AddCommGrpCat.{u} c q)))
    (ha : IsIso (comparison (sectionsIso AddCommGrpCat.{u} c a))),
    (∀ D : Sh X AddCommGrpCat.{u}, (sectionsIso AddCommGrpCat.{u} c a).inv.app D ≫
      (sections AddCommGrpCat.{u} Z).map ((directComp AddCommGrpCat.{u} c p q a w).inv.app D) =
      (sectionsIso AddCommGrpCat.{u} c p).inv.app D ≫ (sectionsIso AddCommGrpCat.{u} c q).inv.app ((direct AddCommGrpCat.{u} c p).obj D)) →
    ∀ {L : Sh Z AddCommGrpCat.{u}} {M : Sh Y AddCommGrpCat.{u}} {N : Sh X AddCommGrpCat.{u}}
      (v : L ⟶ (direct AddCommGrpCat.{u} c q).obj M) (u' : M ⟶ (direct AddCommGrpCat.{u} c p).obj N) (n : ℕ),
    pullCohomology s q hq (((s.adj q).homEquiv _ _).symm v) n ≫
      pullCohomology s p hp (((s.adj p).homEquiv _ _).symm u') n =
    pullCohomology s a ha (((s.adj a).homEquiv _ _).symm
      (v ≫ (direct AddCommGrpCat.{u} c q).map u' ≫ (directComp AddCommGrpCat.{u} c p q a w).hom.app N)) n
end Specs.GeoVolumeTwo.EtaPullComposition
