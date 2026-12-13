import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaQCoh

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.QC
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace Specs.GeoVolumeTwo.EtaStructureDerivedPull

def comparison : Prop :=
  ∃ e : ∀ (X : Scheme.{u}) (h : ok X) (n : ℕ),
      (Derived.H AddCommGrpCat.{u} X n).obj (sheaf X h) ≅ (et X n).obj (sheaf X h),
    (∀ (X : Scheme.{u}) (h : ok X) (n : ℕ) (t : sheaf X h ⟶ sheaf X h),
      (Derived.H AddCommGrpCat.{u} X n).map t ≫ (e X h n).hom =
        (e X h n).hom ≫ (et X n).map t) ∧
    ∀ {X Y : Scheme.{u}} (f : Y ⟶ X) (h : ok X) (k : ok Y) (n : ℕ)
      (a : (et X n).obj (sheaf X h) ⟶ (et Y n).obj (sheaf Y k)), etPull f h k n a →
      ∀ (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c)
        (hf : IsIso (Derived.comparison (sectionsIso AddCommGrpCat.{u} c f)))
        (m : sheaf X h ⟶ (direct AddCommGrpCat.{u} c f).obj (sheaf Y k)),
        (∀ U : X.Etale, m.hom.app (op U) = addForget.map (pullback.fst U.hom f).appTop) →
        pullCohomology s f hf (((s.adj f).homEquiv _ _).symm m) n ≫ (e Y k n).hom =
          (e X h n).hom ≫ a
