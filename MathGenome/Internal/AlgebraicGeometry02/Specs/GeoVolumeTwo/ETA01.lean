import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStrict

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.ETA01
open EtaStrict
variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Point S Ω) (f : X ⟶ S)

abbrev stage (i : N s) : S.Etale := ((EtaStrict.inclusion s).obj i).obj

/-- The projection to the pointed stage, viewed as a section after base change. -/
def graph {T : Scheme.{u}} (g : T ⟶ S) (p : (Functor.const (N s)).obj T ⟶ diagram s)
    (w : ∀ i, p.app i ≫ base s i = g) (i : N s) :
    identityObject (pullback g f) ⟶
      (change (pullback.snd g f)).obj ((change f).obj (stage s i)) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.lift (pullback.fst g f ≫ p.app i) (pullback.snd g f)
      (by rw [Category.assoc]; exact (congrArg (pullback.fst g f ≫ ·) (w i)).trans pullback.condition)) (𝟙 _) (by simp [change])) (by simp [identityObject, change]) trivial

abbrev globalClasses (X : Scheme.{u}) (n : ℕ) :=
  classes AddCommGrpCat.{u} X n ⋙ atObject AddCommGrpCat.{u} (identityObject X)

def formula (d : continuousChange.{u}) (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d) (n : ℕ) : Prop :=
  ∃ (e : relative AddCommGrpCat.{u} f n ⋙ presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u} ≅ Rq (A := AddCommGrpCat.{u}) d f n)
    (b : presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙ stalkAb s ≅
      (Scheme.pointSmallEtale s).presheafFiber),
  ∀ (R : CommRingCat.{u}) (p : (Functor.const (N s)).obj (Spec R) ⟶ diagram s),
    IsLimit (Cone.mk _ p) → ∀ (g : Spec R ⟶ S) (w : ∀ i, p.app i ≫ base s i = g),
    let r := pullback.snd g f
    ∃ (h : globalClasses (pullback g f) n ≅ H AddCommGrpCat.{u} (pullback g f) n)
      (t : Rq (A := AddCommGrpCat.{u}) d f n ⋙ stalkAb s ≅ inverseImage AddCommGrpCat.{u} r ⋙ H AddCommGrpCat.{u} (pullback g f) n),
    ∀ (F : AbSheaf X) (i : N s),
      let L := (relative AddCommGrpCat.{u} f n).obj F
      (Scheme.pointSmallEtale s).toPresheafFiber (stage s i) i.val L ≫
        b.inv.app L ≫ (stalkAb s).map (e.hom.app F) ≫ t.hom.app F =
      along P ((a r).unit.app F) _ (graph s f g p w i) n ≫
        h.hom.app ((inverseImage AddCommGrpCat.{u} r).obj F)
end GeoVolumeTwo.ETA01

namespace Specs.GeoVolumeTwo.ETA01
open _root_.GeoVolumeTwo.ETA01

def detection : Prop := EtaStalk.isoSet.{u} ∧ EtaStalk.isoAb.{u} ∧ EtaStalk.exactAb.{u}

def localization : Prop :=
  ∀ d : continuousChange.{u}, ∃ (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d),
    ∀ {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
      {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point S Ω) (n : ℕ),
      formula s f d a P n

def filtered : Prop :=
  ∀ (d : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (n : ℕ),
    PreservesFilteredColimitsOfSize.{u,u} (Rq (A := AddCommGrpCat.{u}) d f n)
end Specs.GeoVolumeTwo.ETA01
