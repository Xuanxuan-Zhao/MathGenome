import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaQCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaKummer

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.QC
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

namespace GeoVolumeTwo.Etale.AS
variable {X Y : Scheme.{u}} {l : ℕ}
abbrev coeff (X : Scheme.{u}) (l : ℕ) :=
  (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l))
abbrev unitMap (X : Scheme.{u}) (l : ℕ) := toSheafify X.smallEtaleTopology (cyclicPre X l)

def normalized {h : ok X} (i : coeff X l ⟶ sheaf X h) : Prop :=
  ∀ U : X.Etale, (show Γ(U.left, ⊤) from
    i.hom.app (op U) ((unitMap X l).app (op U) (1 : cyclicCoefficients X l))) = 1

def power {h : ok X} (l : ℕ) (t : sheaf X h ⟶ sheaf X h) : Prop :=
  ∀ (U : X.Etale) (x : Γ(U.left, ⊤)), t.hom.app (op U) x = x ^ l

end GeoVolumeTwo.Etale.AS

namespace Specs.GeoVolumeTwo.EtaArtinSchreierExact
open GeoVolumeTwo.Etale.AS
def exactSequence : Prop :=
  ∀ {k : Type u} [Field k] {l : ℕ}, l.Prime → ∀ [CharP k l] {X : Scheme.{u}},
    (X ⟶ Spec (CommRingCat.of k)) → ∀ h : ok X,
    ∃ i : coeff X l ⟶ sheaf X h, normalized i ∧
      ∀ t : sheaf X h ⟶ sheaf X h, power l t → Epi (t - 𝟙 _) ∧
        ∃ w : i ≫ (t - 𝟙 _) = 0, Nonempty (IsLimit (KernelFork.ofι i w))

def compatibility : Prop :=
  ∀ {c : continuousChange.{u}} (a : Adjoints AddCommGrpCat.{u} c)
    {X Y : Scheme.{u}} (f : Y ⟶ X) {l : ℕ}, l.Prime →
    ∀ {h : ok X} {g : ok Y} (i : coeff X l ⟶ sheaf X h) (j : coeff Y l ⟶ sheaf Y g),
    normalized i → normalized j →
    ∀ r : sheaf X h ⟶ (direct AddCommGrpCat c f).obj (sheaf Y g),
    (∀ U : X.Etale, r.hom.app (op U) = addForget.map (pullback.fst U.hom f).appTop) →
    ∃ e : (inverseImage AddCommGrpCat f).obj (coeff X l) ≅ coeff Y l,
      (unitMap X l ≫ ((a f).homEquiv _ _ e.hom).hom =
        Functor.whiskerLeft (change f).op (unitMap Y l)) ∧
      (inverseImage AddCommGrpCat f).map i ≫
        ((a f).homEquiv _ _).symm r = e.hom ≫ j
end Specs.GeoVolumeTwo.EtaArtinSchreierExact
