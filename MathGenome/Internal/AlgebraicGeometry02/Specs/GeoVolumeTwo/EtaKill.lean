import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaAbsoluteClosed

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Continuity
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.EtaKill

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}}
def terminal (X : Scheme.{u}) : IsTerminal (identityObject X) :=
  IsTerminal.ofUniqueHom (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial)
    (by intro U a
        apply MorphismProperty.Over.Hom.ext
        have h : a.left ≫ 𝟙 X = U.hom := a.w
        exact (Category.comp_id (show U.left ⟶ X from a.left)).symm.trans h)

abbrev adj (Λ : Type u) [CommRing Λ] (X : Scheme.{u}) :=
  constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ) (terminal X)

def transition (d : continuousChange.{u}) (M : ModuleCat.{u} Λ) (p : Y ⟶ X) :
    (constantMod X Λ).obj M ⟶ (direct _ d p).obj ((constantMod Y Λ).obj M) :=
  ((adj Λ X).homEquiv _ _).symm ((adj Λ Y).unit.app M ≫
    (sectionsIso (ModuleCat.{u} Λ) d p).inv.app _)

abbrev cohom (M : ModuleCat.{u} Λ) (X : Scheme.{u}) (n : ℕ) :=
  groupAt ((constantMod X Λ).obj M) (identityObject X) n

def restriction {d : continuousChange.{u}} (P : Pull (ModuleCat.{u} Λ) d)
    (M : ModuleCat.{u} Λ) (p : Y ⟶ X) (n : ℕ) : cohom M X n ⟶ cohom M Y n :=
  along P (transition d M p) _ (overIdentity p).inv n

end GeoVolumeTwo.EtaKill
namespace Specs.GeoVolumeTwo.EtaKill
open _root_.GeoVolumeTwo.EtaKill

def kill : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] (d : continuousChange.{u}),
    ∃ P : Pull (ModuleCat.{u} Λ) d,
    ∀ {Z X : Scheme.{u}} [IsAffine Z] [IsAffine X] (i : Z ⟶ X) [IsClosedImmersion i]
      (M : ModuleCat.{u} Λ) [Finite M] (n : ℕ), 0 < n → ∀ x : cohom M Z n,
      ∃ (X' : Scheme.{u}) (f : X' ⟶ X), IsFinite f ∧ Surjective f ∧
        LocallyOfFinitePresentation f ∧ ∃ (Z' : Scheme.{u}) (p : Z' ⟶ Z) (j : Z' ⟶ X'),
        IsPullback p j i f ∧ restriction P M p n x = 0
end Specs.GeoVolumeTwo.EtaKill
