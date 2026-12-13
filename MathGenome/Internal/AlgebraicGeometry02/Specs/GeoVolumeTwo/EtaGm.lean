import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
namespace GeoVolumeTwo.Etale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Y Z : Scheme.{u}}

abbrev Roots (n : ℕ) (T : Scheme.{u}) := Additive (rootsOfUnity n Γ(T, ⊤))

def resRoot (n : ℕ) (f : X ⟶ Y) : Roots n Y →+ Roots n X :=
  (restrictRootsOfUnity f.appTop.hom.toMonoidHom n).toAdditive

@[simp] lemma resRoot_id (n : ℕ) (x : Roots n X) : resRoot n (𝟙 X) x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change (𝟙 X : X ⟶ X).appTop _ = _
  rw [Scheme.Hom.id_appTop]
  rfl

lemma resRoot_comp (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) (x : Roots n Z) :
    resRoot n (f ≫ g) x = resRoot n f (resRoot n g x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change (f ≫ g).appTop _ = _
  rw [Scheme.Hom.comp_appTop]
  rfl

def rootsBig (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (Roots n U.unop)
  map f := AddCommGrpCat.ofHom (resRoot n f.unop)
  map_id U := by apply ConcreteCategory.hom_ext; intro x; exact resRoot_id n (X := U.unop) x
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; exact resRoot_comp n g.unop f.unop x

abbrev rootsPre (X : Scheme.{u}) (n : ℕ) :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ rootsBig n

def rootsDescent : Prop := ∀ (X : Scheme.{u}) (n : ℕ),
  Presheaf.IsSheaf X.smallEtaleTopology (rootsPre X n)

variable (d : rootsDescent.{u})
def rootsSheaf (X : Scheme.{u}) (n : ℕ) : AbSheaf X := ⟨rootsPre X n, d X n⟩

/-- At exponent zero the defining condition on units is vacuous. -/
abbrev Gm (X : Scheme.{u}) := rootsSheaf d X 0
abbrev mu (X : Scheme.{u}) (n : ℕ) (_ : 0 < n) := rootsSheaf d X n
abbrev tate (X : Scheme.{u}) (l : ℕ) (p : l.Prime) (_ : IsUnit (l : Γ(X, ⊤))) :=
  mu d X l p.pos

def rootsDirect (c : continuousChange.{u}) (f : X ⟶ Y) (n : ℕ) :
    rootsSheaf d Y n ⟶ (direct AddCommGrpCat c f).obj (rootsSheaf d X n) where
  hom := {
    app U := AddCommGrpCat.ofHom (resRoot n (pullback.fst U.unop.hom f))
    naturality := by
      intro U V g
      ext x
      change resRoot n (pullback.fst V.unop.hom f) (resRoot n g.unop.left x) =
        resRoot n ((change f).map g.unop).left (resRoot n (pullback.fst U.unop.hom f) x)
      refine (resRoot_comp n _ _ _).symm.trans (Eq.trans ?_ (resRoot_comp n ((change f).map g.unop).left (pullback.fst U.unop.hom f) x))
      simp [change] <;> rfl }

def rootsPull {c : continuousChange.{u}} (a : Adjoints AddCommGrpCat.{u} c)
    (f : X ⟶ Y) (n : ℕ) :
    (inverseImage AddCommGrpCat f).obj (rootsSheaf d Y n) ⟶ rootsSheaf d X n :=
  ((a f).homEquiv _ _).symm (rootsDirect d c f n)


instance rootsModule (n : ℕ) (T : Scheme.{u}) : Module (ZMod n) (Roots n T) :=
  AddCommGroup.zmodModule fun x => by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (x.toMul.val ^ n) = 1
    exact (mem_rootsOfUnity _ _).mp x.toMul.property

def rootsLinear (X : Scheme.{u}) (n : ℕ) : X.Etaleᵒᵖ ⥤ ModuleCat (ZMod n) where
  obj U := ModuleCat.of _ (Roots n U.unop.left)
  map g := ModuleCat.ofHom { resRoot n g.unop.left with
    map_smul' := ZMod.map_smul (resRoot n g.unop.left) }
  map_id U := by apply ConcreteCategory.hom_ext; intro x; exact resRoot_id n (X := U.unop.left) x
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; exact resRoot_comp n g.unop.left f.unop.left x

def tateModule (X : Scheme.{u}) (l : ℕ) (_ : l.Prime) (_ : IsUnit (l : Γ(X, ⊤))) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod l)) :=
  ⟨rootsLinear X l, by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ _ AddCommGrpCat)
    exact d X l⟩
end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaGm
open _root_.GeoVolumeTwo.Etale
def descent := rootsDescent.{u}
def represented : Prop := ∀ (Y : Scheme.{u}) (n : ℕ), 0 < n → IsUnit (n : Γ(Y, ⊤)) →
  ∃ (U : Y.Etale) (_ : IsFinite U.hom) (r : Roots n U.left),
    ∀ (T : Scheme.{u}) (g : T ⟶ Y) (x : Roots n T),
      ∃! h : T ⟶ U.left, h ≫ U.hom = g ∧ resRoot n h r = x

def pullIso : Prop := ∀ (d : rootsDescent.{u}) {c : continuousChange.{u}}
  (a : Adjoints AddCommGrpCat.{u} c) {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ),
  0 < n → IsUnit (n : Γ(Y, ⊤)) → IsIso (rootsPull d (c := c) a f n)

def declType {T : Sort*} (_ : T) := T
def GmType := declType (@_root_.GeoVolumeTwo.Etale.Gm.{u})
def muType := declType (@_root_.GeoVolumeTwo.Etale.mu.{u})
def tateType := declType (@_root_.GeoVolumeTwo.Etale.tate.{u})
def rootsPullType := declType (@_root_.GeoVolumeTwo.Etale.rootsPull.{u})
def tateModuleType := declType (@_root_.GeoVolumeTwo.Etale.tateModule.{u})
end Specs.GeoVolumeTwo.EtaGm
