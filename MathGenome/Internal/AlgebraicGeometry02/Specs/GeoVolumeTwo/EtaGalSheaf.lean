import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteField
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStalk
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGm
import Mathlib.CategoryTheory.Action.Basic

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.EtaFiniteField
universe u
noncomputable section
namespace GeoVolumeTwo.EtaGalSheaf
set_option maxHeartbeats 800000
variable (K : Type u) [Field K]
abbrev base := Spec (CommRingCat.of K)
abbrev geo := Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))
abbrev pt := Scheme.pointSmallEtale (geo K)
abbrev pts (U : (base K).Etale) := (pt K).fiber.obj U
abbrev move (g : G K) {U : (base K).Etale} (x : pts K U) : pts K U :=
  onPoint K g ≫ x

variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
abbrev Sh (B : Type (u+1)) [Category.{u} B] := Sheaf (base K).smallEtaleTopology B
abbrev stalk (B : Type (u+1)) [Category.{u} B] [HasColimitsOfSize.{u,u} B] :
    Sh K B ⥤ B := (pt K).sheafFiber
abbrev germ (F : Sh K A) (U : (base K).Etale) (x : pts K U) :=
  (pt K).toPresheafFiber U x F.obj

def shift (F : Sh K A) (g : G K) : (stalk K A).obj F ⟶ (stalk K A).obj F :=
  (pt K).presheafFiberDesc (P := F.obj) (fun U x => germ K F U (move K g x))
    (by
      intro U V f x
      refine ((pt K).toPresheafFiber_w f (move K g x) F.obj).trans ?_
      apply congrArg (germ K F V)
      exact Category.assoc (onPoint K g) x ((Scheme.Etale.forget _).map f))

variable (D : A ⥤ Type u)
def actionLaw : Prop :=
  (∀ F : Sh K A, shift K F 1 = 𝟙 _ ∧
    (∀ g h, shift K F (g*h) = shift K F h ≫ shift K F g) ∧
    ∀ m : D.obj ((stalk K A).obj F), IsOpen {g | D.map (shift K F g) m = m}) ∧
  ∀ {F H : Sh K A} (f : F ⟶ H) g,
    shift K F g ≫ (stalk K A).map f = (stalk K A).map f ≫ shift K H g

def fullFaith : Prop :=
  ∀ (F H : Sh K A) (f : (stalk K A).obj F ⟶ (stalk K A).obj H),
    (∀ g, shift K F g ≫ f = f ≫ shift K H g) →
    ∃! a : F ⟶ H, (stalk K A).map a = f

def essential : Prop :=
  ∀ (M : Action A (G K)), (∀ m : D.obj M.V, IsOpen {g | D.map ((M.ρ g).asHom) m = m}) →
    ∃ (F : Sh K A) (e : (stalk K A).obj F ≅ M.V),
      ∀ g, shift K F g ≫ e.hom = e.hom ≫ (M.ρ g).asHom

def sections : Prop :=
  ∀ (F : Sh K A) (U : (base K).Etale) (s : pts K U → D.obj ((stalk K A).obj F)),
    (∀ g x, s (move K g x) = D.map (shift K F g) (s x)) ↔
      ∃! a : D.obj (F.obj.obj (op U)), ∀ x, D.map (germ K F U x) a = s x

abbrev topObj := Scheme.Etale.mk (𝟙 (base K))
abbrev topPt : pts K (topObj K) := Over.homMk (geo K) (Category.comp_id _)
def globals : Prop :=
  ∀ (F : Sh K A) (m : D.obj ((stalk K A).obj F)),
    (∀ g, D.map (shift K F g) m = m) ↔
      ∃! a : D.obj (F.obj.obj (op (topObj K))), D.map (germ K F _ (topPt K)) a = m

end GeoVolumeTwo.EtaGalSheaf

namespace Specs.GeoVolumeTwo.EtaGalSheaf
open _root_.GeoVolumeTwo.EtaGalSheaf
set_option maxHeartbeats 800000
def actionLawAb : Prop := ∀ (K : Type u) [Field K],
  actionLaw K (forget AddCommGrpCat.{u})
def actionLawMod : Prop := ∀ (K : Type u) [Field K] (R : Type u) [CommRing R],
  actionLaw K (forget (ModuleCat.{u} R))
def fullFaithAb : Prop := ∀ (K : Type u) [Field K],
  fullFaith K (A := AddCommGrpCat.{u})
def fullFaithMod : Prop := ∀ (K : Type u) [Field K] (R : Type u) [CommRing R],
  fullFaith K (A := (ModuleCat.{u} R))
def essentialAb : Prop := ∀ (K : Type u) [Field K],
  essential K (forget AddCommGrpCat.{u})
def essentialMod : Prop := ∀ (K : Type u) [Field K] (R : Type u) [CommRing R],
  essential K (forget (ModuleCat.{u} R))
def sectionsAb : Prop := ∀ (K : Type u) [Field K],
  sections K (forget AddCommGrpCat.{u})
def sectionsMod : Prop := ∀ (K : Type u) [Field K] (R : Type u) [CommRing R],
  sections K (forget (ModuleCat.{u} R))
def globalsAb : Prop := ∀ (K : Type u) [Field K],
  globals K (forget AddCommGrpCat.{u})
def globalsMod : Prop := ∀ (K : Type u) [Field K] (R : Type u) [CommRing R],
  globals K (forget (ModuleCat.{u} R))
def exactnessAb : Prop := ∀ (K : Type u) [Field K],
  ∀ C : ShortComplex (Sh K AddCommGrpCat.{u}), C.Exact ↔ (C.map (stalk K AddCommGrpCat.{u})).Exact
def exactnessMod : Prop := ∀ (K : Type u) [Field K] (R : Type u) [CommRing R],
  ∀ C : ShortComplex (Sh K (ModuleCat.{u} R)), C.Exact ↔ (C.map (stalk K (ModuleCat.{u} R))).Exact
def unitsAb : Prop := ∀ (K : Type u) [Field K],
  ∀ d : rootsDescent.{u}, ∃ e : (stalk K AddCommGrpCat).obj (Gm d (base K)) ≃+
      Additive (SeparableClosure K)ˣ, ∀ g m,
    (e (shift K (Gm d (base K)) g m)).toMul =
      Units.map (g.toAlgHom.toMonoidHom) (e m).toMul
end Specs.GeoVolumeTwo.EtaGalSheaf
