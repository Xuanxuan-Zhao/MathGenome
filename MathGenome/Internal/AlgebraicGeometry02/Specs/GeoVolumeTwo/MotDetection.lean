import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotGerms
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDensity
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotDetection
open MotSite MotGerms MotDensity
open Mot hiding arrow IsLimit IsColimit
open Mot.MappingCore

/-- The comparison uses the constant path on the common restriction. -/
def Cartesian {T A B C : SSet.{u}} (j : T ⟶ A) (p : T ⟶ B)
    (a : A ⟶ C) (b : B ⟶ C) : Prop :=
  ∃ c : T ⟶ pathPullback a b,
    c ≫ first _ _ ≫ fst _ _ = j ∧ c ≫ first _ _ ≫ snd _ _ = p ∧
    uncurry (c ≫ second _ _) = snd _ T ≫ j ≫ a ∧ WeakEquivalence c

variable {k : Type u} [Field k]
def Excisive {C : Type (u+1)} [Category.{u} C] (F : C ⥤ Site k)
    (P : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  (∀ X, (P.obj X).KanComplex) ∧
  (∀ X, IsEmpty (obj (F.obj X)).left → Contractible (P.obj (op X))) ∧
  ∀ {X U V W : C} (j : U ⟶ X) (p : V ⟶ X) (a : W ⟶ U) (b : W ⟶ V),
    Elementary (arrow (F.map j)) (arrow (F.map p)) →
    IsPullback (arrow (F.map a)) (arrow (F.map b)) (arrow (F.map j)) (arrow (F.map p)) →
    Cartesian (P.map j.op) (P.map p.op) (P.map a.op) (P.map b.op)

variable {T : Site k}
def marked (Y : Over T) (x : (obj Y.left).left) : Neighborhood x ⥤ Over T where
  obj A := Over.mk (A.p ≫ Y.hom)
  map f := Over.homMk f.hom (by simp only [Over.mk_hom, ← Category.assoc, f.over])
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def stalk (Y : Over T) (x : (obj Y.left).left) [EssentiallySmall.{u} (Neighborhood x)]
    (P : (Over T)ᵒᵖ ⥤ SSet.{u}) :=
  colimit ((equivSmallModel (Neighborhood x)).inverse.op ⋙ (marked Y x).op ⋙ P)

def Vanishes {C : Type (u+1)} [Category.{u} C] (F : C ⥤ Site k)
    (P : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (X : C) (s : Vertex (P.obj (op X))) (q r : ℕ) (a b : homotopyGroup q s),
    ∃ (Y : C) (i : Y ⟶ X) (_ : IsOpenImmersion (arrow (F.map i))),
      D _ r (arrow (F.map i)).opensRange ∧
      onGroup (P.map i.op) q s a = onGroup (P.map i.op) q s b

namespace Expected
def global : Prop := ∀ (k : Type u) [Field k]
    [∀ (X : Site k) (x : (obj X).left), EssentiallySmall.{u} (Neighborhood x)]
    (P : Pre k), Excisive (𝟭 _) P →
    (∀ (X : Site k) (x : (obj X).left), Contractible ((germ x SSet).obj P)) →
    Vanishes (𝟭 _) P ∧ ∀ X, Contractible (P.obj X)

def slice : Prop := ∀ (k : Type u) [Field k]
    [∀ (X : Site k) (x : (obj X).left), EssentiallySmall.{u} (Neighborhood x)]
    (T : Site k) (P : (Over T)ᵒᵖ ⥤ SSet.{u}), Excisive (Over.forget T) P →
    (∀ (Y : Over T) (x : (obj Y.left).left), Contractible (stalk Y x P)) →
    Vanishes (Over.forget T) P ∧ ∀ Y, Contractible (P.obj Y)

def detection : Prop := ∀ (k : Type u) [Field k]
    [∀ (X : Site k) (x : (obj X).left), EssentiallySmall.{u} (Neighborhood x)]
    {P Q : Pre k} (f : P ⟶ Q), Excisive (𝟭 _) P → Excisive (𝟭 _) Q →
    (∀ (X : Site k) (x : (obj X).left), WeakEquivalence ((germ x SSet).map f)) →
    ∀ X, WeakEquivalence (f.app X)
end Expected
end GeoVolumeTwo.MotDetection
