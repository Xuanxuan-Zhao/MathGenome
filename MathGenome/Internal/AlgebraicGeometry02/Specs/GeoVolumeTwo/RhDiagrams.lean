import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhRecollement

noncomputable section
open CategoryTheory CochainComplex HomologicalComplex DerivedCategory
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.RH GeoVolumeTwo.Rh GeoVolumeTwo.Recollement
namespace GeoVolumeTwo.Disks
set_option backward.isDefEq.respectTransparency false

structure Diagram where
  near : Vec
  van : Vec
  fn : FiniteDimensional ℂ near
  fv : FiniteDimensional ℂ van
  c : near ⟶ van
  v : van ⟶ near
  invertible : IsIso (𝟙 near + c ≫ v)

def mon (A : Diagram) : A.near ≅ A.near :=
  letI := A.invertible
  asIso (𝟙 A.near + A.c ≫ A.v)

@[ext] structure Arrow (A B : Diagram) where
  u : A.near ⟶ B.near
  w : A.van ⟶ B.van
  can : A.c ≫ w = u ≫ B.c
  var : A.v ≫ u = w ≫ B.v

instance : Category Diagram where
  Hom := Arrow
  id A := ⟨𝟙 _, 𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.u ≫ g.u, f.w ≫ g.w,
    by rw [← Category.assoc, f.can, Category.assoc, g.can, Category.assoc],
    by rw [← Category.assoc, f.var, Category.assoc, g.var, Category.assoc]⟩
  id_comp f := Arrow.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Arrow.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Arrow.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

structure Weak (A B : Diagram) where
  u : A.near ⟶ B.near
  inter : (mon A).hom ≫ u = u ≫ (mon B).hom
  a : A.near ⟶ B.near
  b : A.van ⟶ B.van
  chain : A.c ≫ b = a ≫ B.c
  h : A.van ⟶ B.near
  first : a - u = A.c ≫ h
  second : b ≫ B.v - A.v ≫ u = h ≫ ((mon B).hom - 𝟙 _)

def Represents {A B : Diagram} (x : Weak A B) (f : Arrow A B) : Prop :=
  x.u = f.u ∧ ∃ k : A.van ⟶ B.near,
    x.a - f.u = A.c ≫ k ∧ x.b - f.w = k ≫ B.c ∧ x.h - 0 = k ≫ 𝟙 _

def Components {Y Z Y' Z' : Vec} {d : Y ⟶ Z} {d' : Y' ⟶ Z'}
    (b : double d step ⟶ double d' step) (f : Y ⟶ Y') (g : Z ⟶ Z') : Prop :=
  b.f (-1) ≫ (doubleXIso₀ _ step).hom = (doubleXIso₀ _ step).hom ≫ f ∧
  b.f 0 ≫ (doubleXIso₁ _ step (by decide)).hom =
    (doubleXIso₁ _ step (by decide)).hom ≫ g

structure Model (A : Diagram) where
  L : LS
  T : Rh.fiber L ≅ Rh.fiber L
  pos : Positive L T
  e : Rh.fiber L ≅ A.near
  inter : T.hom ≫ e.hom = e.hom ≫ (mon A).hom
  R : GeoVolumeTwo.Rh.Resolution L
  compare : Q.obj (atZero.obj (push.obj R.I)) ≅ Q.obj (cell (mon A))
  s : double A.c step ⟶ atZero.obj (push.obj R.I)
  normalized : ∃ b : double A.c step ⟶ cell (mon A),
    Components b (𝟙 _) A.v ∧ Q.map s ≫ compare.hom = Q.map b

abbrev total {A : Diagram} (M : Model A) := glue M.R.I _ M.s
abbrev projOpen {A : Diagram} (M : Model A) : total M ⟶ push.obj M.R.I :=
  mappingCocone.fst _ ≫ Limits.biprod.fst
abbrev projPoint {A : Diagram} (M : Model A) : total M ⟶ sky.obj (double A.c step) :=
  mappingCocone.fst _ ≫ Limits.biprod.snd

def Compatible {A B : Diagram} (M : Model A) (N : Model B)
    (a : Arrow A B) (p : Q.obj (total M) ⟶ Q.obj (total N)) : Prop :=
  ∃ (f : M.L.val ⟶ N.L.val) (g : M.R.I ⟶ N.R.I)
    (t : double A.c step ⟶ double B.c step) (u : cell (mon A) ⟶ cell (mon B)),
    action (L := M.L) (M := N.L) f ≫ N.e.hom = M.e.hom ≫ a.u ∧
    Nonempty (Homotopy (M.R.aug ≫ g) (Rh.single.map f ≫ N.R.aug)) ∧
    Components t a.u a.w ∧ OnCells a.u u ∧
    Q.map (atZero.map (push.map g)) ≫ N.compare.hom = M.compare.hom ≫ Q.map u ∧
    p ≫ Q.map (projOpen N) = Q.map (projOpen M ≫ push.map g) ∧
    p ≫ Q.map (projPoint N) = Q.map (projPoint M ≫ sky.map t)

end GeoVolumeTwo.Disks

namespace Specs.GeoVolumeTwo.RhDiagrams
open _root_.GeoVolumeTwo.Disks
set_option backward.isDefEq.respectTransparency false

def classification : Prop :=
  ∃ (F : Diagram ≌ PerverseCategory) (M : ∀ A, Model A)
    (e : ∀ A, Q.obj (total (M A)) ≅ (F.functor.obj A).obj),
    ∀ (A B : Diagram) (f : A ⟶ B), Compatible (M A) (M B) f
      ((e A).hom ≫ (F.functor.map f).hom ≫ (e B).inv)

def converse : Prop :=
  ∀ (A : Diagram) (M : Model A), Perverse (Q.obj (total M))

def strictification : Prop :=
  ∀ (A B : Diagram) (x : Weak A B), ∃! f : Arrow A B, Represents x f

def replacement : Prop :=
  ∀ (Y Z N : Vec) [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
    [FiniteDimensional ℂ N] (T : N ≅ N) (d : Y ⟶ Z) (f : Y ⟶ N) (g : Z ⟶ N),
    d ≫ g = f ≫ (T.hom - 𝟙 _) → (∀ x : Y, d x = 0 → f x = 0 → x = 0) →
    ∃ (W : Vec) (_ : FiniteDimensional ℂ W) (j : Z ⟶ W) (c : N ⟶ W) (v : W ⟶ N),
      (∀ w : W, ∃ (z : Z) (n : N), j z + c n = w) ∧
      (∀ (z : Z) (n : N), j z + c n = 0 ↔ ∃ x : Y, d x = z ∧ -f x = n) ∧
      j ≫ v = g ∧ c ≫ v = T.hom - 𝟙 _ ∧ d ≫ j = f ≫ c ∧
      (∀ x : Y, d x = 0 → f x = 0 → x = 0) ∧
      (∀ n : N, c n = 0 → ∃ x : Y, d x = 0 ∧ f x = n) ∧
      (∀ z : Z, (∃ n : N, c n = j z) ↔ ∃ x : Y, d x = z)

def specialization : Prop :=
  ∀ A : Diagram, ∃ q : (A.near × A.van) →ₗ[ℂ] A.van,
    Function.Surjective q ∧ (∀ n w, q (n,w) = A.c n - w) ∧
    (∀ x, q x = 0 ↔ ∃ n, (n,A.c n) = x) ∧
    (∀ n, q (n,0) = A.c n) ∧
    (∀ x, A.v (q x) = ((mon A).hom - 𝟙 A.near) x.1 - A.v x.2) ∧
    A.c ≫ A.v = (mon A).hom - 𝟙 _

end Specs.GeoVolumeTwo.RhDiagrams
