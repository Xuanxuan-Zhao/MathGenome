import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalDiagrams

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotSegalFlagResolution
open Mot
abbrev Diagram := SimplexCategoryᵒᵖ ⥤ SSet.{u}

def tensor (X : Diagram.{u}) : SSet.{u} ⥤ Diagram.{u} :=
  (tensoringRight SSet.{u}) ⋙ (Functor.whiskeringLeft _ _ _).obj X

variable {X Y : Diagram.{u}} {T U : SSet.{u}} {j k : SimplexCategoryᵒᵖ}
  {m l n : SimplexCategory}

structure Raw (X : Diagram.{u}) (T : SSet.{u}) (j : SimplexCategoryᵒᵖ) (m : SimplexCategory) where
  n : SimplexCategory
  J : Index n ⥤ SimplexCategoryᵒᵖ
  p : n ⟶ ⦋1⦌
  t : T.obj (op n)
  a : Index n
  b : Index n
  s : Flag n m
  h : Admissible a b s
  e : p.toOrderHom a = 0
  v : p.toOrderHom b = 1
  x : (X.obj (J.obj a)).obj (op m)
  g : J.obj b ⟶ j

namespace Raw
variable (r : Raw X T j m)
def vert (f : l ⟶ m) : Raw X T j l :=
  ⟨r.n,r.J,r.p,r.t,r.a,r.b,r.s ∘ f.toOrderHom,
   ⟨r.h.1.comp f.toOrderHom.monotone,fun _ => r.h.2 _⟩,r.e,r.v,
   (X.obj _).map f.op r.x,r.g⟩
def post (f : j ⟶ k) : Raw X T k m := {r with g := r.g ≫ f}
def param (f : T ⟶ U) : Raw X U j m := {r with t := f.app _ r.t}
def arrow : r.J.obj r.a ⟶ j :=
  r.J.map (homOfLE ((r.h.2 0).2.2 (r.h.2 0).1).2) ≫ r.g
end Raw

inductive Rel (X : Diagram.{u}) (T : SSet.{u}) (j : SimplexCategoryᵒᵖ) (m : SimplexCategory) :
    Raw X T j m → Raw X T j m → Prop
  | image {l n : SimplexCategory} (f : l ⟶ n) (J : Index n ⥤ SimplexCategoryᵒᵖ)
      (p : n ⟶ ⦋1⦌) (t : T.obj (op n)) {a b : Index l} {s : Flag l m}
      (h : Admissible a b s) (e : (f ≫ p).toOrderHom a = 0) (v : (f ≫ p).toOrderHom b = 1)
      (x : (X.obj (J.obj (f.toOrderHom a))).obj (op m)) (g : J.obj (f.toOrderHom b) ⟶ j) :
      Rel X T j m ⟨l,f.toOrderHom.toFunctor ⋙ J,f ≫ p,T.map f.op t,a,b,s,h,e,v,x,g⟩
        ⟨n,J,p,t,_,_,_,admissible_image f h,e,v,x,g⟩
  | trim (r : Raw X T j m) (c d : Index r.n) (hc : c ∈ r.s 0) (hd : d ∈ r.s 0)
      (ec : r.p.toOrderHom c = 0) (vd : r.p.toOrderHom d = 1)
      {w : Flag r.n m} (hw : Admissible c d w) (eq : ∀ i, w i = r.s i ∩ Set.Icc c d) :
      Rel X T j m r ⟨r.n,r.J,r.p,r.t,c,d,w,hw,ec,vd,
        (X.map (r.J.map (homOfLE ((r.h.2 0).2.2 hc).1))).app _ r.x,
        r.J.map (homOfLE ((r.h.2 0).2.2 hd).2) ≫ r.g⟩

structure Data (X : Diagram.{u}) (T : SSet.{u}) (Y : Diagram.{u}) where
  val : ∀ {j m}, Raw X T j m → (Y.obj j).obj (op m)
  rel : ∀ {j m} {r q : Raw X T j m}, Rel X T j m r q → val r = val q
  vert : ∀ {j m l} (r : Raw X T j m) (f : l ⟶ m), val (r.vert f) = (Y.obj j).map f.op (val r)
  post : ∀ {j k m} (r : Raw X T j m) (f : j ⟶ k), val (r.post f) = (Y.map f).app _ (val r)

def included (W : SSet.{u} ⥤ Diagram.{u}) (A : T.Subcomplex)
    (j : SimplexCategoryᵒᵖ) (m : SimplexCategory) (z : ((W.obj T).obj j).obj (op m)) :=
  z ∈ Set.range (((W.map A.ι).app j).app (op m))

structure Resolution (X : Diagram.{u}) where
  W : SSet.{u} ⥤ Diagram.{u}
  project : W ⟶ tensor X
  gen : ∀ {T j m}, Raw X T j m → ((W.obj T).obj j).obj (op m)
  surj : ∀ {T j m}, Function.Surjective (@gen T j m)
  exact_rel : ∀ {T j m} (r q : Raw X T j m), gen r = gen q ↔ Relation.EqvGen (Rel X T j m) r q
  vert : ∀ {T j m l} (r : Raw X T j m) (f : l ⟶ m),
    gen (r.vert f) = ((W.obj T).obj j).map f.op (gen r)
  post : ∀ {T j k m} (r : Raw X T j m) (f : j ⟶ k),
    gen (r.post f) = ((W.obj T).map f).app _ (gen r)
  param : ∀ {T U j m} (r : Raw X T j m) (f : T ⟶ U),
    gen (r.param f) = ((W.map f).app j).app _ (gen r)
  formula : ∀ {T j m} (r : Raw X T j m) (α : m ⟶ r.n),
    (∀ i, IsGreatest {b ∈ r.s i | r.p.toOrderHom b = 0} (α.toOrderHom i)) →
    ((project.app T).app j).app _ (gen r) = ((X.map r.arrow).app _ r.x,T.map α.op r.t)
  descend : ∀ {T Y} (d : Data X T Y), ∃! F : W.obj T ⟶ Y,
    ∀ {j m} (r : Raw X T j m), (F.app j).app _ (gen r) = d.val r
  inj : ∀ {T : SSet.{u}} (A : T.Subcomplex) j m, Function.Injective (((W.map A.ι).app j).app m)
  inter : ∀ {T : SSet.{u}} (A B : T.Subcomplex) j m z, included W (A ⊓ B) j m z ↔
    included W A j m z ∧ included W B j m z
  union : ∀ {T : SSet.{u}} (A B : T.Subcomplex) j m z, included W (A ⊔ B) j m z ↔
    included W A j m z ∨ included W B j m z
  empty : ∀ {T : SSet.{u}} j m z, ¬ included W (⊥ : T.Subcomplex) j m z

def Expected.existsResolution : Prop := ∀ X : Diagram.{u}, Nonempty (Resolution X)
end GeoVolumeTwo.MotSegalFlagResolution
