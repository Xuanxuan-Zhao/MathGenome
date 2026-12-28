import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentDiscrete

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.HC
noncomputable section
namespace JointFoundations.FND08
universe u v

namespace HCDiscrete

variable {n : SimplexCategory} {i j : V n}

def full (h : i ≤ j) : Paths.{u} i j :=
  ⟨⟨Set.Icc i j, ⟨le_rfl,h⟩, ⟨h,le_rfl⟩, Set.Subset.rfl⟩⟩

def point (d : SimplexCategoryᵒᵖ) (r : V d.unop) : d ⟶ op ⦋0⦌ :=
  (SimplexCategory.const ⦋0⦌ d.unop r).op

lemma restrict {X : SSet.{u}} {d} (r : V d.unop) (x : X.obj (op ⦋0⦌)) :
    X.map (point d r) (X.map (collapse d) x) = x := by
  have h : collapse d ≫ point d r = 𝟙 _ := Subsingleton.elim _ _
  rw [← CategoryTheory.types_comp_apply, ← X.map_comp, h, X.map_id]
  rfl

variable {A B : Type v} [S : SimplicialCategory.{u} A] [T : SimplicialCategory.{u} B]
variable {a b : A}

lemma evaluate (H : DiscreteHoms A) (p : hom i j ⟶ S.Hom a b)
    {d} (y : (hom.{u} i j).obj d) (r : V d.unop) :
    p.app d y = (S.Hom a b).map (collapse d)
      (p.app (op ⦋0⦌) ((Functor.const _).obj (y.obj r))) := by
  have e : (hom i j).map (point d r) y = (Functor.const _).obj (y.obj r) :=
    CategoryTheory.Functor.ext (fun _ => rfl)
  rw [← e, natPoint]
  obtain ⟨x,hx⟩ := H a b d (p.app d y)
  rw [← hx, restrict]

lemma same (H : DiscreteHoms A) (p : hom i j ⟶ S.Hom a b)
    (x z : Paths.{u} i j) (hx : x ≤ z) :
    p.app (op ⦋0⦌) ((Functor.const _).obj x) =
    p.app (op ⦋0⦌) ((Functor.const _).obj z) := by
  let y : (hom i j).obj (op ⦋1⦌) := ComposableArrows.mk₁ (homOfLE hx)
  have e := (evaluate H p y 0).symm.trans (evaluate H p y 1)
  have q := congrArg (fun t => (S.Hom a b).map (point (op ⦋1⦌) 0) t) e
  dsimp only at q
  rw [restrict, restrict] at q
  exact q

end HCDiscrete
open HCDiscrete
theorem cubeConstant : CubeConstant.{u,v} := by
  intro A S H n i j hij a b p
  refine ⟨p.app (op ⦋0⦌) ((Functor.const _).obj (full hij)), ?_⟩
  intro d y
  rw [evaluate H p y 0, same H p (y.obj 0) (full hij) (y.obj 0).down.property.2.2]

namespace HCDiscrete
attribute [local instance 10] vertices
variable {A B : Type v} [S : SimplicialCategory.{u} A] [T : SimplicialCategory.{u} B]
variable {n : SimplexCategory} {i j : V n}

lemma collapse_comp {d e} (f : d ⟶ e) : collapse d ≫ f = collapse e := by
  rfl

def extend (X : V n ⥤ A) : SimplicialFunctor (V n) A where
  obj := X.obj
  map i j := {
    app d := ↾fun y => (S.Hom (X.obj i) (X.obj j)).map (collapse d)
      (X.map (homOfLE ((y.obj 0).down.property.2.2 (y.obj 0).down.property.2.1).1))
    naturality d e f := by
      apply ConcreteCategory.hom_ext
      intro y
      exact (congrArg (fun g => g (X.map (homOfLE
        ((y.obj 0).down.property.2.2 (y.obj 0).down.property.2.1).1)))
        (show (fun t => (S.Hom (X.obj i) (X.obj j)).map f
          ((S.Hom (X.obj i) (X.obj j)).map (collapse d) t)) =
          (fun t => (S.Hom (X.obj i) (X.obj j)).map (collapse e) t) from by
          funext t
          rw [← types_comp_apply, ← Functor.map_comp, collapse_comp])).symm }
  map_id i := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change (S.Hom _ _).map (collapse d) (X.map (𝟙 i)) = _
    rw [X.map_id]
    exact (natPoint (S.id (X.obj i)) (collapse d) PUnit.unit).symm
  map_comp i j k := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    let f : i ⟶ j := homOfLE ((x.2.obj 0).down.property.2.2 (x.2.obj 0).down.property.2.1).1
    let g : j ⟶ k := homOfLE ((x.1.obj 0).down.property.2.2 (x.1.obj 0).down.property.2.1).1
    change (S.Hom _ _).map (collapse d) (X.map (f ≫ g)) = _
    rw [X.map_comp]
    exact (natPoint (S.comp (X.obj i) (X.obj j) (X.obj k)) (collapse d)
      (X.map g,X.map f)).symm

def inclusion (A : Type v) [SimplicialCategory.{u} A] : ordinary A ⟶ CoherentNerve A where
  app d := ↾fun X => extend (n := d.unop) X
  naturality d e f := by
    apply ConcreteCategory.hom_ext; intro X
    apply functor_ext rfl
    apply heq_of_eq
    funext i j
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro y
    rfl

def corner (h : i ≤ j) : (hom.{u} i j).obj (op ⦋0⦌) :=
  (Functor.const _).obj (full h)

lemma corner_eq (H : DiscreteHoms A) {a b : A} (p : hom i j ⟶ S.Hom a b)
    (h : i ≤ j) (y : (hom.{u} i j).obj (op ⦋0⦌)) :
    p.app _ (corner h) = p.app _ y := by
  obtain ⟨x,hx⟩ := cubeConstant H i j h a b p
  exact (hx _ _).trans (hx _ _).symm

def read (H : DiscreteHoms A) (F : SimplicialFunctor (V n) A) : V n ⥤ A where
  obj := F.obj
  map {i j} f := (F.map i j).app _ (corner (leOfHom f))
  map_id i := by
    exact (corner_eq H (F.map i i) le_rfl ((one i).app _ PUnit.unit)).trans
      (atPoint (F.map_id i) (op ⦋0⦌) PUnit.unit)
  map_comp {i j k} f g := by
    let x := (corner.{u} (leOfHom g), corner.{u} (leOfHom f))
    exact (corner_eq H (F.map i k) (leOfHom (f ≫ g)) ((mul i j k).app _ x)).trans
      (atPoint (F.map_comp i j k) (op ⦋0⦌) x)

lemma extend_read (H : DiscreteHoms A) (F : SimplicialFunctor (V n) A) :
    extend (read H F) = F := by
  refine functor_ext rfl ?_
  apply heq_of_eq
  funext i j
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
  have hij := ((y.obj 0).down.property.2.2 (y.obj 0).down.property.2.1).1
  change (S.Hom _ _).map (collapse d) ((F.map i j).app _ (corner hij)) = (F.map i j).app d y
  rw [evaluate H (F.map i j) y 0, corner_eq H (F.map i j) hij ((Functor.const _).obj (y.obj 0))]

lemma read_extend (H : DiscreteHoms A) (X : V n ⥤ A) : read H (extend X) = X := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change (S.Hom _ _).map (collapse (op ⦋0⦌)) (X.map f) = 𝟙 (X.obj i) ≫ X.map f ≫ 𝟙 (X.obj j)
  rw [show collapse (op ⦋0⦌) = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  rfl

def comparison (A : Type v) [SimplicialCategory.{u} A] (H : DiscreteHoms A) :
    ordinary A ≅ CoherentNerve A :=
  NatIso.ofComponents (fun d =>
    Equiv.toIso {
      toFun := extend (n := d.unop)
      invFun := read (n := d.unop) H
      left_inv := read_extend H
      right_inv := extend_read H })
    (fun f => (inclusion A).naturality f)

lemma natural (H : DiscreteHoms A) (K : DiscreteHoms B) (F : SimplicialFunctor A B) :
    (comparison A H).hom ≫ CoherentNerveMap F =
      NerveMap (onVertices F) ≫ (comparison B K).hom := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro X
  refine functor_ext rfl ?_
  apply heq_of_eq
  funext i j
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; intro y
  have hij := ((y.obj 0).down.property.2.2 (y.obj 0).down.property.2.1).1
  exact natPoint (F.map (X.obj i) (X.obj j)) (collapse e) (X.map (homOfLE hij))

attribute [local instance] pairCategory

lemma discretePair (H : DiscreteHoms A) (K : DiscreteHoms B) : DiscreteHoms (A × B) := by
  intro a b d x
  obtain ⟨s,hs⟩ := H a.1 b.1 d x.1
  obtain ⟨t,ht⟩ := K a.2 b.2 d x.2
  exact ⟨(s,t), Prod.ext hs ht⟩

end HCDiscrete

theorem discreteComparison : DiscreteComparison.{u,v} := by
  refine ⟨comparison, ?_, fun H K F => natural H K F, ?_⟩
  · intro A S H d X
    exact ⟨rfl, fun i j f e y => HEq.rfl⟩
  · intro A B S T H K
    let _ := pairCategory A B
    exact ⟨discretePair H K, natural (discretePair H K) H (first A B),
      natural (discretePair H K) K (second A B)⟩

end JointFoundations.FND08
