import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Coherent

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.HC
universe u v
variable {A B : Type v} [S : SimplicialCategory.{u} A] [T : SimplicialCategory.{u} B]

def collapse (d : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ d :=
  (SimplexCategory.const d.unop ⦋0⦌ 0).op

/-- Every simplex is the degeneracy of a vertex. -/
def DiscreteHoms (A : Type v) [S : SimplicialCategory.{u} A] : Prop :=
  ∀ a b d, Function.Surjective ((S.Hom a b).map (collapse d))

lemma atPoint {X Y : SSet.{u}} {f g : X ⟶ Y} (e : f = g) (d) (x : X.obj d) : f.app d x = g.app d x := by rw [e]

@[reducible] def vertices (A : Type v) [S : SimplicialCategory.{u} A] : Category.{u} A where
  Hom a b := (S.Hom a b).obj (op ⦋0⦌)
  id a := (S.id a).app _ PUnit.unit
  comp {a b c} f g := (S.comp a b c).app _ (g,f)
  id_comp {a b} f := atPoint (S.right_unit a b) (op ⦋0⦌) f
  comp_id {a b} f := atPoint (S.left_unit a b) (op ⦋0⦌) f
  assoc {a b c d} f g h :=
    (atPoint (S.assoc a b c d) (op ⦋0⦌) (h,g,f)).symm

attribute [local instance 10] vertices

def onVertices (F : SimplicialFunctor A B) : A ⥤ B where
  obj := F.obj
  map {a b} := (F.map a b).app (op ⦋0⦌)
  map_id a := atPoint (F.map_id a) (op ⦋0⦌) PUnit.unit
  map_comp {a b c} f g :=
    atPoint (F.map_comp a b c) (op ⦋0⦌) (g,f)

lemma natPoint {X Y : SSet.{u}} (p : X ⟶ Y) {d e} (f : d ⟶ e) (x : X.obj d) :
    p.app e (X.map f x) = Y.map f (p.app d x) := ConcreteCategory.congr_hom (p.naturality f) x

@[reducible]
def pairCategory (A B : Type v) [S : SimplicialCategory.{u} A]
    [T : SimplicialCategory.{u} B] : SimplicialCategory.{u} (A × B) where
  Hom a b := S.Hom a.1 b.1 ⊗ T.Hom a.2 b.2
  id a := {
    app d := ↾fun x => ((S.id a.1).app d x, (T.id a.2).app d x)
    naturality d e f := by
      apply ConcreteCategory.hom_ext
      intro x
      exact Prod.ext (natPoint (S.id a.1) f x)
        (natPoint (T.id a.2) f x) }
  comp a b c := {
    app d := ↾fun x => ((S.comp a.1 b.1 c.1).app d (x.1.1,x.2.1),
      (T.comp a.2 b.2 c.2).app d (x.1.2,x.2.2))
    naturality d e f := by
      apply ConcreteCategory.hom_ext
      intro x
      exact Prod.ext (natPoint (S.comp a.1 b.1 c.1) f (x.1.1,x.2.1))
        (natPoint (T.comp a.2 b.2 c.2) f (x.1.2,x.2.2)) }
  left_unit a b := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact Prod.ext (atPoint (S.left_unit _ _) d x.1) (atPoint (T.left_unit _ _) d x.2)
  right_unit a b := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact Prod.ext (atPoint (S.right_unit _ _) d x.1) (atPoint (T.right_unit _ _) d x.2)
  assoc a b c e := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact Prod.ext (atPoint (S.assoc _ _ _ _) d (x.1.1,x.2.1.1,x.2.2.1))
      (atPoint (T.assoc _ _ _ _) d (x.1.2,x.2.1.2,x.2.2.2))

attribute [local instance] pairCategory

def first (A B : Type v) [SimplicialCategory.{u} A] [SimplicialCategory.{u} B] :
    SimplicialFunctor (A × B) A where
  obj := Prod.fst
  map _ _ := { app _ := ↾Prod.fst, naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

def second (A B : Type v) [SimplicialCategory.{u} A] [SimplicialCategory.{u} B] :
    SimplicialFunctor (A × B) B where
  obj := Prod.snd
  map _ _ := { app _ := ↾Prod.snd, naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

abbrev ordinary (A : Type v) [SimplicialCategory.{u} A] := Nerve A

def CubeConstant : Prop :=
  ∀ {A : Type v} [S : SimplicialCategory.{u} A], DiscreteHoms A →
  ∀ {n : SimplexCategory} (i j : V n), i ≤ j → ∀ a b (p : hom i j ⟶ S.Hom a b),
    ∃ x : (S.Hom a b).obj (op ⦋0⦌), ∀ d y, p.app d y = (S.Hom a b).map (collapse d) x

def DiscreteComparison : Prop :=
  ∃ E : ∀ (A : Type v) [SimplicialCategory.{u} A], DiscreteHoms A →
      (ordinary A ≅ CoherentNerve A),
    (∀ (A : Type v) [S : SimplicialCategory.{u} A] (h : DiscreteHoms A) d
      (X : (ordinary A).obj d), ((E A h).hom.app d X).obj = X.obj ∧
      ∀ i j (f : i ⟶ j) e (y : (hom.{u} i j).obj e),
        HEq ((((E A h).hom.app d X).map i j).app e y)
          ((S.Hom (X.obj i) (X.obj j)).map (collapse e) (X.map f))) ∧
    (∀ {A B : Type v} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
      (h : DiscreteHoms A) (k : DiscreteHoms B) (F : SimplicialFunctor A B),
      (E A h).hom ≫ CoherentNerveMap F = NerveMap (onVertices F) ≫ (E B k).hom) ∧
    ∀ (A B : Type v) [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
      (h : DiscreteHoms A) (k : DiscreteHoms B), ∃ l : DiscreteHoms (A × B),
      (E (A × B) l).hom ≫ CoherentNerveMap (first A B) =
        NerveMap (onVertices (first A B)) ≫ (E A h).hom ∧
      (E (A × B) l).hom ≫ CoherentNerveMap (second A B) =
        NerveMap (onVertices (second A B)) ≫ (E B k).hom

end Specs.JointFoundations.FND08.HC
