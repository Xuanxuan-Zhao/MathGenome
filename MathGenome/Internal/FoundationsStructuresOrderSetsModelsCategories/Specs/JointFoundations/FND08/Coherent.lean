import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Enriched
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Nerve
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Simplicial
import Mathlib.Order.Interval.Finset.Fin

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08
universe u v w t

abbrev SimplicialCategory (A : Type v) := VCategory SSet.{u} A
abbrev SimplicialFunctor (A : Type v) [SimplicialCategory.{u} A]
    (B : Type w) [SimplicialCategory.{u} B] := VFunctor SSet.{u} A B

def LocallyKan (A : Type v) [S : SimplicialCategory.{u} A] : Prop :=
  ∀ a b, IsKanComplex (S.Hom a b)

namespace HC
variable {A : Type v} {B : Type w} {C : Type t}
  [SimplicialCategory.{u} A] [SimplicialCategory.{u} B] [SimplicialCategory.{u} C]

def identity (A : Type v) [S : SimplicialCategory.{u} A] : SimplicialFunctor A A where
  obj := id
  map a b := 𝟙 _
  map_id := by intros; simp
  map_comp := by intros; simp

def comp (F : SimplicialFunctor A B) (G : SimplicialFunctor B C) :
    SimplicialFunctor A C where
  obj a := G.obj (F.obj a)
  map a b := F.map a b ≫ G.map _ _
  map_id a := by rw [← Category.assoc, F.map_id, G.map_id]
  map_comp a b c := by
    rw [← Category.assoc, F.map_comp, Category.assoc, G.map_comp,
      ← Category.assoc, tensorHom_comp_tensorHom]

abbrev V (n : SimplexCategory) := Fin (n.len + 1)
variable {n m l : SimplexCategory} (i j k : V n)

abbrev Paths (i j : V n) := ULift.{u} {s : Set (V n) //
  i ∈ s ∧ j ∈ s ∧ s ⊆ Set.Icc i j}

def unitPath (i : V n) : Paths.{u} i i :=
  ⟨⟨{i}, by simp⟩⟩

def joinPath (y : Paths.{u} j k) (x : Paths.{u} i j) : Paths.{u} i k :=
  ⟨⟨x.down.val ∪ y.down.val, Or.inl x.down.property.1, Or.inr y.down.property.2.1, by
    have ij := (x.down.property.2.2 x.down.property.2.1).1
    have jk := (y.down.property.2.2 y.down.property.2.1).1
    rintro a (ha|ha)
    · exact ⟨(x.down.property.2.2 ha).1, le_trans (x.down.property.2.2 ha).2 jk⟩
    · exact ⟨le_trans ij (y.down.property.2.2 ha).1, (y.down.property.2.2 ha).2⟩⟩⟩

abbrev hom (i j : V n) : SSet.{u} := Nerve (Paths.{u} i j)

def one (i : V n) : 𝟙_ SSet.{u} ⟶ hom i i where
  app _ := ↾fun _ => (Functor.const _).obj (unitPath i)
  naturality _ _ _ := rfl

def mul (i j k : V n) : hom.{u} j k ⊗ hom i j ⟶ hom i k where
  app _ := ↾fun p => {
    obj a := joinPath i j k (p.1.obj a) (p.2.obj a)
    map f := by
      have hx := leOfHom (p.2.map f)
      have hy := leOfHom (p.1.map f)
      exact homOfLE (Set.union_subset_union hx hy) }
  naturality _ _ _ := rfl

lemma hom_ext {X : SSet.{u}} {i j : V n} {f g : X ⟶ hom i j}
    (h : ∀ d (x : X.obj d) a,
      ((f.app d x).obj a).down.val = ((g.app d x).obj a).down.val) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact CategoryTheory.Functor.ext (fun a => ULift.ext (Subtype.ext (h d x a)))

instance simplex (n : SimplexCategory) : SimplicialCategory.{u} (V n) where
  Hom := hom
  id := one
  comp := mul
  left_unit a b := by
    apply hom_ext
    intro d x r
    exact Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr
      (x.obj r).down.property.2.1)
  right_unit a b := by
    apply hom_ext
    intro d x r
    exact Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr
      (x.obj r).down.property.1)
  assoc a b c e := by
    apply hom_ext
    intro d x r
    exact (Set.union_assoc (x.2.2.obj r).down.val (x.2.1.obj r).down.val
      (x.1.obj r).down.val).symm

def imagePath (f : n ⟶ m) (i j : V n) : Paths.{u} i j →o
    Paths.{u} (f.toOrderHom i) (f.toOrderHom j) where
  toFun x := ⟨⟨f.toOrderHom '' x.down.val,
    Set.mem_image_of_mem _ x.down.property.1,
    Set.mem_image_of_mem _ x.down.property.2.1, by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨f.toOrderHom.monotone (x.down.property.2.2 ha).1,
        f.toOrderHom.monotone (x.down.property.2.2 ha).2⟩⟩⟩
  monotone' _ _ h := Set.image_mono h

def action (f : n ⟶ m) : SimplicialFunctor.{u} (V n) (V m) where
  obj := f.toOrderHom
  map i j := NerveMap (imagePath f i j).monotone.functor
  map_id a := by
    apply hom_ext
    intro d x r
    exact Set.image_singleton
  map_comp a b c := by
    apply hom_ext
    intro d x r
    exact Set.image_union _ (x.2.obj r).down.val (x.1.obj r).down.val

lemma functor_ext {F G : SimplicialFunctor A B} (h : F.obj = G.obj)
    (e : HEq F.map G.map) : F = G := by
  cases F; cases G; cases h; cases e; rfl

lemma action_id (n : SimplexCategory) : action.{u} (𝟙 n) = identity (V n) := by
  apply functor_ext
  · rfl
  apply heq_of_eq
  funext a b
  apply hom_ext
  intro d x r
  exact Set.image_id (x.obj r).down.val

lemma action_comp (f : n ⟶ m) (g : m ⟶ l) :
    action.{u} (f ≫ g) = comp (action f) (action g) := by
  apply functor_ext
  · rfl
  apply heq_of_eq
  funext a b
  apply hom_ext
  intro d x r
  exact (Set.image_image g.toOrderHom f.toOrderHom (x.obj r).down.val).symm

lemma id_comp (F : SimplicialFunctor A B) : comp (identity A) F = F := by
  apply functor_ext
  · rfl
  apply heq_of_eq
  funext a b
  exact Category.id_comp _

lemma comp_id (F : SimplicialFunctor A B) : comp F (identity B) = F := by
  apply functor_ext
  · rfl
  apply heq_of_eq
  funext a b
  exact Category.comp_id _

lemma assoc {D : Type*} [SimplicialCategory.{u} D] (F : SimplicialFunctor A B)
    (G : SimplicialFunctor B C) (H : SimplicialFunctor C D) :
    comp (comp F G) H = comp F (comp G H) := by
  apply functor_ext
  · rfl
  apply heq_of_eq
  funext a b
  exact Category.assoc _ _ _

end HC

open HC

def CoherentNerve (A : Type v) [SimplicialCategory.{u} A] : SSet.{max u v} where
  obj d := SimplicialFunctor (V d.unop) A
  map f := ↾fun F => comp (action f.unop) F
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro F
    change comp (action (𝟙 d.unop)) F = F
    rw [action_id, id_comp]
  map_comp {d e k} f g := by
    apply ConcreteCategory.hom_ext
    intro F
    change comp (action (g.unop ≫ f.unop)) F = comp (action g.unop) (comp (action f.unop) F)
    rw [action_comp, HC.assoc]

variable {A B C : Type v} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
  [SimplicialCategory.{u} C]

def CoherentNerveMap (F : SimplicialFunctor A B) : CoherentNerve A ⟶ CoherentNerve B where
  app _ := ↾fun X => comp X F
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro X
    exact HC.assoc (action f.unop) X F

def SimplicialCategoryType := Type v → Type (max (u+1) v)
def SimplicialFunctorType := ∀ (A : Type v) [SimplicialCategory.{u} A]
    (B : Type w) [SimplicialCategory.{u} B], Type (max u v w)
def LocallyKanType := ∀ (A : Type v) [SimplicialCategory.{u} A], Prop
def CoherentSimplexType := ∀ n : SimplexCategory, SimplicialCategory.{u} (V n)
def CoherentActionType := ∀ {n m : SimplexCategory}, (n ⟶ m) → SimplicialFunctor.{u} (V n) (V m)
def CoherentNerveType := ∀ (A : Type v) [SimplicialCategory.{u} A], SSet.{max u v}
def CoherentNerveMapType := ∀ {A B : Type v} [SimplicialCategory.{u} A]
    [SimplicialCategory.{u} B], SimplicialFunctor A B → (CoherentNerve A ⟶ CoherentNerve B)

def CoherentCube : Prop :=
  ∀ {n : SimplexCategory} (i j : V n), i < j →
    Fintype.card (Set.Ioo i j) = j.val - i.val - 1 ∧
    ∃ e : Paths.{u} i j ≃o (Set.Ioo i j → Prop),
      ∀ x r, e x r ↔ r.val ∈ x.down.val

def CoherentSingleton : Prop :=
  ∀ {n : SimplexCategory} (i : V n) (x : Paths.{u} i i), x = unitPath i

def CoherentEmpty : Prop :=
  ∀ {n : SimplexCategory} (i j : V n), j < i →
    ∀ d, IsEmpty ((hom.{u} i j).obj d)

def CoherentActionLaws : Prop :=
  (∀ n, action.{u} (𝟙 n) = identity (V n)) ∧
  ∀ {n m l : SimplexCategory} (f : n ⟶ m) (g : m ⟶ l),
    action.{u} (f ≫ g) = comp (action f) (action g)

def CoherentNerveLaws : Prop :=
  (∀ (A : Type v) [SimplicialCategory.{u} A],
    CoherentNerveMap (identity A) = 𝟙 (CoherentNerve A)) ∧
  ∀ {A B C : Type v} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
    [SimplicialCategory.{u} C] (F : SimplicialFunctor A B) (G : SimplicialFunctor B C),
    CoherentNerveMap (comp F G) = CoherentNerveMap F ≫ CoherentNerveMap G

end Specs.JointFoundations.FND08
