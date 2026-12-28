import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SpaceOperads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Coherent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_02

open CategoryTheory MonoidalCategory JointFoundations.FND08
noncomputable section
namespace Specs.JointFoundations.FND08.SOp
open Operators
universe u v w s t
variable (P : SimplicialOperad.{u,v,w})

def level (d : SimplexCategoryᵒᵖ) : ColoredOperad.{u,v,w} where
  Color := P.Color
  Op x z := (P.Op x z).obj d
  reindex e _ _ a := P.reindex e a
  unit z := P.unit z
  subst g f := P.subst g f
  reindex_refl a := P.reindex_refl a
  reindex_trans e h _ _ a := P.reindex_trans e h a
  reindex_subst e h _ _ _ g f := P.reindex_subst e h g f
  unit_subst a := P.unit_subst a
  subst_unit a := P.subst_unit a
  subst_assoc a b c := P.subst_assoc a b c

abbrev Family (m : FinStar) := Fin m.size → P.Color
abbrev Obj := Σ m, Family P m
variable {m n p : FinStar}
def part (f : m ⟶ n) (X : Family P m) (Y : Family P n) : SSet.{v} where
  obj d := Over (level P d) f X Y
  map θ := ↾fun a j => (P.Op (fun i : Block.{w} f j => X (idx i)) (Y j)).map θ (a j)
  map_id _ := by ext a j; simp; rfl
  map_comp _ _ := by ext a j; simp; rfl

def hom (X Y : Obj P) : SSet.{v} where
  obj d := Σ f : X.1 ⟶ Y.1, (part P f X.2 Y.2).obj d
  map θ := ↾fun a => ⟨a.1, (part P a.1 X.2 Y.2).map θ a.2⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro a; simp
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro a; simp

@[instance_reducible] def base : SimplicialCategory.{v} FinStar where
  Hom m n := (Functor.const _).obj (ULift.{v} (m ⟶ n))
  id m := { app := fun _ => ↾fun _ => ⟨𝟙 m⟩, naturality := by intros; rfl }
  comp _ _ _ := { app := fun _ => ↾fun a => ⟨a.2.down ≫ a.1.down⟩,
                  naturality := by intros; rfl }
  left_unit _ _ := rfl
  right_unit _ _ := rfl
  assoc _ _ _ _ := rfl

def Realizes (C : SimplicialCategory.{v} (Obj P)) : Prop :=
    C.Hom = hom P ∧
    (∀ (X : Obj P) d, ∃ a : Over (level P d) (𝟙 X.1) X.2 X.2,
      evaluate a = (fun j => P.unit (X.2 j)) ∧
      HEq ((C.id X).app d PUnit.unit) (Sigma.mk (β := fun f =>
        Over (level P d) f X.2 X.2) (𝟙 X.1) a)) ∧
    (∀ (X Y Z : Obj P) d, HEq ((C.comp X Y Z).app d)
      (TypeCat.ofHom (fun a : (hom P Y Z).obj d × (hom P X Y).obj d =>
        (⟨a.2.1 ≫ a.1.1, compose (P := level P d) (X := X.2) (Y := Y.2)
          (Z := Z.2) (f := a.2.1) (g := a.1.1) a.2.2 a.1.2⟩ : (hom P X Z).obj d)))) ∧
    (letI := C
     letI := base.{v}
     ∃ F : SimplicialFunctor (Obj P) FinStar, F.obj = Sigma.fst ∧
       ∀ X Y d, HEq ((F.map X Y).app d)
         (TypeCat.ofHom (fun a : (hom P X Y).obj d => ULift.up.{v} a.1)))

def Construction : Prop := ∀ P : SimplicialOperad.{u,v,w}, ∃ C, Realizes P C

def Functorial : Prop :=
  ∀ (P : SimplicialOperad.{u,v,w}) (Q : SimplicialOperad.{s,v,w}) (F : P.Hom Q),
  ∃ (C : SimplicialCategory.{v} (Obj P)) (D : SimplicialCategory.{v} (Obj Q)),
    Realizes P C ∧ Realizes Q D ∧
    (letI := C
     letI := D
     ∃ G : SimplicialFunctor (Obj P) (Obj Q),
      G.obj = (fun X => ⟨X.1, F.color ∘ X.2⟩) ∧
      ∀ X Y d, HEq ((G.map X Y).app d)
        (TypeCat.ofHom (fun a : (hom P X Y).obj d =>
          (⟨a.1, fun j => F.map (n := d) (x := fun i : Block.{w} a.1 j => X.2 (idx i))
            (z := Y.2 j) (a.2 j)⟩ :
            (hom Q ⟨X.1,F.color ∘ X.2⟩ ⟨Y.1,F.color ∘ Y.2⟩).obj d))))

abbrev imageTuple {f : m ⟶ n} (hf : IsInert f) (X : Family P m) : Family P n :=
  fun j => X (idx (oneBlock.{w} hf j .unit))

def Inert : Prop :=
  ∀ (P : SimplicialOperad.{u,v,w}) {m n : FinStar} {f : m ⟶ n}
    (hf : IsInert f) (X : Family P m),
    let Y := imageTuple P hf X
    ∃ a : 𝟙_ SSet.{v} ⟶ part P f X Y,
      (∀ d j, P.reindex (n := d) (oneBlock hf j) (x := fun i => X (idx i)) (z := Y j)
        (a.app d PUnit.unit j) = P.unit (Y j)) ∧
      ∀ {p : FinStar} (g : n ⟶ p) (Z : Family P p),
        ∃ E : part P g Y Z ≅ part P (f ≫ g) X Z,
        ∀ d b, E.hom.app d b = compose (P := level P d) (f := f) (g := g)
          (X := X) (Y := Y) (Z := Z) (a.app d PUnit.unit) b

def unaryProduct (X Y : Family P m) : SSet.{v} where
  obj d := ∀ j, Unary (level P d) (X j) (Y j)
  map θ := ↾fun a j => (P.Op (fun _ : PUnit.{w+1} => X j) (Y j)).map θ (a j)
  map_id _ := by ext a j; simp; rfl
  map_comp _ _ := by ext a j; simp; rfl

def Fibers : Prop :=
  ∀ (P : SimplicialOperad.{u,v,w}) (m : FinStar),
    (∀ X Y : Family P m, ∃ E : part P (𝟙 m) X Y ≅ unaryProduct P X Y,
      ∀ d a, E.hom.app d a = evaluate (P := level P d) (X := X) (A := Y) a) ∧
    ∀ d (X Y Z : Tuple (level P d) m) (a : Over (level P d) (𝟙 m) X Y)
      (b : Over (level P d) (𝟙 m) Y Z),
      evaluate (compose a b) = fun j => unaryComp (evaluate a j) (evaluate b j)

def Kan : Prop :=
  ∀ P : SimplicialOperad.{u,v,w},
    (∀ {I : Type w} [Finite I] (x : I → P.Color) (z), IsKanComplex (P.Op x z)) →
    ∀ X Y, IsKanComplex (hom P X Y)

/-- In each degree the entire operad, including units and substitution,
is the original one, and restriction on total arrows is trivial. -/
def Discrete : Prop :=
  ∀ P : ColoredOperad.{u,v,w}, (∀ d, level (discreteSimp P) d = P) ∧
    ∀ X Y : Objects P, hom (discreteSimp P) X Y =
      (Functor.const _).obj (Σ f : X.1 ⟶ Y.1, Over P f X.2 Y.2)

end Specs.JointFoundations.FND08.SOp
