import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_02

open CategoryTheory MonoidalCategory
noncomputable section
namespace Specs.JointFoundations.FND08.TensorOperators
open FiniteTensor FiniteTensor.Tree Operators
universe w u v

structure Choices where
  tree : ∀ (I : Type w) [Finite I], Tree I
  full : ∀ (I : Type w) [Finite I], (tree I).Full
  empty : ∀ (I : Type w) [Finite I] [IsEmpty I], Path (tree I) nil
  one : Path (tree PUnit.{w+1}) (leaf .unit)
  perm : ∀ {I L : Type w} [Finite I] [Finite L] (e : L ≃ I),
    Path ((tree L).bind (leaf ∘ e)) (tree I)
  split : ∀ {J : Type w} [Finite J] (I : J → Type w) [∀ j, Finite (I j)],
    Path (tree (Sigma I)) ((tree J).bind (fun j => (tree (I j)).bind (leaf ∘ Sigma.mk j)))

variable (c : Choices.{w}) (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

def treeIso {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {I : Type w} {X Y : I → D} (f : ∀ i, X i ≅ Y i) : (t : Tree I) → t.obj X ≅ t.obj Y
  | nil => Iso.refl _
  | leaf i => f i
  | pair l r => treeIso f l ⊗ᵢ treeIso f r

def tensors : D04.Tensors.{w,u,v} C where
  obj {I} _ X := (c.tree I).obj X
  map {I} _ _ _ f := (c.tree I).map f
  empty {I} _ _ X := (c.empty I).iso X
  one Z := c.one.iso (fun _ => Z)
  perm {I L} _ _ e X := ((c.tree L).blocks (leaf ∘ e) X).symm ≪≫ (c.perm e).iso X
  split {J} _ {I} _ X :=
    let A := fun p : Sigma I => X p.1 p.2
    let b := fun j => (c.tree (I j)).bind (leaf ∘ Sigma.mk j)
    (c.split I).iso A ≪≫ (c.tree J).blocks b A ≪≫
      treeIso (X := fun j => (b j).obj A)
        (Y := fun j => (c.tree (I j)).obj (X j))
        (fun j => ((c.tree (I j)).blocks (leaf ∘ Sigma.mk j) A)) (c.tree J)

variable {C}
def Universal (T : D04.Tensors.{w,u,v} C) (h : D04.Laws T (id : C → C)) : Prop :=
  let P := D04.endo T id h
  ∀ {m n : FinStar} (f : m ⟶ n) (X : Tuple P m),
    let Y : Tuple P n := fun j => T.obj (fun i : Block.{w} f j => X (idx i))
    let a : Over P f X Y := fun j => 𝟙 (show C from Y j)
    ∀ {p : FinStar} (g : n ⟶ p) (Z : Tuple P p),
      Function.Bijective (fun b : Over P g Y Z => Operators.compose a b)

def Construction : Prop :=
  ∃ d : Choices.{w}, ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D],
    D04.Coherent (tensors d D) ∧ ∃ h : D04.Laws (tensors d D) (id : D → D),
      Universal (tensors d D) h

end Specs.JointFoundations.FND08.TensorOperators
