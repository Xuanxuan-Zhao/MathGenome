import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Monoidal
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Perm.Basic

/-! A presentation of a finite tensor is a binary tree using each input once.
All trees in a diagram use labels in the same ambient type (e.g. the total
disjoint union). Bijections act by replacing leaves, and nested blocks by
grafting. Paths include structural comparisons inside arbitrary contexts.
Thinness after evaluation states all the structural diagrams at once. -/

open CategoryTheory MonoidalCategory
noncomputable section
namespace Specs.JointFoundations.FND08.FiniteTensor
universe w w' v u

inductive Tree (I : Type w)
  | nil
  | leaf (i : I)
  | pair (l r : Tree I)

variable {I : Type w} {J : Type w'}
open Tree

def Tree.inputs : Tree I → List I
  | nil => []
  | leaf i => [i]
  | pair l r => l.inputs ++ r.inputs

def Tree.Full (t : Tree I) := t.inputs.Nodup ∧ ∀ i, i ∈ t.inputs

def Tree.bind (b : I → Tree J) : Tree I → Tree J
  | nil => nil
  | leaf i => b i
  | pair l r => pair (l.bind b) (r.bind b)

inductive Path : Tree I → Tree I → Type w
  | refl (t) : Path t t
  | rev {s t} : Path s t → Path t s
  | seq {s t r} : Path s t → Path t r → Path s r
  | both {a b c d} : Path a b → Path c d → Path (pair a c) (pair b d)
  | unit (t) : Path (pair nil t) t
  | assoc (a b c) : Path (pair (pair a b) c) (pair a (pair b c))
  | swap (a b) : Path (pair a b) (pair b a)

def Path.bind (b : I → Tree J) {s t : Tree I} : Path s t → Path (s.bind b) (t.bind b)
  | .refl _ => .refl _
  | .rev p => .rev (p.bind b)
  | .seq p q => .seq (p.bind b) (q.bind b)
  | .both p q => .both (p.bind b) (q.bind b)
  | .unit _ => .unit _
  | .assoc _ _ _ => .assoc _ _ _
  | .swap _ _ => .swap _ _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

def Tree.obj (X : I → C) : Tree I → C
  | nil => 𝟙_ C
  | leaf i => X i
  | pair l r => l.obj X ⊗ r.obj X

def Tree.map {X Y : I → C} (f : ∀ i, X i ⟶ Y i) : (t : Tree I) → t.obj X ⟶ t.obj Y
  | nil => 𝟙 _
  | leaf i => f i
  | pair l r => l.map f ⊗ₘ r.map f

def Path.iso (X : I → C) {s t : Tree I} : Path s t → (s.obj X ≅ t.obj X)
  | .refl _ => Iso.refl _
  | .rev p => (p.iso X).symm
  | .seq p q => p.iso X ≪≫ q.iso X
  | .both p q => (p.iso X) ⊗ᵢ (q.iso X)
  | .unit _ => λ_ _
  | .assoc _ _ _ => α_ _ _ _
  | .swap _ _ => β_ _ _

def Tree.blocks (b : I → Tree J) (X : J → C) :
    (t : Tree I) → (t.bind b).obj X ≅ t.obj (fun i => (b i).obj X)
  | nil => Iso.refl _
  | leaf _ => Iso.refl _
  | pair l r => l.blocks b X ⊗ᵢ r.blocks b X

def Presentation := ∀ (I : Type w) [Finite I], ∃ t : Tree I, t.Full

def Reachable := ∀ (I : Type w),
  ∀ {s t : Tree I}, s.inputs.Perm t.inputs ↔ Nonempty (Path s t)

def Relabel := ∀ (I : Type w) (J : Type w'),
  ∀ {s : Tree I} (e : I ≃ J), s.Full → (s.bind (leaf ∘ e)).Full

def Partition := ∀ (I : Type w),
  ∀ {s : Tree I} {B : I → Type w'} (b : ∀ i, Tree (B i)),
  s.Full → (∀ i, (b i).Full) →
  (s.bind (fun i => (b i).bind (leaf ∘ Sigma.mk i))).Full

def Functorial := ∀ (I : Type w) (C : Type u) [Category.{v} C] [MonoidalCategory C],
  ∀ (t : Tree I) (X Y Z : I → C) (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i),
  t.map (fun i => 𝟙 (X i)) = 𝟙 _ ∧ t.map (fun i => f i ≫ g i) = t.map f ≫ t.map g

def Natural := ∀ (I : Type w) (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
  ∀ {s t : Tree I} (p : Path s t) (X Y : I → C) (f : ∀ i, X i ⟶ Y i),
  s.map f ≫ (p.iso Y).hom = (p.iso X).hom ≫ t.map f

def Coherent := ∀ (I : Type w) (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
  ∀ {s t : Tree I} (p q : Path s t) (X : I → C), s.inputs.Nodup → p.iso X = q.iso X

def Substitution := ∀ (I : Type w) (J : Type w') (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
  ∀ {s t : Tree I} (p : Path s t) (b : I → Tree J) (X : J → C),
  (p.bind b).iso X ≪≫ t.blocks b X =
    s.blocks b X ≪≫ p.iso (fun i => (b i).obj X)

def BlockMaps := ∀ (I : Type w) (J : Type w') (C : Type u)
    [Category.{v} C] [MonoidalCategory C],
  ∀ (s : Tree I) (b : I → Tree J) (X Y : J → C) (f : ∀ j, X j ⟶ Y j),
  (s.bind b).map f ≫ (s.blocks b Y).hom =
    (s.blocks b X).hom ≫ s.map (X := fun i => (b i).obj X) (Y := fun i => (b i).obj Y)
      (fun i => (b i).map f)

universe z
def Nested := ∀ (I : Type w) (J : Type w') (K : Type z) (C : Type u)
    [Category.{v} C] [MonoidalCategory C],
  ∀ (s : Tree I) (b : I → Tree J) (d : J → Tree K) (X : K → C),
  ∃ h : (s.bind b).bind d = s.bind (fun i => (b i).bind d),
  ((s.bind b).blocks d X).hom ≫ (s.blocks b (fun j => (d j).obj X)).hom =
    eqToHom (congrArg (Tree.obj X) h) ≫
    (s.blocks (fun i => (b i).bind d) X).hom ≫
    s.map (X := fun i => ((b i).bind d).obj X) (Y := fun i => (b i).obj (fun j => (d j).obj X))
      (fun i => ((b i).blocks d X).hom)

def Comparison := ∀ (I : Type w) {s t : Tree I}, s.Full → t.Full → Nonempty (Path s t)

def Inner := ∀ (I : Type w) (J : Type w') (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (s : Tree I) (b d : I → Tree J) (p : ∀ i, Path (b i) (d i)),
  ∃ q : Path (s.bind b) (s.bind d), ∀ X : J → C,
  (q.iso X).hom ≫ (s.blocks d X).hom =
    (s.blocks b X).hom ≫ s.map (X := fun i => (b i).obj X) (Y := fun i => (d i).obj X)
      (fun i => ((p i).iso X).hom)

def RightUnit := ∀ (I : Type w) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (t : Tree I) (X : I → C),
  ((Path.swap t nil).seq (.unit t)).iso X = ρ_ (t.obj X)

end Specs.JointFoundations.FND08.FiniteTensor
