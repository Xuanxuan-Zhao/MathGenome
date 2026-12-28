import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Operads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Pointed
import Mathlib.Data.Fintype.EquivFin

open CategoryTheory
open JointFoundations.FND08
namespace Specs.JointFoundations.FND08.Operators
universe u v w
noncomputable section

def Factorization : Prop :=
  (∀ {m n : FinStar} (f : m ⟶ n), ∃ (r : FinStar) (a : m ⟶ r) (b : r ⟶ n),
    IsInert a ∧ IsActive b ∧ a ≫ b = f) ∧
  (∀ {m n r s : FinStar} (a : m ⟶ r) (b : r ⟶ n) (c : m ⟶ s) (d : s ⟶ n),
    IsInert a → IsActive b → IsInert c → IsActive d → a ≫ b = c ≫ d →
    ∃! e : pointedSet r ≃ pointedSet s, e none = none ∧
      (∀ i, e (a.val i) = c.val i) ∧ (∀ j, d.val (e j) = b.val j))

variable {m n p q : FinStar}
abbrev Block (f : m ⟶ n) (j : Fin n.size) := ULift.{w} (pointedFiber f j)
abbrev idx {f : m ⟶ n} {j} (i : Block.{w} f j) := i.down.val

def splitBlock (f : m ⟶ n) (g : n ⟶ p) (k : Fin p.size) :
    Block.{w} (f ≫ g) k ≃ Σ j : Block.{w} g k, Block.{w} f (idx j) :=
  (Equiv.ulift.trans (compositeFiber f g k)).trans
    (Equiv.sigmaCongr Equiv.ulift.symm (fun _ => Equiv.ulift.symm))

variable (P : ColoredOperad.{u,v,w})
abbrev Tuple (m : FinStar) := Fin m.size → P.Color
abbrev Over (f : m ⟶ n) (X : Tuple P m) (Y : Tuple P n) :=
  ∀ j : Fin n.size, P.Op (fun i : Block.{w} f j => X (idx i)) (Y j)

variable {P} {X : Tuple P m} {Y : Tuple P n} {Z : Tuple P p} {W : Tuple P q}
  {f : m ⟶ n} {g : n ⟶ p} {h : p ⟶ q}

def compose (a : Over P f X Y) (b : Over P g Y Z) : Over P (f ≫ g) X Z :=
  fun k => P.reindex (splitBlock f g k)
    (P.subst (I := fun j : Block.{w} g k => Block.{w} f (idx j))
      (x := fun _ i => X (idx i)) (b k) (fun j => a (idx j)))

def oneBlock (hf : IsInert f) (j : Fin n.size) :
    PUnit.{w+1} ≃ Block.{w} f j := by
  have ex : Nonempty (Block.{w} f j) := by
    obtain ⟨i, hi, _⟩ := hf j
    cases i with
    | none => rw [f.property] at hi; contradiction
    | some i => exact ⟨⟨⟨i, hi⟩⟩⟩
  refine ⟨fun _ => Classical.choice ex, fun _ => .unit, fun _ => rfl, fun i => ?_⟩
  apply ULift.ext
  apply Subtype.ext
  exact Option.some.inj ((hf j).unique (Classical.choice ex).down.property i.down.property)

def idBlock (j : Fin m.size) : PUnit.{w+1} ≃ Block.{w} (𝟙 m) j where
  toFun _ := ⟨⟨j,rfl⟩⟩
  invFun _ := .unit
  left_inv _ := rfl
  right_inv i := ULift.ext (Subtype.ext (Option.some.inj i.down.property).symm)

def push (hf : IsInert f) (X : Tuple P m) : Tuple P n :=
  fun j => X (idx (oneBlock.{w} hf j .unit))

abbrev Unary (P : ColoredOperad.{u,v,w}) (x y : P.Color) :=
  P.Op (fun _ : PUnit.{w+1} => x) y

def unaryComp {x y z : P.Color} (a : Unary P x y) (b : Unary P y z) : Unary P x z :=
  P.reindex (Equiv.sigmaPUnit PUnit.{w+1}).symm
    (P.subst (I := fun _ => PUnit.{w+1}) (x := fun _ _ => x) b (fun _ => a))

def evaluate {A : Tuple P m} (a : Over P (𝟙 m) X A) :
    ∀ j, Unary P (X j) (A j) :=
  fun j => P.reindex (idBlock j) (a j)

abbrev Objects (P : ColoredOperad.{u,v,w}) := Σ m, Tuple P m

def total (P : ColoredOperad.{u,v,w})
    (identity : ∀ {m : FinStar} (X : Tuple P m), Over P (𝟙 m) X X) :
    CategoryStruct.{v} (Objects P) where
  Hom X Y := Σ f : X.1 ⟶ Y.1, Over P f X.2 Y.2
  id X := ⟨𝟙 _, identity X.2⟩
  comp a b := ⟨a.1 ≫ b.1, compose a.2 b.2⟩

/-- The first projections to FinStar preserve both operations definitionally. -/
def OperatorLaws : Prop :=
  ∀ (P : ColoredOperad.{u,v,w}),
  ∃ identity : ∀ {m : FinStar} (X : Tuple P m), Over P (𝟙 m) X X,
    (∃ C : Category.{v} (Objects P), C.toCategoryStruct = total P identity) ∧
    (∀ {m : FinStar} (X : Tuple P m), evaluate (identity X) = fun j => P.unit (X j)) ∧
    (∀ {m n : FinStar} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n} (a : Over P f X Y),
      compose (identity X) a = a ∧ compose a (identity Y) = a) ∧
    (∀ {m n p q : FinStar} {f : m ⟶ n} {g : n ⟶ p} {h : p ⟶ q}
      {X : Tuple P m} {Y : Tuple P n} {Z : Tuple P p} {W : Tuple P q}
      (a : Over P f X Y) (b : Over P g Y Z) (c : Over P h Z W),
      compose (compose a b) c = compose a (compose b c)) ∧
    (∀ {m n : FinStar} {f : m ⟶ n} (hf : IsInert f) (X : Tuple P m),
      ∃ a : Over P f X (push hf X),
        (∀ j, P.reindex (oneBlock hf j) (a j) = P.unit (push hf X j)) ∧
        ∀ {p : FinStar} (g : n ⟶ p) (Z : Tuple P p),
          Function.Bijective (fun b : Over P g (push hf X) Z => compose a b)) ∧
    (∀ {m : FinStar} (X Y : Tuple P m),
      Function.Bijective (evaluate (X := X) (A := Y))) ∧
    (∀ {m : FinStar} {X Y Z : Tuple P m} (a : Over P (𝟙 m) X Y) (b : Over P (𝟙 m) Y Z),
      evaluate (compose a b) = fun j => unaryComp (evaluate a j) (evaluate b j)) ∧
    Nonempty (Unique (Tuple P ⟨0⟩)) ∧
    ∀ X Y : Tuple P ⟨0⟩, Nonempty (Unique (Over P (𝟙 _) X Y))

end
end Specs.JointFoundations.FND08.Operators
