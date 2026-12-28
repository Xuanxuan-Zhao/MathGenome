import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.TensorOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_03

open CategoryTheory JointFoundations.FND08
noncomputable section
namespace Specs.JointFoundations.FND08.Ordinary
open Operators
universe u v w s t
variable {P : ColoredOperad.{u,v,w}} {Q : ColoredOperad.{s,t,w}}
  {m n : FinStar} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n}

def Cart (a : Over P f X Y) : Prop :=
  ∀ {p : FinStar} (g : n ⟶ p) (Z : Tuple P p),
    Function.Bijective (fun b : Over P g Y Z => compose a b)

def Invertible {x y : P.Color} (a : Unary P x y) :=
  ∃ b : Unary P y x, unaryComp a b = P.unit x ∧ unaryComp b a = P.unit y

def InertCriterion : Prop :=
  ∀ (R : ColoredOperad.{u,v,w}) {m n : FinStar} {f : m ⟶ n} (h : IsInert f)
    {X : Tuple R m} {Y : Tuple R n} (a : Over R f X Y),
    Cart a ↔ ∀ j, Invertible (P := R) (x := push h X j) (y := Y j) (R.reindex (oneBlock h j) (a j))

def Ids (a : Over P (𝟙 m) X X) := evaluate a = fun i => P.unit (X i)

structure Lift (P : ColoredOperad.{u,v,w}) (Q : ColoredOperad.{s,t,w}) where
  obj : ∀ {m}, Tuple P m → Tuple Q m
  map : ∀ {m n} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n},
    Over P f X Y → Over Q f (obj X) (obj Y)
  ids : ∀ {m} {X : Tuple P m} (a : Over P (𝟙 m) X X), Ids a → Ids (map a)
  comp : ∀ {m n p} {f : m ⟶ n} {g : n ⟶ p} {X : Tuple P m} {Y : Tuple P n}
    {Z : Tuple P p} (a : Over P f X Y) (b : Over P g Y Z),
    map (compose a b) = compose (map a) (map b)
  inert : ∀ {m n} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n} (a : Over P f X Y),
    IsInert f → Cart a → Cart (map a)

variable {I : Type w} [Finite I]
def afterOp {x : I → P.Color} {y z} (a : P.Op x y) (b : Unary P y z) : P.Op x z :=
  P.reindex ((Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)).symm
    (P.subst (I := fun _ => I) (x := fun _ => x) b (fun _ => a))

def beforeOp {x y : I → P.Color} {z} (a : ∀ i, Unary P (x i) (y i)) (b : P.Op y z) :
    P.Op x z :=
  P.reindex (Equiv.sigmaPUnit I).symm
    (P.subst (I := fun _ => PUnit.{w+1}) (x := fun i _ => x i) b a)

def AH (A B : P.Hom Q) :=
  { r : ∀ x, Unary Q (A.color x) (B.color x) //
    ∀ {I : Type w} [Finite I] {x : I → P.Color} {z} (a : P.Op x z),
      afterOp (A.map a) (r z) = beforeOp (x := A.color ∘ x) (y := B.color ∘ x)
        (fun i => r (x i)) (B.map a) }

def NT (F G : Lift P Q) :=
  { r : ∀ {m} (X : Tuple P m), Over Q (𝟙 m) (F.obj X) (G.obj X) //
    ∀ {m n} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n} (a : Over P f X Y),
      compose (F.map a) (r Y) = compose (r X) (G.map a) }

/-- Category with prescribed hom sets. -/
structure Cat (A : Type u) (H : A → A → Type v) where
  id : ∀ X, H X X
  comp : ∀ {X Y Z}, H X Y → H Y Z → H X Z
  left : ∀ {X Y} (a : H X Y), comp (id X) a = a
  right : ∀ {X Y} (a : H X Y), comp a (id Y) = a
  assoc : ∀ {X Y Z W} (a : H X Y) (b : H Y Z) (c : H Z W),
    comp (comp a b) c = comp a (comp b c)

@[instance_reducible] def Cat.toCat {A : Type u} {H : A → A → Type v}
    (c : Cat A H) : Category.{v} A where
  Hom := H
  id := c.id
  comp := c.comp
  id_comp := c.left
  comp_id := c.right
  assoc := c.assoc

def Comparison (P : ColoredOperad.{u,v,w}) (Q : ColoredOperad.{s,t,w}) :=
  ∃ (c : Cat (P.Hom Q) AH) (d : Cat (Lift P Q) NT),
    (∀ A x, (c.id A).val x = Q.unit (A.color x)) ∧
    (∀ {A B C} (a : AH A B) (b : AH B C) x,
      (c.comp a b).val x = unaryComp (a.val x) (b.val x)) ∧
    (∀ F {m} (X : Tuple P m), Ids ((d.id F).val X)) ∧
    (∀ {F G H} (a : NT F G) (b : NT G H) {m} (X : Tuple P m),
      (d.comp a b).val X = compose (a.val X) (b.val X)) ∧
    letI := c.toCat
    letI := d.toCat
    ∃ E : P.Hom Q ⥤ Lift P Q, HasQuasiInverse E ∧
      (∀ A {m} (X : Tuple P m), (E.obj A).obj X = A.color ∘ X) ∧
      (∀ A {m n} {f : m ⟶ n} {X : Tuple P m} {Y : Tuple P n} (a : Over P f X Y) j,
        HEq ((E.obj A).map a j) (A.map (a j))) ∧
      (∀ {A B} (a : AH A B) {m} (X : Tuple P m) j,
        HEq (evaluate ((show NT (E.obj A) (E.obj B) from E.map a).val X) j) (a.val (X j)))

def Theorem : Prop := ∀ (P : ColoredOperad.{u,v,w}) (Q : ColoredOperad.{s,t,w}), Comparison P Q

/-- In an endomorphism operad the unary and multiary formulas are the
ordinary composition and tensor squares. -/
def TensorComparison : Prop :=
  ∀ (P : ColoredOperad.{u,v,w}) (C : Type s) [Category.{t} C]
    [MonoidalCategory C] [SymmetricCategory C] (T : D04.Tensors.{w,s,t} C),
    D04.Coherent T → ∃ h : D04.Laws T (id : C → C),
    let Q := D04.endo T id h
    let U := fun {x y : C} (f : x ⟶ y) =>
      (show Unary Q x y from (T.one x).hom ≫ f)
    Comparison P Q ∧
    (∀ x y : C, Function.Bijective (@U x y)) ∧
    (∀ x : C, U (𝟙 x) = Q.unit x) ∧
    (∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z), U (f ≫ g) = unaryComp (U f) (U g)) ∧
    ∀ (A B : P.Hom Q) (r : ∀ x, (show C from A.color x) ⟶ (show C from B.color x)),
      (∃ a : AH A B, ∀ x, a.val x = U (r x)) ↔
      ∀ {I : Type w} [Finite I] {x : I → P.Color} {z} (a : P.Op x z),
        (show T.obj (A.color ∘ x) ⟶ (show C from A.color z) from A.map a) ≫ r z =
          T.map (X := A.color ∘ x) (Y := B.color ∘ x) (fun i => r (x i)) ≫ B.map a

end Specs.JointFoundations.FND08.Ordinary
