import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Operads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiniteTensor

open CategoryTheory MonoidalCategory
noncomputable section
namespace Specs.JointFoundations.FND08.D04
open _root_.JointFoundations.FND08
universe w u v s t

/-- The finite tensor functors and structural isomorphisms. Comparisons
point from the relabeled tensor to the original and from flat to blocked. -/
structure Tensors (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  obj : ∀ {I : Type w} [Finite I], (I → C) → C
  map : ∀ {I : Type w} [Finite I] {X Y : I → C}, (∀ i, X i ⟶ Y i) → (obj X ⟶ obj Y)
  empty : ∀ {I : Type w} [Finite I] [IsEmpty I] (X : I → C), obj X ≅ 𝟙_ C
  one : ∀ Z, obj (fun _ : PUnit.{w+1} => Z) ≅ Z
  perm : ∀ {I L : Type w} [Finite I] [Finite L] (e : L ≃ I) (X : I → C),
    obj (X ∘ e) ≅ obj X
  split : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    (X : ∀ j, I j → C), obj (fun p : Sigma I => X p.1 p.2) ≅ obj (fun j => obj (X j))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : Tensors.{w,u,v} C)

/-- Only functoriality, naturality and structural comparison diagrams
are needed. In particular these conditions never involve an operad. -/
structure Coherent : Prop where
  comp : ∀ {I : Type w} [Finite I] {X Y Z : I → C} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i),
    T.map f ≫ T.map g = T.map (fun i => f i ≫ g i)
  refl : ∀ {I : Type w} [Finite I] (X : I → C), (T.perm (.refl I) X).hom = 𝟙 _
  trans : ∀ {I L M : Type w} [Finite I] [Finite L] [Finite M]
    (e : L ≃ I) (d : M ≃ L) (X : I → C),
    (T.perm d (X ∘ e)).hom ≫ (T.perm e X).hom = (T.perm (d.trans e) X).hom
  natural : ∀ {I L : Type w} [Finite I] [Finite L] (e : L ≃ I) {X Y : I → C}
    (f : ∀ i, X i ⟶ Y i),
    (T.perm e X).hom ≫ T.map f = T.map (X := X ∘ e) (Y := Y ∘ e) (fun i => f (e i)) ≫ (T.perm e Y).hom
  unary : ∀ {X Y : C} (f : X ⟶ Y),
    T.map (I := PUnit.{w+1}) (X := fun _ => X) (Y := fun _ => Y) (fun _ => f) ≫
      (T.one Y).hom = (T.one X).hom ≫ f
  left : ∀ {I : Type w} [Finite I] (X : I → C),
    (T.split (J := PUnit.{w+1}) (I := fun _ => I) (fun _ => X)).hom ≫ (T.one (T.obj X)).hom =
    (T.perm ((Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)) X).hom
  right : ∀ {J : Type w} [Finite J] (Y : J → C),
    (T.split (I := fun _ => PUnit.{w+1}) (fun j _ => Y j)).hom ≫
      T.map (X := fun j => T.obj (fun _ : PUnit.{w+1} => Y j)) (Y := Y) (fun j => (T.one (Y j)).hom) =
    (T.perm (Equiv.sigmaPUnit J) Y).hom
  equivariant : ∀ {J L : Type w} [Finite J] [Finite L]
    {I : J → Type w} {B : L → Type w} [∀ j, Finite (I j)] [∀ j, Finite (B j)]
    (e : L ≃ J) (d : ∀ l, B l ≃ I (e l)) (X : ∀ j, I j → C),
    (T.perm (Equiv.sigmaCongr e d) (fun p => X p.1 p.2)).hom ≫ (T.split X).hom =
    (T.split (I := B) (fun l => X (e l) ∘ d l)).hom ≫
      T.map (X := fun l => T.obj (X (e l) ∘ d l)) (Y := fun l => T.obj (X (e l)))
        (fun l => (T.perm (d l) (X (e l))).hom) ≫ (T.perm e (fun j => T.obj (X j))).hom
  blocks : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {X Y : ∀ j, I j → C} (f : ∀ j i, X j i ⟶ Y j i),
    T.map (X := fun p : Sigma I => X p.1 p.2) (Y := fun p => Y p.1 p.2) (fun p => f p.1 p.2) ≫
      (T.split Y).hom = (T.split X).hom ≫
        T.map (X := fun j => T.obj (X j)) (Y := fun j => T.obj (Y j)) (fun j => T.map (f j))
  nested : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {K : ∀ j, I j → Type w} [∀ j i, Finite (K j i)] (A : ∀ j i, K j i → C),
    (T.split (I := fun p : Sigma I => K p.1 p.2) (fun p => A p.1 p.2)).hom ≫
      (T.split (I := I) (fun j i => T.obj (A j i))).hom =
    (T.perm (Equiv.sigmaAssoc K) (fun p => A p.1 p.2.1 p.2.2)).hom ≫
      (T.split (I := fun j => Sigma (K j)) (fun j p => A j p.1 p.2)).hom ≫
        T.map (X := fun j => T.obj (fun p : Sigma (K j) => A j p.1 p.2))
          (Y := fun j => T.obj (fun i => T.obj (A j i))) (fun j => (T.split (A j)).hom)

variable {S : Type s} (A : S → C)

def EndOp {I : Type w} [Finite I] (x : I → S) (z : S) := T.obj (A ∘ x) ⟶ A z

def rename {I L : Type w} [Finite I] [Finite L] (e : L ≃ I)
    {x : I → S} {z} (g : EndOp T A x z) : EndOp T A (x ∘ e) z :=
  (T.perm e (A ∘ x)).hom ≫ g

def identityOp (z : S) : EndOp T A (fun _ : PUnit.{w+1} => z) z := (T.one (A z)).hom

def compose {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → S} {z} {x : ∀ j, I j → S} (g : EndOp T A y z) (f : ∀ j, EndOp T A (x j) (y j)) :
    EndOp T A (fun p : Sigma I => x p.1 p.2) z :=
  (T.split (I := I) (fun j => A ∘ x j)).hom ≫
    T.map (X := fun j => T.obj (A ∘ x j)) (Y := A ∘ y) f ≫ g
structure Laws : Prop where
  reindex_refl : ∀ {I : Type w} [Finite I] {x : I → S} {z} (f : (EndOp T A) x z),
    (rename T A) (Equiv.refl I) f = f
  reindex_trans : ∀ {I I' I'' : Type w} [Finite I] [Finite I'] [Finite I'']
    (e : I' ≃ I) (d : I'' ≃ I') {x : I → S} {z} (f : (EndOp T A) x z),
    (rename T A) d ((rename T A) e f) = (rename T A) (d.trans e) f
  /-- Relabel blocks and the inputs in each block simultaneously. -/
  reindex_subst : ∀ {J J' : Type w} [Finite J] [Finite J']
    {I : J → Type w} {I' : J' → Type w} [∀ j, Finite (I j)] [∀ j, Finite (I' j)]
    (e : J' ≃ J) (d : ∀ j, I' j ≃ I (e j))
    {y : J → S} {z} {x : ∀ j, I j → S}
    (g : (EndOp T A) y z) (f : ∀ j, (EndOp T A) (x j) (y j)),
    (rename T A) (Equiv.sigmaCongr e d) ((compose T A) g f) =
      compose T A (I := I') (x := fun j => x (e j) ∘ d j)
        ((rename T A) e g) (fun j => (rename T A) (d j) (f (e j)))
  unit_subst : ∀ {I : Type w} [Finite I] {x : I → S} {z} (f : (EndOp T A) x z),
    compose T A (I := fun _ => I) (x := fun _ => x) ((identityOp T A) z) (fun _ => f) =
      (rename T A) ((Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)) f
  subst_unit : ∀ {J : Type w} [Finite J] {y : J → S} {z} (g : (EndOp T A) y z),
    compose T A (I := fun _ => PUnit.{w+1}) (x := fun j _ => y j) g (fun j => (identityOp T A) (y j)) =
      (rename T A) (Equiv.sigmaPUnit J) g
  subst_assoc : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {K : ∀ j, I j → Type w} [∀ j i, Finite (K j i)]
    {z} {y : J → S} {x : ∀ j, I j → S} {a : ∀ j i, K j i → S}
    (g : (EndOp T A) y z) (f : ∀ j, (EndOp T A) (x j) (y j)) (h : ∀ j i, (EndOp T A) (a j i) (x j i)),
    compose T A (I := fun p : Sigma I => K p.1 p.2) (x := fun p => a p.1 p.2)
      ((compose T A) g f) (fun p => h p.1 p.2) =
    (rename T A) (Equiv.sigmaAssoc K)
      (compose T A (I := fun j => Sigma (K j)) (x := fun j p => a j p.1 p.2)
        g (fun j => (compose T A) (f j) (h j)))


def endo (h : Laws T A) : ColoredOperad.{s,v,w} where
  Color := S
  Op := EndOp T A
  reindex := rename T A
  unit := identityOp T A
  subst := compose T A
  reindex_refl := h.reindex_refl
  reindex_trans := h.reindex_trans
  reindex_subst := h.reindex_subst
  unit_subst := h.unit_subst
  subst_unit := h.subst_unit
  subst_assoc := h.subst_assoc

variable (P : ColoredOperad.{s,t,w})
structure Action (B : P.Color → C) where
  map : ∀ {I : Type w} [Finite I] {x : I → P.Color} {z},
    P.Op x z → (EndOp T id) (B ∘ x) (B z)
  map_reindex : ∀ {I I' : Type w} [Finite I] [Finite I'] (e : I' ≃ I)
    {x : I → P.Color} {z} (f : P.Op x z),
    map (P.reindex e f) = (rename T id) e (map f)
  map_unit : ∀ z, map (P.unit z) = (identityOp T id) (B z)
  map_subst : ∀ {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {y : J → P.Color} {z} {x : ∀ j, I j → P.Color}
    (g : P.Op y z) (f : ∀ j, P.Op (x j) (y j)),
    map (P.subst g f) =
      compose T id (I := I) (x := fun j => B ∘ x j) (map g) (fun j => map (f j))


def Algebra (B : P.Color → C) (h : Laws T (id : C → C)) :=
  { F : P.Hom (endo T id h) // F.color = B }

def Correspondence := ∀ (B : P.Color → C) (h : Laws T (id : C → C)),
  ∃ E : Algebra T P B h ≃ Action T P B,
    ∀ a : Action T P B, ∀ {I : Type w} [Finite I] {x : I → P.Color} {z} (f : P.Op x z),
      HEq ((E.symm a).val.map f) (a.map f)

/-- A decorated rooted tree presented by iterated grafts. The outer tree
can itself be composite. A bare wire is represented by a unit corolla. -/
inductive Expr : {I : Type w} → [Finite I] → (I → P.Color) → P.Color → Type (max (w+1) s t)
  | atom {I : Type w} [Finite I] {x : I → P.Color} {z} (f : P.Op x z) : Expr x z
  | relabel {I L : Type w} [Finite I] [Finite L] (e : L ≃ I) {x : I → P.Color} {z}
      (g : Expr x z) : Expr (x ∘ e) z
  | graft {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
      {y : J → P.Color} {z} {x : ∀ j, I j → P.Color}
      (g : Expr y z) (f : ∀ j, Expr (x j) (y j)) : Expr (fun p : Sigma I => x p.1 p.2) z

variable {P}
open Expr

def eval {I : Type w} [Finite I] {x : I → P.Color} {z} (a : Expr P x z) : P.Op x z :=
  Expr.rec (motive := fun {_} _ {x} z _ => P.Op x z)
    (fun f => f) (fun {_ _} _ _ e {_ _} _ h => P.reindex e h) (fun _ _ g f => P.subst g f) a

/-- Contractions and changes of presentation in arbitrary contexts.
To expose a single edge, put units at the other inputs, with their
original subtrees grafted underneath. The nested move then exposes
the selected corolla and the units for contraction. -/
inductive Move : {I : Type w} → [Finite I] → {x : I → P.Color} → {z : P.Color} →
    Expr P x z → Expr P x z → Prop
  | refl {I : Type w} [Finite I] {x : I → P.Color} {z} (a : Expr P x z) : Move a a
  | symm {I : Type w} [Finite I] {x : I → P.Color} {z} {a b : Expr P x z} :
      Move a b → Move b a
  | trans {I : Type w} [Finite I] {x : I → P.Color} {z} {a b c : Expr P x z} :
      Move a b → Move b c → Move a c
  | under {I L : Type w} [Finite I] [Finite L] (e : L ≃ I) {x : I → P.Color} {z}
      {a b : Expr P x z} : Move a b → Move (relabel e a) (relabel e b)
  | parallel {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
      {y : J → P.Color} {z} {x : ∀ j, I j → P.Color}
      {g g' : Expr P y z} {f f' : ∀ j, Expr P (x j) (y j)} :
      Move g g' → (∀ j, Move (f j) (f' j)) → Move (graft g f) (graft g' f')
  | collapse {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
      {y : J → P.Color} {z} {x : ∀ j, I j → P.Color}
      (g : P.Op y z) (f : ∀ j, P.Op (x j) (y j)) :
      Move (graft (atom g) (fun j => atom (f j))) (atom (P.subst g f))
  | label {I L : Type w} [Finite I] [Finite L] (e : L ≃ I) {x : I → P.Color} {z}
      (g : P.Op x z) : Move (relabel e (atom g)) (atom (P.reindex e g))
  | reindex_refl {I : Type w} [Finite I] {x : I → P.Color} {z} (f : Expr P x z) :
    Move (relabel (Equiv.refl I) f) (f)
  | reindex_trans {I I' I'' : Type w} [Finite I] [Finite I'] [Finite I'']
    (e : I' ≃ I) (d : I'' ≃ I') {x : I → P.Color} {z} (f : Expr P x z) :
    Move (relabel d (relabel e f)) (relabel (d.trans e) f)
  | reindex_subst {J J' : Type w} [Finite J] [Finite J']
    {I : J → Type w} {I' : J' → Type w} [∀ j, Finite (I j)] [∀ j, Finite (I' j)]
    (e : J' ≃ J) (d : ∀ j, I' j ≃ I (e j))
    {y : J → P.Color} {z} {x : ∀ j, I j → P.Color}
    (g : Expr P y z) (f : ∀ j, Expr P (x j) (y j)) :
    Move (relabel (Equiv.sigmaCongr e d) (graft g f)) (graft (I := I') (x := fun j => x (e j) ∘ d j)
        (relabel e g) (fun j => relabel (d j) (f (e j))))
  | unit_subst {I : Type w} [Finite I] {x : I → P.Color} {z} (f : Expr P x z) :
    Move (graft (I := fun _ => I) (x := fun _ => x) (atom (P.unit z)) (fun _ => f)) (relabel ((Equiv.sigmaEquivProd PUnit.{w+1} I).trans (Equiv.punitProd I)) f)
  | subst_unit {J : Type w} [Finite J] {y : J → P.Color} {z} (g : Expr P y z) :
    Move (graft (I := fun _ => PUnit.{w+1}) (x := fun j _ => y j) g (fun j => atom (P.unit (y j)))) (relabel (Equiv.sigmaPUnit J) g)
  | subst_assoc {J : Type w} [Finite J] {I : J → Type w} [∀ j, Finite (I j)]
    {K : ∀ j, I j → Type w} [∀ j i, Finite (K j i)]
    {z} {y : J → P.Color} {x : ∀ j, I j → P.Color} {a : ∀ j i, K j i → P.Color}
    (g : Expr P y z) (f : ∀ j, Expr P (x j) (y j)) (h : ∀ j i, Expr P (a j i) (x j i)) :
    Move (graft (I := fun p : Sigma I => K p.1 p.2) (x := fun p => a p.1 p.2)
      (graft g f) (fun p => h p.1 p.2)) (relabel (Equiv.sigmaAssoc K)
      (graft (I := fun j => Sigma (K j)) (x := fun j p => a j p.1 p.2)
        g (fun j => graft (f j) (h j))))

def OrderIndependent (Q : ColoredOperad.{s,t,w}) := ∀ {I : Type w} [Finite I]
    {x : I → Q.Color} {z} (a : Expr Q x z),
    Move a (atom (eval a)) ∧ (∀ b, Move a b → eval a = eval b) ∧
    (∀ f g, Move a (atom f) → Move a (atom g) → f = g)

def Endomorphism := ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    (U : Tensors.{w,u,v} D), Coherent U → ∀ (R : Type s) (B : R → D), Laws U B

def AlgebraTheorem := ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D]
    (U : Tensors.{w,u,v} D) (Q : ColoredOperad.{s,t,w}), Correspondence U Q

def TreeTheorem := ∀ Q : ColoredOperad.{s,t,w}, OrderIndependent Q

end Specs.JointFoundations.FND08.D04
