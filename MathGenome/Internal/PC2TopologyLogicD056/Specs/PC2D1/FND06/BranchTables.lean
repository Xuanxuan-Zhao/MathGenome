import Mathlib.SetTheory.ZFC.VonNeumann
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PadCompression
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b1

open JointFoundations.FND02
namespace PC2D1.FND06.BranchTables
open Iteration PadCompression
universe u
variable {t : OmegaTree.{u}}

abbrev Row (p : Branch t) := ∀ i, (p.stage i).X
abbrev Collapse (t : OmegaTree.{u}) := ∀ n, (t.M n).X → ZFSet.{u}

def Bad (t : OmegaTree.{u}) :=
  ∀ (p : Branch t) (h : Laws p), ¬ WellFounded (diagram p h).edge

def Decreasing (p : Branch t) (x : Row p) :=
  (∀ i, Core.isOrdSet (p.stage i).r (x i)) ∧
  ∀ i j (h : i < j), (p.stage j).r (x j) (p.move h.le (x i))

def Fits (c : Collapse t) (p : Branch t) (x : Row p) (θ : Ordinal.{u}) :=
  ∀ i, (c (p.b i) (x i)).rank < θ

/-- The graph on any bounded segment of a finite iterate. -/
def Segment (c : Collapse t) (p : Branch t) {i j : ℕ} (h : i ≤ j)
    (β : Ordinal.{u}) (G : ZFSet.{u}) :=
  ∀ z, z ∈ G ↔ ∃ x : (p.stage i).X, (c (p.b i) x).rank < β ∧
    z = ZFSet.pair (c (p.b i) x) (c (p.b j) (p.move h x))

def Tables (t : OmegaTree.{u}) :=
  ∃ (c : Collapse t) (θ : Ordinal.{u}) (a : ∀ p : Branch t, Row p),
    (∀ n, Mostowski.Images (t.M n).r (c n) ∧ Function.Injective (c n)) ∧
    (∀ p, Decreasing p (a p) ∧ Fits c p (a p) θ ∧
      ∃ β, Fits c p (a p) β ∧ ∀ y, Decreasing p y → ∀ γ, Fits c p y γ → β ≤ γ) ∧
    ∃ G : ∀ (_p : Branch t) (i j : ℕ), i ≤ j → Ordinal.{u} → ZFSet.{u},
      ∀ p i j h β, Segment c p h β (G p i j h β)

def expected : Prop := ∀ t : OmegaTree.{u}, t.Nice → t.Marked →
  SetTheory.models (t.M 0).r Core.ZFC → WellFounded (t.M 0).r →
  D01_09b1.SmallSets (t.M 0) → Bad t → Tables t

noncomputable def index (i j : ℕ) : ZFSet.{u} :=
  ZFSet.pair (i : Ordinal.{u}).toZFSet (j : Ordinal.{u}).toZFSet

/-- A single set of indexed graph entries for a given bound. -/
def Packed (c : Collapse t) (p : Branch t) (β : Ordinal.{u}) (G : ZFSet.{u}) :=
  ∀ i j (h : i ≤ j) x y, ZFSet.pair (index i j) (ZFSet.pair x y) ∈ G ↔
    ∃ a : (p.stage i).X, (c (p.b i) a).rank < β ∧
      x = c (p.b i) a ∧ y = c (p.b j) (p.move h a)

/-- The test reads only the bounded graph and the candidate sequence. -/
def Reads (G : ZFSet.{u}) (x : ℕ → ZFSet.{u}) :=
  (∀ i, (x i).IsOrdinal) ∧
  (∀ i, ZFSet.pair (index i i) (ZFSet.pair (x i) (x i)) ∈ G) ∧
  ∀ i j, i < j → ∃ y, ZFSet.pair (index i j) (ZFSet.pair (x i) y) ∈ G ∧ x j ∈ y

def testExpected : Prop := ∀ {t : OmegaTree.{u}} (c : Collapse t),
  (∀ n, Core.modelsZF (t.M n).r) →
  (∀ n, Mostowski.Images (t.M n).r (c n) ∧ Function.Injective (c n)) →
  ∀ p β, ∃ G, Packed c p β G ∧ ∀ x, Reads G x ↔
    ∃ a, Decreasing p a ∧ Fits c p a β ∧ ∀ i, x i = c (p.b i) (a i)

end PC2D1.FND06.BranchTables

namespace PC2D1.FND06.BranchTables.Ambient
open Iteration PadCompression PreExtender ExtenderTruth
universe u
noncomputable section
variable {t : OmegaTree.{u+1}}

abbrev Charts (t : OmegaTree.{u+1}) := ∀ n, (t.M n).X → ZFSet.{u}
def Realizes {S : Stage.{u+1}} (c : S.X → ZFSet.{u}) :=
  Mostowski.Images S.r c ∧ Function.Injective c

def seqCode (x : ℕ → ZFSet.{u}) :=
  ZFSet.range (fun i : ℕ => ZFSet.pair (i : Ordinal.{u}).toZFSet (x i))
def real (p : Branch t) : ZFSet.{u} := seqCode fun i => (p.b i : Ordinal.{u}).toZFSet

def Bounded (c : Charts t) (p : Branch t) (β : Ordinal.{u}) (G : ZFSet.{u}) :=
  ∀ i j (h : i ≤ j) x y, ZFSet.pair (index i j) (ZFSet.pair x y) ∈ G ↔
    ∃ a : (p.stage i).X, (c (p.b i) a).rank < β ∧
      x = c (p.b i) a ∧ y = c (p.b j) (p.move h a)

variable {S P T : Stage.{u+1}} (A : Active S P T)
    (s : S.X → ZFSet.{u}) (q : P.X → ZFSet.{u}) (r : T.X → ZFSet.{u})

/-- Binary action of the extender, with the input relation on the actual
ground coordinates and the two output seeds. -/
def BinaryCode (E : ZFSet.{u}) :=
  ∀ (R : A.B.K → A.B.K → Prop) (X : ZFSet.{u}),
    (∀ z, z ∈ X ↔ ∃ i j, R i j ∧ z = ZFSet.pair (q (ground i)) (q (ground j))) →
    ∀ a b : A.B.Lg, ZFSet.pair X (ZFSet.pair (s a.val) (s b.val)) ∈ E ↔
      Test A.F (fun v : Fin 2 → A.B.K => R (v 0) (v 1)) ![a,b]

abbrev Raw (β : Ordinal.{u}) :=
  {x : Rep A.B // ∀ i, (q (value x.1 i)).rank < β}

def tag {β} (x : Raw A q β) := ZFSet.pair (q x.val.1.val) (s x.val.2.val)

def Earlier (E f a g b : ZFSet.{u}) :=
  ∃ X, ZFSet.pair X (ZFSet.pair a b) ∈ E ∧
    ∀ z, z ∈ X ↔ ∃ i j x y, ZFSet.pair i x ∈ f ∧ ZFSet.pair j y ∈ g ∧ x ∈ y ∧
      z = ZFSet.pair i j

/-- Set recursion using just the bounded names and binary action. -/
def Computes (E D G : ZFSet.{u}) :=
  (∀ d ∈ D, ∃! y, ZFSet.pair d y ∈ G) ∧
  ∀ f a y, ZFSet.pair f a ∈ D → ZFSet.pair (ZFSet.pair f a) y ∈ G →
    ∀ z, z ∈ y ↔ ∃ g b, ZFSet.pair g b ∈ D ∧ Earlier E g b f a ∧
      ZFSet.pair (ZFSet.pair g b) z ∈ G

def Calculation (E : ZFSet.{u}) :=
  BinaryCode A s q E ∧ ∀ β : Ordinal.{u}, ∃ D : ZFSet.{u},
    (∀ d, d ∈ D ↔ ∃ x : Raw A q β, tag A s q x = d) ∧
    (∃ G, Computes E D G) ∧
    ∀ G, Computes E D G →
      (∀ x : Raw A q β, ZFSet.pair (tag A s q x) (r (A.repr (name A.F A.rank x.val))) ∈ G) ∧
      ∀ x, (q x).rank < β →
        ZFSet.pair (ZFSet.pair (q (A.const x).val) (s A.B.κ)) (r (A.map x)) ∈ G

def Uniform (c : Charts t) :=
  (∀ n, Realizes (S := t.M n) (c n)) ∧
  (∀ n β, ∃ D : ZFSet.{u}, ∀ z, z ∈ D ↔ ∃ x, (c n x).rank < β ∧ c n x = z) ∧
  (∃ L : ZFSet.{u}, ∀ n A, t.At n A → ∃ E, Calculation A (c n) (c (t.parent n)) (c (n+1)) E ∧
    ∀ F, ZFSet.pair (n : Ordinal.{u}).toZFSet F ∈ L ↔ F = E) ∧
  ∀ p β, ∃ G, Bounded c p β G ∧ ∀ x, Reads G x ↔
    ∃ a, Decreasing p a ∧ (∀ i, (c (p.b i) (a i)).rank < β) ∧ ∀ i, x i = c (p.b i) (a i)

def Chosen (c : Charts t) :=
  ∃ (θ : Ordinal.{u}) (root : (t.M 0).X) (B F : ZFSet.{u})
    (a : ∀ p : Branch t, Row p) (β : Branch t → Ordinal.{u}),
    c 0 root = θ.toZFSet ∧ Core.isOrdSet (t.M 0).r root ∧
    Function.Injective (real (t := t)) ∧
    (∀ z, z ∈ B ↔ ∃ p : Branch t, real p = z) ∧
    (∀ z, z ∈ F ↔ ∃ p, z = ZFSet.pair (real p) (ZFSet.pair (β p).toZFSet
      (seqCode fun i => c (p.b i) (a p i)))) ∧
    ∀ p, Decreasing p (a p) ∧ β p < θ ∧ (∀ i, (c (p.b i) (a p i)).rank < β p) ∧
      ∀ y, Decreasing p y → ∀ γ, (∀ i, (c (p.b i) (y i)).rank < γ) → β p ≤ γ

def expected : Prop := ∀ t : OmegaTree.{u+1}, t.Nice → t.Marked →
  t.M 0 = D01_09b1.V.{u} → ∃ c : Charts t, Uniform c ∧ (Bad t → Chosen c)
end
end PC2D1.FND06.BranchTables.Ambient

namespace PC2D1.FND06.BranchTables.Ambient
open Iteration PreExtender ExtenderTruth
universe u
/-- The input domain of the recursion is computable by set operations
from one bounded parent segment, the cut and the support. The maps on
constants and the entire next stage are recovered by coherent union. -/
def domainsExpected : Prop :=
  ∀ {S P T : Stage.{u+1}} (A : Active S P T)
    (s : S.X → ZFSet.{u}) (q : P.X → ZFSet.{u}),
    Realizes (S := S) s → Realizes (S := P) q →
    (∀ β : Ordinal.{u}, let F := ZFSet.funs (q A.B.cut) (ZFSet.vonNeumann β)
      ∀ U : ZFSet.{u}, (∀ z, z ∈ U ↔ ∃ x, (q x).rank < F.rank ∧ q x = z) →
      ∀ d, (∃ x : Raw A q β, tag A s q x = d) ↔
        d ∈ ZFSet.prod (U ∩ F) (s A.B.support)) ∧
    (∀ x z, z ∈ q (A.const x).val ↔ ∃ i ∈ q A.B.cut, z = ZFSet.pair i (q x)) ∧
    ∀ y, ∃ β, ∃ x : Raw A q β, A.repr (name A.F A.rank x.val) = y
end PC2D1.FND06.BranchTables.Ambient

namespace PC2D1.FND06.BranchTables.Internal
open Core Reflection BranchLimit
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop}

/-- A real enumerating consecutive nodes, with the parent graph keyed by child. -/
def Path (E : U → U → Prop) (o parent b : U) :=
  graphOn E b o ∧
  (∀ i x, graphValue E b i x → E x o ∧ ((∀ z, ¬ E z i) → x = i)) ∧
  (∀ i j x y, graphValue E b i x → graphValue E b j y → E i j → E x y) ∧
  (∀ i j x y, graphValue E b i x → graphValue E b j y → Omega.nextSet E i j →
    graphValue E parent y x) ∧
  ∀ x, E x o → ∃ i y, graphValue E b i y ∧ E x y

/-- Binary part of the extender. Its entries are pairs (relation, pair of seeds). -/
def Earlier (E : U → U → Prop) (e f a g b : U) :=
  ∃ r p, kuratowski E a b p ∧ graphValue E e r p ∧
    ∀ z, E z r ↔ ∃ i j x y, graphValue E f i x ∧ graphValue E g j y ∧
      E x y ∧ kuratowski E i j z

variable {W : Clock E}
def Active (C : BranchLimit.Branch W) {i j : W.I} (h : i ≤ j) (κ support e : U) :=
  E κ support ∧ ∃ N : U → U → U → Prop,
    (∀ {α : Type} (f a x : α), D E (fun s => N (s f) (s a) (s x))) ∧
    (∀ f a, (f ∈ C.S i ∧ graphOn E f κ ∧ E a support) ↔ ∃ x, N f a x) ∧
    (∀ f a x y, N f a x → N f a y → x = y) ∧
    (∀ x, x ∈ C.S j ↔ ∃ f a, N f a x) ∧
    (∀ f a x g b y, N f a x → N g b y → (E x y ↔ Earlier E e f a g b)) ∧
    ∀ x : C.M i, ∃ f, (∀ t, E t κ → graphValue E f t x.val) ∧ N f κ (C.j h x).val

/-- The three partial lists have entries at precisely the active children.
Only local ultrapower data is used. There is no joint formula parameter
for the maps of the different branches. -/
def Follows (C : BranchLimit.Branch W) (b cuts supports actions : U) :=
  (∀ i, modelsZF (C.E i)) ∧
  (∀ i, (∀ z, ¬ E z (W.num i)) → ∀ x, x ∈ C.S i) ∧
  ∀ i j, W.Next i j → ∀ h : i ≤ j, ∀ n, graphValue E b (W.num j) n →
    ((¬ ∃ e, graphValue E actions n e) ∧ C.S i = C.S j ∧
      ∀ x : C.M i, (C.j h x).val = x.val) ∨
    ∃ k l e, (∀ t, graphValue E cuts n t ↔ t = k) ∧
      (∀ t, graphValue E supports n t ↔ t = l) ∧
      (∀ t, graphValue E actions n t ↔ t = e) ∧ Active C h k l e

def RowAt (E : U → U → Prop) (o : U) (J : U → U → U → U → U → Prop)
    (b β r : U) :=
  graphOn E r o ∧
  (∀ i x, graphValue E r i x → isOrdSet E x ∧ E x β ∧ J b i i x x) ∧
  ∀ i j x y, graphValue E r i x → graphValue E r j y → E i j →
    ∃ z, J b i j x z ∧ E y z

def Selected (E : U → U → Prop) (o B : U) (J : U → U → U → U → U → Prop) :=
  ∃ θ bounds rows, isOrdSet E θ ∧ graphOn E bounds B ∧ graphOn E rows B ∧
    ∀ b, E b B → ∃ β r, graphValue E bounds b β ∧ graphValue E rows b r ∧
      E β θ ∧ Least E (fun γ => ∃ s, RowAt E o J b γ s) β ∧ RowAt E o J b β r

def Uniform (E : U → U → Prop) (J : U → U → U → U → U → Prop) :=
  ∀ {α : Type} (b i j x y : α), D E (fun s => J (s b) (s i) (s j) (s x) (s y))

def selectionExpected : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, SetTheory.models E Core.ZFC →
    ∀ o B J, Uniform E J →
      (∀ b, E b B → ∃ β r, isOrdSet E β ∧ RowAt E o J b β r) → Selected E o B J

open PreExtender ExtenderTruth in
/-- The binary table reads the actual relation action of a short pre-extender
over the parent, with the support coordinates identified in the ambient model.
Only its membership tests on pairs of functions are needed. -/
structure Action (C : BranchLimit.Branch W) (i : W.I) (k l e : U) where
  Supplier : Type u
  B : Base Supplier (C.M i)
  rel : B.s = C.E i
  cut : B.cut.val = k
  seeds : B.Lg ≃ Below E l
  F : Short B
  fragment : Fragment B
  binary : ∀ f g : Fn B, ∀ a b,
    Earlier E e f.val.val (seeds a).val g.val.val (seeds b).val ↔
      atom F B.s (f,a) (g,b)

/-- Keep the weaker binary presentation for the indexed theorem. For the
reconstruction from scratch, specify that the list consists of extenders
as in D01-09a1, with the ground agreement of D01-09a2 already applied. -/
structure Iterates (C : BranchLimit.Branch W) (b cuts supports actions : U) : Prop where
  basic : Follows C b cuts supports actions
  action : ∀ i j, W.Next i j → ∀ n, graphValue E b (W.num j) n →
    ∀ k l e, graphValue E cuts n k → graphValue E supports n l →
      graphValue E actions n e → Nonempty (Action C i k l e)

/-- One formula from the three lists and branch real, even when omega
is nonstandard. Diagonal entries give the stage domains. -/
def expected : Prop :=
  ∃ φ : TupleForm 8, ∀ {U : Type u} [Nonempty U] {E : U → U → Prop},
    SetTheory.models E Core.ZFC → ∀ (W : Clock E) (parent cuts supports actions : U)
    (C : ∀ b, Path E W.o parent b → BranchLimit.Branch W),
    (∀ b h, Iterates (C b h) b cuts supports actions) →
    let J := fun b i j x y => Core.satisfies E φ ![cuts,supports,actions,b,i,j,x,y]
    (∀ b h i j (l : i ≤ j) x y, J b (W.num i) (W.num j) x y ↔
      ∃ a : (C b h).M i, a.val = x ∧ ((C b h).j l a).val = y) ∧
    (∀ b h i j (_ : i ≤ j) d, ∃ s g, (∀ x, E x s ↔ E x d ∧ x ∈ (C b h).S i) ∧
      graphOn E g s ∧ ∀ x y, graphValue E g x y ↔ E x s ∧ J b (W.num i) (W.num j) x y) ∧
    ∃ B, (∀ b, E b B ↔ Path E W.o parent b) ∧
      ((∀ b h, (C b h).Bad) → Selected E W.o B J)
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Core BranchLimit
universe u

/-- For a tree presented as transitive classes with the indexed stage
interface of b1, no family of edge or branch map formulas is required. -/
def indexedExpected : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, SetTheory.models E Core.ZFC →
    ∀ (W : Clock E) (parent cuts supports actions : U)
      (M : U → Iteration.Stage.{u}) (p : ∀ n, D01_09b1.Internal.Chart E (M n)),
    D01_09b1.Internal.Uniform p →
    ∀ (C : ∀ b, Path E W.o parent b → BranchLimit.Branch W),
    (∀ b h i n, graphValue E b (W.num i) n →
      ∀ x, x ∈ (C b h).S i ↔ D01_09b1.Internal.InStage p n x) →
    (∀ b h, Follows (C b h) b cuts supports actions) →
    ∃ J, Uniform E J ∧
      (∀ b h i j (l : i ≤ j) x y, J b (W.num i) (W.num j) x y ↔
        ∃ a : (C b h).M i, a.val = x ∧ ((C b h).j l a).val = y) ∧
      (∀ b h i j (_ : i ≤ j) d, ∃ s g, (∀ x, E x s ↔ E x d ∧ x ∈ (C b h).S i) ∧
        graphOn E g s ∧ ∀ x y, graphValue E g x y ↔ E x s ∧ J b (W.num i) (W.num j) x y) ∧
      ∃ B, (∀ b, E b B ↔ Path E W.o parent b) ∧
        ((∀ b h, (C b h).Bad) → Selected E W.o B J)
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Core Reflection BranchLimit
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop}

/-- The one-stage calculation uses a set of representatives, one per
element of a transitive set of values. Equality of raw names is tested
by comparing their predecessors. -/
def Raw (E : U → U → Prop) (P : Set U) (k l p : U) :=
  ∃ f a, kuratowski E f a p ∧ f ∈ P ∧ graphOn E f k ∧ E a l

def RawLt (E : U → U → Prop) (e p q : U) :=
  ∃ f a g b, kuratowski E f a p ∧ kuratowski E g b q ∧ Earlier E e f a g b

def Same (E : U → U → Prop) (P : Set U) (k l e p q : U) :=
  ∀ t, Raw E P k l t → (RawLt E e t p ↔ RawLt E e t q)

def Calculation (E : U → U → Prop) (P : Set U) (k l e d g : U) :=
  Core.transSet E d ∧ graphOn E g d ∧
    ∀ x p, graphValue E g x p → Raw E P k l p ∧
      ∀ q, Raw E P k l q → (RawLt E e q p ↔
        ∃ y r, E y x ∧ graphValue E g y r ∧ Same E P k l e q r)

def Eval (E : U → U → Prop) (P : Set U) (k l e p x : U) :=
  Raw E P k l p ∧ ∃ d g q, Calculation E P k l e d g ∧
    graphValue E g x q ∧ Same E P k l e p q

structure Names (E : U → U → Prop) (P Q : Set U) (k l e : U)
    (N : U → U → Prop) : Prop where
  definable : Def₂ E N
  dom : ∀ p, Raw E P k l p ↔ ∃ x, N p x
  unique : ∀ p x y, N p x → N p y → x = y
  image : ∀ x, x ∈ Q ↔ ∃ p, N p x
  down : ∀ x, x ∈ Q → ∀ y, E y x → y ∈ Q
  edge : ∀ p q x y, N p x → N q y → (E x y ↔ RawLt E e p q)

def ConstantImage (E : U → U → Prop) (P : Set U) (k l e x y : U) :=
  ∃ f p, kuratowski E f k p ∧ (∀ t, E t k → graphValue E f t x) ∧ Eval E P k l e p y

def Edge (E : U → U → Prop) (P : U → U → Set U) (cuts supports actions b i j x y : U) :=
  ∃ n, graphValue E b j n ∧
    (((¬ ∃ e, graphValue E actions n e) ∧ x = y) ∨
      ∃ k l e, graphValue E cuts n k ∧ graphValue E supports n l ∧
        graphValue E actions n e ∧ ConstantImage E (P b i) k l e x y)

def Along (E : U → U → Prop) (o : U) (P : U → U → Set U)
    (G : U → U → U → U → U → Prop) (b i j x y : U) :=
  x ∈ P b i ∧ ∃ g, graphOn E g o ∧ graphValue E g i x ∧ graphValue E g j y ∧
    ∀ a c u v, graphValue E g a u → graphValue E g c v →
      Omega.nextSet E a c → (i = a ∨ E i a) → G b a c u v

/-- The parent proves this general set-recursion lemma independently of
any extender or branch. -/
def EvaluationLaw (E : U → U → Prop) :=
  ∀ {P Q : Set U} {k l e : U} {N : U → U → Prop}, Names E P Q k l e N →
    ∀ p x, Eval E P k l e p x ↔ N p x

/-- S contains every subset of the double power set of T. -/
def Shield (E : U → U → Prop) (T S : U) :=
  ∀ f, (∀ p, E p f → ∀ q, E q p → ∀ x, E x q → E x T) → E f S

def Window (E : U → U → Prop) (t s : U) : Set U :=
  {f | E f s ∧ ∀ i x, graphValue E f i x → E x t}

def boundedStepExpected : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, SetTheory.models E Core.ZFC →
    EvaluationLaw E → ∀ {W : Clock E} (C : BranchLimit.Branch W)
      {i j : W.I} (h : i ≤ j) (k l e : U), Active C h k l e → Action C i k l e →
    (∀ t s : C.M i, Core.transSet (C.E i) t → E k t.val → Shield (C.E i) t s →
      ∀ x : C.M i, C.E i x t → ∀ y,
        ConstantImage E (Window E t.val s.val) k l e x.val y ↔ (C.j h x).val = y) ∧
    (∀ y : C.M j, ∃ f : C.M i, ∀ t : C.M i, Core.transSet (C.E i) t →
      C.E i f t → C.E j y (C.j h t))

/-- A history is a relation of triples (time, root set, image).
Different queries can share witnesses. -/
def Entry (E : U → U → Prop) (g i d x : U) :=
  ∃ p, kuratowski E i d p ∧ graphValue E g p x

def Advance (E : U → U → Prop) (cuts supports actions b g i j d y : U) :=
  ∃ n x, graphValue E b j n ∧ Entry E g i d x ∧
    (((¬ ∃ e, graphValue E actions n e) ∧ x = y) ∨
      ∃ k l e T S t s, graphValue E cuts n k ∧ graphValue E supports n l ∧
        graphValue E actions n e ∧ Entry E g i T t ∧ Entry E g i S s ∧
        Core.transSet E T ∧ E d T ∧ Shield E T S ∧ E k t ∧
        ConstantImage E (Window E t s) k l e x y)

def History (E : U → U → Prop) (o cuts supports actions b g : U) :=
  ∀ j d y, Entry E g j d y → E j o ∧
    ((Omega.voidSet E j ∧ d = y) ∨
      ∃ i, E i o ∧ Omega.nextSet E i j ∧ Advance E cuts supports actions b g i j d y)

def Hit (E : U → U → Prop) (o cuts supports actions b i d y : U) :=
  ∃ g, History E o cuts supports actions b g ∧ Entry E g i d y

def Recovered (E : U → U → Prop) (o cuts supports actions b i : U) : Set U :=
  {x | ∃ d y, Hit E o cuts supports actions b i d y ∧ E x y}

def syntaxExpected : Prop :=
  (∃ ψ : TupleForm 8, ∀ {U : Type u} [Nonempty U] (E : U → U → Prop)
    (o k l e b i d y : U), Core.satisfies E ψ ![o,k,l,e,b,i,d,y] ↔ Hit E o k l e b i d y) ∧
  (∃ φ : TupleForm 8, ∀ {U : Type u} [Nonempty U] (E : U → U → Prop),
    modelsZF E → ∀ (W : Clock E) (k l e b i j x y : U),
      Core.satisfies E φ ![k,l,e,b,i,j,x,y] ↔
        Along E W.o (Recovered E W.o k l e) (Edge E (Recovered E W.o k l e) k l e) b i j x y)

def historyExpected : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, SetTheory.models E Core.ZFC →
    EvaluationLaw E → ∀ {W : Clock E} (C : BranchLimit.Branch W) (parent b k l e : U),
      Path E W.o parent b → Iterates C b k l e →
      ∀ i, Recovered E W.o k l e b (W.num i) = C.S i

end PC2D1.FND06.BranchTables.Internal
