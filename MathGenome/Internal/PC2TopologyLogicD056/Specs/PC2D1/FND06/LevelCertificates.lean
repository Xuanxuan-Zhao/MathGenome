import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Lex
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CountableLevels
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Logic.Equiv.List

namespace PC2D1.FND06.LevelCertificates

abbrev RealCode := ℕ → Prop
abbrev Rel := ℕ → ℕ → Prop
abbrev Env := List ℕ

/-- De Bruijn variables. An out-of-range atom is false. -/
inductive F where
  | eq (a b : ℕ)
  | mem (a b : ℕ)
  | pred (a : ℕ)
  | neg (p : F)
  | conj (p q : F)
  | ex (p : F)
  deriving Encodable

inductive Query where
  | stage (i : ℕ)
  | lt (i j : ℕ)
  | born (i x : ℕ)
  | edge (x y : ℕ)
  | before (x y : ℕ)
  | numeral (x n : ℕ)
  | sat (i : ℕ) (p : F) (v : Env)
  deriving Encodable

structure Frame where
  stage : RealCode
  lt : Rel
  born : Rel
  edge : Rel
  before : Rel

abbrev Table := ℕ → F → Env → Prop

def read (w : RealCode) (q : Query) := w (Encodable.encode q)

def frame (w : RealCode) : Frame :=
  ⟨fun i => read w (.stage i), fun i j => read w (.lt i j),
   fun i x => read w (.born i x), fun x y => read w (.edge x y),
   fun x y => read w (.before x y)⟩

def numbers (w : RealCode) : Rel := fun x n => read w (.numeral x n)
def table (w : RealCode) : Table := fun i p v => read w (.sat i p v)

variable (A : Frame)
def Frame.node (x : ℕ) := ∃ i, A.born i x
/-- Born at i means first present at i+1. Taking all earlier births
includes the empty initial level and implements union at limits. -/
def Frame.dom (i x : ℕ) := ∃ j, A.lt j i ∧ A.born j x

structure Shape : Prop where
  typed : ∀ i j, A.lt i j → A.stage i ∧ A.stage j
  irrefl : ∀ i, ¬ A.lt i i
  trans : ∀ i j k, A.lt i j → A.lt j k → A.lt i k
  total : ∀ i j, A.stage i → A.stage j → i = j ∨ A.lt i j ∨ A.lt j i
  limit : ∀ i, A.stage i → ∃ j, A.lt i j
  stageOf : ∀ i x, A.born i x → A.stage i
  unique : ∀ i j x, A.born i x → A.born j x → i = j
  typedEdge : ∀ x y, A.edge x y → A.node y
  lower : ∀ i x y, A.born i y → A.edge x y → A.dom i x
  ext : ∀ x y, A.node x → A.node y → (∀ z, A.edge z x ↔ A.edge z y) → x = y

def NatRules (N : Rel) :=
  ∀ x n, N x n ↔ A.node x ∧
    (∀ y, A.edge y x ↔ ∃ k < n, N y k) ∧ (∀ k < n, ∃ y, A.edge y x ∧ N y k)

def atom₂ (R : Rel) (v : Env) (a b : ℕ) :=
  ∃ x y, v[a]? = some x ∧ v[b]? = some y ∧ R x y

def atom₁ (P : RealCode) (v : Env) (a : ℕ) := ∃ x, v[a]? = some x ∧ P x

def truthStep (P : RealCode) (T : Table) (i : ℕ) (v : Env) : F → Prop
  | .eq a b => atom₂ Eq v a b
  | .mem a b => atom₂ A.edge v a b
  | .pred a => atom₁ P v a
  | .neg p => ¬ T i p v
  | .conj p q => T i p v ∧ T i q v
  | .ex p => ∃ x, A.dom i x ∧ T i p (x :: v)

def eval (P : RealCode) (i : ℕ) : F → Env → Prop
  | .eq a b, v => atom₂ Eq v a b
  | .mem a b, v => atom₂ A.edge v a b
  | .pred a, v => atom₁ P v a
  | .neg p, v => ¬ eval P i p v
  | .conj p q, v => eval P i p v ∧ eval P i q v
  | .ex p, v => ∃ x, A.dom i x ∧ eval P i p (x :: v)

abbrev Datum := F × Env
abbrev Defines := ℕ → ℕ → Datum → Prop

def allowed (i : ℕ) (d : Datum) := ∀ x ∈ d.2, A.dom i x

def earlier (d e : Datum) :=
  Encodable.encode d.1 < Encodable.encode e.1 ∨
  (d.1 = e.1 ∧ (d.2.length < e.2.length ∨
    (d.2.length = e.2.length ∧ List.Lex A.before d.2 e.2)))

def least (D : Defines) (i x : ℕ) (d : Datum) :=
  D i x d ∧ ∀ e, D i x e → ¬ earlier A e d

structure RecursionLaws (D : Defines) : Prop where
  allData : ∀ i, A.stage i → ∀ d, allowed A i d →
    ∃ x, (A.dom i x ∨ A.born i x) ∧ D i x d
  newData : ∀ i x, A.born i x → ∃ d, least A D i x d
  order : ∀ i j x y, A.born i x → A.born j y →
    (A.before x y ↔ A.lt i j ∨
      (i = j ∧ ∃ d e, least A D i x d ∧ least A D j y e ∧ earlier A d e))

def byBits (T : Table) : Defines := fun i x d =>
  A.node x ∧ allowed A i d ∧ ∀ y, A.edge y x ↔ A.dom i y ∧ T i d.1 (y :: d.2)

def trace (r : RealCode) (N : Rel) : RealCode := fun x => ∃ n, N x n ∧ r n

/-- First-order checks over integers and finite syntax only. -/
def arithmetic (r w : RealCode) :=
  Shape (frame w) ∧ NatRules (frame w) (numbers w) ∧
  (∀ i p v, table w i p v ↔ truthStep (frame w) (trace r (numbers w)) (table w) i v p) ∧
  RecursionLaws (frame w) (byBits (frame w) (table w))

def valid (r w : RealCode) := arithmetic r w ∧ WellFounded (frame w).lt

abbrev V := ZFSet.{0}

def Realization (c : ℕ → V) :=
  Set.InjOn c {x | A.node x} ∧ ∀ x, A.node x → ∀ z, z ∈ c x ↔ ∃ y, A.edge y x ∧ c y = z

noncomputable def vn (n : ℕ) : V :=
  ZFSet.range (fun k : Fin n => vn k.val)
termination_by n

def actual (c : ℕ → V) : Rel := fun x n => A.node x ∧ c x = vn n

def semantics (r : RealCode) (c : ℕ → V) : Table := eval A (trace r (actual A c))

noncomputable def subset (T : Table) (i : ℕ) (d : Datum) (c : ℕ → V) : V :=
  ZFSet.range (fun y : {y // A.dom i y ∧ T i d.1 (y :: d.2)} => c y.val)

def bySets (r : RealCode) (c : ℕ → V) : Defines := fun i x d =>
  A.node x ∧ allowed A i d ∧ c x = subset A (semantics A r c) i d c

/-- An enumerated transitive segment. Formula semantics uses the
membership presentation, actual von Neumann integers and ordinary
structural recursion. Defining data denote actual sets. -/
def Segment (r : RealCode) (c : ℕ → V) :=
  Shape A ∧ WellFounded A.lt ∧ Realization A c ∧ RecursionLaws A (bySets A r c)

def Successors (r : RealCode) (c : ℕ → V) :=
  ∀ i, A.stage i → ∀ z : V,
    (∃ x, (A.dom i x ∨ A.born i x) ∧ c x = z) ↔
    ∃ d, allowed A i d ∧ subset A (semantics A r c) i d c = z

namespace Expected
def internal.{u} : Prop := CountableLevels.Expected.countableLevels.{u}
def sound : Prop := ∀ r w, valid r w → ∃ c, Segment (frame w) r c ∧ Successors (frame w) r c ∧
  numbers w = actual (frame w) c ∧ table w = semantics (frame w) r c
def complete : Prop := ∀ (B : Frame) r c, Segment B r c →
  ∃ w, valid r w ∧ frame w = B ∧ numbers w = actual B c ∧ table w = semantics B r c
/-- Transport arbitrary externally countable stages and transitive sets
to a presentation. The last implication tests the semantic Def and
least-presentation equations in those coordinates. -/
def external.{u,v} : Prop :=
  ∀ {I : Type u} {X : Type v} [Countable I] [Countable X]
    (L : I → I → Prop) (b : X → I) (g : X → V) (R : X → X → Prop),
    WellFounded L → (∀ i j k, L i j → L j k → L i k) →
    (∀ i j, i = j ∨ L i j ∨ L j i) → (∀ i, ∃ j, L i j) →
    Function.Injective g → (∀ x z, z ∈ g x → ∃ y, g y = z) →
    (∀ x y, g x ∈ g y → L (b x) (b y)) →
    ∃ (B : Frame) (c : ℕ → V) (a : I → ℕ) (e : X → ℕ),
      Function.Injective a ∧ Function.Injective e ∧
      Shape B ∧ WellFounded B.lt ∧ Realization B c ∧
      B.stage = Set.range a ∧ B.node = Set.range e ∧
      (∀ i j, B.lt (a i) (a j) ↔ L i j) ∧
      (∀ x, c (e x) = g x ∧ B.born (a (b x)) (e x)) ∧
      (∀ x y, B.edge (e x) (e y) ↔ g x ∈ g y) ∧
      (∀ x y, B.before (e x) (e y) ↔ R x y) ∧
      ∀ r, RecursionLaws B (bySets B r c) → ∃ w, valid r w ∧ frame w = B
end Expected
end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates
open Encodable

/-- Effective enumeration suffices for both kinds of number quantifier.
Only the encoded output of the enumerator needs to be computed. -/
def Enumerated (Y : Type) [Encodable Y] : Prop :=
  ∃ (D : Type) (_ : Primcodable D) (f : D → Y), Function.Surjective f ∧
    Primrec (fun d => encode (f d))

def Term {X Y : Type} [Encodable X] [Encodable Y] (f : X → Y) : Prop :=
  ∃ g : ℕ → ℕ, Primrec g ∧ ∀ x, g (encode x) = encode (f x)

/-- Uniform number formulas. The context contains only bound variables.
Each atom acts by a primitive recursive map on the context code. -/
inductive Ar : {X : Type} → [Encodable X] → (RealCode → RealCode → X → Prop) → Prop
  | eq {X Y : Type} [Encodable X] [Encodable Y] {f g : X → Y} :
      Term f → Term g → Ar (fun _ _ x => f x = g x)
  | lt {X : Type} [Encodable X] {f g : X → ℕ} :
      Term f → Term g → Ar (fun _ _ x => f x < g x)
  | left {X : Type} [Encodable X] {f : X → ℕ} :
      Term f → Ar (fun r _ x => r (f x))
  | right {X : Type} [Encodable X] {f : X → ℕ} :
      Term f → Ar (fun _ w x => w (f x))
  | and {X : Type} [Encodable X] {p q : RealCode → RealCode → X → Prop} :
      Ar p → Ar q → Ar (fun r w x => p r w x ∧ q r w x)
  | or {X : Type} [Encodable X] {p q : RealCode → RealCode → X → Prop} :
      Ar p → Ar q → Ar (fun r w x => p r w x ∨ q r w x)
  | imp {X : Type} [Encodable X] {p q : RealCode → RealCode → X → Prop} :
      Ar p → Ar q → Ar (fun r w x => p r w x → q r w x)
  | iff {X : Type} [Encodable X] {p q : RealCode → RealCode → X → Prop} :
      Ar p → Ar q → Ar (fun r w x => p r w x ↔ q r w x)
  | neg {X : Type} [Encodable X] {p : RealCode → RealCode → X → Prop} :
      Ar p → Ar (fun r w x => ¬ p r w x)
  | all {X Y : Type} [Encodable X] [Encodable Y] {p : RealCode → RealCode → X → Y → Prop} :
      Enumerated Y → Ar (fun r w (z : X × Y) => p r w z.1 z.2) →
      Ar (fun r w x => ∀ y, p r w x y)
  | ex {X Y : Type} [Encodable X] [Encodable Y] {p : RealCode → RealCode → X → Y → Prop} :
      Enumerated Y → Ar (fun r w (z : X × Y) => p r w z.1 z.2) →
      Ar (fun r w x => ∃ y, p r w x y)

def Expected.complexity : Prop := Ar (fun r w (_ : ℕ) => arithmetic r w)
end PC2D1.FND06.LevelCertificates

universe u
namespace PC2D1.FND06.LevelCertificates
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}

/-- The real has no extra entries outside the enumerated domain. -/
def MatrixCode (D : Machine E o) (m f : M) (R : M → M → Prop) :=
  ∃ w, setIncl E w o ∧ ∀ z, E z w ↔ ∃ x y, E x m ∧ E y m ∧ R x y ∧
    ∃ a b : Num E o, graphValue E f x a.val ∧ graphValue E f y b.val ∧
      z = (D.ops.pair a b).val

def LevelDiagram (P : Programs) (D : Machine E o) (r i m : M) (c : Form (Fin 3)) :=
  ∃ f, graphOn E f m ∧ (∀ x y, graphValue E f x y → E y o) ∧
    (∀ x y z, graphValue E f x z → graphValue E f y z → x = y) ∧
    MatrixCode D m f Eq ∧ MatrixCode D m f E ∧
    MatrixCode D m f (fun x _ => E x r) ∧ MatrixCode D m f (fun x _ => E x i) ∧
    MatrixCode D m f (level E P false true r) ∧ MatrixCode D m f (At E true r c) ∧
    (∀ j, E j i → E j m ∧ ∃ n, E n m ∧ level E P false true r j n)

/-- The same order and syntax as in the internal order type theorem.
The codes, injection and numbers are objects of the inner model. -/
def Expected.diagrams : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)),
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∀ r, setIncl E r o →
      let S := relativeL E P r
      Core.innerModel E Core.ZFC S ∧
      ∃ (_ : Nonempty S) (w a : S), w.val = o ∧ a.val = r ∧
        CountableLevels.InClass E P q c S w a ∧
        ∃ D : Machine (sub E S) w, D.Laws ∧ D.represents P ∧
          ∀ i m, level (sub E S) P false true a i m → injectsInto (sub E S) i w →
            LevelDiagram P D a i m c

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}

abbrev Members (E : M → M → Prop) (x : M) := {y // E y x}
def FoundedOn (E : M → M → Prop) (x : M) :=
  WellFounded (fun a b : Members E x => E a.val b.val)

/-- Rows for the ambient interpretation of actual levels. The presentation
row records the extension of each section, with formula numbers and
parameter positions interpreted by the syntax machine. -/
inductive Row where
  | domain (x : ℕ)
  | edge (x y : ℕ)
  | predicate (x : ℕ)
  | indexOf (j : ℕ)
  | levelAt (j n : ℕ)
  | before (x y : ℕ)
  | sectionAt (n x code : ℕ) (v : List ℕ)
  deriving Encodable

def ExternalDiagram (P : Programs) (D : Machine E o) (r i m : M) (c : Form (Fin 3)) :=
  ∃ (e : Members E m → ℕ) (w : RealCode), Function.Injective e ∧
    let bit := fun p : Row => w (Encodable.encode p)
    (∀ k, bit (.domain k) ↔ k ∈ Set.range e) ∧
    (∀ x y, bit (.edge (e x) (e y)) ↔ E x.val y.val) ∧
    (∀ x, bit (.predicate (e x)) ↔ E x.val r) ∧
    (∀ j, bit (.indexOf (e j)) ↔ E j.val i) ∧
    (∀ j n, bit (.levelAt (e j) (e n)) ↔ level E P false true r j.val n.val) ∧
    (∀ x y, bit (.before (e x) (e y)) ↔ At E true r c x.val y.val) ∧
    ∀ n x k v, bit (.sectionAt (e n) (e x) k v) ↔
      ∃ t, Presents E P true r n.val x.val
        ⟨(D.ops.num k).val,(D.ops.num v.length).val,t⟩ ∧
        ∀ l : Fin v.length, ∃ y, e y = v[l] ∧ graphValue E t (D.ops.num l.val).val y.val

def Expected.ambient : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
    {P : Programs}, modelsZF E → leastInductive E o → D.Laws → D.represents P →
    FoundedOn E o → Function.Surjective D.ops.num ∧
    ∀ r i m, level E P false true r i m → FoundedOn E i → Countable (Members E i) →
      Countable (Members E m) ∧ ∀ c, ExternalDiagram P D r i m c
end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o m : M}

def Coordinates (D : Machine E o) (e : Members E m → ℕ) (p : Presentation M)
    (k : ℕ) (v : Env) :=
  p.code = (D.ops.num k).val ∧ p.arity = (D.ops.num v.length).val ∧
  ∀ l : Fin v.length, ∃ x, e x = v[l] ∧ graphValue E p.tuple (D.ops.num l.val).val x.val

def FirstDifference (R : Rel) (v w : Env) :=
  ∃ l : ℕ, ∃ (a : l < v.length) (b : l < w.length),
    (∀ j : ℕ, ∀ h : j < l, v[j]'(h.trans a) = w[j]'(h.trans b)) ∧ R v[l] w[l]

def precedes (R : Rel) (k : ℕ) (v : Env) (l : ℕ) (w : Env) :=
  k < l ∨ (k = l ∧ (v.length < w.length ∨
    (v.length = w.length ∧ FirstDifference R v w)))

def Expected.presentations : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
    {P : Programs}, modelsZF E → leastInductive E o → D.Laws → D.represents P →
    FoundedOn E o → ∀ r n m, setIncl E n m →
    ∀ e : Members E m → ℕ, Function.Injective e →
    (∀ x p, Presents E P true r n x p → ∃ k v, Coordinates D e p k v) ∧
    ∀ s (R : Rel), (∀ x y, R (e x) (e y) ↔ graphValue E s x.val y.val) →
      ∀ x y p q k v l w, Presents E P true r n x p → Presents E P true r n y q →
        Coordinates D e p k v → Coordinates D e q l w →
        (Earlier E s p q ↔ precedes R k v l w)

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates.Internal
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}

/-- One address space shared by the domain, the stage relation, the tuple
operations, satisfaction and presentations. There are no standardness
requirements on the arguments. -/
def address (D : Machine E o) (tag a b c k t : Num E o) :=
  D.ops.pair tag (D.ops.pair a (D.ops.pair b (D.ops.pair c (D.ops.pair k t))))

def Hit (E : M → M → Prop) (P : Programs) (o z r n x c k t : M) :=
  ∃ d s h, Core.satisfies E (membershipEdges 0 1) ![n,d] ∧
    Core.satisfies E (slice 0 1 2) ![r,n,s] ∧
    Core.satisfies E (padded 0 1 2 3 4 5 6) ![o,z,n,k,t,x,h] ∧
    TrueAt E P true n d s c h

/-- Fields a,b name elements via f. In a section row they name the
level and the argument or output respectively. t names a tuple via g,
c and k are raw internal numbers. In a tuple lookup c is a position. -/
def Entry (D : Machine E o) (P : Programs) (q ord : Form (Fin 3))
    (r i f g tag a b c k t : M) :=
  (tag = (D.ops.num 0).val ∧ ∃ x, graphValue E f x a) ∨
  (tag = (D.ops.num 1).val ∧ ∃ x y, graphValue E f x a ∧ graphValue E f y b ∧ E x y) ∨
  (tag = (D.ops.num 2).val ∧ ∃ x, graphValue E f x a ∧ E x i) ∨
  (tag = (D.ops.num 3).val ∧ ∃ x, graphValue E f x a ∧ E x r) ∨
  (tag = (D.ops.num 4).val ∧ graphValue E f c a) ∨
  (tag = (D.ops.num 5).val ∧ ∃ j n, graphValue E f j a ∧ graphValue E f n b ∧
    level E P false true r j n) ∨
  (tag = (D.ops.num 6).val ∧ ∃ x y, graphValue E f x a ∧ graphValue E f y b ∧
    At E true r ord x y) ∨
  (tag = (D.ops.num 7).val ∧ ∃ u, graphValue E g u t ∧ graphOn E u k) ∨
  (tag = (D.ops.num 8).val ∧ ∃ u y, graphValue E g u t ∧ graphValue E f y b ∧
    graphValue E u c y) ∨
  (tag = (D.ops.num 9).val ∧ ∃ n x u, graphValue E f n a ∧ graphValue E f x b ∧
    graphValue E g u t ∧ Hit E P o D.ops.zero.val r n x c k u) ∨
  (tag = (D.ops.num 10).val ∧ ∃ n x u, graphValue E f n a ∧ graphValue E f x b ∧
    graphValue E g u t ∧ Presents E P true r n x ⟨c,k,u⟩) ∨
  (tag = (D.ops.num 11).val ∧ ∃ n x u j s, graphValue E f n a ∧ graphValue E f x b ∧
    graphValue E g u t ∧ E j i ∧ level E P false true r j n ∧ At E true r q j s ∧
    Least E P true r n s x ⟨c,k,u⟩)

def Injection (E : M → M → Prop) (a o f : M) :=
  graphOn E f a ∧ (∀ x y, graphValue E f x y → E y o) ∧
  ∀ x y z, graphValue E f x z → graphValue E f y z → x = y

def Packed (D : Machine E o) (P : Programs) (q ord : Form (Fin 3)) (r i m : M) :=
  ∃ s f g w, (∀ t, E t s ↔ ∃ k, E k o ∧ finiteSeq E m k t) ∧
    Injection E m o f ∧ Injection E s o g ∧ setIncl E w o ∧
    ∀ tag a b c k t, E (address D tag a b c k t).val w ↔
      Entry D P q ord r i f g tag.val a.val b.val c.val k.val t.val

def Expected.packed : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)),
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∀ r, setIncl E r o →
      let S := relativeL E P r
      Core.innerModel E Core.ZFC S ∧
      ∃ (_ : Nonempty S) (w a : S), w.val = o ∧ a.val = r ∧
        CountableLevels.InClass E P q c S w a ∧
        ∃ D : Machine (sub E S) w, D.Laws ∧ D.represents P ∧
          ∀ i m, level (sub E S) P false true a i m → injectsInto (sub E S) i w →
            Packed D P q c a i m

end PC2D1.FND06.LevelCertificates.Internal

namespace PC2D1.FND06.LevelCertificates.Internal
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes

def Expected.rows : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
    {P : Programs}, modelsZF E → leastInductive E o → D.Laws → D.represents P →
    ∀ r n d, Core.Constructible.operation E P true r n d →
    let ok := fun (k c : Num E o) (t : M) =>
      D.accepts true D.ops.zero c ∧ ¬ E (D.ops.succ k).val (width D c).val ∧ finiteSeq E n k.val t
    let hit := fun (k c : Num E o) (t x : M) => Hit E P o D.ops.zero.val r n x c.val k.val t
    (∀ (k c : Num E o) t y, Presents E P true r n y ⟨c.val,k.val,t⟩ ↔
      ok k c t ∧ ∀ x, E x y ↔ E x n ∧ hit k c t x) ∧
    (∀ k c t, ok k c t → ∃! y, E y d ∧ ∀ x, E x y ↔ E x n ∧ hit k c t x) ∧
    (∀ y, E y d ↔ ∃ k c t, ok k c t ∧ ∀ x, E x y ↔ E x n ∧ hit k c t x) ∧
    (¬ voidSet E n → ∃ e s h,
      (∀ z, E z e ↔ ∃ x, E x n ∧ ∃ y, E y n ∧ E x y ∧ kuratowski E x y z) ∧
      (∀ z, E z s ↔ E z n ∧ E z r) ∧ Graph D true n e s h ∧
      (∀ (j c : Num E o) v b, D.accepts true j c → finiteSeq E n o v →
        finiteSeq E n j.val b → (Holds E h c.val v b ↔ Step D n e s h j c v b)) ∧
      ∀ k c t x, hit k c t x ↔ ∃ v,
        Core.satisfies E (padded 0 1 2 3 4 5 6) ![o,D.ops.zero.val,n,k.val,t,x,v] ∧
        Holds E h c.val v D.ops.zero.val)

end PC2D1.FND06.LevelCertificates.Internal

namespace PC2D1.FND06.LevelCertificates.Birth
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes

variable (w : RealCode)
def bit (p : Row) := w (Encodable.encode p)
def dom (x : ℕ) := bit w (.domain x)
def edge (x y : ℕ) := bit w (.edge x y)
def lt (x y : ℕ) := bit w (.before x y)
def below (n : ℕ) : Rel := fun x y => edge w x n ∧ edge w y n ∧ lt w x y
def sectionBit (n x k : ℕ) (v : Env) := bit w (.sectionAt n x k v)
def minimal (n x k : ℕ) (v : Env) :=
  sectionBit w n x k v ∧ ∀ l u, sectionBit w n x l u → ¬ precedes (below w n) l u k v
def compareNew (n x y : ℕ) :=
  ∃ k v l u, minimal w n x k v ∧ minimal w n y l u ∧ precedes (below w n) k v l u

/-- The four cases for the order on a successor. The empty base produces
only one new element, so no tie-breaking comparison is made there. -/
def advance (n x y : ℕ) :=
  (edge w x n ∧ (¬ edge w y n ∨ lt w x y)) ∨
  (¬ edge w x n ∧ ¬ edge w y n ∧ ¬ x = y ∧ compareNew w n x y)

def next (j l : ℕ) :=
  ∀ k, dom w k → (edge w k l ↔ edge w k j ∨ k = j)

def check :=
  ∀ j l n d, dom w j → dom w l → dom w n → dom w d →
    bit w (.indexOf j) → bit w (.indexOf l) → next w j l →
    bit w (.levelAt j n) → bit w (.levelAt l d) →
    ∀ x y, dom w x → dom w y → edge w x d → edge w y d →
      (lt w x y ↔ advance w n x y)

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}

/-- All inputs to the order verification. No assumption on the bits
of the comparison itself. -/
structure Data (P : Programs) (D : Machine E o) (r i m : M) (e : Members E m → ℕ) : Prop where
  inj : Function.Injective e
  domain : ∀ k, dom w k ↔ k ∈ Set.range e
  mem : ∀ x y, edge w (e x) (e y) ↔ E x.val y.val
  index : ∀ j, bit w (.indexOf (e j)) ↔ E j.val i
  stage : ∀ j n, bit w (.levelAt (e j) (e n)) ↔ level E P false true r j.val n.val
  sections : ∀ n x k v, sectionBit w (e n) (e x) k v ↔
    ∃ p, Presents E P true r n.val x.val p ∧ Coordinates D e p k v

def Expected.orderArithmetic : Prop := Ar (fun _ w (_ : ℕ) => check w)

def Expected.verify : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
    {P : Programs}, modelsZF E → leastInductive E o → D.Laws → D.represents P →
    FoundedOn E o → ∀ r i m q c, Laws E P true r q c → level E P false true r i m →
    OrdinalRec.limitAt E i → FoundedOn E i →
    ∀ w e, Data w P D r i m e →
      (check w ↔ ∀ x y, lt w (e x) (e y) ↔ At E true r c x.val y.val)

def Expected.existsChecked : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
    {P : Programs}, modelsZF E → leastInductive E o → D.Laws → D.represents P →
    FoundedOn E o → ∀ r i m q c, Laws E P true r q c → level E P false true r i m →
    OrdinalRec.limitAt E i → FoundedOn E i → Countable (Members E i) →
    ∃ w e, Data w P D r i m e ∧ check w ∧
      (∀ x, bit w (.predicate (e x)) ↔ E x.val r) ∧
      ∀ x y, lt w (e x) (e y) ↔ At E true r c x.val y.val
end PC2D1.FND06.LevelCertificates.Birth

namespace PC2D1.FND06.LevelCertificates.TruthBits
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Birth

abbrev Answers := ℕ → ℕ → Env → ℕ → Env → Prop
def answers (z : RealCode) : Answers := fun n a v c h => z (Encodable.encode (n,a,v,c,h))

def lookup (a : ℕ) (v h : Env) (x b : ℕ) :=
  ∃ j : ℕ, (Nat.pair 0 j = x ∧ (a :: v).getD j a = b) ∨
    (Nat.pair (j+1) 0 = x ∧ h[j]? = some b)

def clause (w : RealCode) (n a : ℕ) (v h : Env) (t x y : ℕ) (p q : Prop)
    (allP : ℕ → Prop) :=
  (∃ b d, dom w b ∧ dom w d ∧ lookup a v h x b ∧ lookup a v h y d ∧
    ((t = 0 ∧ b = d) ∨ (t = 1 ∧ edge w b d))) ∨
  (t = 2 ∧ ∃ b, dom w b ∧ bit w (.predicate b) ∧ lookup a v h x b) ∨
  (t = 3 ∧ (p → q)) ∨
  (t = 4 ∧ ∀ b, dom w b → edge w b n → allP b)

def honest (w : RealCode) (T : Answers) :=
  ∀ n a v c h, T n a v c h ↔ Codes.valid true h.length c ∧
    ∃ t x y, Codes.node t x y = c ∧
      clause w n a v h t x y (T n a v x h) (T n a v y h) (fun b => T n a v x (h ++ [b]))

def extension (w : RealCode) (T : Answers) (n y c : ℕ) (v : Env) :=
  Codes.valid true 0 c ∧ ¬ (v.length + 1 < Codes.run .width 0 0 c) ∧
  (∀ b ∈ v, dom w b ∧ edge w b n) ∧
  ∀ a, dom w a → (edge w a y ↔ edge w a n ∧ T n a v c [])

def sections (w : RealCode) (T : Answers) :=
  ∀ n y c v, dom w n → dom w y → (sectionBit w n y c v ↔ extension w T n y c v)

def Expected.tableExists : Prop := ∀ w, ∃ z, honest w (answers z) ∧
  ∀ T, honest w T → T = answers z

def Expected.sectionCorrect : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
    {P : Programs}, modelsZF E → leastInductive E o → D.Laws → D.represents P →
    FoundedOn E o → ∀ r m, Core.transSet E m →
    ∀ (w : RealCode) (e : Members E m → ℕ), Function.Injective e →
    (∀ k, dom w k ↔ k ∈ Set.range e) →
    (∀ x y, edge w (e x) (e y) ↔ E x.val y.val) →
    (∀ x, bit w (.predicate (e x)) ↔ E x.val r) →
    ∀ T, honest w T → ∀ n y c v,
      extension w T (e n) (e y) c v ↔
        ∃ p, Presents E P true r n.val y.val p ∧ Coordinates D e p c v

def Expected.arithmeticTables : Prop :=
  Ar (fun w z (_ : ℕ) => honest w (answers z) ∧ sections w (answers z))

end PC2D1.FND06.LevelCertificates.TruthBits

namespace PC2D1.FND06.LevelCertificates.Certificate
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Birth TruthBits
variable (w : RealCode)

def page (i : ℕ) : RealCode := fun k => w (Nat.pair i k)
def index (j : ℕ) := dom w j ∧ bit w (.indexOf j)
def stage (j n : ℕ) := index w j ∧ dom w n ∧ bit w (.levelAt j n)
def time (j l : ℕ) := index w j ∧ index w l ∧ edge w j l
def member (x n : ℕ) := dom w x ∧ edge w x n

def shape :=
  (∀ x y, dom w x → dom w y → (∀ z, member w z x ↔ member w z y) → x = y) ∧
  (∀ j x, index w j → member w x j → index w x) ∧
  (∀ j l, index w j → index w l → j = l ∨ edge w j l ∨ edge w l j) ∧
  (∀ j l k, time w j l → time w l k → time w j k) ∧
  (∀ j, index w j → ∃ l, time w j l) ∧
  (∀ j, index w j → ∃ n, stage w j n) ∧
  (∀ j n d, stage w j n → stage w j d → n = d) ∧
  (∀ x, dom w x → ∃ j n, stage w j n ∧ edge w x n)

def legal (n c : ℕ) (v : Env) :=
  Codes.valid true 0 c ∧ ¬ (v.length + 1 < Codes.run .width 0 0 c) ∧
    ∀ b ∈ v, member w b n

def recursion :=
  (∀ j n, stage w j n → (¬ ∃ k, index w k ∧ Birth.next w k j) →
    ∀ x, member w x n ↔ ∃ k s, time w k j ∧ stage w k s ∧ member w x s) ∧
  (∀ j l n d, stage w j n → stage w l d → Birth.next w j l →
    (∀ y, dom w y → (edge w y d ↔ ∃ c v, sectionBit w n y c v)) ∧
    (∀ c v, legal w n c v → ∃ y, member w y d ∧ sectionBit w n y c v))

def numeric (r u : RealCode) :=
  (∀ x k, u (Nat.pair x k) ↔ dom w x ∧
    (∀ y, member w y x ↔ ∃ j < k, u (Nat.pair y j)) ∧
    (∀ j < k, ∃ y, member w y x ∧ u (Nat.pair y j))) ∧
  ∀ x, dom w x → (bit w (.predicate x) ↔ ∃ k, u (Nat.pair x k) ∧ r k)

def tests (r z : RealCode) :=
  let a := page z 0
  let T := answers (page z 1)
  shape a ∧ recursion a ∧ numeric a r (page z 2) ∧ Birth.check a ∧
    honest a T ∧ sections a T

def accepts (r z : RealCode) := tests r z ∧ WellFounded (time (page z 0))

def Expected.complexity : Prop := Ar (fun r z (_ : ℕ) => tests r z)

def Expected.existence : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {D : Machine E o}
    {P : Programs}, modelsZF E → leastInductive E o → D.Laws → D.represents P →
    FoundedOn E o → ∀ r i m q c, setIncl E r o → Laws E P true r q c →
    level E P false true r i m → OrdinalRec.limitAt E i → FoundedOn E i →
    Countable (Members E i) →
    ∃ z e, accepts (fun k => E (D.ops.num k).val r) z ∧
      Data (page z 0) P D r i m e ∧
      (∀ x, bit (page z 0) (.predicate (e x)) ↔ E x.val r) ∧
      ∀ x y, lt (page z 0) (e x) (e y) ↔ At E true r c x.val y.val

end PC2D1.FND06.LevelCertificates.Certificate

namespace PC2D1.FND06.LevelCertificates.Certificate
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Birth TruthBits

structure Copy (w : RealCode) (f : ℕ → V) : Prop where
  inj : Set.InjOn f {x | dom w x}
  image : ∀ x, dom w x → ∀ z, z ∈ f x ↔ ∃ y, member w y x ∧ f y = z

variable (D : ℕ → Prop) (f : ℕ → V) (r : RealCode)

def setClause (N : V) (a : ℕ) (v h : Env) (t x y : ℕ) (p q : Prop)
    (allP : ℕ → Prop) :=
  (∃ b d, D b ∧ D d ∧ lookup a v h x b ∧ lookup a v h y d ∧
    ((t = 0 ∧ f b = f d) ∨ (t = 1 ∧ f b ∈ f d))) ∨
  (t = 2 ∧ ∃ b, D b ∧ (∃ k, f b = vn k ∧ r k) ∧ lookup a v h x b) ∨
  (t = 3 ∧ (p → q)) ∨
  (t = 4 ∧ ∀ b, D b → f b ∈ N → allP b)

private theorem smaller (t x y : ℕ) : x < Codes.node t x y ∧ y < Codes.node t x y :=
  ⟨Nat.lt_succ_of_le ((Nat.left_le_pair x y).trans (Nat.right_le_pair _ _)),
   Nat.lt_succ_of_le ((Nat.right_le_pair x y).trans (Nat.right_le_pair _ _))⟩

def setTruth (N : V) (a : ℕ) (v : Env) (c : ℕ) (h : Env) : Prop :=
  Codes.valid true h.length c ∧ ∃ t x y, ∃ _eq : Codes.node t x y = c,
    setClause D f r N a v h t x y (setTruth N a v x h) (setTruth N a v y h)
      (fun b => setTruth N a v x (h ++ [b]))
termination_by c
decreasing_by all_goals subst c; first | exact (smaller _ _ _).1 | exact (smaller _ _ _).2

def admissible (N : V) (c : ℕ) (v : Env) :=
  Codes.valid true 0 c ∧ ¬ (v.length + 1 < Codes.run .width 0 0 c) ∧
    ∀ b ∈ v, D b ∧ f b ∈ N

noncomputable def definedSet (N : V) (c : ℕ) (v : Env) : V :=
  ZFSet.range (fun b : {b // D b ∧ f b ∈ N ∧ setTruth D f r N b v c []} => f b.val)

def leastData (R : V → V → Prop) (N Y : V) (c : ℕ) (v : Env) :=
  admissible D f N c v ∧ definedSet D f r N c v = Y ∧
    ∀ l u, admissible D f N l u → definedSet D f r N l u = Y →
      ¬ precedes (fun a b => f a ∈ N ∧ f b ∈ N ∧ R (f a) (f b)) l u c v

def Segment (w : RealCode) (R : V → V → Prop) : Prop :=
  (∀ j n, stage w j n → (¬ ∃ k, index w k ∧ Birth.next w k j) →
    ∀ X : V, X ∈ f n ↔ ∃ k s, time w k j ∧ stage w k s ∧ X ∈ f s) ∧
  ∀ j l n d, stage w j n → stage w l d → Birth.next w j l →
    (∀ Y : V, Y ∈ f d ↔ ∃ c v, admissible D f (f n) c v ∧ definedSet D f r (f n) c v = Y) ∧
    ∀ X Y : V, X ∈ f d → Y ∈ f d →
      (R X Y ↔ (X ∈ f n ∧ (¬ Y ∈ f n ∨ R X Y)) ∨
        (¬ X ∈ f n ∧ ¬ Y ∈ f n ∧ ¬ X = Y ∧ ∃ k v l u,
          leastData D f r R (f n) X k v ∧ leastData D f r R (f n) Y l u ∧
          precedes (fun a b => f a ∈ f n ∧ f b ∈ f n ∧ R (f a) (f b)) k v l u))

def Expected.sound : Prop :=
  ∀ r z, accepts r z →
    let w := page z 0
    ∃ f R, Copy w f ∧ Segment (dom w) f r w R ∧
      (∀ x y, dom w x → dom w y → (lt w x y ↔ R (f x) (f y))) ∧
      (∀ x, dom w x → (bit w (.predicate x) ↔ ∃ k, f x = vn k ∧ r k)) ∧
      ∀ n, dom w n → ∀ a v c h, answers (page z 1) n a v c h ↔ setTruth (dom w) f r (f n) a v c h

end PC2D1.FND06.LevelCertificates.Certificate
