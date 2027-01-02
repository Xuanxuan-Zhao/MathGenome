import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_04
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_05
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_06

universe u
namespace PC2D1.FND04.TInterpret
open TheoryT SetFamilies SetTrees C04_04 C04_05
noncomputable section
open scoped Classical

structure Model where
  κ : Cardinal.{u}
  large : κ.IsInaccessible
  S : Constructor.{u}
  I : (d : TreeData S) → Term d.D
  J : (d : NatData.{u}) → Term d.D
  graft : ∀ {A : ZFSet.{u}} (B : Family A) (p : Polynomial B (Tree B)) (t : Tree B),
    Grafts B p t → S B ⟨p.1, SetTrees.encode B ∘ p.2⟩ = SetTrees.encode B t
  treeLaw : ∀ d, Solves d (I d)
  natLaw : ∀ d, NatSolves d (J d)

abbrev Values := List ZFSet.{u}
abbrev Argument := Values.{u} → Option ZFSet.{u}

/-- Open arguments receive their bound values in outermost-first order.
Only the required fibers are tested, including for empty domains. -/
inductive Step (m : Model.{u}) : Head → List Argument.{u} → ZFSet.{u} → Prop where
  | pi {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x)) :
      Step m .pi [r0,r1] (piSet A B)
  | cPi {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x)) :
      Step m .cPi [r0,r1] (piSet A B)
  | sigma {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x)) :
      Step m .sigma [r0,r1] (extend B)
  | cSigma {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x)) :
      Step m .cSigma [r0,r1] (extend B)
  | tree {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x)) :
      Step m .tree [r0,r1] (W B)
  | cTree {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x)) :
      Step m .cTree [r0,r1] (W B)
  | lam {r0 r1 r2 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A} {t : Term B}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x))
      (h2 : ∀ (x : A), r2 [x.val] = some ((t x).val)) :
      Step m .lam [r0,r1,r2] (termGraph (A := B) t)
  | app {r0 r1 r2 r3 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A} {f : ↥(piSet A B)} {a : ↥A}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x))
      (h2 : r2 [] = some (f.val))
      (h3 : r3 [] = some (a.val)) :
      Step m .app [r0,r1,r2,r3] ((eval A B f a).val)
  | pair {r0 r1 r2 r3 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A} {a : ↥A} {t : ↥(B a)}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x))
      (h2 : r2 [] = some (a.val))
      (h3 : r3 [] = some (t.val)) :
      Step m .pair [r0,r1,r2,r3] ((tag B a t).val)
  | fst {r0 r1 r2 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A} {v : ↥(extend B)}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x))
      (h2 : r2 [] = some (v.val)) :
      Step m .fst [r0,r1,r2] ((components B v).1.val)
  | snd {r0 r1 r2 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A} {v : ↥(extend B)}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x))
      (h2 : r2 [] = some (v.val)) :
      Step m .snd [r0,r1,r2] ((components B v).2.val)
  | ident {r0 r1 r2 : Argument.{u}}
      {A : ZFSet.{u}} {a : ↥A} {b : ↥A}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (a.val))
      (h2 : r2 [] = some (b.val)) :
      Step m .ident [r0,r1,r2] (idSet A a b)
  | cId {r0 r1 r2 : Argument.{u}}
      {A : ZFSet.{u}} {a : ↥A} {b : ↥A}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (a.val))
      (h2 : r2 [] = some (b.val)) :
      Step m .cId [r0,r1,r2] (idSet A a b)
  | refl {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {a : ↥A}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (a.val)) :
      Step m .refl [r0,r1] ((reflex A a).val)
  | based {r0 r1 r2 r3 r4 r5 : Argument.{u}}
      {A : ZFSet.{u}} {a : ↥A} {D : ∀ y : A, Family (idSet A a y)} {d : ↥(D a (reflex A a))} {b : ↥A} {q : ↥(idSet A a b)}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (a.val))
      (h2 : ∀ (y : A) (p : idSet A a y), r2 [y.val, p.val] = some (D y p))
      (h3 : r3 [] = some (d.val))
      (h4 : r4 [] = some (b.val))
      (h5 : r5 [] = some (q.val)) :
      Step m .based [r0,r1,r2,r3,r4,r5] ((based A a D d b q).val)
  | void :
      Step m .void [] (nilSet)
  | cVoid :
      Step m .cVoid [] (nilSet)
  | unit :
      Step m .unit [] (oneSet)
  | cUnit :
      Step m .cUnit [] (oneSet)
  | star :
      Step m .star [] (point.val)
  | nat :
      Step m .nat [] (N)
  | cNat :
      Step m .cNat [] (N)
  | zero :
      Step m .zero [] (C04_05.zero.val)
  | univ :
      Step m .univ [] (ZFSet.vonNeumann m.κ.ord)
  | el {r0 : Argument.{u}}
      {c : ↥(ZFSet.vonNeumann m.κ.ord)}
      (h0 : r0 [] = some (c.val)) :
      Step m .el [r0] (c.val)
  | plus {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {Y : ZFSet.{u}}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (Y)) :
      Step m .plus [r0,r1] (plusSet A Y)
  | cPlus {r0 r1 : Argument.{u}}
      {A : ZFSet.{u}} {Y : ZFSet.{u}}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (Y)) :
      Step m .cPlus [r0,r1] (plusSet A Y)
  | left {r0 r1 r2 : Argument.{u}}
      {A : ZFSet.{u}} {Y : ZFSet.{u}} {a : ↥A}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (Y))
      (h2 : r2 [] = some (a.val)) :
      Step m .left [r0,r1,r2] ((inject A Y (.inl a)).val)
  | right {r0 r1 r2 : Argument.{u}}
      {A : ZFSet.{u}} {Y : ZFSet.{u}} {y : ↥Y}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (Y))
      (h2 : r2 [] = some (y.val)) :
      Step m .right [r0,r1,r2] ((inject A Y (.inr y)).val)
  | succ {r0 : Argument.{u}}
      {n : ↥N}
      (h0 : r0 [] = some (n.val)) :
      Step m .succ [r0] ((C04_05.succ n).val)
  | abort {r0 r1 : Argument.{u}}
      {D : Family (nilSet)} {v : ↥(nilSet)}
      (h0 : ∀ (x : nilSet), r0 [x.val] = some (D x))
      (h1 : r1 [] = some (v.val)) :
      Step m .abort [r0,r1] ((absurdAt D v).val)
  | unitRec {r0 r1 r2 : Argument.{u}}
      {D : Family (oneSet)} {d : ↥(D point)} {v : ↥(oneSet)}
      (h0 : ∀ (x : oneSet), r0 [x.val] = some (D x))
      (h1 : r1 [] = some (d.val))
      (h2 : r2 [] = some (v.val)) :
      Step m .unitRec [r0,r1,r2] ((only D d v).val)
  | cases {r0 r1 r2 r3 r4 r5 : Argument.{u}}
      {A : ZFSet.{u}} {Y : ZFSet.{u}} {D : Family (plusSet A Y)} {l : ∀ x : A, ↥(D (inject A Y (.inl x)))} {r : ∀ y : Y, ↥(D (inject A Y (.inr y)))} {v : ↥(plusSet A Y)}
      (h0 : r0 [] = some (A))
      (h1 : r1 [] = some (Y))
      (h2 : ∀ (x : plusSet A Y), r2 [x.val] = some (D x))
      (h3 : ∀ (x : A), r3 [x.val] = some ((l x).val))
      (h4 : ∀ (y : Y), r4 [y.val] = some ((r y).val))
      (h5 : r5 [] = some (v.val)) :
      Step m .cases [r0,r1,r2,r3,r4,r5] ((copair A Y D l r v).val)
  | natRec {r0 r1 r2 r3 : Argument.{u}}
      {D : Family (N)} {z : ↥(D C04_05.zero)} {s : ∀ n : N, ↥(D n) → ↥(D (C04_05.succ n))} {v : ↥(N)}
      (h0 : ∀ (x : N), r0 [x.val] = some (D x))
      (h1 : r1 [] = some (z.val))
      (h2 : ∀ (n : N) (t : D n), r2 [n.val, t.val] = some ((s n t).val))
      (h3 : r3 [] = some (v.val)) :
      Step m .natRec [r0,r1,r2,r3] ((m.J ⟨D,z,s⟩ v).val)
  | sup {r0 r1 r2 r3 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A} {a : ↥A} {f : ↥(piSet (B a) (fun _ => W B))}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x))
      (h2 : r2 [] = some (a.val))
      (h3 : r3 [] = some (f.val)) :
      Step m .sup [r0,r1,r2,r3] ((m.S B ⟨a,eval (B a) (fun _ => W B) f⟩).val)
  | treeRec {r0 r1 r2 r3 r4 : Argument.{u}}
      {A : ZFSet.{u}} {B : Family A} {D : Family (W B)} {d : ∀ (x : A) (f : B x → W B), ((b : B x) → ↥(D (f b))) → ↥(D (m.S B ⟨x,f⟩))} {v : ↥(W B)}
      (h0 : r0 [] = some (A))
      (h1 : ∀ (x : A), r1 [x.val] = some (B x))
      (h2 : ∀ (x : W B), r2 [x.val] = some (D x))
      (h3 : ∀ (x : A) (f : B x → W B) (g : (b : B x) → ↥(D (f b))), r3 [x.val, graph (B x) (fun b => (f b).val), graph (B x) (fun b => (g b).val)] = some ((d x f g).val))
      (h4 : r4 [] = some (v.val)) :
      Step m .treeRec [r0,r1,r2,r3,r4] ((m.I ⟨A,B,D,fun p => d p.1 p.2⟩ v).val)

variable (m : Model.{u})

def dispatch (h : Head) (rs : List Argument.{u}) : Option ZFSet.{u} :=
  if p : ∃ z, Step m h rs z then some p.choose else none

/-- Accumulate the application spine and consume scopes one at a time. -/
def run : Expr → Values.{u} → Values.{u} → List Argument.{u} → Option ZFSet.{u}
  | .var i, ρ, [], [] => ρ[i]?
  | .atom h, _, [], rs => dispatch m h rs
  | .join e t, ρ, [], rs => run e ρ [] ((fun xs => run t ρ xs []) :: rs)
  | .scope e, ρ, x :: xs, [] => run e (x :: ρ) xs []
  | _, _, _, _ => none

def denote (ρ : Values.{u}) (e : Expr) := run m e ρ [] []

def pack : Values.{u} → ZFSet.{u}
  | [] => ∅
  | x :: xs => ZFSet.pair (pack xs) x

/-- A context set with its newest-first de Bruijn coordinates. -/
inductive Telescope : Ctx → (G : ZFSet.{u}) → (G → Values.{u}) → Prop where
  | nil : Telescope [] emptyContext (fun _ => [])
  | cons {Γ A G ρ} (B : Family G) : Telescope Γ G ρ →
      (∀ g, denote m (ρ g) A = some (B g)) →
      Telescope (A :: Γ) (extend B)
        (fun z => (components B z).2.val :: ρ (components B z).1)

def actuals (δ : Values.{u}) (ts : List Expr) := ts.mapM (denote m δ)

def substitution (δ : Values.{u}) (ts : List Expr) := (actuals m δ ts).map pack

namespace Expected
def existence : Prop := ∀ κ : Cardinal.{u}, κ.IsInaccessible → ∃ m : Model.{u}, m.κ = κ

def constructors : Prop := ∀ (m : Model.{u}) ρ h (ts : List Expr) z,
  denote m ρ (ts.foldl Expr.join (.atom h)) = some z ↔
    Step m h (ts.map fun t xs => run m t ρ xs []) z

def coordinates : Prop := ∀ (m : Model.{u}) Γ G ρ,
  Telescope m Γ G ρ → ∀ g : G, pack (ρ g) = g.val

def simultaneous : Prop := ∀ (m : Model.{u}) (ρ δ : Values.{u}) (σ : Nat → Expr),
  (∀ i x, ρ[i]? = some x → denote m δ (σ i) = some x) →
  ∀ e z, denote m ρ e = some z → denote m δ (subst σ e) = some z

def lists : Prop := ∀ (m : Model.{u}) δ ts ρ, actuals m δ ts = some ρ →
  substitution m δ ts = some (pack ρ) ∧
  (∀ x, actuals m (x :: δ) (extendSub ts) = some (x :: ρ) ∧
    substitution m (x :: δ) (extendSub ts) = some (ZFSet.pair (pack ρ) x)) ∧
  ∀ e z, denote m ρ e = some z → denote m δ (inst e ts) = some z

def codes : Prop := ∀ m : Model.{u}, let U := ZFSet.vonNeumann m.κ.ord
  nilSet ∈ U ∧ oneSet ∈ U ∧ N ∈ U ∧ ∀ A ∈ U,
    (∀ Y ∈ U, plusSet A Y ∈ U) ∧ (∀ a b : A, idSet A a b ∈ U) ∧
    ∀ B : Family A, (∀ x, B x ∈ U) → piSet A B ∈ U ∧ extend B ∈ U ∧ W B ∈ U

def denoteType := Model.{u} → Values.{u} → Expr → Option ZFSet.{u}
def substitutionType := Model.{u} → Values.{u} → List Expr → Option ZFSet.{u}
end Expected
end
end PC2D1.FND04.TInterpret

namespace PC2D1.FND04.TInterpret.Internal
open TCodes TCodes.Alphabet JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)
universe v
variable {M : Type v}

/-- Expression, packed point, bound inputs, pending argument closures, value. -/
abbrev Eval (M : Type v) := M → M → M → M → M → Prop
variable (c : Alphabet M) (R : Eval M)
def At (e ρ z : M) := R e ρ c.nil c.nil z
def More (x ρ y δ : M) := ∀ b a z, R x ρ b a z → R y δ b a z

/-- The structural interface needed from a dispatcher. The spine contains
closures so argument values can be requested at arbitrary binder inputs. -/
structure Machine : Prop where
  variableOnly : ∀ i ρ b a z, R (c.v i) ρ b a z → b = c.nil ∧ a = c.nil
  empty : ∀ i z, ¬ At c R (c.v i) c.nil z
  newest : ∀ ρ x z, At c R (c.v c.nil) (c.p ρ x) z ↔ x = z
  older : ∀ ρ x i z, At c R (c.v (c.p c.nil i)) (c.p ρ x) z ↔ At c R (c.v i) ρ z
  atom : ∀ i ρ δ, More R (c.atom i) ρ (c.atom i) δ
  join : ∀ x y ρ b a z, R (c.join x y) ρ b a z ↔
    b = c.nil ∧ R x ρ c.nil (c.p (c.p y ρ) a) z
  argument : ∀ x ρ y δ, More R x ρ y δ → ∀ f γ a z,
    R f γ c.nil (c.p (c.p x ρ) a) z → R f γ c.nil (c.p (c.p y δ) a) z
  scope : ∀ x ρ b a z, R (c.scope x) ρ b a z ↔
    a = c.nil ∧ ∃ v t, b = c.p v t ∧ R x (c.p ρ v) t c.nil z

/-- An internal certificate follows the substitution program. Its entries
are triples of program, old point and new point. -/
def Entry (E : M → M → Prop) (S s ρ δ : M) := E (c.p s (c.p ρ δ)) S

variable (E : M → M → Prop)
def Link (S s ρ δ : M) : Prop :=
  (s = c.shift c.nil ∧ (ρ = δ ∨ ρ = c.nil)) ∨
  (∃ k d x, s = c.shift (c.p c.nil k) ∧ δ = c.p d x ∧ Entry c E S (c.shift k) ρ d) ∨
  (∃ t r d x, s = c.lift t ∧ ρ = c.p r x ∧ δ = c.p d x ∧ Entry c E S t r d) ∨
  (∃ k, s = c.repl k c.nil ∧ Entry c E S (c.shift k) ρ δ) ∨
  (∃ k e l r x, s = c.repl k (c.p e l) ∧ ρ = c.p r x ∧ At c R e δ x ∧
    Entry c E S (c.repl k l) r δ)

def Matches (s ρ δ : M) : Prop :=
  ∃ S, Entry c E S s ρ δ ∧ ∀ t r d, Entry c E S t r d → Link c R E S t r d

def Invariant (j : M) : Prop :=
  (∀ s i x, j = c.applyS s i x → ∀ ρ δ, Matches c R E s ρ δ →
    ∀ z, At c R (c.v i) ρ z → At c R x δ z) ∧
  (∀ s x y, j = c.sub s x y → ∀ ρ δ, Matches c R E s ρ δ → More R x ρ y δ)

def Readable [Nonempty M] (E : M → M → Prop) (R : Eval M) : Prop :=
  ∀ {α : Type} (e r b a z : α), D E (fun s => R (s e) (s r) (s b) (s a) (s z))

def structural : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ R : Eval M, Machine c R →
  Readable E R →
  (∀ {α : Type} (i j k : α), D E (fun s => Matches c R E (s i) (s j) (s k))) ∧
  (∀ j, c.Accepted E j → Invariant c R E j) ∧
  (∀ δ, Matches c R E (c.repl c.nil c.nil) c.nil δ) ∧
  (∀ l ρ δ e x, Matches c R E (c.repl c.nil l) ρ δ → At c R e δ x →
    Matches c R E (c.repl c.nil (c.p e l)) (c.p ρ x) δ) ∧
  (∀ s ρ δ x, Matches c R E s ρ δ → Matches c R E (c.lift s) (c.p ρ x) (c.p δ x)) ∧
  ∀ l ρ δ e f z, Matches c R E (c.repl c.nil l) ρ δ →
    c.Accepted E (c.instanceOf e l f) → At c R e ρ z → At c R f δ z

/- A local evaluation rule relates an encoded request with its result
to a set of subsidiary evaluation facts. This permits unbounded branching
over a family in the model, including domains as large as the universe. -/
variable (F : M → M → Prop)
def Supports (S : M) : Prop :=
  ∀ B, (∃ x, E x S ∧ E x B) → ∃ x, E x S ∧ E x B ∧
    ∃ A, F x A ∧ ∀ y, E y A → E y S ∧ ¬ E y B

def Generated (x : M) := ∃ S, E x S ∧ Supports E F S

def recursion : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ F : M → M → Prop, Reflection.Def₂ E F →
    D E (fun s : Unit → M => Generated E F (s ())) ∧
    (∀ x, Generated E F x ↔ ∃ A, F x A ∧ ∀ y, E y A → Generated E F y) ∧
    ∀ P : M → Prop, D E (fun s : Unit → M => P (s ())) →
      (∀ x A, F x A → (∀ y, E y A → P y) → P x) → ∀ x, Generated E F x → P x

def fact (e r b a z : M) := c.p e (c.p r (c.p b (c.p a z)))
def evaluate : Eval M := fun e r b a z => Generated E F (fact c e r b a z)

def graphLaw : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ F : M → M → Prop, Reflection.Def₂ E F →
    Readable E (evaluate c E F) ∧
    ∀ e G, (∀ r, E r G → ∃! z, At c (evaluate c E F) e r z) →
      ∃! f, graphOn E f G ∧ ∀ r z, graphValue E f r z → At c (evaluate c E F) e r z

/-- A head rule sees only the head index, spine, result and required
evaluation facts. Its arguments carry their own environments. -/
abbrev HeadRule (M : Type v) := M → M → M → M → Prop
variable (H : HeadRule M)

def Local (e r b a z S : M) :=
  (∃ t, e = c.v c.nil ∧ r = c.p t z ∧ b = c.nil ∧ a = c.nil) ∨
  (∃ i t x, e = c.v (c.p c.nil i) ∧ r = c.p t x ∧ b = c.nil ∧ a = c.nil ∧
    E (fact c (c.v i) t c.nil c.nil z) S) ∨
  (∃ i, e = c.atom i ∧ b = c.nil ∧ H i a z S) ∨
  (∃ x y, e = c.join x y ∧ b = c.nil ∧ E (fact c x r c.nil (c.p (c.p y r) a) z) S) ∨
  (∃ x w t, e = c.scope x ∧ a = c.nil ∧ b = c.p w t ∧ E (fact c x (c.p r w) t c.nil z) S)

def Rule (j S : M) :=
  ∃ e r b a z, j = fact c e r b a z ∧ Local c E H e r b a z S

def interpret := evaluate c E (Rule c E H)

def HeadD [Nonempty M] :=
  ∀ {α : Type} (i a z S : α), D E (fun s => H (s i) (s a) (s z) (s S))

def Fires (i a z : M) :=
  ∃ S, H i a z S ∧ ∀ y, E y S → Generated E (Rule c E H) y

def Change (a a' : M) :=
  ∃ S, E (c.p a a') S ∧ ∀ t u, E (c.p t u) S → t = u ∨
    ∃ x r y d l k, t = c.p (c.p x r) l ∧ u = c.p (c.p y d) k ∧
      More R x r y d ∧ E (c.p l k) S

def engine : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ H : HeadRule M, HeadD E H →
    Readable E (interpret c E H) ∧
    (∀ i r b a z, interpret c E H (c.atom i) r b a z ↔ b = c.nil ∧ Fires c E H i a z) ∧
    ((∀ i a a' z, Change c (interpret c E H) E a a' →
      Fires c E H i a z → Fires c E H i a' z) → Machine c (interpret c E H))

/-- Parameterized by any internal set, hence also by the internal rank
segment at an inaccessible. These two reserved heads override H. -/
def withUniverse (U : M) : HeadRule M := fun i a z S =>
  (i = c.n 26 ∧ a = c.nil ∧ z = U) ∨
  (i = c.n 27 ∧ ∃ e r, a = c.p (c.p e r) c.nil ∧ E z U ∧
    E (fact c e r c.nil c.nil z) S) ∨
  (i ≠ c.n 26 ∧ i ≠ c.n 27 ∧ H i a z S)

def decoding : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ H : HeadRule M, HeadD E H → ∀ U,
  let K := withUniverse c E H U
  let R := interpret c E K
  HeadD E K ∧ Readable E R ∧
  (∀ r z, At c R (c.atom (c.encHead .univ)) r z ↔ z = U) ∧
  (∀ r e z, At c R (c.join (c.atom (c.encHead .el)) e) r z ↔ E z U ∧ At c R e r z) ∧
  ((∀ i, i ≠ c.n 26 → i ≠ c.n 27 → ∀ a a' z, Change c R E a a' →
    Fires c E K i a z → Fires c E K i a' z) → Machine c R)

open SetFamilies

/-- Set operations for the model's own graphs. -/
def ProductSet (A B P : M) := ∀ f, E f P ↔ IsTerm E A B f
def EitherSet (zero one A B P : M) := ∀ z, E z P ↔
  (∃ x, E x A ∧ kuratowski E zero x z) ∨ ∃ y, E y B ∧ kuratowski E one y z
def EqualSet (zero a b P : M) := ∀ z, E z P ↔ a = b ∧ z = zero

def Word (o X w : M) := ∃ n, E n o ∧ Omega.finiteSeq E X n w
def NodeAt (t w : M) := ∃ a, graphValue E t w a
def Edge (w e v : M) := ∃ n, graphOn E w n ∧ Omega.appended E w n e v

/-- X is the total space of the branch family. A tree is represented
by its actual graph on finite ordinal words. The marked part in the last
clause is an arbitrary set of the ambient model. -/
def TreeGraph (zero o A B X t : M) :=
  (∀ z, E z t → ∃ w a, Word E o X w ∧ E a A ∧ kuratowski E w a z) ∧
  NodeAt E t zero ∧
  (∀ w a b, graphValue E t w a → graphValue E t w b → a = b) ∧
  (∀ w u, NodeAt E t w → Word E o X u → setIncl E u w → NodeAt E t u) ∧
  (∀ w a e v, graphValue E t w a → Edge E w e v →
    (NodeAt E t v ↔ ∃ Y b, graphValue E B a Y ∧ E b Y ∧ kuratowski E a b e)) ∧
  ∀ S, (∃ w, E w S ∧ NodeAt E t w) → ∃ w, E w S ∧ NodeAt E t w ∧
    ∀ e v, Edge E w e v → NodeAt E t v → ¬ E v S

def TreeSet (zero o A B W : M) :=
  ∃ X, IsExtension E A B X ∧ ∀ t, E t W ↔ TreeGraph E zero o A B X t

def Constructions (zero one o : M) (P : M → Prop) :=
  P zero ∧ P one ∧ P o ∧
  (∀ a b, ∃! I, EqualSet E zero a b I ∧ P I) ∧
  (∀ A B, P A → P B → ∃! Y, EitherSet E zero one A B Y ∧ P Y) ∧
  ∀ A B, P A → IsFamily E A B → (∀ x Y, graphValue E B x Y → P Y) →
    P B ∧ (∃! Y, IsExtension E A B Y ∧ P Y) ∧
    (∃! Y, ProductSet E A B Y ∧ P Y) ∧ (∃! Y, TreeSet E zero o A B Y ∧ P Y)

def rankStage [Nonempty M] (κ U : M) :=
  ∃ r q : Core.ClassRec.Rel 0,
    hierarchy E (instanceRel E r Fin.elim0) (instanceRel E q Fin.elim0) ∧
    instanceRel E q Fin.elim0 κ U

def internalTypes : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  Core.satisfies E Core.choiceAx default → ∀ {α : Type} (s : α → M) (i : α),
  Core.satisfies E (Core.stronglyInaccessible i) s → ∀ c : Alphabet M, Realizes E c →
  ∃ U one o, rankStage E (s i) U ∧ Core.transSet E U ∧
    (∀ x, E x one ↔ x = c.nil) ∧ Omega.leastInductive E o ∧
    Constructions E c.nil one o (fun _ => True) ∧
    Constructions E c.nil one o (fun x => E x U)

/-- A finite constructor program processes the pending closures in order.
The graph instruction reads a whole internal family at once. In unary mode
the keys are individual values, otherwise they are lists of bound inputs. -/
inductive Program (M : Type v) where
  | finish (output : M → Prop)
  | skip (tail : Program M)
  | read (tail : M → Program M)
  | family (unary : Bool) (A : M) (tail : M → Program M)
  | derive (Q : M → Prop) (tail : M → Program M)

def UniqueAt (Q : M → Prop) (z : M) := Q z ∧ ∀ y, Q y → y = z
def boundInput (unary : Bool) (x : M) := if unary then c.p x c.nil else x

def Execute (Q : M → Prop) : Program M → M → M → Prop
  | .finish out, a, z => a = c.nil ∧ UniqueAt out z
  | .skip t, a, z => ∃ x r l, a = c.p (c.p x r) l ∧ Execute Q t l z
  | .read t, a, z => ∃ x r l y, a = c.p (c.p x r) l ∧
      Q (fact c x r c.nil c.nil y) ∧ Execute Q (t y) l z
  | .family u A t, a, z => ∃ x r l f, a = c.p (c.p x r) l ∧ graphOn E f A ∧
      (∀ i y, graphValue E f i y → Q (fact c x r (boundInput c u i) c.nil y)) ∧
      Execute Q (t f) l z
  | .derive p t, a, z => ∃ y, UniqueAt p y ∧ Execute Q (t y) a z

def instructions (n : Nat) (T : Nat → Program M) : HeadRule M :=
  fun i a z S => ∃ j : Fin n, i = c.n j.val ∧ Execute c E (fun x => E x S) (T j.val) a z

def Functional := ∀ e r b a z w, R e r b a z → R e r b a w → z = w

def programLaw : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ n T,
  let H := instructions c E n T
  HeadD E H →
  let R := interpret c E H
  Machine c R ∧ Readable E R ∧ Functional R ∧
  (∀ (j : Fin n) r a z, R (c.atom (c.n j.val)) r c.nil a z ↔
    Execute c E (Generated E (Rule c E H)) (T j.val) a z) ∧
  ∀ s x y r d, c.Accepted E (c.sub s x y) → Matches c R E s r d → More R x r y d

def NatInputs (o D S : M) := ∀ l, E l S ↔ ∃ n Y y,
  E n o ∧ graphValue E D n Y ∧ E y Y ∧ l = c.p n (c.p y c.nil)

def NatAnswer (o D base step n z : M) := ∃ f, IsTerm E o D f ∧
  graphValue E f c.nil base ∧ graphValue E f n z ∧
  ∀ i j x y, Omega.nextSet E i j → graphValue E f i x → graphValue E f j y →
    graphValue E step (c.p i (c.p x c.nil)) y

def Branches (B W a f : M) := ∃ Y, graphValue E B a Y ∧ graphOn E f Y ∧
  ∀ b t, graphValue E f b t → E t W

/-- Prepending an edge to a word shifts every old graph entry by one. -/
def PrependWord (zero e w v : M) := (∃ n, graphOn E w n) ∧ ∀ p, E p v ↔ kuratowski E zero e p ∨
  ∃ i j x, graphValue E w i x ∧ Omega.nextSet E i j ∧ kuratowski E j x p

def Graft (zero B W a f t : M) :=
  Branches E B W a f ∧ E t W ∧ graphValue E t zero a ∧
  ∀ b s e w v y, graphValue E f b s → kuratowski E a b e → PrependWord E zero e w v →
    (graphValue E s w y ↔ graphValue E t v y)

def TreeInputs (B W D S : M) := ∀ l, E l S ↔ ∃ a f g Y,
  Branches E B W a f ∧ graphValue E B a Y ∧ graphOn E g Y ∧
  (∀ b t X y, graphValue E f b t → graphValue E D t X → graphValue E g b y → E y X) ∧
  l = c.p a (c.p f (c.p g c.nil))

def TreeAnswer (B W D step t z : M) := ∃ I, IsTerm E W D I ∧ graphValue E I t z ∧
  ∀ a f w y, Graft E c.nil B W a f w → graphValue E I w y →
    ∃ g, isComposite E f I g ∧ graphValue E step (c.p a (c.p f (c.p g c.nil))) y

def constResult (x : M) : Program M := .finish (fun z => z = x)

def dependent (k : M → M → Program M) : Program M :=
  .read fun A => .family true A (k A)

/-- Indices follow TCodes.Alphabet.encHead. Code formation shares
the very same programs as type formation. -/
def table (U one o : M) : Nat → Program M
  | 0 | 32 => dependent fun A B => .finish (ProductSet E A B)
  | 1 | 33 => dependent fun A B => .finish (IsExtension E A B)
  | 2 | 34 => dependent fun A B => .finish (TreeSet E c.nil o A B)
  | 3 => dependent fun A _ => .family true A constResult
  | 4 => dependent fun _ _ => .read fun f => .read fun x => .finish (graphValue E f x)
  | 5 => dependent fun _ _ => .read fun a => .read fun b => constResult (c.p a b)
  | 6 => dependent fun _ _ => .read fun v => .finish fun x => ∃ y, v = c.p x y
  | 7 => dependent fun _ _ => .read fun v => .finish fun y => ∃ x, v = c.p x y
  | 8 | 35 => .read fun _ => .read fun a => .read fun b => .finish (EqualSet E c.nil a b)
  | 9 => .read fun _ => .read fun _ => constResult c.nil
  | 10 => .read fun _ => .read fun a => .skip <| .read fun d =>
      .read fun b => .read fun p => .finish fun z => b = a ∧ p = c.nil ∧ z = d
  | 11 | 13 | 18 | 28 => constResult c.nil
  | 12 | 29 => constResult one
  | 14 | 31 => .read fun A => .read fun B => .finish (EitherSet E c.nil one A B)
  | 15 => .read fun _ => .read fun _ => .read fun a => constResult (c.p c.nil a)
  | 16 => .read fun _ => .read fun _ => .read fun b => constResult (c.p one b)
  | 17 | 30 => constResult o
  | 19 => .read fun n => .finish (Omega.nextSet E n)
  | 20 => .skip <| .read fun v => .finish fun _ => E v c.nil
  | 21 => .family true one fun _ => .read fun d => .read fun v =>
      .finish fun z => v = c.nil ∧ z = d
  | 22 => .read fun A => .read fun B => .derive (EitherSet E c.nil one A B) fun X =>
      .family true X fun _ => .family true A fun l => .family true B fun r =>
      .read fun v => .finish fun z =>
        (∃ x, v = c.p c.nil x ∧ graphValue E l x z) ∨ (∃ y, v = c.p one y ∧ graphValue E r y z)
  | 23 => .family true o fun D => .read fun base => .derive (NatInputs c E o D) fun S =>
      .family false S fun step => .read fun n => .finish (NatAnswer c E o D base step n)
  | 24 => dependent fun A B => .derive (TreeSet E c.nil o A B) fun W =>
      .read fun a => .read fun f => .finish (Graft E c.nil B W a f)
  | 25 => dependent fun A B => .derive (TreeSet E c.nil o A B) fun W =>
      .family true W fun D => .derive (TreeInputs c E B W D) fun S =>
      .family false S fun step => .read fun t => .finish (TreeAnswer c E B W D step t)
  | 26 => constResult U
  | 27 => .read fun x => .finish fun z => E x U ∧ z = x
  | _ => .finish fun _ => False

def heads (U one o : M) := instructions c E 36 (table c E U one o)
def evalT (U one o : M) := interpret c E (heads c E U one o)

def semantics : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ U one o,
  let R := evalT c E U one o
  Machine c R ∧ Readable E R ∧ Functional R ∧
  (∀ (j : Fin 36) r a z, R (c.atom (c.n j.val)) r c.nil a z ↔
    Execute c E (Generated E (Rule c E (heads c E U one o))) (table c E U one o j.val) a z) ∧
  (∀ s x y r d, c.Accepted E (c.sub s x y) → Matches c R E s r d → More R x r y d) ∧
  (∀ r z, At c R (c.atom (c.encHead .univ)) r z ↔ z = U) ∧
  (∀ r e z, At c R (c.join (c.atom (c.encHead .el)) e) r z ↔ E z U ∧ At c R e r z)

def FoldStep (base : M) (J : HeadRule M) (d j S : M) :=
  j = c.p c.nil base ∨ ∃ x l y z, j = c.p (c.p x l) z ∧ E (c.p l y) S ∧ J d x y z

def Fold (base : M) (J : HeadRule M) (d l z : M) :=
  Generated E (FoldStep c E base J d) (c.p l z)

def ExtendBy (_d e G X : M) :=
  ∃ B, IsExtension E G B X ∧ ∀ r z, graphValue E B r z → At c R e r z
def PairBy (d e r z : M) :=
  ∃ x, At c R e d x ∧ z = c.p r x

def ContextSet (one g G : M) := Fold c E one (ExtendBy c R E) c.nil g G
def ListValue (d l z : M) := Fold c E c.nil (PairBy c R) d l z

def MapsList (H G l f : M) :=
  IsMap E H G f ∧ ∀ d r, graphValue E f d r → ListValue c R E d l r

def telescopeLaws : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ U one o,
  let R := evalT c E U one o
  let C := ContextSet c R E one
  let L := ListValue c R E
  (∀ {α : Type} (g G : α), D E (fun s => C (s g) (s G))) ∧
  (∀ {α : Type} (d l r : α), D E (fun s => L (s d) (s l) (s r))) ∧
  (∀ g G X, C g G → C g X → G = X) ∧
  (∀ d l r t, L d l r → L d l t → r = t) ∧
  (∀ G, C c.nil G ↔ G = one) ∧
  (∀ g e X, C (c.p e g) X ↔ ∃ G, C g G ∧ ExtendBy c R E c.nil e G X) ∧
  (∀ g G e, C g G → (∀ r, E r G → ∃ z, At c R e r z) → ∃! X, C (c.p e g) X) ∧
  (∀ d r, L d c.nil r ↔ r = c.nil) ∧
  (∀ d l e z, L d (c.p e l) z ↔ ∃ r x, L d l r ∧ At c R e d x ∧ z = c.p r x) ∧
  (∀ H G l, (∀ d, E d H → ∃ r, L d l r ∧ E r G) → ∃! f, MapsList c R E H G l f) ∧
  ∀ d l r, L d l r → Matches c R E (c.repl c.nil l) r d ∧
    (∀ x, Matches c R E (c.lift (c.repl c.nil l)) (c.p r x) (c.p d x)) ∧
    ∀ e y z, c.Accepted E (c.instanceOf e l y) → At c R e r z → At c R y d z

def CaseValue (one l r v z : M) :=
  (∃ x, v = c.p c.nil x ∧ graphValue E l x z) ∨
  (∃ y, v = c.p one y ∧ graphValue E r y z)

def NatStep (o D base step : M) :=
  graphOn E D o ∧ (∃ X, graphValue E D c.nil X ∧ E base X) ∧
  (∃ S, NatInputs c E o D S ∧ graphOn E step S) ∧
  ∀ i j x y X, Omega.nextSet E i j → graphValue E D j X →
    graphValue E step (c.p i (c.p x c.nil)) y → E y X

def TreeStep (B W D step : M) :=
  graphOn E D W ∧ (∃ S, TreeInputs c E B W D S ∧ graphOn E step S) ∧
  ∀ a f g t y X, Graft E c.nil B W a f t → graphValue E D t X →
    graphValue E step (c.p a (c.p f (c.p g c.nil))) y → E y X

/-- Input conditions for primitive operations. In particular there is no
output hypothesis for a dependent product, tree set or recursor. -/
inductive BasicOp (one o : M) : (M → Prop) → Prop where
  | value (x) : BasicOp one o (fun z => z = x)
  | pi {A B} : graphOn E B A → BasicOp one o (ProductSet E A B)
  | sigma {A B} : graphOn E B A → BasicOp one o (IsExtension E A B)
  | trees {A B} : graphOn E B A → BasicOp one o (TreeSet E c.nil o A B)
  | application {A f x} : graphOn E f A → E x A → BasicOp one o (graphValue E f x)
  | first (x y) : BasicOp one o (fun z => ∃ w, c.p x y = c.p z w)
  | second (x y) : BasicOp one o (fun z => ∃ w, c.p x y = c.p w z)
  | identity (a b) : BasicOp one o (EqualSet E c.nil a b)
  | based (a b p d : M) : b = a → p = c.nil → BasicOp one o (fun z => b = a ∧ p = c.nil ∧ z = d)
  | sum (A B) : BasicOp one o (EitherSet E c.nil one A B)
  | succ {n} : E n o → BasicOp one o (Omega.nextSet E n)
  | unit (v d) : v = c.nil → BasicOp one o (fun z => v = c.nil ∧ z = d)
  | cases {A B X l r v} : EitherSet E c.nil one A B X → graphOn E l A → graphOn E r B →
      E v X → BasicOp one o (CaseValue c E one l r v)
  | el {x U} : E x U → BasicOp one o (fun z => E x U ∧ z = x)

inductive RecursiveOp (o : M) : (M → Prop) → Prop where
  | natDomain {D} : graphOn E D o → RecursiveOp o (NatInputs c E o D)
  | nat {D base step n} : NatStep c E o D base step → E n o →
      RecursiveOp o (NatAnswer c E o D base step n)
  | node {A B W a f} : TreeSet E c.nil o A B W → Branches E B W a f →
      RecursiveOp o (Graft E c.nil B W a f)
  | treeDomain {A B W D} : TreeSet E c.nil o A B W → graphOn E D W →
      RecursiveOp o (TreeInputs c E B W D)
  | tree {A B W D step t} : TreeSet E c.nil o A B W → TreeStep c E B W D step → E t W →
      RecursiveOp o (TreeAnswer c E B W D step t)

def Admissible (one o : M) (p : M → Prop) := BasicOp c E one o p ∨ RecursiveOp c E o p

/-- At a family instruction, evaluation is required pointwise. The
continuation must work for the graph with those entries. -/
def Ready (P : (M → Prop) → Prop) : Program M → M → Prop
  | .finish out, _a => _a = c.nil ∧ P out
  | .skip t, a => ∃ x r l, a = c.p (c.p x r) l ∧ Ready P t l
  | .read t, a => ∃ x r l y, a = c.p (c.p x r) l ∧ At c R x r y ∧ Ready P (t y) l
  | .family u A t, a => ∃ x r l, a = c.p (c.p x r) l ∧
      (∀ i, E i A → ∃ y, R x r (boundInput c u i) c.nil y) ∧
      ∀ f, graphOn E f A → (∀ i y, graphValue E f i y → R x r (boundInput c u i) c.nil y) →
        Ready P (t f) l
  | .derive p t, a => P p ∧ ∀ y, p y → Ready P (t y) a

def TotalFor (U one o : M) (P : (M → Prop) → Prop) :=
  ∀ (j : Fin 36) r a, Ready c (evalT c E U one o) E P (table c E U one o j.val) a →
    ∃! z, evalT c E U one o (c.atom (c.n j.val)) r c.nil a z

def basicTotality : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ U one o,
  (∀ x, E x one ↔ x = c.nil) → Omega.leastInductive E o →
    (∀ Q, BasicOp c E one o Q → ∃! z, Q z) ∧ TotalFor c E U one o (BasicOp c E one o)

def totality : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  Core.satisfies E Core.choiceAx default → ∀ {α : Type} (s : α → M) (i : α),
  Core.satisfies E (Core.stronglyInaccessible i) s → ∀ c : Alphabet M, Realizes E c →
  ∃ U one o, rankStage E (s i) U ∧ Core.transSet E U ∧
    (∀ x, E x one ↔ x = c.nil) ∧ Omega.leastInductive E o ∧
    Constructions E c.nil one o (fun _ => True) ∧
    Constructions E c.nil one o (fun x => E x U) ∧
    (∀ Q, Admissible c E one o Q → ∃! z, Q z) ∧ TotalFor c E U one o (Admissible c E one o)

def codeHeads : List (Fin 36 × Fin 36) :=
  [(28,11),(29,12),(30,17),(31,14),(32,0),(33,1),(34,2),(35,8)]

def codeLaws : Prop := ∀ {M : Type v} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ c : Alphabet M, Realizes E c → ∀ U one o,
  let R := evalT c E U one o
  ∀ i j, (i,j) ∈ codeHeads → ∀ r a z,
    (R (c.atom (c.n i.val)) r c.nil a z ↔ R (c.atom (c.n j.val)) r c.nil a z) ∧
    ∀ l : List M, a = c.seq (l.map fun x => c.p x r) → E z U →
      (At c R (c.join (c.atom (c.encHead .el)) (l.foldl c.join (c.atom (c.n i.val)))) r z ↔
        At c R (l.foldl c.join (c.atom (c.n j.val))) r z)

def evaluationType := ∀ {M : Type v}, Alphabet M → (M → M → Prop) → M → M → M → Eval M
def contextType := ∀ {M : Type v}, Alphabet M → Eval M → (M → M → Prop) → M → M → M → Prop
def listType := ∀ {M : Type v}, Alphabet M → Eval M → (M → M → Prop) → M → M → M → Prop
end PC2D1.FND04.TInterpret.Internal
