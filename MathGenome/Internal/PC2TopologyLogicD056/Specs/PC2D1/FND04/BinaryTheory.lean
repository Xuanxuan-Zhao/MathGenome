import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HA

/-! FND-04 D01. Two-sorted intuitionistic arithmetic with even subsequences. -/
namespace PC2D1.FND04.BinaryTheory

inductive Kind where
  | num
  | seq
  deriving DecidableEq

abbrev Name := Kind × Nat

inductive Tm : Kind → Type where
  | var {k} (x : Nat) : Tm k
  | arith {n} (op : Arithmetic.Op n) (args : Fin n → Tm .num) : Tm .num
  | apply (a : Tm .seq) (t : Tm .num) : Tm .num
  | even (a : Tm .seq) : Tm .seq

inductive Form where
  | equal {k} (s t : Tm k)
  | bot
  | conj (A B : Form)
  | disj (A B : Form)
  | imp (A B : Form)
  | all (k : Kind) (x : Nat) (A : Form)
  | ex (k : Kind) (x : Nat) (A : Form)

def Form.neg (A : Form) := A.imp .bot

def liftTerm : Arithmetic.Tm [] → Tm .num
  | .var x => .var x
  | .func f ts => .arith f fun i => liftTerm (ts i)

def liftForm : HA.Form [] → Form
  | .atom r _ => Fin.elim0 r.val
  | .equal _ s t => .equal (liftTerm s) (liftTerm t)
  | .bot => .bot
  | .conj A B => .conj (liftForm A) (liftForm B)
  | .disj A B => .disj (liftForm A) (liftForm B)
  | .imp A B => .imp (liftForm A) (liftForm B)
  | .all x A => .all .num x (liftForm A)
  | .ex x A => .ex .num x (liftForm A)

def numeral (n : Nat) := liftTerm (Arithmetic.numeral n)
def succ (t : Tm .num) : Tm .num := .arith .succ fun _ => t
def add (s t : Tm .num) : Tm .num := .arith .add fun i => if i.val = 0 then s else t
def mul (s t : Tm .num) : Tm .num := .arith .mul fun i => if i.val = 0 then s else t

def Tm.fv : {k : Kind} → Tm k → Finset Name
  | k, .var x => {(k,x)}
  | _, .arith _ ts => Finset.univ.biUnion fun i => (ts i).fv
  | _, .apply a t => a.fv ∪ t.fv
  | _, .even a => a.fv

def Form.fv : Form → Finset Name
  | .equal s t => s.fv ∪ t.fv
  | .bot => ∅
  | .conj A B | .disj A B | .imp A B => A.fv ∪ B.fv
  | .all k x A | .ex k x A => A.fv.erase (k,x)

abbrev Sub := (k : Kind) → Nat → Tm k

def update (σ : Sub) {k : Kind} (x : Nat) (t : Tm k) : Sub :=
  fun j y => if h : k = j then if x = y then h ▸ t else σ j y else σ j y

def Tm.subst (σ : Sub) : {k : Kind} → Tm k → Tm k
  | k, .var x => σ k x
  | _, .arith f ts => .arith f fun i => (ts i).subst σ
  | _, .apply a t => .apply (a.subst σ) (t.subst σ)
  | _, .even a => .even (a.subst σ)

/-- Avoid every free name in the images of unbound variables, including
sequence parameters occurring inside substituted numerical terms. -/
def binderName (σ : Sub) (k : Kind) (x : Nat) (A : Form) : Nat :=
  let used := (A.fv.erase (k,x)).biUnion fun p => (σ p.1 p.2).fv
  if (k,x) ∈ used then used.sup Prod.snd + 1 else x

def Form.subst (σ : Sub) : Form → Form
  | .equal s t => .equal (s.subst σ) (t.subst σ)
  | .bot => .bot
  | .conj A B => .conj (A.subst σ) (B.subst σ)
  | .disj A B => .disj (A.subst σ) (B.subst σ)
  | .imp A B => .imp (A.subst σ) (B.subst σ)
  | .all k x A =>
    let y := binderName σ k x A
    .all k y (A.subst (update σ x (.var (k := k) y)))
  | .ex k x A =>
    let y := binderName σ k x A
    .ex k y (A.subst (update σ x (.var (k := k) y)))

def Form.inst (A : Form) {k : Kind} (x : Nat) (t : Tm k) :=
  A.subst (update (fun _ => Tm.var) x t)

/-- Odd codes identify the nearest binding position in the mixed stack.
Even codes retain free names. Term indices retain the sort. -/
def leaf (Γ : List Name) : Sub := fun k x =>
  .var (if (k,x) ∈ Γ then 2 * Γ.idxOf (k,x) + 1 else 2 * x)

def Form.alphaCode : Form → List Name → Form
  | .equal s t, Γ => .equal (s.subst (leaf Γ)) (t.subst (leaf Γ))
  | .bot, _ => .bot
  | .conj A B, Γ => .conj (A.alphaCode Γ) (B.alphaCode Γ)
  | .disj A B, Γ => .disj (A.alphaCode Γ) (B.alphaCode Γ)
  | .imp A B, Γ => .imp (A.alphaCode Γ) (B.alphaCode Γ)
  | .all k x A, Γ => .all k 0 (A.alphaCode ((k,x)::Γ))
  | .ex k x A, Γ => .ex k 0 (A.alphaCode ((k,x)::Γ))

def Form.Alpha (A B : Form) := A.alphaCode [] = B.alphaCode []

def closeSort (k : Kind) (A : Form) : Form :=
  let xs := (A.fv.filter fun p => p.1 = k).image Prod.snd
  (xs.sort (· ≤ ·)).foldr (.all k) A

def inductionAxiom (x : Nat) (A : Form) : Form :=
  closeSort .seq (closeSort .num
    (.imp (.conj (A.inst x (numeral 0))
      (.all .num x (.imp A (A.inst x (succ (.var x)))))) (.all .num x A)))

def evenAxiom : Form :=
  let a : Tm .seq := .var 0
  let n : Tm .num := .var 0
  .all .seq 0 (.all .num 0 (.equal (a.even.apply n) (a.apply (mul n (numeral 2)))))

def rangeAxiom : Form :=
  let t := Tm.apply (.var 0) (.var 0)
  .all .seq 0 (.all .num 0 (.disj (.equal t (numeral 0)) (.equal t (numeral 1))))

def extAxiom : Form :=
  let a : Tm .seq := .var 0
  let b : Tm .seq := .var 1
  .all .seq 0 (.all .seq 1 (.imp
    (.all .num 0 (.equal (a.apply (.var 0)) (b.apply (.var 0)))) (.equal a b)))

def axioms : Set Form :=
  {B | B ∈ (HA.basic []).map liftForm ∨ B = evenAxiom ∨ B = rangeAxiom ∨
    B = extAxiom ∨ ∃ x A, B = inductionAxiom x A}

abbrev Context := List (Nat × Form)
def Available (i : Nat) (Γ : Context) := i ∉ Γ.map Prod.fst
def Fresh (k : Kind) (a : Nat) (Γ : Context) := ∀ h ∈ Γ, (k,a) ∉ h.2.fv

/-- Labelled finite proofs with their conclusion and available context as indices. -/
inductive Proof : Context → Form → Type where
  | hyp {Γ A} (i : Nat) : (i,A) ∈ Γ → Proof Γ A
  | pair {Γ A B} : Proof Γ A → Proof Γ B → Proof Γ (.conj A B)
  | fst {Γ A B} : Proof Γ (.conj A B) → Proof Γ A
  | snd {Γ A B} : Proof Γ (.conj A B) → Proof Γ B
  | inl {Γ A B} : Proof Γ A → Proof Γ (.disj A B)
  | inr {Γ A B} : Proof Γ B → Proof Γ (.disj A B)
  | split {Γ A B C i j} : Proof Γ (.disj A B) →
      Available i Γ → Proof ((i,A)::Γ) C →
      Available j Γ → Proof ((j,B)::Γ) C → Proof Γ C
  | lam {Γ i A B} : Available i Γ → Proof ((i,A)::Γ) B → Proof Γ (.imp A B)
  | app {Γ A B} : Proof Γ (.imp A B) → Proof Γ A → Proof Γ B
  | abort {Γ C} : Proof Γ .bot → Proof Γ C
  | gen {Γ k x A a} : Fresh k a Γ → (k,a) ∉ (Form.all k x A).fv →
      Proof Γ (A.inst x (.var (k := k) a)) → Proof Γ (.all k x A)
  | spec {Γ k x A} (t : Tm k) : Proof Γ (.all k x A) → Proof Γ (A.inst x t)
  | pack {Γ k x A} (t : Tm k) : Proof Γ (Form.inst A x t) → Proof Γ (.ex k x A)
  | unpack {Γ k x A a i C} : Proof Γ (.ex k x A) → Fresh k a Γ →
      (k,a) ∉ (Form.ex k x A).fv → (k,a) ∉ Form.fv C → Available i Γ →
      Proof ((i,A.inst x (.var (k := k) a))::Γ) C → Proof Γ C
  | refl {Γ k} (t : Tm k) : Proof Γ (.equal t t)
  | replace {Γ k x A} {s t : Tm k} : Proof Γ (.equal s t) →
      Proof Γ (Form.inst A x s) → Proof Γ (A.inst x t)
  | alpha {Γ A B} : Proof Γ A → Form.Alpha A B → Proof Γ B

def HA_bin (S : Set Form) (A : Form) : Prop :=
  ∃ Γ : Context, (Γ.map Prod.fst).Nodup ∧ (∀ h ∈ Γ, h.2 ∈ axioms ∪ S) ∧ Nonempty (Proof Γ A)

namespace Expected
def KindType := Type
def KindValue := @PC2D1.FND04.BinaryTheory.Kind
def NameType := Type
def TmType := Kind → Type
def TmValue := @PC2D1.FND04.BinaryTheory.Tm
def FormType := Type
def FormValue := @PC2D1.FND04.BinaryTheory.Form
def Form_negType := Form → Form
def liftTermType := Arithmetic.Tm [] → Tm .num
def liftFormType := HA.Form [] → Form
def numeralType := Nat → Tm .num
def succType := Tm .num → Tm .num
def addType := Tm .num → Tm .num → Tm .num
def mulType := Tm .num → Tm .num → Tm .num
def Tm_fvType := {k : Kind} → Tm k → Finset Name
def Form_fvType := Form → Finset Name
def SubType := Type
def updateType := Sub → {k : Kind} → Nat → Tm k → Sub
def Tm_substType := Sub → {k : Kind} → Tm k → Tm k
def binderNameType := Sub → Kind → Nat → Form → Nat
def Form_substType := Sub → Form → Form
def Form_instType := Form → {k : Kind} → Nat → Tm k → Form
def leafType := List Name → Sub
def Form_alphaCodeType := Form → List Name → Form
def Form_AlphaType := Form → Form → Prop
def closeSortType := Kind → Form → Form
def inductionAxiomType := Nat → Form → Form
def evenAxiomType := Form
def rangeAxiomType := Form
def extAxiomType := Form
def axiomsType := Set Form
def ContextType := Type
def AvailableType := Nat → Context → Prop
def FreshType := Kind → Nat → Context → Prop
def ProofType := Context → Form → Type
def ProofValue := @PC2D1.FND04.BinaryTheory.Proof
def HA_binType := Set Form → Form → Prop
end Expected
end PC2D1.FND04.BinaryTheory
