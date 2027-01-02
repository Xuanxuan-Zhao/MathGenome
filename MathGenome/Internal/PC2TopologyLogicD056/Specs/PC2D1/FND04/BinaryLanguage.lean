import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryTheory
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Realizability

namespace PC2D1.FND04.BinaryLanguage
open BinaryTheory PairData

/-- Ambient values. The admissible objects are exactly those with a name.
Using the ambient function space lets evaluation ignore unused parameters. -/
def Val : Kind → Type
  | .num => Nat
  | .seq => Nat → Nat

abbrev Env := (k : Kind) → Nat → Val k

def Names : (k : Kind) → Nat → Val k → Prop
  | .num, i, n => i = n
  | .seq, i, a => ∀ n : Nat, a n ∈ Kleene.app i n ∧ (a n = 0 ∨ a n = 1)

def setVar (ρ : Env) (k : Kind) (x : Nat) (v : Val k) : Env :=
  fun j y => if h : k = j then if x = y then h ▸ v else ρ j y else ρ j y

def eval (ρ : Env) : {k : Kind} → Tm k → Val k
  | k, .var x => ρ k x
  | _, .arith op ts => Arithmetic.natOp op fun i => eval ρ (ts i)
  | _, .apply a t => (eval ρ a : Nat → Nat) (eval ρ t)
  | _, .even a => fun n : Nat => (eval ρ a : Nat → Nat) (n * 2)

def realizes (ρ : Env) (e : Nat) : Form → Prop
  | .equal s t => eval ρ s = eval ρ t
  | .bot => False
  | .conj A B => realizes ρ (fstT e) A ∧ realizes ρ (sndT e) B
  | .disj A B => (fstT e = 0 ∧ realizes ρ (sndT e) A) ∨
      (fstT e = 1 ∧ realizes ρ (sndT e) B)
  | .imp A B => ∀ d, realizes ρ d A → ∃ v ∈ Kleene.app e d, realizes ρ v B
  | .all k x A => ∀ i a, Names k i a →
      ∃ v ∈ Kleene.app e i, realizes (setVar ρ k x a) v A
  | .ex k x A => ∃ a, Names k (fstT e) a ∧ realizes (setVar ρ k x a) (sndT e) A

namespace Expected
def ValType := Kind → Type
def EnvType := Type
def NamesType := (k : Kind) → Nat → Val k → Prop
def setVarType := Env → (k : Kind) → Nat → Val k → Env
def evalType := Env → {k : Kind} → Tm k → Val k
def realizesType := Env → Nat → Form → Prop

def eval_congr : Prop := ∀ {k} (t : Tm k) (ρ τ : Env),
  (∀ j x, (j,x) ∈ t.fv → ρ j x = τ j x) → eval ρ t = eval τ t

def realizes_congr : Prop := ∀ (A : Form) (ρ τ : Env),
  (∀ j x, (j,x) ∈ A.fv → ρ j x = τ j x) → ∀ e, realizes ρ e A ↔ realizes τ e A

def eval_subst : Prop := ∀ {k} (t : Tm k) (σ : Sub) (ρ : Env),
  eval ρ (t.subst σ) = eval (fun j x => eval ρ (σ j x)) t

def realizes_subst : Prop := ∀ (A : Form) (σ : Sub) (ρ : Env) (e : Nat),
  realizes ρ e (A.subst σ) ↔ realizes (fun j x => eval ρ (σ j x)) e A

def realizes_inst : Prop := ∀ (A : Form) {k} (x : Nat) (t : Tm k) (ρ : Env) (e : Nat),
  realizes ρ e (A.inst x t) ↔ realizes (setVar ρ k x (eval ρ t)) e A

def evenIndex : Prop := ∃ s : Nat → Nat, Computable s ∧
  (∀ i n, Kleene.app (s i) n = Kleene.app i (n * 2)) ∧
  ∀ i a, Names .seq i a → Names .seq (s i) (fun n : Nat => (a : Nat → Nat) (n * 2))

/-- A numerical input can code any finite environment with computable projections. -/
def compileTerm : Prop := ∀ {k} (t : Tm k) (read : Kind → Nat → Nat → Nat),
  (∀ j x, Computable (read j x)) → ∃ f : Nat → Part Nat, Partrec f ∧
    ∀ u (ρ : Env), (∀ j x, (j,x) ∈ t.fv → Names j (read j x u) (ρ j x)) →
      ∃ i ∈ f u, Names k i (eval ρ t)

def ordinary_lift : Prop := ∀ (A : HA.Form []) (ρ : Env) (e : Nat),
  realizes ρ e (liftForm A) ↔ Realizability.ordinary (ρ .num) e A
end Expected
end PC2D1.FND04.BinaryLanguage
