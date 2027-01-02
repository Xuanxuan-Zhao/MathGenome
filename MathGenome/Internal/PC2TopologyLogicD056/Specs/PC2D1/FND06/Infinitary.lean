import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PermutationSpace
import Mathlib.Data.Fin.Tuple.Basic

namespace PC2D1.FND06.Infinitary
open PermutationSpace
universe u v w
variable {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ)

/-- A constant is a function symbol of arity zero. -/
abbrev Model (D : Type w) :=
  ((r : R) → (Fin (a r) → D) → Bool) × ((f : F) → (Fin (b f) → D) → D)

inductive Term (n : ℕ) where
  | var (i : Fin n)
  | app (f : F) (ts : Fin (b f) → Term n)

-- Negation and countable conjunction generate the Boolean operations.
-- Unique existence abbreviates the ordinary first-order unique quantifier.
inductive Formula : ℕ → Type (max u v) where
  | top {n} : Formula n
  | eq {n} (s t : Term b n) : Formula n
  | rel {n} (r : R) (ts : Fin (a r) → Term b n) : Formula n
  | neg {n} (p : Formula n) : Formula n
  | conj {n} (ps : ℕ → Formula n) : Formula n
  | all {n} (k : ℕ) (p : Formula (k+n)) : Formula n
  | one {n} (p : Formula (n+1)) : Formula n

abbrev Sentence := Formula a b 0

variable {a b} {D : Type w} {n : ℕ}

def eval (M : Model a b D) (x : Fin n → D) : Term b n → D
  | .var i => x i
  | .app f ts => M.2 f (fun i => eval M x (ts i))

def Sat (M : Model a b D) : {n : ℕ} → Formula a b n → (Fin n → D) → Prop
  | _, .top, _ => True
  | _, .eq s t, x => eval M x s = eval M x t
  | _, .rel r ts, x => M.1 r (fun i => eval M x (ts i)) = true
  | _, .neg p, x => ¬ Sat M p x
  | _, .conj ps, x => ∀ i, Sat M (ps i) x
  | _, .all k p, x => ∀ y : Fin k → D, Sat M p (Fin.append y x)
  | _, .one p, x => ∃! y : D, Sat M p (Fin.cons y x)

def Iso (g : D ≃ D) (M N : Model a b D) : Prop :=
  (∀ r t, M.1 r t = N.1 r (g ∘ t)) ∧
  (∀ f t, g (M.2 f t) = N.2 f (g ∘ t))

def graphArity (a : R → ℕ) (b : F → ℕ) : R ⊕ F → ℕ :=
  Sum.elim a fun f => b f + 1

noncomputable def graph (M : Model a b D) : (r : R ⊕ F) → (Fin (graphArity a b r) → D) → Bool := by
  classical
  exact fun r => match r with
    | .inl s => M.1 s
    | .inr f => fun t => decide (M.2 f (fun i => t i.succ) = t (0 : Fin (b f + 1)))

abbrev noFunc : Empty → ℕ := Empty.elim
def relational {I : Type*} {c : I → ℕ} (S : (r : I) → (Fin (c r) → D) → Bool) :
    Model c noFunc D := (S, fun f => f.elim)

def graphLaw (a : R → ℕ) (b : F → ℕ) (f : F) : Sentence (graphArity a b) noFunc :=
  .all (b f) (.one (.rel (.inr f) Term.var))

def liftVar : Term noFunc n → Term b n
  | .var i => .var i
  | .app f _ => f.elim

def backAtom (a : R → ℕ) (b : F → ℕ) :
    (r : R ⊕ F) → (Fin (graphArity a b r) → Term noFunc n) → Formula a b n
  | .inl r, ts => .rel r (fun i => liftVar (ts i))
  | .inr f, ts => .eq (.app f (fun i => liftVar (ts i.succ))) (liftVar (ts (0 : Fin (b f + 1))))

def back (a : R → ℕ) (b : F → ℕ) :
    {n : ℕ} → Formula (graphArity a b) noFunc n → Formula a b n
  | _, .top => .top
  | _, .eq s t => .eq (liftVar s) (liftVar t)
  | _, .rel r ts => backAtom a b r ts
  | _, .neg p => .neg (back a b p)
  | _, .conj ps => .conj fun i => back a b (ps i)
  | _, .all k p => .all k (back a b p)
  | _, .one p => .one (back a b p)

namespace Expected
def ModelType := {R : Type u} → {F : Type v} → (R → ℕ) → (F → ℕ) → Type w → Type (max u v w)
def TermType := {F : Type v} → (F → ℕ) → ℕ → Type v
def FormulaType := {R : Type u} → {F : Type v} → (R → ℕ) → (F → ℕ) → ℕ → Type (max u v)
def SatType := {R : Type u} → {F : Type v} → {a : R → ℕ} → {b : F → ℕ} → {D : Type w} → Model a b D → {n : ℕ} → Formula a b n → (Fin n → D) → Prop
abbrev TermValue := @Term.{v}
abbrev FormulaValue := @Formula.{u,v}

def truthBorel : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ), ∀ [Countable R] [Countable F] {n} (p : Formula a b n) (x : Fin n → ℕ),
    MeasurableSet {M : Model a b ℕ | Sat M p x}

def coding : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ), ∀ [Countable R] [Countable F], MeasurableEmbedding (graph (a := a) (b := b) (D := ℕ))

def laws : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ), ∀ S : Str (graphArity a b), S ∈ Set.range graph ↔
    ∀ f, Sat (relational S) (graphLaw a b f) Fin.elim0

def isomorphism : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ), ∀ (g : SInf) (M N : Model a b ℕ), Iso g M N ↔ IsIso g (graph M) (graph N)

def invariant : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ), ∀ (g : SInf) (S T : Str (graphArity a b)), IsIso g S T →
    S ∈ Set.range graph → T ∈ Set.range graph

def translation : Prop :=
  ∀ {R : Type u} {F : Type v} (a : R → ℕ) (b : F → ℕ), ∀ {D : Type w} (M : Model a b D) {n} (p : Formula (graphArity a b) noFunc n)
    (x : Fin n → D), Sat M (back a b p) x ↔ Sat (relational (graph M)) p x
end Expected
end PC2D1.FND06.Infinitary
