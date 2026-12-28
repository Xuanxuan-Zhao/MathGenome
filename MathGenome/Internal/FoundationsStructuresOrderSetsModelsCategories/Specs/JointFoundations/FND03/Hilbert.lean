import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language
universe u v

namespace JointFoundations.FND03

/-- Propositional syntax in the same Boolean basis as BoundedFormula. -/
inductive PropPattern (n : ℕ) where
  | atom (i : Fin n)
  | falsum
  | imp (p q : PropPattern n)

variable {n : ℕ} {L : Language.{u,v}}

def PropPattern.eval (v : Fin n → Prop) : PropPattern n → Prop
  | .atom i => v i
  | .falsum => False
  | .imp p q => p.eval v → q.eval v

def PropPattern.instantiate (f : Fin n → NamedFormula L) : PropPattern n → NamedFormula L
  | .atom i => f i
  | .falsum => ⊥
  | .imp p q => (p.instantiate f).imp (q.instantiate f)

def asNamed (s : L.Sentence) : NamedFormula L :=
  Formula.relabel Empty.elim s

def forallName (x : ℕ) (p : NamedFormula L) : NamedFormula L :=
  (bindName x p).all

def substName (x : ℕ) (t : NamedTerm L) (p : NamedFormula L) : NamedFormula L :=
  p.subst (Function.update Term.var x t)

/-- Finite labelled trees indexed by their last formula. The propositional
test quantifies only over truth assignments to the pattern letters. -/
inductive HilbertTree (T : L.Theory) : NamedFormula L → Type (max u v) where
  | premise (s : L.Sentence) (h : s ∈ T) : HilbertTree T (asNamed s)
  | taut {k : ℕ} (a : PropPattern k) (f : Fin k → NamedFormula L)
      (h : ∀ v, a.eval v) : HilbertTree T (a.instantiate f)
  | inst (x : ℕ) (p : NamedFormula L) (t : NamedTerm L) :
      HilbertTree T ((forallName x p).imp (substName x t p))
  | dist (x : ℕ) (p q : NamedFormula L) (h : x ∉ p.freeVarFinset) :
      HilbertTree T ((forallName x (p.imp q)).imp (p.imp (forallName x q)))
  | refl (t : NamedTerm L) : HilbertTree T (t.equal t)
  | replace (x : ℕ) (p : NamedFormula L) (s t : NamedTerm L) :
      HilbertTree T ((s.equal t).imp ((substName x s p).imp (substName x t p)))
  | mp {p q : NamedFormula L} (major : HilbertTree T (p.imp q)) (minor : HilbertTree T p) :
      HilbertTree T q
  | gen (x : ℕ) {p : NamedFormula L} (d : HilbertTree T p) :
      HilbertTree T (forallName x p)

namespace Hilbert

abbrev ProofCode (T : L.Theory) (p : NamedFormula L) := HilbertTree T p

def Derives (T : L.Theory) (p : NamedFormula L) : Prop := Nonempty (ProofCode T p)

def Proves (T : L.Theory) (s : L.Sentence) : Prop := Derives T (asNamed s)

def Consistent (T : L.Theory) : Prop := ¬ Proves T ⊥

/-- The displayed variable is level zero. The matrix may ignore it. -/
def witnessAxiom (p : L.BoundedFormula Empty 1) (c : L.Constants) : L.Sentence :=
  p.ex.imp (p.toFormula.subst (fun _ => c.term))

def Henkin (T : L.Theory) : Prop :=
  ∀ p : L.BoundedFormula Empty 1, ∃ c : L.Constants, witnessAxiom p c ∈ T

end Hilbert
end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def ProofCode_type := ∀ {L : Language.{u,v}}, L.Theory → NamedFormula L → Type (max u v)
def ProofCode_value : ProofCode_type.{u,v} := @Hilbert.ProofCode.{u,v}

def Derives_type := ∀ {L : Language.{u,v}}, L.Theory → NamedFormula L → Prop
def Derives_value : Derives_type.{u,v} := @Hilbert.Derives.{u,v}

def Proves_type := ∀ {L : Language.{u,v}}, L.Theory → L.Sentence → Prop
def Proves_value : Proves_type.{u,v} := @Hilbert.Proves.{u,v}

def Consistent_type := ∀ {L : Language.{u,v}}, L.Theory → Prop
def Consistent_value : Consistent_type.{u,v} := @Hilbert.Consistent.{u,v}

def witnessAxiom_type := ∀ {L : Language.{u,v}}, L.BoundedFormula Empty 1 → L.Constants → L.Sentence
def witnessAxiom_value : witnessAxiom_type.{u,v} := @Hilbert.witnessAxiom.{u,v}

def Henkin_type := ∀ {L : Language.{u,v}}, L.Theory → Prop
def Henkin_value : Henkin_type.{u,v} := @Hilbert.Henkin.{u,v}

end Specs.JointFoundations.FND03
