import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z u' v'
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] {α : Type z}

def Evaluates (E : (α → M) → L.Term α → M) : Prop :=
  (∀ s x, E s (.var x) = s x) ∧
  (∀ s {k} (f : L.Functions k) ts, E s (.func f ts) = funMap f (fun i => E s (ts i)))

abbrev Satisfaction (L : Language.{u,v}) (α : Type z) (M : Type w) :=
  ∀ n, L.BoundedFormula α n → (α → M) → (Fin n → M) → Prop

def Satisfies (S : Satisfaction L α M) : Prop :=
  ∀ n (s : α → M) (b : Fin n → M),
  (¬ S n .falsum s b) ∧
  (∀ t r, S n (.equal t r) s b ↔ t.realize (Sum.elim s b) = r.realize (Sum.elim s b)) ∧
  (∀ {k} (R : L.Relations k) ts, S n (.rel R ts) s b ↔
    RelMap R (fun i => (ts i).realize (Sum.elim s b))) ∧
  (∀ p q, S n (.imp p q) s b ↔ (S n p s b → S n q s b)) ∧
  (∀ p, S n (.all p) s b ↔ ∀ a : M, S (n+1) p s (Fin.snoc b a))

end JointFoundations.FND03
open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def syntaxSmall_type : Prop := ∀ (L : Language.{u,v}) (α : Type z),
  Small.{max u z} (L.Term α) ∧ ∀ n, Small.{max u v z} (L.BoundedFormula α n)

def evaluationUnique_type : Prop := ∀ (L : Language.{u,v}) (α : Type z) (M : Type w)
    [L.Structure M] [Nonempty M],
  Evaluates (L := L) (α := α) (M := M) Term.realize ∧
  ∀ E : (α → M) → L.Term α → M, Evaluates E → E = Term.realize

def satisfactionUnique_type : Prop := ∀ (L : Language.{u,v}) (α : Type z) (M : Type w)
    [L.Structure M] [Nonempty M],
  Satisfies (L := L) (α := α) (M := M) (fun _ => BoundedFormula.Realize) ∧
  ∀ S : Satisfaction L α M, Satisfies S → S = fun _ => BoundedFormula.Realize

def derivedClauses_type : Prop := ∀ {L : Language.{u,v}} {α : Type z} {M : Type w}
    [L.Structure M] [Nonempty M] {n} (s : α → M) (b : Fin n → M)
    (p q : L.BoundedFormula α n) (r : L.BoundedFormula α (n+1)),
  (⊤ : L.BoundedFormula α n).Realize s b ∧
  (p.not.Realize s b ↔ ¬p.Realize s b) ∧
  ((p ⊓ q).Realize s b ↔ p.Realize s b ∧ q.Realize s b) ∧
  (r.ex.Realize s b ↔ ∃ a : M, r.Realize s (Fin.snoc b a))

def termLocal_type : Prop := ∀ {L : Language.{u,v}} {α : Type z} [DecidableEq α]
    {M : Type w} [L.Structure M] [Nonempty M] (t : L.Term α) (s s' : α → M),
  (∀ x ∈ t.varFinset, s x = s' x) → t.realize s = t.realize s'

def formulaLocal_type : Prop := ∀ {L : Language.{u,v}} {α : Type z} [DecidableEq α]
    {M : Type w} [L.Structure M] [Nonempty M] {n} (p : L.BoundedFormula α n)
    (s s' : α → M) (b : Fin n → M),
  (∀ x ∈ p.freeVarFinset, s x = s' x) → (p.Realize s b ↔ p.Realize s' b)

def finiteSignatureSupport_type : Prop := ∀ {L : Language.{u,v}} {K : Language.{u',v'}}
    {α : Type z} (f g : L →ᴸ K),
  (∀ t : L.Term α, AgreeSymbols f g (termSymbols t) → f.onTerm t = g.onTerm t) ∧
  (∀ {n} (p : L.BoundedFormula α n), AgreeSymbols f g (formulaSymbols p) →
    f.onBoundedFormula p = g.onBoundedFormula p)

end Specs.JointFoundations.FND03
