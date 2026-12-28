import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w z u' v'

namespace JointFoundations.FND03

/- All syntax and maps are Mathlib's. Bound variables use Fin levels, so
   renaming a bound variable requires no change to the tree. -/
abbrev NamedTerm (L : Language.{u,v}) := L.Term ℕ
abbrev NamedFormula (L : Language.{u,v}) := L.Formula ℕ
abbrev TupleFormula (L : Language.{u,v}) (n : ℕ) := L.Formula (Fin n)
abbrev Domain (L : Language.{u,v}) := Theory.ModelType.{u,v,w} (∅ : L.Theory)

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]

abbrev SourceSubstructure (L : Language.{u,v}) (M : Type w) [L.Structure M] :=
  { S : L.Substructure M // Nonempty S }

abbrev SourceElementarySubstructure (L : Language.{u,v}) (M : Type w) [L.Structure M] :=
  { S : L.ElementarySubstructure M // Nonempty S }

abbrev Consequence (T : L.Theory) {α : Type z} (p : L.Formula α) := T ⊨ᵇ p
abbrev Complete (T : L.Theory) := T.IsComplete

def bindName (x : ℕ) (p : NamedFormula L) : L.BoundedFormula ℕ 1 :=
  BoundedFormula.relabel (n := 1) (fun y => if y = x then Sum.inr 0 else Sum.inl y) p

def openName (x : ℕ) (p : L.BoundedFormula ℕ 1) : NamedFormula L :=
  Formula.relabel (Sum.elim id (fun _ => x)) p.toFormula

open scoped Classical in
noncomputable def termSymbols {α : Type z} : L.Term α → Finset L.Symbols
  | .var _ => ∅
  | .func f ts => insert (.inl ⟨_, f⟩) (Finset.univ.biUnion fun i => termSymbols (ts i))

open scoped Classical in
noncomputable def formulaSymbols {α : Type z} : ∀ {n}, L.BoundedFormula α n → Finset L.Symbols
  | _, .falsum => ∅
  | _, .equal t r => termSymbols t ∪ termSymbols r
  | _, .rel R ts => insert (.inr ⟨_, R⟩) (Finset.univ.biUnion fun i => termSymbols (ts i))
  | _, .imp p q => formulaSymbols p ∪ formulaSymbols q
  | _, .all p => formulaSymbols p

def AgreeSymbols {K : Language.{u',v'}} (f g : L →ᴸ K) (s : Finset L.Symbols) : Prop :=
  (∀ {n} (a : L.Functions n), Sum.inl ⟨n,a⟩ ∈ s → f.onFunction a = g.onFunction a) ∧
  (∀ {n} (a : L.Relations n), Sum.inr ⟨n,a⟩ ∈ s → f.onRelation a = g.onRelation a)

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def existsName_type := ∀ {L : Language.{u,v}}, ℕ → NamedFormula L → NamedFormula L

def existsName_value : existsName_type.{u,v} :=
  fun x p => (bindName x p).ex

def binding_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : NamedFormula L) (a : M),
    (bindName x p).Realize s (fun _ => a) ↔ p.Realize (Function.update s x a)

def opening_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : L.BoundedFormula ℕ 1),
    (openName x p).Realize s ↔ p.Realize s (fun _ => s x)

def exName_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : NamedFormula L),
    Formula.Realize (bindName x p).ex s ↔ ∃ a : M, p.Realize (Function.update s x a)

def allName_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) (p : NamedFormula L),
    Formula.Realize (bindName x p).all s ↔ ∀ a : M, p.Realize (Function.update s x a)

def termClauses_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (x : ℕ) {n : ℕ} (f : L.Functions n) (ts : Fin n → NamedTerm L),
    (Term.var x : NamedTerm L).realize s = s x ∧
    (Term.func f ts).realize s = funMap f (fun i => (ts i).realize s)

def atomicClauses_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (t r : NamedTerm L) {n : ℕ} (R : L.Relations n) (ts : Fin n → NamedTerm L),
    ((t.equal r).Realize s ↔ t.realize s = r.realize s) ∧
    ((R.formula ts).Realize s ↔ RelMap R (fun i => (ts i).realize s))

def booleanClauses_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (p q : NamedFormula L),
    (⊤ : NamedFormula L).Realize s ∧ ¬(⊥ : NamedFormula L).Realize s ∧
    (Formula.Realize p.not s ↔ ¬p.Realize s) ∧
    ((p ⊓ q).Realize s ↔ p.Realize s ∧ q.Realize s) ∧
    (Formula.Realize (p.imp q) s ↔ (p.Realize s → q.Realize s))

def logicalConstants_type : Prop := ∀ {L : Language.{u,v}},
    (⊤ : L.Sentence).IsQF ∧ (⊥ : L.Sentence).IsQF

def substitution_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (s : ℕ → M) (f : ℕ → NamedTerm L) (t : NamedTerm L) (p : NamedFormula L),
    (t.subst f).realize s = t.realize (fun i => (f i).realize s) ∧
    (Formula.Realize (p.subst f) s ↔ p.Realize (fun i => (f i).realize s))

def termSupport_type : Prop := ∀ {L : Language.{u,v}} {K : Language.{u',v'}} {α : Type z} (f g : L →ᴸ K) (t : L.Term α),
    AgreeSymbols f g (termSymbols t) → f.onTerm t = g.onTerm t

def formulaSupport_type : Prop := ∀ {L : Language.{u,v}} {K : Language.{u',v'}} {α : Type z} (f g : L →ᴸ K) {n} (p : L.BoundedFormula α n),
    AgreeSymbols f g (formulaSymbols p) → f.onBoundedFormula p = g.onBoundedFormula p

def substSupport_type : Prop := ∀ {L : Language.{u,v}} {α : Type z} [DecidableEq α] (f g : α → L.Term ℕ) {n} (p : L.BoundedFormula α n),
    (∀ x ∈ p.freeVarFinset, f x = g x) → p.subst f = p.subst g

def consequenceAt_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (T : L.Theory) [M ⊨ T] {α : Type z} (p : L.Formula α) (s : α → M),
    Consequence T p → p.Realize s

def modelExists_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] (T : L.Theory) [M ⊨ T],
    T.IsSatisfiable

def theoryClauses_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] (T : L.Theory) (p : L.Sentence),
    (p ∈ L.completeTheory M ↔ M ⊨ p) ∧
    (M ⊨ T ↔ T ⊆ L.completeTheory M) ∧
    (ElementarilyEquivalent L M N ↔ L.completeTheory M = L.completeTheory N) ∧
    (Complete T ↔ T.IsSatisfiable ∧ ∀ q : L.Sentence, Consequence T q ∨ Consequence T q.not)

end Specs.JointFoundations.FND03
