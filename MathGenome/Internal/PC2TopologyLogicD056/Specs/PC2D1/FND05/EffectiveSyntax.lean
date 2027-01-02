import Mathlib.Computability.Partrec
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Syntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_01

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.EffectiveSyntax
universe u v w
variable {L : Language.{u,v}}

/-- Separate function and relation tags. Zero means invalid, successor gives arity. -/
structure Alphabet (A : ℕ → Type u) where
  num : ∀ {n}, A n → ℕ
  inj : ∀ n, Function.Injective (@num n)
  test : ℕ → ℕ
  comp : Computable test
  exactArity : ∀ c n, test c = n+1 ↔ ∃ a : A n, num a = c

structure Signature (L : Language.{u,v}) where
  fn : Alphabet L.Functions
  rel : Alphabet L.Relations

def node (k a b : ℕ) := Nat.pair k (Nat.pair a b) + 1
def pack (l : List ℕ) := l.foldr (node 0) 0
def free (x : ℕ) := node 1 x 0
def bound (i : ℕ) := node 2 i 0

variable (S : Signature L)
def tc {α : Type} (f : α → ℕ) : L.Term α → ℕ
  | .var x => f x
  | .func g ts => node 3 (S.fn.num g) (pack (List.ofFn fun i => tc f (ts i)))

def vc {α : Type} (f : α → ℕ) {n} : α ⊕ Fin n → ℕ :=
  Sum.elim (free ∘ f) (bound ∘ Fin.val)

def fc {α : Type} (f : α → ℕ) : ∀ {n}, L.BoundedFormula α n → ℕ
  | _, .falsum => node 4 0 0
  | _, .equal a b => node 5 (tc S (vc f) a) (tc S (vc f) b)
  | _, .rel r ts => node 6 (S.rel.num r) (pack (List.ofFn fun i => tc S (vc f) (ts i)))
  | _, .imp p q => node 7 (fc f p) (fc f q)
  | _, .all p => node 8 0 (fc f p)

abbrev term := tc S free
abbrev form : NamedFormula L → ℕ := fc S id
abbrev sent : L.Sentence → ℕ := fc S Empty.elim

def codingSpec : Prop :=
  Function.Injective (term S) ∧ Function.Injective (form S) ∧ Function.Injective (sent S) ∧
  (∀ s, form S (asNamed s) = sent S s) ∧
  Computable (fun p : ℕ × ℕ × ℕ => node p.1 p.2.1 p.2.2) ∧ Computable pack

def testsSpec : Prop :=
  ∃ t p s : ℕ → Bool, Computable t ∧ Computable p ∧ Computable s ∧
    (∀ c, t c = true ↔ c ∈ Set.range (term S)) ∧
    (∀ c, p c = true ↔ c ∈ Set.range (form S)) ∧
    (∀ c, s c = true ↔ c ∈ Set.range (sent S))

def varsSpec : Prop :=
  ∃ vars : ℕ → List ℕ, Computable vars ∧
    (∀ t, (vars (term S t)).toFinset = t.varFinset) ∧
    (∀ p, (vars (form S p)).toFinset = p.freeVarFinset) ∧
    ∃ fresh : List ℕ → ℕ, Computable fresh ∧
      ∀ l c, c ∈ l → ∀ x ∈ vars c, x < fresh l

def opsSpec : Prop :=
  ∃ sub : ℕ × ℕ × ℕ → ℕ, Computable sub ∧
    (∀ t x r, sub (term S t,x,term S r) = term S (t.subst (Function.update Term.var x r))) ∧
    (∀ p x r, sub (form S p,x,term S r) = form S (substName x r p)) ∧
    (∀ p x y, sub (form S p,x,free y) = form S (substName x (.var y) p)) ∧
    ∃ gen : ℕ × ℕ → ℕ, Computable gen ∧
      ∀ p x, gen (form S p,x) = form S (forallName x p)

def semanticsSpec (L : Language.{u,v}) : Prop :=
  (∀ {M : Type w} [L.Structure M] [Nonempty M] (ρ : ℕ → M)
    (σ : ℕ → NamedTerm L) (t : NamedTerm L) (p : NamedFormula L) (x : ℕ),
    (t.subst σ).realize ρ = t.realize (fun i => (σ i).realize ρ) ∧
    (Formula.Realize (p.subst σ) ρ ↔ p.Realize (fun i => (σ i).realize ρ)) ∧
    ((forallName x p).Realize ρ ↔ ∀ m, p.Realize (Function.update ρ x m))) ∧
  (∀ (T : L.Theory) (s : L.Sentence), Hilbert.Proves T s ↔ T ⊨ᵇ s)

def namesSpec : Prop :=
  ∀ d : ℕ → Bool, Computable d →
    ∃ E : Signature L[[{x : ℕ // d x = true}]],
      (∀ {n} (f : L.Functions n), E.fn.num (Sum.inl f) = Nat.pair 0 (S.fn.num f)) ∧
      (∀ {n} (r : L.Relations n), E.rel.num (Sum.inl r) = S.rel.num r) ∧
      (∀ x : {x : ℕ // d x = true}, E.fn.num (n := 0) (Sum.inr x) = Nat.pair 1 x.val)

def codingSpecFull : Prop := ∀ {L : Language.{u,v}} (S : Signature L), codingSpec S
def testsSpecFull : Prop := ∀ {L : Language.{u,v}} (S : Signature L), testsSpec S
def varsSpecFull : Prop := ∀ {L : Language.{u,v}} (S : Signature L), varsSpec S
def opsSpecFull : Prop := ∀ {L : Language.{u,v}} (S : Signature L), opsSpec S
def semanticsSpecFull : Prop := ∀ L : Language.{u,v}, semanticsSpec.{u,v,w} L
def namesSpecFull : Prop := ∀ {L : Language.{u,v}} (S : Signature L), namesSpec S
end PC2D1.FND05.EffectiveSyntax
