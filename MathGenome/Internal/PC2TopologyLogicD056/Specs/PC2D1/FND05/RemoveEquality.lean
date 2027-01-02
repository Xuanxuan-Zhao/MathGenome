import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.RemoveEquality
open EffectiveSyntax
universe u v w
variable {L : Language.{u,v}}

def extLang (L : Language.{u,v}) : Language.{u,v} :=
  ⟨L.Functions, fun n => L.Relations n ⊕ PLift (n = 2)⟩

def old {k} (r : L.Relations k) : (extLang L).Relations k := Sum.inl r
def ident (L : Language) : (extLang L).Relations 2 := Sum.inr ⟨rfl⟩

def noEq {α : Type} : ∀ {n}, L.BoundedFormula α n → Prop
  | _, .equal _ _ => False
  | _, .imp p q => noEq p ∧ noEq q
  | _, .all p => noEq p
  | _, _ => True

variable (h : L.IsRelational)
def liftTerm {α : Type} : L.Term α → (extLang L).Term α
  | .var x => .var x
  | .func f _ => (h _).elim f

def body {α : Type} : ∀ {n}, L.BoundedFormula α n → (extLang L).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal a b => (ident L).boundedFormula₂ (liftTerm h a) (liftTerm h b)
  | _, .rel r ts => .rel (old r) (fun i => liftTerm h (ts i))
  | _, .imp p q => .imp (body p) (body q)
  | _, .all p => .all (body p)

variable {M : Type w}
def related (A : (extLang L).Structure M) (x y : M) := A.RelMap (ident L) ![x,y]

def Good (A : (extLang L).Structure M) : Prop :=
  Equivalence (related A) ∧
  ∀ {k} (r : L.Relations k) (x y : Fin k → M), (∀ i, related A (x i) (y i)) →
    (A.RelMap (old r) x ↔ A.RelMap (old r) y)

def Transfer {M N : Type w} (A : (extLang L).Structure M) (B : L.Structure N)
    (π : M → N) : Prop :=
  letI := A
  letI := B
  ∀ {α : Type} {n} (p : L.BoundedFormula α n) (ρ : α → M) (xs : Fin n → M),
    (body h p).Realize ρ xs ↔ p.Realize (π ∘ ρ) (π ∘ xs)

def modelsSpec : Prop :=
  ∀ {L : Language.{u,v}} (h : L.IsRelational) (M : Type w) [Nonempty M],
    (∀ B : L.Structure M, ∃ A : (extLang L).Structure M,
      Good A ∧ (∀ x y, related A x y ↔ x = y) ∧ Transfer h A B id) ∧
    (∀ A : (extLang L).Structure M, Good A →
      ∃ (N : Type w) (_ : Nonempty N) (B : L.Structure N) (π : M → N),
        Function.Surjective π ∧ (∀ x y, related A x y ↔ π x = π y) ∧ Transfer h A B π)

def Sat (p : L.Sentence) : Prop :=
  ∃ (M : Type w) (_ : Nonempty M) (A : L.Structure M), letI := A; M ⊨ p

def reductionSpec : Prop :=
  ∀ {L : Language.{u,v}} (h : L.IsRelational) [Finite (Σ k, L.Relations k)]
    (S : Signature L),
    (extLang L).IsRelational ∧ Finite (Σ k, (extLang L).Relations k) ∧
    ∃ (T : Signature (extLang L)) (ax : (extLang L).Sentence) (f : ℕ → ℕ),
      noEq ax ∧ (∀ (M : Type w) [Nonempty M] [A : (extLang L).Structure M],
        M ⊨ ax ↔ Good A) ∧ Computable f ∧
      ∀ p : L.Sentence, noEq (ax ⊓ body h p) ∧
        f (sent S p) = sent T (ax ⊓ body h p) ∧
        (Sat.{u,v,w} p ↔ Sat.{u,v,w} (ax ⊓ body h p))
end PC2D1.FND05.RemoveEquality
