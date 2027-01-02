import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace PC2D1.FND05.RemoveFunctions
open EffectiveSyntax
universe u v w
variable (L : Language.{u,v})

inductive Predicate : ℕ → Type (max u v)
  | old {n} : L.Relations n → Predicate n
  | graph {n} : L.Functions n → Predicate (n+1)

def relational : Language.{0,max u v} := ⟨fun _ => Empty, Predicate L⟩

variable {L} {M : Type w}

/-- Graph tuples put the output first, including for nullary functions. -/
def Matches [L.Structure M] [(relational L).Structure M] : Prop :=
  (∀ {n} (r : L.Relations n) (x : Fin n → M),
    RelMap (L := relational L) (Predicate.old r) x ↔ RelMap r x) ∧
  (∀ {n} (f : L.Functions n) (x : Fin n → M) (y : M),
    RelMap (L := relational L) (Predicate.graph f) (Fin.cons y x) ↔ y = funMap f x)

def Graphs (L : Language.{u,v}) (M : Type w) [(relational L).Structure M] : Prop :=
  ∀ {n} (f : L.Functions n) (x : Fin n → M),
    ∃! y : M, RelMap (L := relational L) (Predicate.graph f) (Fin.cons y x)

def reductionSpec : Prop :=
  ∀ (L : Language.{u,v}) [Finite L.Symbols],
    (relational L).IsRelational ∧ Finite (relational L).Symbols ∧
    Nonempty (Signature L) ∧ Nonempty (Signature (relational L)) ∧
    ∃ (axioms : (relational L).Sentence)
      (value : ∀ {α : Type}, L.Term α → (relational L).Formula (Option α))
      (translate : L.Sentence → (relational L).Sentence),
    (∀ (S : Signature L) (T : Signature (relational L)),
      ∃ c : ℕ → ℕ, Computable c ∧ ∀ p, c (sent S p) = sent T (axioms ⊓ translate p)) ∧
    ∀ (M : Type w) [Nonempty M],
      (∀ [L.Structure M], ∃ I : (relational L).Structure M, letI := I; Matches (L := L) (M := M)) ∧
      (∀ [(relational L).Structure M], (M ⊨ axioms ↔ Graphs L M) ∧
        (M ⊨ axioms → ∃ I : L.Structure M, letI := I; Matches (L := L) (M := M))) ∧
      (∀ [L.Structure M] [(relational L).Structure M], Matches (L := L) (M := M) →
        M ⊨ axioms ∧
        (∀ {α : Type} (t : L.Term α) (ρ : α → M) (y : M),
          (value t).Realize (fun x => x.elim y ρ) ↔ y = t.realize ρ) ∧
        ∀ p, M ⊨ (axioms ⊓ translate p) ↔ M ⊨ p) ∧
      ∀ p : L.Sentence, (∃ I : L.Structure M, letI := I; M ⊨ p) ↔
        ∃ I : (relational L).Structure M, letI := I; M ⊨ (axioms ⊓ translate p)
end PC2D1.FND05.RemoveFunctions
