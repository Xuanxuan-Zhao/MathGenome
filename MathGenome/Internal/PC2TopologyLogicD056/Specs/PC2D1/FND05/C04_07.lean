import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DenseClass
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OracleRuns

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_07
open Presentation EffectiveSyntax Oracle
noncomputable section
universe u v w
variable {L : Language.{u,v}} {M : Type w}

/-- Input, output, stage bound and exact reverse query log. -/
abbrev Trace := ℕ × ℕ × ℕ × Log
def questions (ts : List Trace) : Log := ts.flatMap fun t => t.2.2.2
def io (ts : List Trace) := ts.map fun t => (t.1,t.2.1)

def Atom (S : Signature L) (c : ℕ) (p : L.Formula ℕ) :=
  form S p = c ∧ p.IsAtomic

/-- The literal list is represented by signed atom codes in questions,
skipping nonatoms. The length n also codes all pairwise disequalities. -/
def Candidate (S : Signature L) (e n : ℕ) (ts : List Trace) : Prop :=
  (∀ t ∈ ts, verify e t.1 t.2.2.1 t.2.2.2 t.2.1 = true) ∧
  agrees (replay (questions ts)) (questions ts) ∧
  ∀ q ∈ questions ts,
    (q.2 = true → ∃ p, Atom S q.1 p) ∧
    ∀ p, Atom S q.1 p → ∀ i ∈ p.freeVarFinset, i < n

def Realizes (S : Signature L) (A : L.Structure M) (n : ℕ) (ts : List Trace)
    (ρ : ℕ → M) : Prop :=
  letI := A
  Function.Injective (fun i : Fin n => ρ i.val) ∧
  ∀ q ∈ questions ts, ∀ p, Atom S q.1 p → (p.Realize ρ ↔ q.2 = true)

def diagramOf (S : Signature L) (A : L.Structure M) (g : ℕ ≃ M) :=
  fullAtomic S (pullback A g)

namespace Expected
def density : Prop := DenseClass.Expected.denseClass.{w,u}

def effective : Prop := ∀ {L : Language.{u,v}} (S : Signature L),
  (∃ valid : ℕ → Bool, Computable valid ∧ ∀ c, valid c = true ↔ ∃ p, Atom S c p) ∧
  ∃ check : ℕ × ℕ × List Trace → Bool, Computable check ∧
    ∀ e n ts, check (e,n,ts) = true ↔ Candidate S e n ts

def complete : Prop := ∀ {L : Language.{u,v}} (S : Signature L)
    {M : Type w} (A : L.Structure M) (g : ℕ ≃ M) (e k : ℕ) (xs : List (ℕ × ℕ)),
    (∀ z ∈ xs, z.2 ∈ phi e (diagramOf S A g) z.1) →
    ∃ n ts, k ≤ n ∧ io ts = xs ∧ Candidate S e n ts ∧ Realizes S A n ts g

def sound : Prop := ∀ {L : Language.{u,v}} (S : Signature L)
    {M : Type w} (A : L.Structure M) (e n : ℕ) (ts : List Trace) (ρ : ℕ → M),
    Candidate S e n ts → Realizes S A n ts ρ →
    Function.Injective (fun i : Fin n => ρ i.val) ∧
    ∀ g : ℕ ≃ M, (∀ i : Fin n, g i.val = ρ i.val) →
      agrees (full (diagramOf S A g)) (questions ts) ∧
      (∀ z ∈ io ts, z.2 ∈ phi e (diagramOf S A g) z.1) ∧
      ∀ t ∈ ts, ∀ s, stage e (full (diagramOf S A g)) t.1 s =
        stage e (replay (questions ts)) t.1 s
end Expected
end
end PC2D1.FND05.C04_07
