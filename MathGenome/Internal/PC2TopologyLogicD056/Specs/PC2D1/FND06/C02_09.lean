import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.C02_09
open FND05.SequenceTrees Analytic TopologicalSpace Set
universe u

/-- A total table of labels. Only words reached from [] following the indicated
children are nodes. Labels 0, 1, n+2 mean union, complement, leaf n. -/
abbrev LabelTree := Word ℕ → ℕ

def branches (k i : ℕ) : Prop := k = 0 ∨ (k = 1 ∧ i = 0)

def child (d c : LabelTree) : Prop :=
  ∃ i, branches (c []) i ∧ d = fun s => c (i :: s)

def valid : Set LabelTree := {c | Acc child c}

variable {X : Type u}

/-- An enumeration of the basic opens and empty set. -/
def BasisList [TopologicalSpace X] [PolishSpace X] (b : ℕ → Set X) : Prop :=
  range b = insert ∅ (countableBasis X)

abbrev Assignment := Word ℕ → Bool × Bool

/-- First bit marks nodes to be checked, second bit gives their truth value. -/
def checks (b : ℕ → Set X) (x : X) (c : LabelTree) (a : Assignment) : Prop :=
  ∀ s, (a s).1 = true →
    (∀ i, branches (c s) i → (a (s ++ [i])).1 = true) ∧
    ((a s).2 = true ↔
      (c s = 0 ∧ ∃ i, (a (s ++ [i])).2 = true) ∨
      (c s = 1 ∧ ¬ (a (s ++ [0])).2 = true) ∨
      (∃ n, c s = n + 2 ∧ x ∈ b n))

def test (b : ℕ → Set X) (v : Bool) : Set (LabelTree × X) :=
  {p | ∃ a, checks b p.2 p.1 a ∧ (a []).1 = true ∧ (a []).2 = v}

def decode (b : ℕ → Set X) (c : LabelTree) : Set X :=
  {x | (c,x) ∈ test b true}

namespace Expected
def basis_exists : Prop := ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X],
  ∃ b : ℕ → Set X, BasisList b

def validity : Prop := coanalytic valid

def membership : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (b : ℕ → Set X), BasisList b →
    analytic (test b true) ∧ analytic (test b false) ∧ coanalytic (test b false)ᶜ ∧
    ∀ c ∈ valid, ∀ x, x ∈ decode b c ↔ (c,x) ∈ (test b false)ᶜ

def exhaustion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (b : ℕ → Set X), BasisList b →
    ∀ A : Set X, @MeasurableSet X (borel X) A ↔ ∃ c ∈ valid, decode b c = A
end Expected
end PC2D1.FND06.C02_09
