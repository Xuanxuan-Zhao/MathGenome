import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MachineOps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C01_01
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Pi

open JointFoundations.FND03 JointFoundations.FND03.Control
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v
namespace Specs.JointFoundations.FND03

/-- A deterministic one-sided word transducer, with a designated output track.
The output is left aligned, blank everywhere after the result. -/
def Transduces (f : Word → Word) : Prop :=
  ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (m : Row S A)
    (s : S) (read : Option Bool → A) (out : A → Option Bool),
    ∀ w : Word, ∃ n z t, Run m s 0 (fun i => read w[i]?) n z 0 t ∧
      m z (t 0) = .inl true ∧ ∀ i, out (t i) = (f w)[i]?

def wordCompiler_type : Prop := ∀ f : Word → Word, Primrec f → Transduces f
def searchCompiler_type : Prop := ∀ f : Word → ℕ → Bool, Primrec₂ f →
  recursivelyEnumerable_value (fun w => ∃ n, f w n = true)
def decisionCompiler_type : Prop := ∀ f : Word → Bool, Primrec f →
  machineDecidable_value (fun w => f w = true)

def fields (xs : List ℕ) := xs.flatMap fieldBits
def header (xs : List ℕ) := fieldBits xs.length ++ fields xs

/-- Constructors on the payload after the vocabulary header. -/
def constructors_type : Prop :=
  Primrec fieldBits ∧ Primrec fields ∧ Primrec header ∧
  Primrec₂ (fun i j => fields [1,i,j]) ∧
  Primrec₂ (fun r args => fields (2 :: r :: args)) ∧
  Primrec₂ (fun p q : Word => fieldBits 3 ++ p ++ q) ∧
  Primrec (fun p : Word => fieldBits 4 ++ p)

def machineCheck_type : Prop :=
  ∃ check : Word → Bool, Primrec check ∧ ∀ w,
    (check w = true ↔ ∃ T, machineCode_value T = w ∧ deterministic_value T)

/-- Order, head, one unary state predicate per state and one binary
tape predicate per letter, including the two halts and the blank. -/
def tableauHeader_type : Prop :=
  ∃ gen : Word → Word, Primrec gen ∧ ∀ T : Machine,
    gen (machineCode_value T) =
      header ([2,2] ++ List.replicate (T.q+2) 1 ++ List.replicate (T.a+3) 2)

variable {L : Language.{u,v}} [L.IsRelational] {d : ℕ}
abbrev Listing (L : Language.{u,v}) (d : ℕ) := Fin d ≃ (Σ k, L.Relations k)

/-- Split off one complete subtree at any depth, leaving the suffix untouched. -/
def traversal_type : Prop :=
  ∃ parse : Word × ℕ × Word → Option (Word × Word), Primrec parse ∧
  ∀ {L : Language.{u,v}} [L.IsRelational] {d} (s : Listing L d) (k : ℕ) (w a b : Word),
    parse (vocabularyCode_value s,k,w) = some (a,b) ↔
      w = a ++ b ∧ ∃ p : L.BoundedFormula Empty k, formulaBits s p = a

def sentenceCheck_type : Prop :=
  ∃ check : Word → Bool, Primrec check ∧
  ∀ {L : Language.{u,v}} [L.IsRelational] {d} (s : Listing L d) (w : Word),
    check (vocabularyCode_value s ++ w) = true ↔ ∃ p : L.Sentence, formulaBits s p = w

def enumerate_type : Prop :=
  ∃ models : Word → ℕ → List Word, Primrec₂ models ∧
  ∀ {L : Language.{u,v}} {d} (s : Listing L d) (n : ℕ) (w : Word),
    w ∈ models (vocabularyCode_value s) n ↔
      ∃ (hn : 0 < n) (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool), structureCode_value s n hn b = w

def truth_type : Prop :=
  ∃ eval : Word → Word → Bool, Primrec₂ eval ∧
  ∀ {L : Language.{u,v}} [L.IsRelational] {d} (s : Listing L d)
    (p : L.Sentence) (n : ℕ) (hn : 0 < n) [L.Structure (Fin n)]
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool),
    (∀ i t, b i t = true ↔ RelMap (s i).2 t) →
    (eval (sentenceCode_value s p) (structureCode_value s n hn b) = true ↔
      Sentence.Realize (Fin n) p)

end Specs.JointFoundations.FND03
