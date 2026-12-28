import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteLogic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w

namespace JointFoundations.FND03

abbrev Word := List Bool

/-- State 0 accepts, 1 rejects. Letter 0 is blank, 1 and 2 are the input bits.
The two size parameters count additional states and work symbols. -/
abbrev State (q : ℕ) := Fin (q + 2)
abbrev Letter (a : ℕ) := Fin (a + 3)
abbrev Instruction (q a : ℕ) := State q × Letter a × Fin 3

structure Machine where
  q : ℕ
  a : ℕ
  start : State q
  table : State q → Letter a → List (Instruction q a)

structure Config (T : Machine) where
  state : State T.q
  pos : ℕ
  tape : ℕ → Letter T.a

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

/-- Each numeric field ends at the next zero. -/
def fieldBits (i : ℕ) : Word := List.replicate i true ++ [false]

variable {L : Language.{u,v}} [L.IsRelational] {d : ℕ}

/-- Symbols are named by their indices. The header lists the arities in order. -/
def vocabularyCode_value (s : Fin d ≃ (Σ k, L.Relations k)) : Word :=
  fieldBits d ++ (List.finRange d).flatMap fun i => fieldBits (s i).1

def variableBits {n : ℕ} : L.Term (Empty ⊕ Fin n) → Word
  | .var (.inl x) => nomatch x
  | .var (.inr i) => fieldBits i.val
  | .func f _ => isEmptyElim f

/-- Prefix grammar. The relation index determines how many levels to read.
The parser increments the level bound under tag 4. -/
def formulaBits (s : Fin d ≃ (Σ k, L.Relations k)) :
    ∀ {n}, L.BoundedFormula Empty n → Word
  | _, .falsum => fieldBits 0
  | _, .equal x y => fieldBits 1 ++ variableBits x ++ variableBits y
  | _, .rel (l := k) R t => fieldBits 2 ++ fieldBits (s.symm ⟨k,R⟩).val ++
      (List.finRange k).flatMap fun j => variableBits (t j)
  | _, .imp p r => fieldBits 3 ++ formulaBits s p ++ formulaBits s r
  | _, .all p => fieldBits 4 ++ formulaBits s p

def sentenceCode_value (s : Fin d ≃ (Σ k, L.Relations k)) (p : L.Sentence) : Word :=
  vocabularyCode_value s ++ formulaBits s p

def structureCode_value (s : Fin d ≃ (Σ k, L.Relations k)) (n : ℕ) (_ : 0 < n)
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool) : Word :=
  fieldBits n ++ (List.finRange d).flatMap fun i => (tableRows n (s i).1).map (b i)

def halting_value (T : Machine) (c : Config T) : Prop :=
  c.state = 0 ∨ c.state = 1

def instructions_value (T : Machine) (j : State T.q) (x : Letter T.a) :
    List (Instruction T.q T.a) :=
  if j = 0 ∨ j = 1 then [(j,x,1)] else
    match T.table j x with
    | [] => [(1,x,1)]
    | i :: is => i :: is

/-- Row lengths delimit the branches, each of which has exactly three fields. -/
def machineCode_value (T : Machine) : Word :=
  fieldBits T.q ++ fieldBits T.a ++ fieldBits T.start.val ++
    (List.finRange (T.q+2)).flatMap fun j =>
      (List.finRange (T.a+3)).flatMap fun x =>
        let row := T.table j x
        fieldBits row.length ++ row.flatMap fun i =>
          fieldBits i.1.val ++ fieldBits i.2.1.val ++ fieldBits i.2.2.val

def initial_value (T : Machine) (w : Word) : Config T :=
  ⟨T.start, 0, fun p => match w[p]? with
    | none => 0
    | some false => 1
    | some true => 2⟩

/-- Motion codes 0,1,2 mean left, stay, right. Nat subtraction saturates. -/
def execute_value (T : Machine) (c : Config T) (i : Instruction T.q T.a) : Config T :=
  ⟨i.1, if i.2.2 = 0 then c.pos - 1 else if i.2.2 = 1 then c.pos else c.pos + 1,
    fun p => if p = c.pos then i.2.1 else c.tape p⟩

def step_value (T : Machine) (c c' : Config T) : Prop :=
  ∃ i ∈ instructions_value T c.state (c.tape c.pos), execute_value T c i = c'

def deterministic_value (T : Machine) : Prop :=
  ∀ j x, ∃ i, instructions_value T j x = [i]

def branch_value (T : Machine) (w : Word) (r : ℕ → Config T) : Prop :=
  r 0 = initial_value T w ∧ ∀ t, step_value T (r t) (r (t+1))

def accepts_value (T : Machine) (w : Word) : Prop :=
  ∃ r, branch_value T w r ∧ ∃ t, (r t).state = 0

def stops_value (T : Machine) : Prop :=
  ∀ w r, branch_value T w r → ∃ t, halting_value T (r t)

/-- c(n+1)^k dominates any fixed polynomial on natural lengths, including zero. -/
def polyTime_value (T : Machine) : Prop :=
  ∃ c k : ℕ, ∀ w r, branch_value T w r →
    ∃ t ≤ c * (w.length + 1)^k, halting_value T (r t)

def recognizes_value (T : Machine) (P : Word → Prop) : Prop :=
  ∀ w, accepts_value T w ↔ P w

def recursivelyEnumerable_value (P : Word → Prop) : Prop :=
  ∃ T, deterministic_value T ∧ recognizes_value T P

def machineDecidable_value (P : Word → Prop) : Prop :=
  ∃ T, deterministic_value T ∧ stops_value T ∧ recognizes_value T P

def inP_value (P : Word → Prop) : Prop :=
  ∃ T, deterministic_value T ∧ polyTime_value T ∧ recognizes_value T P

def inNP_value (P : Word → Prop) : Prop :=
  ∃ T, polyTime_value T ∧ recognizes_value T P

def invariantClass_value [Finite (Σ n, L.Relations n)]
    (s : Fin d ≃ (Σ k, L.Relations k)) (P : Word → Prop) : Prop :=
  ∀ M : Type, labelInvariant_value M L s P

def vocabularyCode_type :=
  ∀ {L : Language.{u,v}} {d : ℕ}, (Fin d ≃ (Σ k, L.Relations k)) → Word

def sentenceCode_type :=
  ∀ {L : Language.{u,v}} [L.IsRelational] {d : ℕ},
    (Fin d ≃ (Σ k, L.Relations k)) → L.Sentence → Word

def structureCode_type :=
  ∀ {L : Language.{u,v}} {d : ℕ} (s : Fin d ≃ (Σ k, L.Relations k)) (n : ℕ),
    0 < n → ((i : Fin d) → (Fin (s i).1 → Fin n) → Bool) → Word

def halting_type := ∀ T : Machine, Config T → Prop
def instructions_type := ∀ T : Machine, State T.q → Letter T.a → List (Instruction T.q T.a)
def machineCode_type := Machine → Word
def initial_type := ∀ T : Machine, Word → Config T
def execute_type := ∀ T : Machine, Config T → Instruction T.q T.a → Config T
def step_type := ∀ T : Machine, Config T → Config T → Prop
def deterministic_type := Machine → Prop
def branch_type := ∀ T : Machine, Word → (ℕ → Config T) → Prop
def accepts_type := Machine → Word → Prop
def stops_type := Machine → Prop
def polyTime_type := Machine → Prop
def recognizes_type := Machine → (Word → Prop) → Prop
def recursivelyEnumerable_type := (Word → Prop) → Prop
def machineDecidable_type := (Word → Prop) → Prop
def inP_type := (Word → Prop) → Prop
def inNP_type := (Word → Prop) → Prop

def invariantClass_type :=
  ∀ {L : Language.{u,v}} [L.IsRelational] {d : ℕ} [Finite (Σ n, L.Relations n)],
    (Fin d ≃ (Σ k, L.Relations k)) → (Word → Prop) → Prop

def structureCode_eq_type : Prop :=
  ∀ {L : Language.{u,v}} [L.IsRelational] {d : ℕ} [Finite (Σ k, L.Relations k)]
    (s : Fin d ≃ (Σ k, L.Relations k)) {M : Type w} [L.Structure M] [Finite M]
    [Nonempty M] {n : ℕ} (hn : 0 < n) (label : Fin n ≃ M)
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool),
    (∀ i t, b i t = true ↔ RelMap (s i).2 (label ∘ t)) →
    structureCode_value s n hn b = relationCode_value L s label

def step_absorbing_type : Prop :=
  ∀ (T : Machine) (c c' : Config T), halting_value T c →
    step_value T c c' → c' = c

def branch_exists_type : Prop :=
  ∀ (T : Machine) (w : Word), ∃ r, branch_value T w r

end Specs.JointFoundations.FND03
