import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_WordDefs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bits

/-! Binary input and machine cost conventions for GEO-02, D03. -/

namespace Specs.JointGeometry.BinaryModel

open Specs.JointGeometry.WordDefs (Word)

abbrev Bits := List Bool
abbrev Language := Bits → Prop
abbrev Parser (α : Type) := Bits → Option (α × Bits)

/-- Each little-endian payload bit is preceded by 1. A 0 in that position ends the code. -/
def frameBits : Bits → Bits
  | [] => [false]
  | b :: bs => true :: b :: frameBits bs

def readBits : Parser Bits
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (bs, tail) ← readBits rest
      pure (b :: bs, tail)
  | _ => none

def encodeNat (n : ℕ) : Bits := frameBits n.bits

def readNat : Parser ℕ := fun input => do
  let (bs, rest) ← readBits input
  let n := bs.foldr Nat.bit 0
  if n.bits = bs then some (n, rest) else none

def encodeInt (z : ℤ) : Bits := decide (z < 0) :: encodeNat z.natAbs

def readInt : Parser ℤ
  | [] => none
  | sign :: input => do
      let (n, rest) ← readNat input
      if sign then
        if n = 0 then none else some (-(n : ℤ), rest)
      else some ((n : ℤ), rest)

/-- Lean rationals store a reduced numerator and a strictly positive denominator. -/
def encodeRat (q : ℚ) : Bits := encodeInt q.num ++ encodeNat q.den

def readRat : Parser ℚ := fun input => do
  let (num, tail) ← readInt input
  let (den, rest) ← readNat tail
  if hd : den ≠ 0 then
    if hg : num.natAbs.Coprime den then some (⟨num, den, hd, hg⟩, rest) else none
  else none

def encodeSymbol {n : ℕ} (i : Fin n) : Bits := encodeNat i.val

def readSymbol (n : ℕ) : Parser (Fin n) := fun input => do
  let (i, rest) ← readNat input
  if h : i < n then some (⟨i, h⟩, rest) else none

def encodePair {α β : Type} (e₁ : α → Bits) (e₂ : β → Bits) (p : α × β) : Bits :=
  e₁ p.1 ++ e₂ p.2

def readPair {α β : Type} (r₁ : Parser α) (r₂ : Parser β) : Parser (α × β) := fun input => do
  let (a, tail) ← r₁ input
  let (b, rest) ← r₂ tail
  pure ((a, b), rest)

def encodeList {α : Type} (encode : α → Bits) (xs : List α) : Bits :=
  encodeNat xs.length ++ xs.flatMap encode

def readItems {α : Type} (read : Parser α) : ℕ → Parser (List α)
  | 0 => fun input => some ([], input)
  | n + 1 => fun input => do
      let (a, tail) ← read input
      let (as, rest) ← readItems read n tail
      pure (a :: as, rest)

def readList {α : Type} (read : Parser α) : Parser (List α) := fun input => do
  let (n, rest) ← readNat input
  readItems read n rest

/-- Finite sparse exponent data. Repeated indices contribute additively. -/
abbrev WordData (n : ℕ) := List (Fin n × ℕ)

noncomputable def WordData.value {n : ℕ} (w : WordData n) : Word (Fin n) :=
  (w.map fun (i, a) => Finsupp.single i a).sum

def encodeWord {n : ℕ} : WordData n → Bits :=
  encodeList (encodePair encodeSymbol encodeNat)

def readWord (n : ℕ) : Parser (WordData n) :=
  readList (readPair (readSymbol n) readNat)

structure ReplacementInput where
  arity : ℕ
  rules : List (WordData arity × WordData arity)
  left : WordData arity
  right : WordData arity

noncomputable def ReplacementInput.ruleValues (a : ReplacementInput) : List (Word (Fin a.arity) ×
    Word (Fin a.arity)) :=
  a.rules.map fun (u, v) => (u.value, v.value)

def encodeReplacement (a : ReplacementInput) : Bits :=
  encodeNat a.arity ++ encodeList (encodePair encodeWord encodeWord) a.rules ++
    encodeWord a.left ++ encodeWord a.right

def readReplacement : Parser ReplacementInput := fun input => do
  let (n, tail) ← readNat input
  let (rules, tail) ← readList (readPair (readWord n) (readWord n)) tail
  let (left, tail) ← readWord n tail
  let (right, rest) ← readWord n tail
  pure (⟨n, rules, left, right⟩, rest)

/-- Sparse polynomial data. The empty list denotes zero, and terms may cancel. -/
abbrev PolynomialData (n : ℕ) := List (ℚ × WordData n)

noncomputable def PolynomialData.value {n : ℕ} (p : PolynomialData n) :
    MvPolynomial (Fin n) ℚ :=
  (p.map fun (q, w) => MvPolynomial.monomial w.value q).sum

def encodePolynomial {n : ℕ} : PolynomialData n → Bits :=
  encodeList (encodePair encodeRat encodeWord)

def readPolynomial (n : ℕ) : Parser (PolynomialData n) :=
  readList (readPair readRat (readWord n))

structure IdealInput where
  arity : ℕ
  generators : List (PolynomialData arity)
  query : PolynomialData arity

def encodeIdeal (a : IdealInput) : Bits :=
  encodeNat a.arity ++ encodeList encodePolynomial a.generators ++ encodePolynomial a.query

def readIdeal : Parser IdealInput := fun input => do
  let (n, tail) ← readNat input
  let (generators, tail) ← readList (readPolynomial n) tail
  let (query, rest) ← readPolynomial n tail
  pure (⟨n, generators, query⟩, rest)

def ReplacementInput.Accepts (a : ReplacementInput) : Prop :=
  WordDefs.Joined a.ruleValues a.left.value a.right.value

def ReplacementInput.HasBoundedSides (d : ℕ) (a : ReplacementInput) : Prop :=
  (∀ r ∈ a.ruleValues, WordDefs.length r.1 ≤ d ∧ WordDefs.length r.2 ≤ d) ∧
    WordDefs.length a.left.value = 1 ∧ WordDefs.length a.right.value = 1

def IdealInput.Accepts (a : IdealInput) : Prop :=
  a.query.value ∈ Ideal.span {p | p ∈ a.generators.map PolynomialData.value}

def replacementLanguage : Language := fun input =>
  ∃ a : ReplacementInput, input = encodeReplacement a ∧ a.Accepts

def boundedReplacementLanguage (d : ℕ) : Language := fun input =>
  ∃ a : ReplacementInput, input = encodeReplacement a ∧ a.HasBoundedSides d ∧ a.Accepts

def idealMembershipLanguage : Language := fun input =>
  ∃ a : IdealInput, input = encodeIdeal a ∧ a.Accepts

/-- Zero is blank, one is the input bit 0, and two is the input bit 1. -/
abbrev Symbol (work : ℕ) := Fin (work + 3)

def bitSymbol {work : ℕ} (b : Bool) : Symbol work := if b then 2 else 1

inductive Move
  | left | stay | right
  deriving DecidableEq

def Move.offset : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A tape is indexed by integers and the head starts at cell zero. -/
structure Tape (work : ℕ) where
  head : ℤ
  cell : ℤ → Symbol work

def bitCells {work : ℕ} (input : Bits) (i : ℤ) : Symbol work :=
  if i < 0 then 0 else
    match input[i.toNat]? with
    | none => 0
    | some b => bitSymbol b

def Tape.writeMove {work : ℕ} (t : Tape work) (a : Symbol work) (d : Move) : Tape work :=
  ⟨t.head + d.offset, fun i => if i = t.head then a else t.cell i⟩

/-- Each nonhalting transition writes at the current heads and moves each by at most one cell. -/
inductive Action (tapes states work : ℕ)
  | halt (accept : Bool)
  | next (state : Fin (states + 1)) (write : Fin tapes → Symbol work) (move : Fin tapes → Move)

structure Configuration (tapes states work : ℕ) where
  state : Fin (states + 1)
  tape : Fin tapes → Tape work

/-- Both the control and the domain of the transition table are finite. -/
structure Machine (tapes : ℕ) where
  states : ℕ
  work : ℕ
  start : Fin (states + 1)
  transition : Fin (states + 1) → (Fin tapes → Symbol work) → Action tapes states work

abbrev Machine.Cfg {k : ℕ} (m : Machine k) := Configuration k m.states m.work

def Machine.initial {k : ℕ} (m : Machine k) (input : Bits) : m.Cfg :=
  ⟨m.start, fun t => ⟨0, if t.val = 0 then bitCells input else fun _ => 0⟩⟩

def Machine.instruction {k : ℕ} (m : Machine k) (c : m.Cfg) : Action k m.states m.work :=
  m.transition c.state (fun t => (c.tape t).cell (c.tape t).head)

def Machine.step {k : ℕ} (m : Machine k) (c : m.Cfg) : Option m.Cfg :=
  match m.instruction c with
  | .halt _ => none
  | .next q write move => some ⟨q, fun t => (c.tape t).writeMove (write t) (move t)⟩

/-- A halted configuration remains fixed for subsequent time indices. -/
def Machine.run {k : ℕ} (m : Machine k) (c : m.Cfg) : ℕ → m.Cfg
  | 0 => c
  | t + 1 =>
      let cur := m.run c t
      (m.step cur).getD cur

def Machine.haltsAt {k : ℕ} (m : Machine k) (input : Bits) (t : ℕ) (answer : Bool) : Prop :=
  m.instruction (m.run (m.initial input) t) = .halt answer

/-- Count distinct head positions from time zero through time t, inclusive. -/
def Machine.visited (m : Machine 1) (input : Bits) (t : ℕ) : Finset ℤ :=
  (Finset.range (t + 1)).image fun s => ((m.run (m.initial input) s).tape 0).head

def DecidesInSpace (m : Machine 1) (L : Language) (space : ℕ → ℕ) : Prop :=
  ∀ input, ∃ (t : ℕ) (answer : Bool),
    m.haltsAt input t answer ∧ (answer = true ↔ L input) ∧
      (m.visited input t).card ≤ space input.length

def ExpSpace (L : Language) : Prop :=
  ∃ (m : Machine 1) (p : Polynomial ℕ), DecidesInSpace m L (fun n => 2 ^ p.eval n)

/-- The last tape is initially blank. At halt it gives the binary output from cell zero,
with blanks outside that output. The output head may finish at any position. -/
def Machine.outputsAt {k : ℕ} (m : Machine (k + 2)) (input : Bits) (t : ℕ)
    (output : Bits) : Prop :=
  (∃ answer, m.haltsAt input t answer) ∧
    ((m.run (m.initial input) t).tape (Fin.last (k + 1))).cell = bitCells output

def PolyTimeComputable (f : Bits → Bits) : Prop :=
  ∃ (k : ℕ) (m : Machine (k + 2)) (p : Polynomial ℕ),
    ∀ input, ∃ t ≤ p.eval input.length, m.outputsAt input t (f input)

def PolyTimeManyOne (L K : Language) : Prop :=
  ∃ f : Bits → Bits, PolyTimeComputable f ∧ ∀ input, (L input ↔ K (f input))

def ExpSpaceHard (K : Language) : Prop :=
  ∀ L : Language, ExpSpace L → PolyTimeManyOne L K

/-! Types of the specification bindings. -/

private def typeOf {α : Sort u} (_ : α) : Sort u := α

def BitsType := typeOf (@Bits)
def LanguageType := typeOf (@Language)
def ParserType := typeOf (@Parser)
def frameBitsType := typeOf (@frameBits)
def readBitsType := typeOf (@readBits)
def encodeNatType := typeOf (@encodeNat)
def readNatType := typeOf (@readNat)
def encodeIntType := typeOf (@encodeInt)
def readIntType := typeOf (@readInt)
def encodeRatType := typeOf (@encodeRat)
def readRatType := typeOf (@readRat)
def encodeSymbolType := typeOf (@encodeSymbol)
def readSymbolType := typeOf (@readSymbol)
def encodePairType := typeOf (@encodePair)
def readPairType := typeOf (@readPair)
def encodeListType := typeOf (@encodeList)
def readItemsType := typeOf (@readItems)
def readListType := typeOf (@readList)
def WordDataType := typeOf (@WordData)
def WordData_valueType := typeOf (@WordData.value)
def encodeWordType := typeOf (@encodeWord)
def readWordType := typeOf (@readWord)
abbrev ReplacementInputValue := ReplacementInput
def ReplacementInputType := typeOf (@ReplacementInputValue)
def ReplacementInput_ruleValuesType := typeOf (@ReplacementInput.ruleValues)
def encodeReplacementType := typeOf (@encodeReplacement)
def readReplacementType := typeOf (@readReplacement)
def PolynomialDataType := typeOf (@PolynomialData)
def PolynomialData_valueType := typeOf (@PolynomialData.value)
def encodePolynomialType := typeOf (@encodePolynomial)
def readPolynomialType := typeOf (@readPolynomial)
abbrev IdealInputValue := IdealInput
def IdealInputType := typeOf (@IdealInputValue)
def encodeIdealType := typeOf (@encodeIdeal)
def readIdealType := typeOf (@readIdeal)
def ReplacementInput_AcceptsType := typeOf (@ReplacementInput.Accepts)
def ReplacementInput_HasBoundedSidesType := typeOf (@ReplacementInput.HasBoundedSides)
def IdealInput_AcceptsType := typeOf (@IdealInput.Accepts)
def replacementLanguageType := typeOf (@replacementLanguage)
def boundedReplacementLanguageType := typeOf (@boundedReplacementLanguage)
def idealMembershipLanguageType := typeOf (@idealMembershipLanguage)
def SymbolType := typeOf (@Symbol)
def bitSymbolType := typeOf (@bitSymbol)
abbrev MoveValue := Move
def MoveType := typeOf (@MoveValue)
def Move_offsetType := typeOf (@Move.offset)
abbrev TapeValue := Tape
def TapeType := typeOf (@TapeValue)
def bitCellsType := typeOf (@bitCells)
def Tape_writeMoveType := typeOf (@Tape.writeMove)
abbrev ActionValue := Action
def ActionType := typeOf (@ActionValue)
abbrev ConfigurationValue := Configuration
def ConfigurationType := typeOf (@ConfigurationValue)
abbrev MachineValue := Machine
def MachineType := typeOf (@MachineValue)
def Machine_CfgType := typeOf (@Machine.Cfg)
def Machine_initialType := typeOf (@Machine.initial)
def Machine_instructionType := typeOf (@Machine.instruction)
def Machine_stepType := typeOf (@Machine.step)
def Machine_runType := typeOf (@Machine.run)
def Machine_haltsAtType := typeOf (@Machine.haltsAt)
def Machine_visitedType := typeOf (@Machine.visited)
def DecidesInSpaceType := typeOf (@DecidesInSpace)
def ExpSpaceType := typeOf (@ExpSpace)
def Machine_outputsAtType := typeOf (@Machine.outputsAt)
def PolyTimeComputableType := typeOf (@PolyTimeComputable)
def PolyTimeManyOneType := typeOf (@PolyTimeManyOne)
def ExpSpaceHardType := typeOf (@ExpSpaceHard)
end Specs.JointGeometry.BinaryModel
