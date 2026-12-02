import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.VerifierTableau

namespace TopicsUA.CSP.Circuits

open TimeModelSpec (Word Language unary readUnary)

inductive Gate where
  | input
  | constant (value : Bool)
  | not (source : Nat)
  | and (left right : Nat)
  deriving DecidableEq, Repr

def Gate.bounded (i : Nat) : Gate → Prop
  | .input | .constant _ => True
  | .not j => j < i
  | .and j k => j < i ∧ k < i

instance (g : Gate) (i : Nat) : Decidable (g.bounded i) := by
  cases g <;> unfold Gate.bounded <;> infer_instance

/-- Positions are zero-indexed. Each predecessor precedes its gate. -/
structure Circuit where
  gates : List Gate
  output : Nat
  output_lt : output < gates.length
  bounded : ∀ i : Fin gates.length, (gates[i.val]).bounded i.val

def Gate.eval (g : Gate) (input : Bool) (wire : Nat → Bool) : Bool :=
  match g with
  | .input => input
  | .constant b => b
  | .not i => !wire i
  | .and i j => wire i && wire j

/-- The assignment gives the bit of each free input gate by its position. -/
def gateValues (gates : List Gate) (assignment : Nat → Bool) : List Bool :=
  gates.foldl
    (fun values g =>
      values ++ [g.eval (assignment values.length) (fun i => values[i]?.getD false)]) []

def evaluate (c : Circuit) (assignment : Nat → Bool) : Bool :=
  (gateValues c.gates assignment)[c.output]?.getD false

def Satisfiable (c : Circuit) : Prop :=
  ∃ assignment : Nat → Bool, evaluate c assignment = true

def encodeGate : Gate → Word
  | .input => [false, false]
  | .constant b => [false, true, b]
  | .not i => [true, false] ++ unary i
  | .and i j => [true, true] ++ unary i ++ unary j

def readGate : Word → Option (Gate × Word)
  | false :: false :: rest => some (.input, rest)
  | false :: true :: b :: rest => some (.constant b, rest)
  | true :: false :: rest => do
    let (i, tail) ← readUnary rest
    pure (.not i, tail)
  | true :: true :: rest => do
    let (i, rest) ← readUnary rest
    let (j, tail) ← readUnary rest
    pure (.and i j, tail)
  | _ => none

def encodeCircuit (c : Circuit) : Word :=
  [true] ++ unary c.gates.length ++ c.gates.flatMap encodeGate ++ unary c.output

def decodeCircuit : Word → Option Circuit
  | true :: rest => do
    let (n, rest) ← readUnary rest
    let (gates, rest) ← TimeModelSpec.readList readGate n rest
    let (output, tail) ← readUnary rest
    if tail.isEmpty then
      if h : output < gates.length ∧
          ∀ i : Fin gates.length, (gates[i.val]).bounded i.val then
        some ⟨gates, output, h.1, h.2⟩
      else none
    else none
  | _ => none

/-- Failure has the empty representation. Success carries the entire canonical code. -/
def encodeParsedCircuit : Option Circuit → Word
  | none => []
  | some c => encodeCircuit c

def circuitLanguage : Language :=
  fun w => ∃ c, decodeCircuit w = some c ∧ Satisfiable c

/-- The first bound + 1 input positions encode the length by a run of true
bits up to the first false. The next bound positions hold the payload.
An unterminated length is rejected. Positions after the used payload are ignored. -/
def paddedCertificate (bound : Nat) (assignment : Nat → Bool) : Option Word := do
  let markers : Word := List.ofFn (fun i : Fin (bound + 1) => assignment i.val)
  let payload : Word := List.ofFn (fun i : Fin bound => assignment (bound + 1 + i.val))
  let (used, _) ← readUnary markers
  if used ≤ bound then some (payload.take used) else none

end TopicsUA.CSP.Circuits

namespace TopicsUA.CSP.Tableau.Formula

variable {ι : Type}

/-- Number of new gates emitted by the formula. Variables are existing wires. -/
def gateCount : Formula ι → Nat
  | .var _ => 0
  | .constant _ => 1
  | .not e => e.gateCount + 1
  | .and left right => left.gateCount + right.gateCount + 1

end TopicsUA.CSP.Tableau.Formula

namespace TopicsUA.CSP.Circuits.BooleanFormula

open Tableau (Formula)

/-- Append a formula to an already emitted gate list, keeping the wires it uses.
Every Boolean connective and constant emits one gate. -/
def lower : (base : List Gate) → Formula Nat → List Gate × Nat
  | base, .var i => (base, i)
  | base, .constant b => (base ++ [.constant b], base.length)
  | base, .not e =>
    let (gs, wire) := lower base e
    (gs ++ [.not wire], gs.length)
  | base, .and p q =>
    let (gs, left) := lower base p
    let (gs', right) := lower gs q
    (gs' ++ [.and left right], gs'.length)

/-- Each block allocates the same number of gates and has its output at its
last position. The padding makes all inter-row addresses arithmetic. -/
def lowerBlock (base : List Gate) (budget : Nat) (e : Formula Nat) : List Gate :=
  let (gs, i) := lower base e
  gs ++ List.replicate (budget - e.gateCount) (.constant false) ++ [.and i i]

/-- Formula outputs in a row are appended in order. A formula may only read
wires from the original prefix of this row. -/
def lowerRow (base : List Gate) (budget : Nat) (formulas : List (Formula Nat)) : List Gate :=
  formulas.foldl (fun gs e => lowerBlock gs budget e) base

def rowOutput (baseLength budget i : Nat) : Nat :=
  baseLength + i * (budget + 1) + budget

end TopicsUA.CSP.Circuits.BooleanFormula

namespace TopicsUA.CSP.Circuits.ScheduleLowering

open Tableau (Formula Schedule)
open BooleanFormula

variable {inputs width : Nat}

/-- The assignment fixes each of these input gates by its absolute position. -/
def inputGates (n : Nat) : List Gate := List.replicate n .input

def emitLayer {α : Type} (gs : List Gate) (budget : Nat) (address : α → Nat)
    (formulas : Fin width → Formula α) : List Gate :=
  lowerRow gs budget (List.ofFn fun i => (formulas i).map address)

def Fits (s : Schedule inputs) (budget : Nat) : Prop :=
  (∀ i, (s.initial i).gateCount ≤ budget) ∧
    (∀ i, (s.transition i).gateCount ≤ budget) ∧ s.output.gateCount ≤ budget

variable (s : Schedule inputs) (budget : Nat)

def rowStart (row : Nat) : Nat := inputs + row * (s.width * (budget + 1))

def slotWire (r : Nat) (i : Fin s.width) : Nat :=
  rowOutput (rowStart s budget r) budget i.val

def frameGates : Nat → List Gate
  | 0 => emitLayer (inputGates inputs) budget Fin.val s.initial
  | r + 1 => emitLayer (frameGates r) budget (slotWire s budget r) s.transition

def outputRef : Tableau.Reference inputs s.width → Nat :=
  Sum.elim Fin.val (slotWire s budget s.steps)

/-- The circuit contains the input block, all tableau rows in order, and the
final output block. The equalities refer to the gates of the circuit itself. -/
def LowersSchedule (c : Circuit) : Prop :=
  Fits s budget ∧
    c.gates = lowerBlock (frameGates s budget s.steps) budget (s.output.map (outputRef s budget)) ∧
    c.output = rowStart s budget (s.steps + 1) + budget

end TopicsUA.CSP.Circuits.ScheduleLowering

namespace TopicsUA.CSP.VerifierCircuitSpec

open Circuits
open TimeModelSpec (Word Language)

def GateValuesType := List Gate → (Nat → Bool) → List Bool
def EvaluateType := Circuit → (Nat → Bool) → Bool
def SatisfiableType := Circuit → Prop
def EncodeType := Circuit → Word
def DecodeType := Word → Option Circuit
def LanguageType := Language
def PaddedCertificateType := Nat → (Nat → Bool) → Option Word

def GateValuesLength : Prop :=
  ∀ (gates : List Gate) assignment, (gateValues gates assignment).length = gates.length

def GateValuesAt : Prop :=
  ∀ (gates : List Gate) (assignment : Nat → Bool) (i : Fin gates.length),
    (gateValues gates assignment)[i.val]?.getD false =
      (gates[i.val]).eval (assignment i.val)
        (fun j => (gateValues (gates.take i.val) assignment)[j]?.getD false)

def DecodeExact : Prop :=
  ∀ w c, decodeCircuit w = some c ↔ encodeCircuit c = w

def DecodeEncode : Prop :=
  ∀ c, decodeCircuit (encodeCircuit c) = some c

def EncodingSize : Prop :=
  ∀ c, let n := c.gates.length
    n ≤ (encodeCircuit c).length ∧ (encodeCircuit c).length ≤ 2 * n * n + 5 * n + 2

def ParsingTime : Prop :=
  TimeModelSpec.polyTime id encodeParsedCircuit decodeCircuit

def LanguageEncode : Prop :=
  ∀ c, circuitLanguage (encodeCircuit c) ↔ Satisfiable c

def PaddedCertificateRange : Prop :=
  ∀ (bound : Nat) (c : Word),
    (∃ a, paddedCertificate bound a = some c) ↔ c.length ≤ bound

/-- Exact verifier semantics for every assignment, including invalid length words. -/
def SimulatesVerifier (q : Polynomial Nat) (verify : Word → Bool) (build : Word → Circuit) : Prop :=
  ∀ w a, evaluate (build w) a =
    ((paddedCertificate (q.eval w.length) a).map
      (fun c => verify (TimeModelSpec.pairWords w c))).getD false

/-- The certificate length flags and payload occupy the entire free-input block. -/
def HasCertificateInputs (q : Polynomial Nat) (build : Word → Circuit) : Prop :=
  ∀ w i, (build w).gates[i]? = some Gate.input ↔ i < 2 * q.eval w.length + 1

/-- The gates implement the certified schedule for a machine computing the
given verifier. A polynomial supplies the common gate budget of the blocks. -/
def LowersVerifier (q : Polynomial Nat) (verify : Word → Bool) (build : Word → Circuit) : Prop :=
  ∃ (m : Turing.TM2ComputableInPolyTime id TimeModelSpec.decisionBit verify)
    (alphabets : ∀ k, Fintype (m.tm.Γ k)) (budget : Polynomial Nat),
    letI := alphabets
    ∃ compiler : Tableau.Compiler q verify m, ∀ w,
      ScheduleLowering.LowersSchedule (compiler.build w) (budget.eval w.length) (build w)

def HasPolynomialSize (build : Word → Circuit) : Prop :=
  ∃ p : Polynomial Nat, ∀ w, (encodeCircuit (build w)).length ≤ p.eval w.length

def VerifierCompilation : Prop :=
  ∀ (q : Polynomial Nat) (verify : Word → Bool),
    TimeModelSpec.polyTime id TimeModelSpec.decisionBit verify →
    ∃ build : Word → Circuit,
      SimulatesVerifier q verify build ∧ HasCertificateInputs q build ∧
        LowersVerifier q verify build ∧ HasPolynomialSize build ∧
        TimeModelSpec.polyTime id encodeCircuit build

def VerifierReduction : Prop :=
  ∀ L : Language, TimeModelSpec.inNP L → TimeModelSpec.manyOneReduction L circuitLanguage

end TopicsUA.CSP.VerifierCircuitSpec
