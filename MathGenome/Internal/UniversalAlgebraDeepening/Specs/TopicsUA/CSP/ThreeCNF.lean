import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.VerifierCircuits

namespace TopicsUA.CSP.ThreeCNF

open TimeModelSpec (Word Language unary readIndex)
open Circuits (Circuit Gate)

structure Literal (numVars : Nat) where
  var : Fin numVars
  positive : Bool
  deriving DecidableEq

structure Clause (numVars : Nat) where
  first : Literal numVars
  second : Literal numVars
  third : Literal numVars
  deriving DecidableEq

structure Formula where
  numVars : Nat
  clauses : List (Clause numVars)

def Assignment (F : Formula) := Fin F.numVars → Bool

def Literal.eval {n : Nat} (l : Literal n) (a : Fin n → Bool) : Bool :=
  if l.positive then a l.var else !a l.var

def Clause.eval {n : Nat} (c : Clause n) (a : Fin n → Bool) : Bool :=
  c.first.eval a || c.second.eval a || c.third.eval a

def Satisfies (F : Formula) (a : Assignment F) : Prop :=
  ∀ c ∈ F.clauses, c.eval a = true

def Satisfiable (F : Formula) : Prop := ∃ a : Assignment F, Satisfies F a

def encodeLiteral {n : Nat} (l : Literal n) : Word :=
  l.positive :: unary l.var.val

def encodeClause {n : Nat} (c : Clause n) : Word :=
  true :: (encodeLiteral c.first ++ encodeLiteral c.second ++ encodeLiteral c.third)

/-- The header and unary variable count are followed by tagged clauses and a
terminating false tag. Each literal carries its sign and a unary index. -/
def encodeFormula (F : Formula) : Word :=
  true :: (unary F.numVars ++ F.clauses.flatMap encodeClause ++ [false])

def readLiteral (n : Nat) : Word → Option (Literal n × Word)
  | sign :: w => (readIndex n w).map fun (i, rest) => (⟨i, sign⟩, rest)
  | [] => none

def readClause (n : Nat) (w : Word) : Option (Clause n × Word) := do
  let (a, w) ← readLiteral n w
  let (b, w) ← readLiteral n w
  let (c, w) ← readLiteral n w
  pure (⟨a, b, c⟩, w)

/-- Fuel starts at the input length. Each clause consumes its tag and literals. -/
def readClauses (n : Nat) : Nat → Word → Option (List (Clause n))
  | _, [false] => some []
  | fuel + 1, true :: w => do
    let (c, rest) ← readClause n w
    let cs ← readClauses n fuel rest
    pure (c :: cs)
  | _, _ => none

def decodeFormula : Word → Option Formula
  | true :: w => do
    let (n, rest) ← TimeModelSpec.readUnary w
    let clauses ← readClauses n rest.length rest
    pure ⟨n, clauses⟩
  | _ => none

def language : Language :=
  fun w => ∃ F, decodeFormula w = some F ∧ Satisfiable F

def Clause.unit {n : Nat} (a : Literal n) : Clause n := ⟨a, a, a⟩

def Clause.two {n : Nat} (a b : Literal n) : Clause n := ⟨a, b, b⟩

def gateClauses {n : Nat} (z : Fin n) (g : Gate) (h : g.bounded z.val) : List (Clause n) :=
  let p : Literal n := ⟨z, true⟩
  let q : Literal n := ⟨z, false⟩
  match g with
  | .input => []
  | .constant b => [Clause.unit ⟨z, b⟩]
  | .not i =>
    let x : Fin n := ⟨i, h.trans z.isLt⟩
    [Clause.two q ⟨x, false⟩, Clause.two p ⟨x, true⟩]
  | .and i j =>
    let x : Fin n := ⟨i, h.1.trans z.isLt⟩
    let y : Fin n := ⟨j, h.2.trans z.isLt⟩
    [Clause.two q ⟨x, true⟩, Clause.two q ⟨y, true⟩, ⟨p, ⟨x, false⟩, ⟨y, false⟩⟩]

def ofCircuit (c : Circuit) : Formula where
  numVars := c.gates.length
  clauses := (List.ofFn (fun i : Fin c.gates.length =>
    gateClauses i c.gates[i.val] (c.bounded i))).flatten ++
      [Clause.unit ⟨⟨c.output, c.output_lt⟩, true⟩]

def circuitToCNF (w : Word) : Word :=
  match Circuits.decodeCircuit w with
  | none => []
  | some c => encodeFormula (ofCircuit c)

end TopicsUA.CSP.ThreeCNF

namespace TopicsUA.CSP.ThreeCNFSpec

open ThreeCNF
open TimeModelSpec (Word Language)
open Circuits (Circuit Gate)

def AssignmentType := Formula → Type
def LiteralEvalType := ∀ {n : Nat}, Literal n → (Fin n → Bool) → Bool
def ClauseEvalType := ∀ {n : Nat}, Clause n → (Fin n → Bool) → Bool
def SatisfiesType := ∀ F : Formula, Assignment F → Prop
def SatisfiableType := Formula → Prop
def EncodeType := Formula → Word
def DecodeType := Word → Option Formula
def LanguageType := Language
def OfCircuitType := Circuit → Formula
def CircuitToCNFType := Word → Word

def DecodeEncode : Prop :=
  ∀ F, decodeFormula (encodeFormula F) = some F

def DecodeExact : Prop :=
  ∀ w F, decodeFormula w = some F ↔ encodeFormula F = w

def EmptyRejected : Prop := ¬ language []

def LanguageEncode : Prop :=
  ∀ F, language (encodeFormula F) ↔ Satisfiable F

def FormulaEncodingSize : Prop :=
  ∀ F,
    F.numVars + F.clauses.length + 3 ≤ (encodeFormula F).length ∧
    (encodeFormula F).length ≤
      F.numVars + 3 + F.clauses.length * (3 * F.numVars + 4)

def CircuitExtension : Prop :=
  ∀ (c : Circuit) (inputs : Nat → Bool), Circuits.evaluate c inputs = true ↔
    ∃ a : Assignment (ofCircuit c),
      (∀ i : Fin c.gates.length, c.gates[i.val] = Gate.input → a i = inputs i.val) ∧
      Satisfies (ofCircuit c) a

def CircuitClauseBound : Prop :=
  ∀ c, (ofCircuit c).clauses.length ≤ 3 * c.gates.length + 1

def CircuitToCNFSize : Prop :=
  ∀ w, let n := w.length
    (circuitToCNF w).length ≤ n + 3 + (3 * n + 1) * (3 * n + 4)

def CircuitToCNFTime : Prop :=
  TimeModelSpec.polyTime id id circuitToCNF

def CircuitToCNFCorrect : Prop :=
  ∀ w, Circuits.circuitLanguage w ↔ language (circuitToCNF w)

def Reduction : Prop :=
  TimeModelSpec.manyOneReduction Circuits.circuitLanguage language

end TopicsUA.CSP.ThreeCNFSpec
