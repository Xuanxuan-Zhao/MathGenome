import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

namespace TopicsUA.CSP.Runtime.AffineRecoveryWordsSpec

open Affine
open MembershipQuerySpec (Program RecoveredEquation seeds collect moves)
open LiftingQueriesSpec (ProjectedEquation)
open FieldArithmeticSpec (FieldOp encodeList encodeSelected encodeSpace encodeVector)
open TimeModelSpec (Word pairWords unpairWords unary readUnary readList optionalPair separatePair polyTime)

/-- The coefficient and anchor blocks use the same scalar order as the vector codec. -/
def encodeRecovered {P : PrimeSpace} (e : RecoveredEquation P) : Word :=
  unary e.prime.val ++
    (List.finRange (P.dimension e.prime)).flatMap (fun i => unary (e.coefficient i).val) ++
    (List.finRange (P.dimension e.prime)).flatMap (fun i => unary (e.anchor i).val)

def encodeRecovery {P : PrimeSpace} : MembershipQuerySpec.Result P → Word
  | none => [false]
  | some e => true :: encodeRecovered e

def encodeProjected {P : PrimeSpace} (e : ProjectedEquation P) : Word :=
  encodeSelected P e.selected ++ encodeRecovered e.equation

def encodeProjection {P : PrimeSpace} : Option (List (ProjectedEquation P)) → Word
  | none => [false]
  | some es => true :: encodeList encodeProjected es

def encodeCoordinate {P : PrimeSpace} (c : P.Coordinate) : Word :=
  unary c.1.val ++ unary c.2.val

def encodeSeedBatch (P : PrimeSpace) (points : List P.Point) : Word :=
  true :: encodeList (fun x : P.Point => encodeVector x) points

def linkedBatchInput (P : PrimeSpace) (points : List P.Point) : Word :=
  pairWords (encodeSpace P) (encodeSeedBatch P points)

def linkedInput (P : PrimeSpace) : Word := linkedBatchInput P (seeds P)

def projectedFromInput (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) : Word :=
  encodeSpace P ++ encodeList encodeCoordinate cs ++ encodeSelected P free ++
    encodeList encodeProjected rows

/-- Membership and seed dispatch are distinct ports. Only a projected membership
ask carries an ambient selection mask. Seed checkpoints receive a word reply. -/
inductive Port where
  | done (result : Word)
  | seed (request saved : Word)
  | ask (selected : Option Word) (point saved : Word)
  | scalar (request saved : Word)

def encodeSelection : Option Word → Word
  | none => [false]
  | some mask => true :: mask

def portWord : Port → Word
  | .done result => false :: result
  | .seed request saved => true :: false :: false :: pairWords request saved
  | .ask selected point saved =>
    true :: true :: pairWords (encodeSelection selected) (pairWords point saved)
  | .scalar request saved => true :: false :: true :: pairWords request saved

/-- A seed checkpoint continues with the entries it receives. A scalar action
uses the dispatcher result before decoding the next coefficient. -/
inductive AuditSchedule where
  | done (result : Word)
  | seed (P : PrimeSpace) (next : List P.Point → AuditSchedule)
  | ask (selected : Option Word) (point : Word) (next : Bool → AuditSchedule)
  | scalar (p : Nat) (hp : p.Prime) (op : FieldOp) (a b : ZMod p)
      (next : ZMod p → AuditSchedule)

def auditRecoveryProgram {P : PrimeSpace} {α : Type} (selected : Option Word)
    (finish : α → AuditSchedule) : Program P α → AuditSchedule
  | .done a => finish a
  | .ask x next => .ask selected (encodeVector x)
    (fun b => auditRecoveryProgram selected finish (next b))

/-- Decode the scalar values in order, consuming each computation's result. -/
def auditVector {K : Type} : (n : Nat) →
    (Fin n → (K → AuditSchedule) → AuditSchedule) → ((Fin n → K) → AuditSchedule) → AuditSchedule
  | 0, _, finish => finish Fin.elim0
  | n + 1, get, finish => get 0 fun b =>
    auditVector n (fun i => get i.succ) (fun rest => finish (Fin.cons b rest))

def auditReadEquation {P : PrimeSpace} (anchor : P.Point)
    (hits : List (P.Coordinate × P.Point)) (finish : MembershipQuerySpec.Result P → AuditSchedule) :
    AuditSchedule :=
  match hits with
  | [] => finish none
  | hit :: _ =>
    let p := hit.1.1
    let hp := P.isPrime p.val p.property
    auditVector (P.dimension p) (fun i next =>
      match hits.find? (fun entry => decide (entry.1 = ⟨p, i⟩)) with
      | none => next 0
      | some entry =>
        .scalar p.val hp .sub (entry.2 p i) (anchor p i) (fun difference =>
          .scalar p.val hp .inv difference 0 next))
      (fun coefficients => finish (some ⟨p, coefficients, anchor p⟩))

def auditRecoveryFrom {P : PrimeSpace} (selected : Option Word)
    (points : List P.Point) (finish : MembershipQuerySpec.Result P → AuditSchedule) :
    AuditSchedule :=
  auditRecoveryProgram selected (fun
    | [] => finish none
    | anchor :: _ =>
      auditRecoveryProgram selected (fun hits => auditReadEquation anchor hits finish)
        (collect Prod.snd true (moves anchor) Program.done))
    (collect id false points Program.done)

def linkedAudit (P : PrimeSpace) (points : List P.Point) : AuditSchedule :=
  auditRecoveryFrom none points (fun e => .done (encodeRecovery e))

/-- An optional raw word, keeping a successful empty payload distinct from failure. -/
def tagOption (o : Option Word) : Word :=
  (o.map (fun w => true :: w)).getD []

namespace UnaryFields

/-- Retain exactly the given number of complete unary records and their suffix. -/
def split : Nat → Word → Option (Word × Word)
  | 0, input => some ([], input)
  | n + 1, input => do
    let (a, rest) ← readUnary input
    let (front, tail) ← split n rest
    return (unary a ++ front, tail)

def splitInput (input : Word) : Option (Word × Word) := do
  let (n, rest) ← readUnary input
  split n rest

def SplitType := Nat → Word → Option (Word × Word)
def SplitInputType := Word → Option (Word × Word)

def SplitReadList : Prop :=
  ∀ n input, split n input =
    (readList readUnary n input).map (fun (values, tail) => (values.flatMap unary, tail))

def SplitInputTime : Prop :=
  polyTime id id (optionalPair ∘ splitInput)

end UnaryFields

def unarySplitWord (r : Option (Nat × Word)) : Word :=
  optionalPair (r.map fun (n, rest) => (unary n, rest))

def UnarySplitWordType := Option (Nat × Word) → Word

def ReadUnaryTime : Prop :=
  polyTime id unarySplitWord readUnary

def TailTime : Prop :=
  polyTime (id : Word → Word) id List.tail

def UnaryPolynomialTime : Prop :=
  ∀ p : Polynomial Nat, polyTime unary unary p.eval

def askInput (p : Option Word × (Word × Word)) : Word :=
  separatePair (encodeSelection p.1, separatePair p.2)

/-- The encoders for all four ports, together with the common exact pair delimiter. -/
def PortWords : Prop :=
  polyTime id portWord Port.done ∧
  polyTime separatePair portWord (fun p : Word × Word => Port.seed p.1 p.2) ∧
  polyTime askInput portWord (fun p : Option Word × (Word × Word) => Port.ask p.1 p.2.1 p.2.2) ∧
  polyTime separatePair portWord (fun p : Word × Word => Port.scalar p.1 p.2) ∧
  polyTime separatePair id (fun p : Word × Word => pairWords p.1 p.2) ∧
  polyTime id optionalPair unpairWords ∧
  ∀ x c, unpairWords (pairWords x c) = some (x, c)

/-- The parser uses the header only for its layout and keeps each supplied point word. -/
def EntryWords : Prop :=
  ∃ (ordinaryDimension : Nat → Word → Word)
    (splitPoint : Word → Word → Option (Word × Word))
    (seedRecords : (Word × Word) → Option Word)
    (linkedSeedRecords : Nat → Word → Option Word),
    (∀ m, 3 ≤ m → polyTime id id (ordinaryDimension m)) ∧
    (∀ m (P : PrimeSpace), BasicSpec.validArity P m →
      ordinaryDimension m (encodeSpace P) = unary (Fintype.card P.Coordinate)) ∧
    polyTime separatePair optionalPair (fun p : Word × Word => splitPoint p.1 p.2) ∧
    (∀ (P : PrimeSpace) (point : P.Point) tail,
      splitPoint (unary (Fintype.card P.Coordinate)) (encodeVector point ++ tail) =
        some (encodeVector point, tail)) ∧
    polyTime separatePair tagOption seedRecords ∧
    (∀ (P : PrimeSpace) (points : List P.Point),
      seedRecords (unary (Fintype.card P.Coordinate), encodeSeedBatch P points) =
        some (FrameWordScansSpec.writeCounted (points.map (fun x => encodeVector x)))) ∧
    (∀ m, 3 ≤ m → polyTime id tagOption (linkedSeedRecords m)) ∧
    (∀ m (P : PrimeSpace) (points : List P.Point), BasicSpec.validArity P m →
      linkedSeedRecords m (linkedBatchInput P points) =
        some (FrameWordScansSpec.writeCounted (points.map (fun x => encodeVector x))))

namespace ProjectionFields

/-- In order, the header, pending addresses, selection mask, and counted row suffix. -/
abbrev Fields := Word × Word × Word × Word

def encodeFields (fields : Fields) : Word :=
  separatePair (fields.1, separatePair (fields.2.1, separatePair fields.2.2))

def optionalFields (fields : Option Fields) : Word :=
  tagOption (fields.map encodeFields)

def assemble (fields : Fields) : Word :=
  fields.1 ++ fields.2.1 ++ fields.2.2.1 ++ fields.2.2.2

def projectedFields (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) : Fields :=
  (encodeSpace P, encodeList encodeCoordinate cs, encodeSelected P free,
    encodeList encodeProjected rows)

def Assemblies : Prop :=
  polyTime encodeFields id assemble ∧
  ∀ (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
    assemble (projectedFields P cs free rows) = projectedFromInput P cs free rows

/-- Row contents are opaque to state splitting and insertion. -/
def StateWords : Prop :=
  ∃ (splitCountedPairs : Word → Option (Word × Word))
    (splitState : Word → Option Fields)
    (prependRow : (Word × Word) → Option Word),
    polyTime id optionalPair splitCountedPairs ∧
    (∀ (pairs : List (Nat × Nat)) suffix,
      let front := encodeList (fun p => unary p.1 ++ unary p.2) pairs
      splitCountedPairs (front ++ suffix) = some (front, suffix)) ∧
    polyTime id optionalFields splitState ∧
    (∀ (P : PrimeSpace) (cs : List P.Coordinate)
      (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
      splitState (projectedFromInput P cs free rows) = some (projectedFields P cs free rows)) ∧
    (∀ (header pending : List (Nat × Nat)) (mask rowSuffix : Word),
      mask.length = (header.map Prod.snd).sum →
      let write := encodeList (fun p : Nat × Nat => unary p.1 ++ unary p.2)
      let fields : Fields := (write header, write pending, mask, rowSuffix)
      splitState (assemble fields) = some fields) ∧
    (∀ input fields, splitState input = some fields → assemble fields = input) ∧
    polyTime separatePair tagOption prependRow ∧
    (∀ row n suffix, prependRow (row, unary n ++ suffix) =
      some (unary (n + 1) ++ row ++ suffix))

end ProjectionFields

end TopicsUA.CSP.Runtime.AffineRecoveryWordsSpec
