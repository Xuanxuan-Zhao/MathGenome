import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.MembershipQueries
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

/-! The word interface for the ordered single-coordinate moves in affine recovery. -/

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWordsSpec

open Affine
open TimeModelSpec (Word unary readUnary pairWords polyTime)
open MembershipQuerySpec (coordinates scalars replace moves)

structure RecordView where
  prime : Nat
  coordinate : Nat
  old : Nat
  replacement : Nat
  point : Word

def encodeRecord (prime coordinate old replacement : Nat) (point : Word) : Word :=
  unary prime ++ unary coordinate ++ unary old ++ unary replacement ++ point

abbrev ReadRecordType := Word → Option RecordView

def readRecord : ReadRecordType := fun w => do
  let (prime, w) ← readUnary w
  let (coordinate, w) ← readUnary w
  let (old, w) ← readUnary w
  let (replacement, point) ← readUnary w
  pure ⟨prime, coordinate, old, replacement, point⟩

namespace ScalarReplacement

def replaceAt : Nat → Nat → Word → Option Word
  | 0, a, w => (readUnary w).map fun (_, tail) => unary a ++ tail
  | i + 1, a, w => do
    let (b, tail) ← readUnary w
    let rest ← replaceAt i a tail
    pure (unary b ++ rest)

abbrev ReplaceWordType := Word → Word

/-- Input starts with the global coordinate ordinal and the new scalar value
in unary. A successful result starts with true and contains the updated vector. -/
def replaceWord : ReplaceWordType := fun w =>
  match (do
    let (i, rest) ← readUnary w
    let (a, vector) ← readUnary rest
    replaceAt i a vector) with
  | some out => true :: out
  | none => []

def ReplaceWordTime : Prop := polyTime id id replaceWord

def ReplaceWordMove : Prop :=
  ∀ {P : PrimeSpace} (t : P.Point) (c : P.Coordinate) (a : P.Scalar c.1),
    replaceWord (unary ((coordinates P).idxOf c) ++ unary a.val ++
      FieldArithmeticSpec.encodeVector t) =
      true :: FieldArithmeticSpec.encodeVector (replace t c a)

end ScalarReplacement

def alternatives {P : PrimeSpace} (t : P.Point) :
    List (Σ c : P.Coordinate, P.Scalar c.1) :=
  (coordinates P).flatMap fun c =>
    ((scalars P c.1).erase (t c.1 c.2)).map fun a => ⟨c, a⟩

def encodeMove {P : PrimeSpace} (t : P.Point) (c : P.Coordinate)
    (a : P.Scalar c.1) : Word :=
  encodeRecord c.1.val c.2.val (t c.1 c.2).val a.val
    (FieldArithmeticSpec.encodeVector (replace t c a))

def records {P : PrimeSpace} (t : P.Point) : List Word :=
  (alternatives t).map fun entry => encodeMove t entry.1 entry.2

def encodeMoves {P : PrimeSpace} (t : P.Point) : Word :=
  FrameWordScansSpec.writeCounted (records t)

def input {P : PrimeSpace} (t : P.Point) : Word :=
  pairWords (FieldArithmeticSpec.encodeSpace P) (FieldArithmeticSpec.encodeVector t)

/-- The transducer is total on arbitrary words. Its exact output on a valid
input is one length-delimited record for every reference move in order. -/
def MoveWords : Prop :=
  ∀ m : Nat, 3 ≤ m →
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ (P : PrimeSpace), BasicSpec.validArity P m →
        ∀ (t : P.Point), run (input t) = encodeMoves t

def RecordWidths : Prop :=
  ∀ m : Nat, 3 ≤ m →
    ∃ bound : Polynomial Nat,
      ∀ (P : PrimeSpace), BasicSpec.validArity P m →
        ∀ (t : P.Point),
          (records t).length ≤ bound.eval (input t).length ∧
          (∀ w ∈ records t, w.length ≤ bound.eval (input t).length) ∧
          (encodeMoves t).length ≤ bound.eval (input t).length

def MovesAgreement : Prop :=
  ∀ {P : PrimeSpace} (t : P.Point),
    (alternatives t).map (fun entry => (entry.1, replace t entry.1 entry.2)) = moves t

def ReadAgreement : Prop :=
  ∀ (prime coordinate old replacement : Nat) (point : Word),
    readRecord (encodeRecord prime coordinate old replacement point) =
      some ⟨prime, coordinate, old, replacement, point⟩

abbrev IndexRecordType := Word → Word

def indexRecord : IndexRecordType := FrameWordScansSpec.access

/-- The unary ordinal precedes the counted word. The success tag separates a
found record from an invalid request or an out-of-range ordinal. -/
def IndexWords : Prop :=
  FrameWordScansSpec.RetainingTime indexRecord ∧
    ∀ {P : PrimeSpace} (t : P.Point) (i : Nat),
      indexRecord (unary i ++ encodeMoves t) =
        FrameWordScansSpec.reply ((records t)[i]?)

/-- The lookup exposes the numerical address and scalar values together with the
whole point of the same reference move. -/
def IndexedView : Prop :=
  ∀ {P : PrimeSpace} (t : P.Point) (i : Nat),
    (match indexRecord (unary i ++ encodeMoves t) with
      | true :: w => readRecord w
      | _ => none) =
      ((alternatives t)[i]?).map (fun entry =>
        ⟨entry.1.1.val, entry.1.2.val, (t entry.1.1 entry.1.2).val, entry.2.val,
          FieldArithmeticSpec.encodeVector (replace t entry.1 entry.2)⟩)

end TopicsUA.CSP.Runtime.AffineRecoveryMoveWordsSpec
