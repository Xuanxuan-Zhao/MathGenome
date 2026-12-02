import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.OracleDriver

namespace TopicsUA.CSP.Runtime.AffineRecoveryWordsSpec

open Affine
open MembershipQuerySpec (Program RecoveredEquation recoveryProgram coordinates seeds collect moves)
open LiftingQueriesSpec (ProjectedEquation ProjectionOracle projectionSpace)
open FieldArithmeticSpec (Request FieldOp encodeList encodeSelected encodeSpace encodeVector)
open TimeModelSpec (Word pairWords unpairWords unary readUnary)
open OracleDriver (WordRoutine)

/-- The word-level reference branches on membership replies by occurrence and
records the expected successful reply to each seed checkpoint. -/
inductive Schedule where
  | done (result : Word)
  | seed (request result : Word) (next : Schedule)
  | ask (selected : Option Word) (point : Word) (next : Bool → Schedule)

def seedCheckpoint (P : PrimeSpace) (next : Schedule) : Schedule :=
  let r := Request.seeds P
  .seed r.encode r.result next

def recoverySchedule {P : PrimeSpace} {α : Type} (selected : Option Word)
    (finish : α → Schedule) : Program P α → Schedule
  | .done a => finish a
  | .ask x next => .ask selected (encodeVector x) (fun b => recoverySchedule selected finish (next b))

def linkedSchedule (P : PrimeSpace) : Schedule :=
  recoverySchedule none (fun e => .done (encodeRecovery e)) (recoveryProgram P)

def fullnessSchedule {P : PrimeSpace} (selected : Word) (full missing : Schedule) :
    List P.Point → Schedule
  | [] => full
  | x :: xs => .ask (some selected) (encodeVector x)
    (fun b => if b then fullnessSchedule selected full missing xs else missing)

def projectedScheduleFrom (P : PrimeSpace) :
    List P.Coordinate → Finset P.Coordinate → List (ProjectedEquation P) → Schedule
  | [], _, rows => .done (encodeProjection (some rows))
  | c :: cs, free, rows =>
    let s := insert c free
    let Q := projectionSpace P s
    let selected := encodeSelected P s
    seedCheckpoint Q
      (fullnessSchedule (P := Q) selected (projectedScheduleFrom P cs s rows)
        (seedCheckpoint Q (recoverySchedule (some selected)
          (fun
            | none => .done (encodeProjection (P := P) none)
            | some e => projectedScheduleFrom P cs free (⟨s, e⟩ :: rows))
          (recoveryProgram Q))) (seeds Q))

def projectedSchedule (P : PrimeSpace) : Schedule :=
  .ask (some (encodeSelected P ∅))
    (encodeVector (0 : (projectionSpace P ∅).Point))
    (fun b => if b then projectedScheduleFrom P (coordinates P) ∅ []
      else .done (encodeProjection (P := P) none))

/-- Raw word entry points. Their witnesses must halt in polynomial time on
every word, including malformed entry and continuation words. -/
structure Controller where
  startLinked : Word → Port
  startProjected : Word → Port
  startProjectedFrom : Word → Port
  resumeSeed : Word → Port
  resumeBool : Word → Port
  linkedCode : WordRoutine id portWord startLinked
  projectedCode : WordRoutine id portWord startProjected
  fromCode : WordRoutine id portWord startProjectedFrom
  seedCode : WordRoutine id portWord resumeSeed
  boolCode : WordRoutine id portWord resumeBool

/-- At each seed port pass the actual result word back to the machine. At a
membership port pass one Boolean and its own continuation. The cost includes
the work of each invoked local routine and the lengths of its two ports. -/
inductive Runs (C : Controller) (size : Nat) :
    Schedule → (Nat → Bool) → Nat → Port → Nat → Prop
  | done {tape i result} (small : (portWord (.done result)).length ≤ size) :
    Runs C size (.done result) tape i (.done result) 0
  | seed {tape i request result saved next cost}
      (smallOut : (portWord (.seed request saved)).length ≤ size)
      (smallIn : (pairWords result saved).length ≤ size)
      (tail : Runs C size next tape i (C.resumeSeed (pairWords result saved)) cost) :
    Runs C size (.seed request result next) tape i (.seed request saved)
      ((portWord (.seed request saved)).length + (pairWords result saved).length +
        C.seedCode.work (pairWords result saved) + 1 + cost)
  | ask {tape i selected point saved next cost}
      (smallOut : (portWord (.ask selected point saved)).length ≤ size)
      (smallIn : (tape i :: saved).length ≤ size)
      (tail : Runs C size (next (tape i)) tape (i + 1)
        (C.resumeBool (tape i :: saved)) cost) :
    Runs C size (.ask selected point next) tape i (.ask selected point saved)
      ((portWord (.ask selected point saved)).length + (tape i :: saved).length +
        C.boolCode.work (tape i :: saved) + 1 + cost)

def BoundedRun (C : Controller) (start : Word → Port)
    (code : WordRoutine id portWord start) (width time : Polynomial Nat)
    (input : Word) (schedule : Schedule) : Prop :=
  ∀ tape : Nat → Bool, ∃ cost,
    Runs C (width.eval input.length) schedule tape 0 (start input) cost ∧
      input.length + code.work input + cost ≤ time.eval input.length

def AuditSchedule.canonical : AuditSchedule → Schedule
  | .done result => .done result
  | .seed P next => seedCheckpoint P ((next (seeds P)).canonical)
  | .ask selected point next => .ask selected point (fun b => (next b).canonical)
  | .scalar p hp op a b next =>
    letI : Fact p.Prime := ⟨hp⟩
    (next (op.eval a b)).canonical

def auditFullness {P : PrimeSpace} (mask : Word) (full missing : AuditSchedule) :
    List P.Point → AuditSchedule
  | [] => full
  | x :: xs => .ask (some mask) (encodeVector x)
    (fun b => if b then auditFullness mask full missing xs else missing)

def projectedAuditFrom (P : PrimeSpace) :
    List P.Coordinate → Finset P.Coordinate → List (ProjectedEquation P) → AuditSchedule
  | [], _, rows => .done (encodeProjection (some rows))
  | c :: cs, free, rows =>
    let s := insert c free
    let Q := projectionSpace P s
    let mask := encodeSelected P s
    .seed Q (fun points => auditFullness mask (projectedAuditFrom P cs s rows)
      (.seed Q (fun recoveryPoints => auditRecoveryFrom (some mask) recoveryPoints (fun
        | none => .done (encodeProjection (P := P) none)
        | some e => projectedAuditFrom P cs free (⟨s, e⟩ :: rows)))) points)

def projectedAudit (P : PrimeSpace) : AuditSchedule :=
  .ask (some (encodeSelected P ∅))
    (encodeVector (0 : (projectionSpace P ∅).Point))
    (fun b => if b then projectedAuditFrom P (coordinates P) ∅ []
      else .done (encodeProjection (P := P) none))

def ReferenceAgreement : Prop :=
  ∀ P : PrimeSpace,
    (linkedAudit P (seeds P)).canonical = linkedSchedule P ∧
    (projectedAudit P).canonical = projectedSchedule P ∧
    ∀ (cs : List P.Coordinate) (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
      (projectedAuditFrom P cs free rows).canonical = projectedScheduleFrom P cs free rows

/-- A checkpoint can be tested with any well-formed batch of at most the
canonical length. The real field reply selects `seeds P` at each occurrence. -/
structure SeedReplies where
  batch : ∀ P : PrimeSpace, Nat → List P.Point
  batchLength : ∀ P i, (batch P i).length ≤ (seeds P).length

def canonicalSeeds : SeedReplies := ⟨fun P _ => seeds P, fun _ _ => le_rfl⟩

structure AuditedController extends Controller where
  dispatchScalar : Word → Word
  dispatchScalarCode : WordRoutine id id dispatchScalar
  resumeScalar : Word → Port
  resumeScalarCode : WordRoutine id portWord resumeScalar

def AuditedController.scalarCorrect (C : AuditedController) (m : Nat) : Prop :=
  (∀ p (hp : p.Prime) op a b, p ∣ m - 1 →
    C.dispatchScalar (Request.field p hp op a b).encode = (Request.field p hp op a b).result) ∧
  (∀ w, (¬ ∃ (p : Nat) (hp : p.Prime) (op : FieldOp) (a b : ZMod p), p ∣ m - 1 ∧
    (Request.field p hp op a b).encode = w) → C.dispatchScalar w = [])

/-- Scalar actions are local calls. Both the dispatcher and the receiver
contribute their checked transition counts to the cost. -/
inductive AuditedRuns (C : AuditedController) (m size : Nat)
    (tape : Nat → Bool) (seedReplies : SeedReplies) :
    AuditSchedule → Nat → Nat → Port → Nat → Prop
  | done {i j result} (small : (portWord (.done result)).length ≤ size) :
    AuditedRuns C m size tape seedReplies (.done result) i j (.done result) 0
  | seed {i j P next saved cost}
      (valid : BasicSpec.validArity P m)
      (smallOut : (portWord (.seed (Request.seeds P).encode saved)).length ≤ size)
      (smallIn : (pairWords (encodeSeedBatch P (seedReplies.batch P j)) saved).length ≤ size)
      (tail : AuditedRuns C m size tape seedReplies (next (seedReplies.batch P j)) i (j + 1)
        (C.resumeSeed (pairWords (encodeSeedBatch P (seedReplies.batch P j)) saved)) cost) :
    AuditedRuns C m size tape seedReplies (.seed P next) i j (.seed (Request.seeds P).encode saved)
      ((portWord (.seed (Request.seeds P).encode saved)).length +
        (pairWords (encodeSeedBatch P (seedReplies.batch P j)) saved).length +
        C.seedCode.work (pairWords (encodeSeedBatch P (seedReplies.batch P j)) saved) + 1 + cost)
  | ask {i j selected point saved next cost}
      (smallOut : (portWord (.ask selected point saved)).length ≤ size)
      (smallIn : (tape i :: saved).length ≤ size)
      (tail : AuditedRuns C m size tape seedReplies (next (tape i)) (i + 1) j
        (C.resumeBool (tape i :: saved)) cost) :
    AuditedRuns C m size tape seedReplies (.ask selected point next) i j (.ask selected point saved)
      ((portWord (.ask selected point saved)).length + (tape i :: saved).length +
        C.boolCode.work (tape i :: saved) + 1 + cost)
  | scalar {i j p hp op a b next saved cost}
      (valid : p ∣ m - 1)
      (smallOut : (portWord (.scalar (Request.field p hp op a b).encode saved)).length ≤ size)
      (smallIn : (pairWords (C.dispatchScalar (Request.field p hp op a b).encode) saved).length ≤ size)
      (tail : letI : Fact p.Prime := ⟨hp⟩
        AuditedRuns C m size tape seedReplies (next (op.eval a b)) i j
          (C.resumeScalar (pairWords (C.dispatchScalar (Request.field p hp op a b).encode) saved)) cost) :
    AuditedRuns C m size tape seedReplies (.scalar p hp op a b next) i j
      (.scalar (Request.field p hp op a b).encode saved)
      ((portWord (.scalar (Request.field p hp op a b).encode saved)).length +
        (pairWords (C.dispatchScalar (Request.field p hp op a b).encode) saved).length +
        C.dispatchScalarCode.work (Request.field p hp op a b).encode +
        C.resumeScalarCode.work (pairWords (C.dispatchScalar (Request.field p hp op a b).encode) saved) +
        1 + cost)

def AuditedBoundedRun (C : AuditedController) (m : Nat) (start : Word → Port)
    (code : WordRoutine id portWord start) (width time : Polynomial Nat)
    (input : Word) (schedule : AuditSchedule) : Prop :=
  ∀ (tape : Nat → Bool) (seedReplies : SeedReplies), ∃ cost,
    AuditedRuns C m (width.eval input.length) tape seedReplies schedule 0 0 (start input) cost ∧
      input.length + code.work input + cost ≤ time.eval input.length

/-- The three ports available to a caller of the recovery routines. -/
inductive VisiblePort where
  | done (result : Word)
  | seed (request saved : Word)
  | ask (selected : Option Word) (point saved : Word)

def VisiblePort.toPort : VisiblePort → Port
  | .done result => .done result
  | .seed request saved => .seed request saved
  | .ask selected point saved => .ask selected point saved

def visibleWord : Option VisiblePort → Word
  | none => []
  | some p => portWord p.toPort

/-- Perform scalar actions until an outward port is reached. The caller
sets both guards from the retained entry length.
A guard failure produces the distinct malformed-input word. -/
def closeScalars (C : AuditedController) (width : Nat) : Nat → Port → Option VisiblePort
  | fuel, port =>
    if (portWord port).length > width then none else
      match port with
      | .done result => some (.done result)
      | .seed request saved => some (.seed request saved)
      | .ask selected point saved => some (.ask selected point saved)
      | .scalar request saved =>
        match fuel with
        | 0 => none
        | n + 1 =>
          closeScalars C width n (C.resumeScalar (pairWords (C.dispatchScalar request) saved))

/-- The outward word prefixes the original entry length in unary.
For a seed or membership reply, place that prefix before the saved word. -/
def closedWord : Option (Nat × VisiblePort) → Word
  | none => []
  | some (n, port) => unary n ++ visibleWord (some port)

def closeCall (C : AuditedController) (fuel width : Polynomial Nat)
    (n : Nat) (port : Port) : Option (Nat × VisiblePort) :=
  (closeScalars C (width.eval n) (fuel.eval n) port).map (fun outward => (n, outward))

def closeEntry (C : AuditedController) (fuel width : Polynomial Nat)
    (openCall : Word → Port) (input : Word) : Option (Nat × VisiblePort) :=
  closeCall C fuel width input.length (openCall input)

def closeSeedReply (C : AuditedController) (fuel width : Polynomial Nat)
    (input : Word) : Option (Nat × VisiblePort) := do
  let (reply, saved) ← unpairWords input
  let (n, core) ← readUnary saved
  closeCall C fuel width n (C.resumeSeed (pairWords reply core))

def closeBoolReply (C : AuditedController) (fuel width : Polynomial Nat) :
    Word → Option (Nat × VisiblePort)
  | [] => none
  | b :: saved => do
    let (n, core) ← readUnary saved
    closeCall C fuel width n (C.resumeBool (b :: core))

/-- The caller installs these composed machines directly. Their checked outputs
include the scalar loop after the selected entry or receiver call. -/
structure ClosedController (C : AuditedController) where
  fuel : Polynomial Nat
  width : Polynomial Nat
  linkedCode : WordRoutine id closedWord (closeEntry C fuel width C.startLinked)
  projectedCode : WordRoutine id closedWord (closeEntry C fuel width C.startProjected)
  fromCode : WordRoutine id closedWord (closeEntry C fuel width C.startProjectedFrom)
  seedCode : WordRoutine id closedWord (closeSeedReply C fuel width)
  boolCode : WordRoutine id closedWord (closeBoolReply C fuel width)

abbrev ClosedController.startLinked {C : AuditedController} (K : ClosedController C) :=
  closeEntry C K.fuel K.width C.startLinked

abbrev ClosedController.startProjected {C : AuditedController} (K : ClosedController C) :=
  closeEntry C K.fuel K.width C.startProjected

abbrev ClosedController.startProjectedFrom {C : AuditedController} (K : ClosedController C) :=
  closeEntry C K.fuel K.width C.startProjectedFrom

abbrev ClosedController.resumeSeed {C : AuditedController} (K : ClosedController C) :=
  closeSeedReply C K.fuel K.width

abbrev ClosedController.resumeBool {C : AuditedController} (K : ClosedController C) :=
  closeBoolReply C K.fuel K.width

/-- Successful outward runs preserve both reply indices while consuming the
internal scalar chain in a single checked local call. The execution trace
charges each composed routine, including its scalar dispatches and receivers. -/
inductive ClosedRuns {C : AuditedController} (K : ClosedController C) (size entryLength : Nat)
    (tape : Nat → Bool) (seedReplies : SeedReplies) :
    AuditSchedule → Nat → Nat → Option (Nat × VisiblePort) → Nat → Prop
  | done {i j result}
      (small : (closedWord (some (entryLength, .done result))).length ≤ size) :
    ClosedRuns K size entryLength tape seedReplies (.done result) i j
      (some (entryLength, .done result)) 0
  | seed {i j P next saved cost}
      (smallOut : (closedWord (some (entryLength, .seed (Request.seeds P).encode saved))).length ≤ size)
      (smallIn : (pairWords (encodeSeedBatch P (seedReplies.batch P j)) (unary entryLength ++ saved)).length ≤ size)
      (tail : ClosedRuns K size entryLength tape seedReplies (next (seedReplies.batch P j)) i (j + 1)
        (K.resumeSeed (pairWords (encodeSeedBatch P (seedReplies.batch P j)) (unary entryLength ++ saved))) cost) :
    ClosedRuns K size entryLength tape seedReplies (.seed P next) i j
      (some (entryLength, .seed (Request.seeds P).encode saved))
      ((closedWord (some (entryLength, .seed (Request.seeds P).encode saved))).length +
        (pairWords (encodeSeedBatch P (seedReplies.batch P j)) (unary entryLength ++ saved)).length +
        K.seedCode.work (pairWords (encodeSeedBatch P (seedReplies.batch P j)) (unary entryLength ++ saved)) +
        1 + cost)
  | ask {i j selected point saved next cost}
      (smallOut : (closedWord (some (entryLength, .ask selected point saved))).length ≤ size)
      (smallIn : (tape i :: (unary entryLength ++ saved)).length ≤ size)
      (tail : ClosedRuns K size entryLength tape seedReplies (next (tape i)) (i + 1) j
        (K.resumeBool (tape i :: (unary entryLength ++ saved))) cost) :
    ClosedRuns K size entryLength tape seedReplies (.ask selected point next) i j
      (some (entryLength, .ask selected point saved))
      ((closedWord (some (entryLength, .ask selected point saved))).length +
        (tape i :: (unary entryLength ++ saved)).length +
        K.boolCode.work (tape i :: (unary entryLength ++ saved)) + 1 + cost)
  | scalar {i j : Nat} {p : Nat} {hp : p.Prime} {op : FieldOp}
      {a b : ZMod p} {next : ZMod p → AuditSchedule} {port cost}
      (tail : letI : Fact p.Prime := ⟨hp⟩
        ClosedRuns K size entryLength tape seedReplies (next (op.eval a b)) i j port cost) :
    ClosedRuns K size entryLength tape seedReplies (.scalar p hp op a b next) i j port cost

def ClosedBoundedRun {C : AuditedController} (K : ClosedController C)
    (start : Word → Option (Nat × VisiblePort)) (code : WordRoutine id closedWord start)
    (width time : Polynomial Nat) (input : Word) (schedule : AuditSchedule) : Prop :=
  ∀ (tape : Nat → Bool) (seedReplies : SeedReplies), ∃ cost,
    ClosedRuns K (width.eval input.length) input.length tape seedReplies schedule 0 0 (start input) cost ∧
      input.length + code.work input + cost ≤ time.eval input.length

def RecoveryWords : Prop :=
  ReferenceAgreement ∧
  ∀ m : Nat, 3 ≤ m → ∃ (C : AuditedController) (K : ClosedController C)
      (width time : Polynomial Nat),
    C.scalarCorrect m ∧
    ∀ (P : PrimeSpace), BasicSpec.validArity P m →
      (∀ points : List P.Point,
        AuditedBoundedRun C m C.startLinked C.linkedCode width time
          (linkedBatchInput P points) (linkedAudit P points) ∧
        ClosedBoundedRun K K.startLinked K.linkedCode width time
          (linkedBatchInput P points) (linkedAudit P points)) ∧
      (AuditedBoundedRun C m C.startProjected C.projectedCode width time
          (encodeSpace P) (projectedAudit P) ∧
        ClosedBoundedRun K K.startProjected K.projectedCode width time
          (encodeSpace P) (projectedAudit P)) ∧
      ∀ (cs : List P.Coordinate) (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
        AuditedBoundedRun C m C.startProjectedFrom C.fromCode width time
          (projectedFromInput P cs free rows) (projectedAuditFrom P cs free rows) ∧
        ClosedBoundedRun K K.startProjectedFrom K.fromCode width time
          (projectedFromInput P cs free rows) (projectedAuditFrom P cs free rows)

end TopicsUA.CSP.Runtime.AffineRecoveryWordsSpec
