import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryStateWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

open Affine
open AffineRecoveryWordsSpec (Port AuditSchedule)
open TimeModelSpec (Word unary readUnary readList pairWords unpairWords)
open FieldArithmeticSpec (Request FieldOp encodeList encodeVector)

/-- The saved response preserves its original port kind and its position. -/
inductive LinkedReply where
  | member (b : Bool)
  | field (word : Word)

def encodeLinkedReply : LinkedReply → Word
  | .member b => [false, b]
  | .field word => true :: pairWords word []

/-- Parse the actual field reply. Scalar requests are resumed only after a
successful, in-range scalar response with no trailing bits. -/
def readScalarResult (p : Nat) : Word → Option (ZMod p)
  | true :: bits =>
    match readUnary bits with
    | some (x, []) => if x < p then some (x : ZMod p) else none
    | _ => none
  | _ => none


/-- Replay the observed membership and scalar responses by occurrence. No
field computation or membership query is reissued while replaying a prefix. -/
def followLinkedAudit (schedule : AuditSchedule) : List LinkedReply → Option AuditSchedule
  | [] => some schedule
  | reply :: replies =>
    match schedule, reply with
    | .ask _ _ next, .member b => followLinkedAudit (next b) replies
    | .scalar p _ _ _ _ next, .field bits =>
      match readScalarResult p bits with
      | some a => followLinkedAudit (next a) replies
      | none => none
    | _, _ => none

def linkedAuditSaved (entry : Word) (history : List LinkedReply) : Word :=
  false :: pairWords entry (encodeList encodeLinkedReply history)

def linkedAuditPort (entry : Word) (history : List LinkedReply) : AuditSchedule → Port
  | .done result => .done result
  | .seed P _ => .seed (Request.seeds P).encode (linkedAuditSaved entry history)
  | .ask selection point _ => .ask selection point (linkedAuditSaved entry history)
  | .scalar p hp op a b _ =>
    .scalar (Request.field p hp op a b).encode (linkedAuditSaved entry history)

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

namespace TopicsUA.CSP.Runtime.AffineRecoveryLinkedWordsSpec

open Affine
open AffineRecoveryWordsSpec (Port AuditSchedule portWord linkedAudit linkedBatchInput)
open AffineRecoveryWords.Recovery
open FieldArithmeticSpec (FieldOp Request)
open TimeModelSpec (Word pairWords polyTime)

/-- The machines use the supplied batch, resume a membership port with one
Boolean, and resume a field port with the dispatcher's successful result. -/
def LinkedWords : Prop :=
  ∀ m : Nat, 3 ≤ m →
    ∃ start resumeBool resumeScalar : Word → Port,
      polyTime id portWord start ∧
      polyTime id portWord resumeBool ∧
      polyTime id portWord resumeScalar ∧
      (∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ points : List P.Point,
        let entry := linkedBatchInput P points
        start entry = linkedAuditPort entry [] (linkedAudit P points)) ∧
      (∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ (points : List P.Point)
          (history : List LinkedReply) (selection : Option Word) (point : Word)
          (next : Bool → AuditSchedule),
        followLinkedAudit (linkedAudit P points) history = some (.ask selection point next) →
        ∀ b : Bool, let entry := linkedBatchInput P points
          resumeBool (b :: linkedAuditSaved entry history) =
            linkedAuditPort entry (history ++ [.member b]) (next b)) ∧
      (∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ (points : List P.Point)
          (history : List LinkedReply) (p : Nat) (hp : p.Prime) (op : FieldOp)
          (a b : ZMod p) (next : ZMod p → AuditSchedule),
        followLinkedAudit (linkedAudit P points) history = some (.scalar p hp op a b next) →
        ∀ (reply : Word) (value : ZMod p), readScalarResult p reply = some value →
        let entry := linkedBatchInput P points
        resumeScalar (pairWords reply (linkedAuditSaved entry history)) =
          linkedAuditPort entry (history ++ [.field reply]) (next value)) ∧
      ∃ width : Polynomial Nat,
        ∀ (P : PrimeSpace), BasicSpec.validArity P m →
        ∀ (points : List P.Point) (history : List LinkedReply) (stage : AuditSchedule),
          followLinkedAudit (linkedAudit P points) history = some stage →
          let entry := linkedBatchInput P points
          let saved := linkedAuditSaved entry history
          let bound := width.eval entry.length
          history.length ≤ bound ∧ saved.length ≤ bound ∧
          (portWord (linkedAuditPort entry history stage)).length ≤ bound ∧
          (match stage with
            | .ask _ _ _ => ∀ b : Bool, (b :: saved).length ≤ bound
            | .scalar p _ _ _ _ _ =>
              ∀ (reply : Word) (value : ZMod p), readScalarResult p reply = some value →
                (pairWords reply saved).length ≤ bound
            | _ => True)

end TopicsUA.CSP.Runtime.AffineRecoveryLinkedWordsSpec
