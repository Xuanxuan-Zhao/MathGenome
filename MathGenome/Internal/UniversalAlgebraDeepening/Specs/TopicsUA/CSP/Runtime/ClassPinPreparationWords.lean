import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.OracleDriver

namespace TopicsUA.CSP.ClassPinPreparationWordsSpec

open FrameEncodingSpec (FrameRecord TableRecord recordOf frameWord writeRecord readRecord
  writeList readCounted)
open TimeModelSpec (Word unary readUnary pairWords unpairWords)
open FiniteDecisionSpec IrreducibilityQueriesSpec

universe u

/-- Slots use carrier tokens, with zero at values absent from the current domain. -/
abbrev LabelSlots (d : Nat) := Fin d → Fin (d + 1)

/-- The two variable indices refer to the frame before the selected pin is prepared. -/
structure PinIndex (d : Nat) where
  seed : Nat × LabelSlots d
  tested : Nat
  value : Nat
  deriving DecidableEq

structure PreparedRecord (d : Nat) where
  pin : PinIndex d
  labels : List (Option (LabelSlots d))
  retained : List Nat
  projection : FrameRecord
  deriving DecidableEq

/-- The cache key includes the original ordinals, all projected occurrences in
their original order, and the caps before normalization. -/
def QueryRecord := FrameRecord

structure RepinResult where
  key : FrameRecord
  singletonReply : Option Bool
  raw : Option FrameRecord
  deriving DecidableEq

def writePositionList (positions : List Nat) : Word := writeList unary positions

def writeComponent (component : List Nat × FrameRecord) : Word :=
  pairWords (writePositionList component.1) (writeRecord component.2)

def writeSlots {d : Nat} (slots : LabelSlots d) : Word :=
  (List.ofFn fun i => unary (slots i).val).flatten

def readSlots (d : Nat) (input : Word) : Option (LabelSlots d × Word) :=
  TimeModelSpec.readTuple (TimeModelSpec.readIndex (d + 1)) d input

def writePin {d : Nat} (p : PinIndex d) : Word :=
  unary p.seed.1 ++ writeSlots p.seed.2 ++ unary p.tested ++ unary p.value

def readPin (d : Nat) (input : Word) : Option (PinIndex d × Word) := do
  let (x, tail) ← readUnary input
  let (label, tail) ← readSlots d tail
  let (y, tail) ← readUnary tail
  let (a, tail) ← readUnary tail
  pure (⟨(x, label), y, a⟩, tail)

def writeLabel {d : Nat} : Option (LabelSlots d) → Word
  | none => [false]
  | some slots => true :: writeSlots slots

def readLabel (d : Nat) : Word → Option (Option (LabelSlots d) × Word)
  | [] => none
  | false :: tail => some (none, tail)
  | true :: tail => (readSlots d tail).map fun (slots, rest) => (some slots, rest)

def writePrepared {d : Nat} (saved : PreparedRecord d) : Word :=
  writePin saved.pin ++ writeList writeLabel saved.labels ++
    writePositionList saved.retained ++ writeRecord saved.projection

def readPrepared (d : Nat) (input : Word) : Option (PreparedRecord d) := do
  let (pin, tail) ← readPin d input
  let (labels, tail) ← readCounted (readLabel d) tail
  let (retained, tail) ← readCounted readUnary tail
  let projection ← readRecord tail
  pure ⟨pin, labels, retained, projection⟩

def writeOptional {X : Type} (write : X → Word) : Option X → Word
  | none => [false]
  | some x => true :: write x

def writeRepin (result : RepinResult) : Word :=
  pairWords (writeRecord result.key)
    (writeOptional (fun b => [b]) result.singletonReply ++ writeOptional writeRecord result.raw)

section Reference

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def labelSlots (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w} {x : S.Variable}
    (f : Label (Fintype.card A) (S.D x)) : LabelSlots (Fintype.card A) :=
  fun token => if h : number.symm token ∈ S.domains x then f ⟨number.symm token, h⟩ else 0

def pinIndex (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (p : Pin S.D (Fintype.card A)) : PinIndex (Fintype.card A) :=
  ⟨(S.vars.idxOf p.1.1, labelSlots number p.1.2), S.vars.idxOf p.2.1, (number p.2.2.val).val⟩

def rootOrdinals (S : Frame.{u,0} w) : List Nat :=
  (componentRoots S).map S.vars.idxOf

def componentRecord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (root : S.Variable) : List Nat × FrameRecord :=
  (( (Affine.LearningSpec.reachedScope S.tables root).sort (· ≤ ·)).map S.vars.idxOf,
    recordOf number (testComponent S root))

def pinIndices (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    List (PinIndex (Fintype.card A)) :=
  (orderedPins S (Fintype.card A)).map (pinIndex number)

def preparedRecord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (r : FailedPin S.D (Fintype.card A)) : PreparedRecord (Fintype.card A) :=
  ⟨pinIndex number r.endpoint, S.vars.map (fun x => (r.labels x).map (labelSlots number)),
    ((reached r.labels).sort (· ≤ ·)).map S.vars.idxOf,
    recordOf number (S.retained Subtype.val r.tables)⟩

def keyTable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {U : Finset S.Variable} (T : ExplicitTable (fun x : U => S.D x.val)) : TableRecord :=
  let (scope, rows) := ofLex (tableKey T)
  ⟨scope.map (fun x => S.vars.idxOf x.val), rows.map fun row => row.map (fun a => (number a).val)⟩

def queryRecord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (q : Query S.D) : FrameRecord :=
  ⟨q.retained.sort.map S.vars.idxOf ::
      ((Finset.univ : Finset q.retained).sort.map fun x =>
        (q.caps x).sort.map fun a => (number a.val).val),
    q.tables.map (keyTable number S)⟩

def repinResult (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val) : RepinResult :=
  let q := r.repin a
  ⟨queryRecord number S q, if q.singletonOnly then some (q.reply fun _ => false) else none,
    (FiniteDecisionSpec.queryFrame S q).map (recordOf number)⟩

end Reference

/-- One verified bank for each of the five calls used by the parent.
Arguments to component, preparation and repin consist of a pair. -/
structure Operations where
  roots : Word → Word
  component : Word → Word
  pins : Word → Word
  prepare : Word → Word
  repin : Word → Word

namespace Operations

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def Exact (ops : Operations) (number : A ≃ Fin (Fintype.card A)) (k : Nat) : Prop :=
  ∀ (S : Frame.{u,0} w), arityBounded k S →
    let entry := frameWord number S
    ops.roots entry = writePositionList (rootOrdinals S) ∧
    (∀ x, ops.component (pairWords entry (unary (S.vars.idxOf x))) =
      writeOptional writeComponent (some (componentRecord number S x))) ∧
    ops.pins entry = writeList writePin (pinIndices number S) ∧
    (∀ p ∈ orderedPins S (Fintype.card A),
      ops.prepare (pairWords entry (writePin (pinIndex number p))) =
        writeOptional writePrepared
          ((preparePin S.vars S.tables p).map (preparedRecord number S))) ∧
    (∀ p ∈ orderedPins S (Fintype.card A),
      ∀ r, preparePin S.vars S.tables p = some r → ∀ a : S.D r.tested.val,
        ops.repin (pairWords (writePrepared (preparedRecord number S r)) (unary (number a.val).val)) =
          writeOptional writeRepin (some (repinResult number S r a)))

/-- Both words in a paired call count toward the bound, including a saved
prepared record used for any subsequent value at the tested variable. -/
def PolynomialSize (ops : Operations) : Prop :=
  ∃ bound : Polynomial Nat, ∀ input : Word,
    (ops.roots input).length ≤ bound.eval input.length ∧
    (ops.component input).length ≤ bound.eval input.length ∧
    (ops.pins input).length ≤ bound.eval input.length ∧
    (ops.prepare input).length ≤ bound.eval input.length ∧
    (ops.repin input).length ≤ bound.eval input.length

def NativeTime (ops : Operations) : Prop :=
  ∃ (roots component pins prep repin : OracleDriver.Routine) (bound : Polynomial Nat),
    roots.realizes ops.roots bound ∧ component.realizes ops.component bound ∧
    pins.realizes ops.pins bound ∧ prep.realizes ops.prepare bound ∧ repin.realizes ops.repin bound

end Operations

def PreparationWordsStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat),
    ∃ ops : Operations, ops.Exact (w := w) number k ∧ ops.PolynomialSize ∧ ops.NativeTime

def QueryKeyStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (q r : Query S.D),
    (writeRecord (queryRecord number S q) == writeRecord (queryRecord number S r)) =
      FiniteDecisionSpec.Query.same S q r

end TopicsUA.CSP.ClassPinPreparationWordsSpec
