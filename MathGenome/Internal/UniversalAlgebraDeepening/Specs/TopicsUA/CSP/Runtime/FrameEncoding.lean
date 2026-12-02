import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionProcedure
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.FrameEncodingSpec

set_option linter.checkUnivs false

open FiniteDecisionSpec TimeModelSpec
open ExplicitCSPTablesSpec (RelationData)

universe u v

structure TableRecord where
  scope : List Nat
  rows : List (List Nat)
  deriving DecidableEq

structure FrameRecord where
  domains : List (List Nat)
  tables : List TableRecord
  deriving DecidableEq

def writeList {X : Type*} (write : X → Word) (xs : List X) : Word :=
  unary xs.length ++ xs.flatMap write

def readCounted {X : Type} (read : Word → Option (X × Word))
    (input : Word) : Option (List X × Word) := do
  let (n, tail) ← readUnary input
  readList read n tail

def writeTable (T : TableRecord) : Word :=
  writeList unary T.scope ++ writeList (writeList unary) T.rows

def readTable (input : Word) : Option (TableRecord × Word) := do
  let (scope, tail) ← readCounted readUnary input
  let (rows, rest) ← readCounted (readCounted readUnary) tail
  pure (⟨scope, rows⟩, rest)

def writeRecord (R : FrameRecord) : Word :=
  writeList (writeList unary) R.domains ++ writeList writeTable R.tables

/-- Syntax only. Semantic validation additionally checks bounds, order,
domain closure, and that every listed row uses values from its domains. -/
def readRecord (input : Word) : Option FrameRecord := do
  let (domains, tail) ← readCounted (readCounted readUnary) input
  let (tables, []) ← readCounted readTable tail | none
  pure ⟨domains, tables⟩

section Frame

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Value lists and row order use the carrier order. The numbering only
specifies the tokens used to write individual carrier values. -/
def recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) : FrameRecord :=
  let idx := fun a : A => (number a).val
  ⟨S.vars.map (fun x => (S.values x).map (fun a => idx a.val)),
    S.tables.map (fun T => ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
      (ofLex (tableKey T)).2.map (fun r => r.map idx)⟩)⟩

def frameWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) : Word :=
  writeRecord (recordOf number S)

def domainOf (number : A ≃ Fin (Fintype.card A)) (R : FrameRecord)
    (i : Fin R.domains.length) : Finset A :=
  R.domains[i].toFinset.biUnion (fun j =>
    if h : j < Fintype.card A then {number.symm ⟨j, h⟩} else ∅)

def tableOf (number : A ≃ Fin (Fintype.card A)) (R : FrameRecord) (T : TableRecord) :
    ExplicitTable (Domains (domainOf number R)) :=
  let scope : Finset (Fin R.domains.length) :=
    Finset.univ.filter (fun i => i.val ∈ T.scope)
  ⟨scope, Finset.univ.filter (fun r =>
    (rowKey r |>.map fun a => (number a).val) ∈ T.rows)⟩

/-- The bounded arity test precedes tuple enumeration. Re-encoding is the
canonical-form check, so a malformed index or a redundant token cannot be
silently discarded. Raw empty tables and closed empty domains can be read
and are rejected by normalization. -/
def restore (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (R : FrameRecord) : Option (Frame.{u,0} w) :=
  if ∀ T ∈ R.tables, T.scope.length ≤ k then
    if h : ∀ i, Frame.operationClosed (w := w) (domainOf number R i) then
      let S : Frame.{u,0} w :=
        ⟨Fin R.domains.length, inferInstance, inferInstance, domainOf number R,
          fun i => (h i).subuniverse, R.tables.map (tableOf number R)⟩
      if recordOf number S = R then some S else none
    else none
  else none

def parseFrame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Option (Frame.{u,0} w) :=
  (readRecord input).bind (restore number w k)

/-- Equality of all domains and all ordered table records after a single
increasing bijection on the retained variables. Rows are in the induced
order on scope coordinates on each side. -/
def SameFrame (S T : Frame.{u,0} w) : Prop :=
  ∃ e : S.Variable ≃o T.Variable,
    (∀ x, T.domains (e x) = S.domains x) ∧
    List.Forall₂ (fun P Q =>
      (P.scope.sort (· ≤ ·)).map e = Q.scope.sort (· ≤ ·) ∧
      (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2) S.tables T.tables

def RecordRoundTrip : Prop :=
  (∀ R, readRecord (writeRecord R) = some R) ∧
  (∀ input R, readRecord input = some R → writeRecord R = input)

def FrameRoundTrip : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (k : Nat) (S : Frame.{u,0} w),
    arityBounded k S →
    ∃ T, parseFrame number w k (frameWord number S) = some T ∧
      Nonempty (T.Variable ≃ Fin S.vars.length) ∧ SameFrame S T

def ParseExact : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word) (S : Frame.{u,0} w),
    parseFrame number w k input = some S → frameWord number S = input ∧ arityBounded k S

/-- An optional frame response has a one-bit success prefix. -/
def frameReply : Option Word → Word
  | none => []
  | some output => true :: output

def initialFrame {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (symbols : SymbolEnumeration L) (input : Word) : Word :=
  frameReply ((decodeInstance symbols input).bind fun I =>
    ((templateFrame B rel (w := w) I).normalize).map (frameWord number))

/-- The raw initial frame already diagonalizes repeated scope coordinates. -/
def externalFrame {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (symbols : SymbolEnumeration L) (input : Word) : Word :=
  frameReply ((decodeInstance symbols input).map fun I =>
    frameWord number (templateFrame B rel (w := w) I))

def normalizeFrame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  frameReply (((parseFrame number w k input).bind Frame.normalize).map (frameWord number))

def baseCaseFrame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  match parseFrame number w k input with
  | none => [false, false]
  | some S => match S.baseCase with
    | none => [true]
    | some b => [false, b]

/-- Compare two already prepared frames, with the queried frame first. -/
def rankFrame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  match unpairWords input with
  | none => [false]
  | some (query, entry) =>
    match parseFrame number w k query, parseFrame number w k entry with
    | some T, some S => decisionBit (decide (RankLess (T.rank k) (S.rank k)))
    | _, _ => [false]

/-- Reply immediately for a rejection or base case. The remaining tag
carries the new invocation word. -/
def queryFrame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  match unpairWords input with
  | none => [false, false]
  | some (raw, entry) =>
    match parseFrame number w k entry, (parseFrame number w k raw).bind Frame.normalize with
    | some S, some T =>
      match T.baseCase with
      | some b => [false, b]
      | none =>
        if RankLess (T.rank k) (S.rank k) then true :: frameWord number T else [false, false]
    | _, _ => [false, false]

def restartFrame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  match unpairWords input with
  | none => []
  | some (raw, current) =>
    match parseFrame number w k current, (parseFrame number w k raw).bind Frame.normalize with
    | some S, some T =>
      if T.totalSize < S.totalSize ∧ RankLE (T.rank k) (S.rank k) then
        true :: frameWord number T
      else []
    | _, _ => []

def NormalizeCorrespondence : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (k : Nat) (S : Frame.{u,0} w),
    arityBounded k S →
      normalizeFrame number w k (frameWord number S) =
        frameReply (S.normalize.map (frameWord number))

def ControlCorrespondence : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (k : Nat) (S R : Frame.{u,0} w),
    arityBounded k S → arityBounded k R →
    let raw := frameWord number R
    let entry := frameWord number S
    baseCaseFrame number w k entry =
      (match S.baseCase with | none => [true] | some b => [false, b]) ∧
    rankFrame number w k (pairWords raw entry) =
      decisionBit (decide (RankLess (R.rank k) (S.rank k))) ∧
    queryFrame number w k (pairWords raw entry) =
      ((R.normalize.map fun T => match T.baseCase with
        | some b => [false, b]
        | none => if RankLess (T.rank k) (S.rank k) then true :: frameWord number T
          else [false, false]).getD [false, false]) ∧
    restartFrame number w k (pairWords raw entry) =
      frameReply (R.normalize.bind fun T =>
        if T.totalSize < S.totalSize ∧ RankLE (T.rank k) (S.rank k) then
          some (frameWord number T)
        else none)

def recordBound (d k n t : Nat) : Nat :=
  let values := fun l => l + 1 + l * d
  n + 1 + n * values d + (t + 1) +
    t * (k + 1 + k * (n + 1) + (d ^ k + 1) + d ^ k * values k)

def tableBound (d k n : Nat) : Nat :=
  (k + 1) * (n + 1) ^ k * 2 ^ (d ^ k)

def RawSizeBound : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (k : Nat),
    0 < Fintype.card A → arityBounded k S →
    (frameWord number S).length ≤
      recordBound (Fintype.card A) k (Fintype.card S.Variable) S.tables.length

def NormalizeShape : Prop :=
  ∀ (S T : Frame.{u,0} w) (k : Nat), S.normalize = some T → arityBounded k S →
    arityBounded k T ∧ T.tables.Nodup ∧ T.tables.length ≤ S.tables.length ∧
      Fintype.card T.Variable = Fintype.card S.Variable

def NormalizedSizeBound : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (k : Nat),
    0 < Fintype.card A → arityBounded k S → S.tables.Nodup →
    (frameWord number S).length ≤ recordBound (Fintype.card A) k
      (Fintype.card S.Variable) (tableBound (Fintype.card A) k (Fintype.card S.Variable))

def ExternalSizeBound : Prop :=
  ∀ {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (symbols : SymbolEnumeration L) (input : Word) (I : Instance L),
    decodeInstance symbols input = some I →
    let k := maxArity L
    let raw := templateFrame B rel (w := w) I
    arityBounded k raw ∧ Fintype.card raw.Variable + raw.tables.length ≤ input.length ∧
    (frameWord number raw).length ≤ recordBound (Fintype.card B.Carrier) k
      input.length input.length ∧
    (∀ T, raw.normalize = some T →
      arityBounded k T ∧ T.tables.Nodup ∧
        Fintype.card T.Variable + T.tables.length ≤ input.length ∧
        (frameWord number T).length ≤ recordBound (Fintype.card B.Carrier) k
          input.length input.length)

def CapShape : Prop :=
  ∀ (S T : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) (k : Nat),
    S.cap C = some T → arityBounded k S →
    arityBounded k T ∧ T.tables.length = S.tables.length ∧
      Fintype.card T.Variable = Fintype.card S.Variable

def ComponentShape : Prop :=
  ∀ (S : Frame.{u,0} w) (x : S.Variable) (k : Nat), arityBounded k S →
    arityBounded k (testComponent S x) ∧
      Fintype.card (testComponent S x).Variable ≤ Fintype.card S.Variable ∧
      (testComponent S x).tables.length = S.tables.length

def WeakeningShape : Prop :=
  ∀ (S : Frame.{u,0} w) (k : Nat), 0 < Fintype.card A → arityBounded k S →
    arityBounded k (allWeakened S) ∧
      Fintype.card (allWeakened S).Variable = Fintype.card S.Variable ∧
      (allWeakened S).tables.length ≤ S.tables.length * 2 ^ (Fintype.card A ^ k)

end Frame

def FrameRoundTripStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    FrameRoundTrip (w := w)

def ParseExactStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    ParseExact (w := w)

def NormalizeCorrespondenceStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    NormalizeCorrespondence (w := w)

def ControlCorrespondenceStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    ControlCorrespondence (w := w)

def RawSizeBoundStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    RawSizeBound (w := w)

def NormalizeShapeStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    NormalizeShape (w := w)

def NormalizedSizeBoundStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    NormalizedSizeBound (w := w)

def CapShapeStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    CapShape (w := w)

def ComponentShapeStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    ComponentShape (w := w)

def WeakeningShapeStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    WeakeningShape (w := w)

/-- The computed result comes with an intact copy of the supplied word.
The implementation is charged for producing both words. -/
def RetainingTime (f : Word → Word) : Prop :=
  polyTime id id (fun input => separatePair (input, f input))

def ExternalTime : Prop :=
  ∀ {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (symbols : SymbolEnumeration L),
    RetainingTime (externalFrame B number w rel symbols) ∧
    RetainingTime (initialFrame B number w rel symbols)

def InternalTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat),
    RetainingTime (normalizeFrame number w k) ∧
    RetainingTime (baseCaseFrame number w k) ∧
    RetainingTime (rankFrame number w k) ∧
    RetainingTime (queryFrame number w k) ∧
    RetainingTime (restartFrame number w k)

def declarationType {α : Sort*} (_ : α) : Sort _ := α

def frameWordType := declarationType (@frameWord)
def writeRecordType := declarationType (@writeRecord)
def readRecordType := declarationType (@readRecord)
def parseFrameType := declarationType (@parseFrame)
def externalFrameType := declarationType (@externalFrame)
def initialFrameType := declarationType (@initialFrame)
def normalizeFrameType := declarationType (@normalizeFrame)
def baseCaseFrameType := declarationType (@baseCaseFrame)
def rankFrameType := declarationType (@rankFrame)
def queryFrameType := declarationType (@queryFrame)
def restartFrameType := declarationType (@restartFrame)

end TopicsUA.CSP.FrameEncodingSpec
