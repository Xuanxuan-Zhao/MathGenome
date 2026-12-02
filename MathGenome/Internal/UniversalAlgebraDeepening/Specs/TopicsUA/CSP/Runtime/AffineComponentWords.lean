import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding

namespace TopicsUA.CSP.AffineComponentWordsSpec

open TimeModelSpec FrameEncodingSpec FiniteDecisionSpec
open Affine

universe u

/-- Each vertex consults the same previous round, using list scans. -/
def reachRounds {X : Type} [DecidableEq X] (vertices : List X) (edge : X → X → Bool)
    (root : X) : Nat → List X
  | 0 => [root]
  | n + 1 =>
    let previous := reachRounds vertices edge root n
    vertices.filter fun a => previous.contains a ||
      vertices.any fun b => edge a b && previous.contains b

def reach {X : Type} [DecidableEq X] (vertices : List X) (edge : X → X → Bool)
    (root : X) : List X :=
  reachRounds vertices edge root vertices.length

def scopeUsed (R : FrameRecord) (root : Nat) : Bool :=
  R.tables.any fun T => T.scope.contains root

def scopeEdge (R : FrameRecord) (a b : Nat) : Bool :=
  (a != b) && R.tables.any fun T => T.scope.contains a && T.scope.contains b

def scopeTables (R : FrameRecord) (root : Nat) : List TableRecord :=
  let seen := reach (List.range R.domains.length) (scopeEdge R) root
  R.tables.filter fun T => !T.scope.isEmpty && T.scope.all seen.contains

def retainedOrdinals (R : FrameRecord) (root : Nat) : List Nat :=
  let tables := scopeTables R root
  (List.range R.domains.length).filter fun i =>
    tables.any fun T => T.scope.contains i

def relabelTable (kept : List Nat) (T : TableRecord) : TableRecord :=
  { T with scope := T.scope.map kept.idxOf }

def retainedRecord (R : FrameRecord) (root : Nat) : Option (List Nat × FrameRecord) :=
  if root < R.domains.length && scopeUsed R root then
    let kept := retainedOrdinals R root
    some (kept,
      ⟨kept.map (fun i => R.domains[i]?.getD []), (scopeTables R root).map (relabelTable kept)⟩)
  else none

/-- A root consists of a variable ordinal and a carrier numbering token. -/
abbrev Root := Nat × Nat

def valueVertices (R : FrameRecord) : List Root :=
  R.domains.zipIdx.flatMap fun (ds, i) => ds.map (fun a => (i, a))

def rowEdge (T : TableRecord) (a b : Root) : Bool :=
  T.scope.contains a.1 && T.scope.contains b.1 &&
    T.rows.any fun r => r[T.scope.idxOf a.1]? == some a.2 && r[T.scope.idxOf b.1]? == some b.2

def valueEdge (R : FrameRecord) (a b : Root) : Bool :=
  (a.1 != b.1) && R.tables.any fun T => rowEdge T a b

def linkedRecord (R : FrameRecord) : Bool :=
  let roots := valueVertices R
  roots.all fun a =>
    let seen := reach roots (valueEdge R) a
    roots.all fun b => (a.1 != b.1) || seen.contains b

def maskMatches (R : FrameRecord) (mask : List (List Bool)) : Bool :=
  (mask.map List.length == R.domains.map List.length)

def capRecord (R : FrameRecord) (root : Root) (mask : List (List Bool)) :
    Option (List (List Bool)) :=
  let roots := valueVertices R
  if roots.contains root && maskMatches R mask then
    let seen := reach roots (valueEdge R) root
    some ((R.domains.zipIdx.zip mask).map fun ((ds, i), bits) =>
      (ds.zip bits).map fun (a, b) => b && seen.contains (i, a))
  else none

def writeRoot (r : Root) : Word :=
  unary r.1 ++ unary r.2

def readRoot (input : Word) : Option (Root × Word) := do
  let (i, tail) ← readUnary input
  let (a, rest) ← readUnary tail
  pure ((i, a), rest)

def writeMask (mask : List (List Bool)) : Word :=
  writeList (fun bits => unary bits.length ++ bits) mask

def readMask (input : Word) : Option (List (List Bool) × Word) :=
  readCounted (fun input => do
    let (n, tail) ← readUnary input
    splitPrefix n tail) input

/-- A successful reply encodes the retained frame followed by a paired
increasing parent-ordinal map. Unused or invalid ordinals yield the empty word. -/
def retainedWord (input : Word) : Word :=
  frameReply (do
    let (frame, query) ← unpairWords input
    let (root, []) ← readUnary query | none
    let R ← readRecord frame
    let (kept, C) ← retainedRecord R root
    pure (pairWords (writeRecord C) (writeList unary kept)))

def linkedWord (input : Word) : Word :=
  decisionBit ((readRecord input).elim false linkedRecord)

/-- The counted reply contains one entry per root in the input domain order. -/
def rootsWord (input : Word) : Word :=
  frameReply ((readRecord input).map fun R => writeList writeRoot (valueVertices R))

def capsWord (input : Word) : Word :=
  frameReply (do
    let (frame, query) ← unpairWords input
    let (root, tail) ← readRoot query
    let (mask, []) ← readMask tail | none
    let R ← readRecord frame
    let caps ← capRecord R root mask
    pure (writeMask caps))

section Frame

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def encodeRoot (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (root : Σ x, S.D x) : Root :=
  (S.vars.idxOf root.1, (number root.2.val).val)

def orderedRoots (S : Frame.{u,0} w) : List (Σ x, S.D x) :=
  S.vars.flatMap fun x => (S.values x).map fun a => ⟨x, a⟩

def orderedMask (S : Frame.{u,0} w) (U : ∀ x, Finset (S.D x)) : List (List Bool) :=
  S.vars.map fun x => (S.values x).map fun a => decide (a ∈ U x)

def componentOrdinals (S : Frame.{u,0} w) (root : S.Variable) : List Nat :=
  (S.vars.filter fun x => decide (x ∈ LearningSpec.usedComponent S.tables root)).map S.vars.idxOf

def componentFrame (S : Frame.{u,0} w) (root : S.Variable) : Frame.{u,0} w :=
  S.retained (fun x : LearningSpec.usedComponent S.tables root => x.val)
    (LearningSpec.componentRows S.tables root)

def ScopeRecordCorrect : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (root : S.Variable),
    scopeUsed (recordOf number S) (S.vars.idxOf root) = LearningSpec.uses S.tables root ∧
    retainedRecord (recordOf number S) (S.vars.idxOf root) =
      if LearningSpec.uses S.tables root then
        some (componentOrdinals S root, recordOf number (componentFrame S root))
      else none

def ValueRecordCorrect : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w),
    let R := recordOf number S
    valueVertices R = (orderedRoots S).map (encodeRoot number S) ∧
    linkedRecord R = LearningSpec.linkedTest S.tables ∧
    (∀ a b : Σ x, S.D x,
      encodeRoot number S b ∈ reach (valueVertices R) (valueEdge R) (encodeRoot number S a) ↔
        b ∈ LinkedComponentsSpec.componentBlocks S.tables a) ∧
    ∀ (U : ∀ x, Finset (S.D x)) (root : Σ x, S.D x),
      capRecord R (encodeRoot number S root) (orderedMask S U) =
        some (orderedMask S (LiftingQueriesSpec.componentCaps S.tables U root))

def WordCorrect : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w),
    let frame := frameWord number S
    (∀ root : S.Variable,
      retainedWord (pairWords frame (unary (S.vars.idxOf root))) =
        if LearningSpec.uses S.tables root then
          frameReply (some (pairWords (frameWord number (componentFrame S root))
            (writeList unary (componentOrdinals S root))))
        else []) ∧
    linkedWord frame = decisionBit (LearningSpec.linkedTest S.tables) ∧
    rootsWord frame =
      frameReply (some (writeList writeRoot ((orderedRoots S).map (encodeRoot number S)))) ∧
    ∀ (U : ∀ x, Finset (S.D x)) (root : Σ x, S.D x),
      capsWord (pairWords frame (writeRoot (encodeRoot number S root) ++ writeMask (orderedMask S U))) =
        frameReply (some (writeMask (orderedMask S (LiftingQueriesSpec.componentCaps S.tables U root))))

end Frame

def ScopeRecordCorrectStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    ScopeRecordCorrect (w := w)

def ValueRecordCorrectStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    ValueRecordCorrect (w := w)

def WordCorrectStatement : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    WordCorrect (w := w)

/-- Agreement with the checked finite table scan at every number of rounds. -/
def ReachScanCorrect : Prop :=
  ∀ {X : Type} [DecidableEq X] (vertices : List X) (edge : X → X → LinkedComponentsSpec.Scan)
    (root : X) (n : Nat),
    (reachRounds vertices (fun a b => (edge a b).1) root n).toFinset =
      (LinkedComponentsSpec.reachRoundsScan vertices.toFinset edge root n).1

/-- Actual finite-alphabet TM2 bounds for all input words, including copies
of the inputs for the caller. -/
def WordTime : Prop :=
  RetainingTime retainedWord ∧ RetainingTime linkedWord ∧
    RetainingTime rootsWord ∧ RetainingTime capsWord

def declarationType {X : Sort*} (_ : X) : Sort _ := X

def reachRoundsType := declarationType (@reachRounds)
def componentOrdinalsType := declarationType (@componentOrdinals.{u})
def retainedWordType := declarationType retainedWord
def linkedWordType := declarationType linkedWord
def rootsWordType := declarationType rootsWord
def capsWordType := declarationType capsWord

end TopicsUA.CSP.AffineComponentWordsSpec
