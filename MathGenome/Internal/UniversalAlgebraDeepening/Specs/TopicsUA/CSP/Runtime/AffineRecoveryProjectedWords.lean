import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryProjectionLayoutWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryProjectedWordsSpec

open Affine
open LiftingQueriesSpec (ProjectedEquation projectionSpace)
open MembershipQuerySpec (RecoveredEquation coordinates)
open AffineRecoveryWordsSpec
open AffineRecoveryWordsSpec.ProjectionFields (Fields assemble projectedFields)
open FieldArithmeticSpec (Request encodeSelected encodeVector)
open FrameWordScansSpec (writeCounted)
open TimeModelSpec (Word pairWords polyTime)

def tagInitial (fields : Fields) (payload : Word) : Word :=
  [true, false, false] ++ pairWords (assemble fields) payload

def tagFullness (fields : Fields) (payload : Word) : Word :=
  [true, false, true] ++ pairWords (assemble fields) payload

def tagRecovery (fields : Fields) (payload : Word) : Word :=
  [true, true, false] ++ pairWords (assemble fields) payload

/-- A routine is checked on all words, including malformed replies and states. -/
def CheckedPort (f : Word → Port) : Prop :=
  polyTime id portWord f

def Advances (advance : Fields → Port) : Prop :=
  (∀ (P : PrimeSpace) (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
    advance (projectedFields P [] free rows) = .done (encodeProjection (some rows))) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
    let fields := projectedFields P (c :: cs) free rows
    advance fields = .seed (Request.seeds (projectionSpace P (insert c free))).encode
      (true :: assemble fields))

def ContinuesFullness (advance : Fields → Port) (continueFullness : Fields × Word → Port) : Prop :=
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
    let fields := projectedFields P (c :: cs) free rows
    continueFullness (fields, writeCounted []) =
      advance (projectedFields P cs (insert c free) rows)) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) (point : Word)
    (rest : List Word),
    let fields := projectedFields P (c :: cs) free rows
    continueFullness (fields, writeCounted (point :: rest)) =
      .ask (some (encodeSelected P (insert c free))) point (tagFullness fields (writeCounted rest)))

def ContinuesRecovery (advance : Fields → Port) (continueRecovery : Fields × Port → Port) : Prop :=
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P))
    (e : RecoveredEquation (projectionSpace P (insert c free))),
    let fields := projectedFields P (c :: cs) free rows
    continueRecovery (fields, .done (encodeRecovery (some e))) =
      advance (projectedFields P cs free (⟨insert c free, e⟩ :: rows))) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) (point saved : Word),
    let fields := projectedFields P (c :: cs) free rows
    continueRecovery (fields, .ask none point saved) =
      .ask (some (encodeSelected P (insert c free))) point (tagRecovery fields saved)) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) (request saved : Word),
    let fields := projectedFields P (c :: cs) free rows
    continueRecovery (fields, .scalar request saved) = .scalar request (tagRecovery fields saved)) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
    continueRecovery (projectedFields P (c :: cs) free rows, .done [false]) = .done [false])

def StartsFrom (advance : Fields → Port) (startProjectedFrom : Word → Port) : Prop :=
  ∀ (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)),
    startProjectedFrom (projectedFromInput P cs free rows) = advance (projectedFields P cs free rows)

def SeedEquations (startLinked : Word → Port) (continueFullness : Fields × Word → Port)
    (continueRecovery : Fields × Port → Port) (resumeProjectedSeed : Word → Port) : Prop :=
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P))
    (batch : List (projectionSpace P (insert c free)).Point),
    let Q := projectionSpace P (insert c free)
    let fields := projectedFields P (c :: cs) free rows
    resumeProjectedSeed (pairWords (encodeSeedBatch Q batch) (true :: assemble fields)) =
      continueFullness (fields, writeCounted (batch.map (fun x : Q.Point => encodeVector x)))) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P))
    (batch : List (projectionSpace P (insert c free)).Point),
    let Q := projectionSpace P (insert c free)
    let fields := projectedFields P (c :: cs) free rows
    resumeProjectedSeed (pairWords (encodeSeedBatch Q batch) (false :: assemble fields)) =
      continueRecovery (fields, startLinked (linkedBatchInput Q batch)))

def BoolEquations (resumeLinkedBool : Word → Port) (advance : Fields → Port)
    (continueFullness : Fields × Word → Port) (continueRecovery : Fields × Port → Port)
    (resumeProjectedBool : Word → Port) : Prop :=
  (∀ (P : PrimeSpace) (b : Bool),
    let fields := projectedFields P (coordinates P) ∅ []
    resumeProjectedBool (b :: tagInitial fields []) =
      if b then advance fields else .done [false]) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) (rest : List Word) (b : Bool),
    let fields := projectedFields P (c :: cs) free rows
    resumeProjectedBool (b :: tagFullness fields (writeCounted rest)) =
      if b then continueFullness (fields, writeCounted rest)
      else .seed (Request.seeds (projectionSpace P (insert c free))).encode
        (false :: assemble fields)) ∧
  (∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) (saved : Word) (b : Bool),
    let fields := projectedFields P (c :: cs) free rows
    resumeProjectedBool (b :: tagRecovery fields saved) =
      continueRecovery (fields, resumeLinkedBool (b :: saved)))

def ScalarEquation (resumeLinkedScalar : Word → Port) (continueRecovery : Fields × Port → Port)
    (resumeProjectedScalar : Word → Port) : Prop :=
  ∀ (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) (saved result : Word),
    let fields := projectedFields P (c :: cs) free rows
    resumeProjectedScalar (pairWords result (tagRecovery fields saved)) =
      continueRecovery (fields, resumeLinkedScalar (pairWords result saved))

/-- The outer projection machine uses three checked linked routines at their
shared port interface, one for entry and one for each kind of reply. -/
def ProjectedWords : Prop :=
  ∀ (startLinked resumeLinkedBool resumeLinkedScalar : Word → Port),
    CheckedPort startLinked → CheckedPort resumeLinkedBool → CheckedPort resumeLinkedScalar →
    ∃ (advance : Fields → Port) (continueFullness : Fields × Word → Port)
      (continueRecovery : Fields × Port → Port)
      (startProjected startProjectedFrom resumeProjectedSeed resumeProjectedBool
        resumeProjectedScalar : Word → Port),
      AffineRecoveryProjectionLayoutWordsSpec.StartProjected startProjected ∧
      CheckedPort startProjectedFrom ∧ CheckedPort resumeProjectedSeed ∧
      CheckedPort resumeProjectedBool ∧ CheckedPort resumeProjectedScalar ∧
      Advances advance ∧ ContinuesFullness advance continueFullness ∧
      ContinuesRecovery advance continueRecovery ∧ StartsFrom advance startProjectedFrom ∧
      SeedEquations startLinked continueFullness continueRecovery resumeProjectedSeed ∧
      BoolEquations resumeLinkedBool advance continueFullness continueRecovery resumeProjectedBool ∧
      ScalarEquation resumeLinkedScalar continueRecovery resumeProjectedScalar

end TopicsUA.CSP.Runtime.AffineRecoveryProjectedWordsSpec
