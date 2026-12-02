import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineStage
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace TopicsUA.CSP.Runtime.InvocationBoundsSpec

open FiniteDecisionSpec
open TimeModelSpec (Word)
open Affine.LearningSpec (ExplicitTermination)
open Polynomial

universe u v

/-- The resource invariant for a successfully normalized frame. The parameter
`n` is the length of the original external input. -/
def NormalizedFrame {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (k n : Nat) (S : Frame.{u,0} w) : Prop :=
  arityBounded k S ∧ S.tables.Nodup ∧ Fintype.card S.Variable ≤ n

def normalizedFrameType := FrameEncodingSpec.declarationType (@NormalizedFrame)

def initialNormalizedType : Prop :=
  ∀ {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (rel : ExplicitCSPTablesSpec.RelationData B) (symbols : TimeModelSpec.SymbolEnumeration L)
    (input : Word) (I : Instance L) (S : Frame.{u,0} w) {k : Nat},
    TimeModelSpec.maxArity L ≤ k → TimeModelSpec.decodeInstance symbols input = some I →
    (templateFrame B rel (w := w) I).normalize = some S →
    NormalizedFrame k input.length S

def normalizedFrameBoundsType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {k n : Nat} {S : Frame.{u,0} w},
    0 < Fintype.card A → NormalizedFrame k n S →
    let d := Fintype.card A
    S.tables.length ≤ FrameEncodingSpec.tableBound d k n ∧
      (FrameEncodingSpec.frameWord number S).length ≤
        FrameEncodingSpec.recordBound d k n (FrameEncodingSpec.tableBound d k n)

def normalizedRestartType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) {n : Nat} {S raw next : Frame.{u,0} w},
    NormalizedFrame data.arityBound n S → stage terminate data S call = .restart raw →
    raw.normalize = some next →
    NormalizedFrame data.arityBound n next ∧ Fintype.card next.Variable = Fintype.card S.Variable

def totalSizeBoundType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) {n : Nat},
    Fintype.card S.Variable ≤ n → S.totalSize ≤ n * Fintype.card A

/-- Encode the lexicographic rank using the fixed range of the table rank. -/
def tableRankLevels (d k : Nat) : Nat := (k + 1) * (k * d + 1) * (d ^ k + 1)

def invocationDepth (d k : Nat) : Nat := (d + 1) * tableRankLevels d k

def invocationLevel {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (k : Nat) (S : Frame.{u,v} w) : Nat :=
  S.maximumSize * tableRankLevels (Fintype.card A) k + S.tableRank k

def invocationLevelType :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    Nat → Frame.{u,v} w → Nat

def invocationLevelRangeType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (k : Nat) (S : Frame.{u,v} w), arityBounded k S →
    invocationLevel k S < invocationDepth (Fintype.card A) k

def invocationLevelDecreasesType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (T S : Frame.{u,v} w), arityBounded data.arityBound T →
    Edge data T S → invocationLevel data.arityBound T < invocationLevel data.arityBound S

/-- A raw query emitted during the actual consistency prefix or its selected
affine continuation. The same callback supplies replies to both stages. -/
def QueryOccurrence {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) (raw : Frame.{u,0} w) (b : Bool) : Prop :=
  ConsistencyStageSpec.Event.query raw b ∈ ConsistencyStageSpec.referenceLog data S call ∨
    ∃ T, ConsistencyStageSpec.referenceOutcome data S call = .affine T ∧
      AffineStageSpec.Event.query raw b ∈ AffineStageSpec.affineLog terminate data T call

def queryOccurrenceType := FrameEncodingSpec.declarationType (@QueryOccurrence)

/-- A single pair of polynomials bounds sizes at a normalized pass and each
raw query emitted by that pass, with the external input length fixed. -/
def queryResourcesType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w), 0 < Fintype.card A →
    ∃ tables size : Polynomial Nat,
      ∀ (terminate : ExplicitTermination.{u,0})
        (number : A ≃ Fin (Fintype.card A)) (call : Frame.{u,0} w → Bool)
        {n : Nat} {S : Frame.{u,0} w},
        NormalizedFrame data.arityBound n S → S.tables.length ≤ tables.eval n ∧
          (FrameEncodingSpec.frameWord number S).length ≤ size.eval n ∧
          ∀ {raw : Frame.{u,0} w} {b : Bool}, QueryOccurrence data terminate S call raw b →
            arityBounded data.arityBound raw ∧ Fintype.card raw.Variable ≤ n ∧
              raw.tables.length ≤ tables.eval n ∧
              (FrameEncodingSpec.frameWord number raw).length ≤ size.eval n ∧
              ∀ next, raw.normalize = some next → NormalizedFrame data.arityBound n next

/-- The recursive branch of `callBelow` fits in one fewer physical level
whenever the current level bounds the entry rank. -/
def callBelowChildType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (entry raw next : Frame.{u,0} w)
    (recur : (T : Frame.{u,0} w) → Edge data T entry → Bool)
    {n level : Nat}, arityBounded data.arityBound raw → Fintype.card raw.Variable ≤ n →
    raw.normalize = some next → next.baseCase = none → (edge : Edge data next entry) →
    invocationLevel data.arityBound entry ≤ level →
    callBelow data entry recur raw = recur next edge ∧
      NormalizedFrame data.arityBound n next ∧
      0 < level ∧ invocationLevel data.arityBound next ≤ level - 1
/-- Raw class projections and repins keep at most the current number of
variables, and all-weakened pins multiply table count by a fixed factor. -/
def consistencyQueryShapeType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    {k : Nat} (raw : Frame.{u,0} w) (b : Bool),
    arityBounded k S →
    ConsistencyStageSpec.Event.query raw b ∈ ConsistencyStageSpec.referenceLog data S call →
    arityBounded k raw ∧ Fintype.card raw.Variable ≤ Fintype.card S.Variable ∧
      raw.tables.length ≤ S.tables.length * 2 ^ (Fintype.card A ^ k)

/-- The consistency prefix hands over its current frame after pair certification. -/
def consistencyAffineSubdirectType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (S T : Frame.{u,0} w) (call : Frame.{u,0} w → Bool),
    ConsistencyStageSpec.referenceOutcome data S call = .affine T →
    T = S ∧ subdirectTables T

/-- The consistency pass charges its terminal step and the complete ordered
reference log, including the failed class-pin family and the weakened families. -/
def consistencyPassStepsType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool),
    let n := Fintype.card S.Variable
    let d := Fintype.card A
    (ConsistencyStageSpec.referenceLog data S call).length + 1 ≤
      3 + n * (3 * ((n * (d + 1) ^ d) * (n * d)) + (1 + 3 * d) + 1) +
        n * (2 + 3 * d)

/-- Both kinds of completed pin families visit at most one copy of each
value of the tested variable. -/
def consistencyPinCountsType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    (i count : Nat),
    ConsistencyStageSpec.Event.classPins i count ∈ ConsistencyStageSpec.referenceLog data S call ∨
    ConsistencyStageSpec.Event.weakenedPins i count ∈ ConsistencyStageSpec.referenceLog data S call →
    count ≤ Fintype.card A

/-- The single-domain closure event charges the tuples of the changed domain. -/
def singleDomainClosureType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)),
    match ConsistencyStageSpec.capAtClosureEvent S x C with
    | .closure _ _ tuples => tuples ≤ Fintype.card A ^ m
    | _ => False

/-- Class-pin completion visits every value exactly once in the ordered log,
including hits in the reply cache. -/
def classCompletionPinCountType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) {d : Nat} (rec : IrreducibilityQueriesSpec.FailedPin S.D d)
    (cache : PinCache S) (call : Frame.{u,0} w → Bool),
    let visits := ((ConsistencyStageSpec.completeClassPins S rec cache).run call).2.countP
      (fun | .pinReply _ _ => true | _ => false)
    visits = (S.values rec.tested.val).length ∧ visits ≤ Fintype.card A

/-- Each weakened pin block visits one value at a time, and the scan
runs at most one such block for each variable it is asked to test. -/
def weakenedScanPinCountType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) (xs : List S.Variable),
    ((ConsistencyStageSpec.scanWeakened S xs).run call).2.countP
      (fun | .pinReply _ _ => true | _ => false) ≤ xs.length * Fintype.card A
/-- Uniform bounds for raw queries in the affine pass, including the queries on
the retained component before and after fixing the selected coordinates. -/
def affineQueryTables (d k n : Nat) : Nat :=
  FrameEncodingSpec.tableBound d k n *
    ((2 ^ (d ^ k) + 1) ^ ((k + 1) * (k * d + 1) * (d ^ k + 1))) + 2 ^ (d ^ k)

def AffineQueryBounds : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (data : FixedData w)
    (terminate : ExplicitTermination.{u,0}) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) (n : Nat),
    0 < Fintype.card A → arityBounded data.arityBound S → S.tables.Nodup →
    subdirectTables S → Fintype.card S.Variable ≤ n →
    ∀ (raw : Frame.{u,0} w) (reply : Bool),
      AffineStageSpec.Event.query raw reply ∈ AffineStageSpec.affineLog terminate data S call →
      arityBounded data.arityBound raw ∧ Fintype.card raw.Variable ≤ n ∧
      raw.tables.length ≤ affineQueryTables (Fintype.card A) data.arityBound n ∧
      (FrameEncodingSpec.frameWord number raw).length ≤ FrameEncodingSpec.recordBound
        (Fintype.card A) data.arityBound n (affineQueryTables (Fintype.card A) data.arityBound n)

section PassBudgets

/-- Every consistency pass, with its affine continuation when selected, has a
common event budget measured against the original input length. -/
def passEventBoundType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (recordSize tableCount : Polynomial Nat),
    ∃ budget : Polynomial Nat,
      ∀ (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
        (terminate : ExplicitTermination.{u,0}) (n : Nat),
        NormalizedFrame data.arityBound n S →
        (FrameEncodingSpec.frameWord number S).length ≤ recordSize.eval n →
        S.tables.length ≤ tableCount.eval n →
        (ConsistencyStageSpec.referenceLog data S call).length +
          (match ConsistencyStageSpec.referenceOutcome data S call with
            | .affine current => (AffineStageSpec.affineLog terminate data current call).length
            | _ => 0) ≤ budget.eval n

/-- Compose the two local transition budgets with the size bounds on their
respective inputs. The consistency witness counts one transition per event
and one final transition. The affine witness also counts silent transitions. -/
def composeStageStepBudgetType : Prop :=
  ∀ (recordSize tableCount consistencySteps affineSteps : Polynomial Nat),
    ∃ steps : Polynomial Nat,
      ∀ (n recordLength variableCount tables consistencyEvents affineCount : Nat),
        recordLength ≤ recordSize.eval n →
        variableCount ≤ n →
        tables ≤ tableCount.eval n →
        consistencyEvents + 1 ≤ consistencySteps.eval recordLength →
        affineCount ≤ affineSteps.eval (variableCount + tables) →
        consistencyEvents + 1 + affineCount ≤ steps.eval n

/-- The sum of local charges over the entry pass and its continuing passes
uses at most one pass budget per unit of entry domain size, plus the entry. -/
def restartChainBudgetType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (localBudget : Polynomial Nat),
    ∃ budget : Polynomial Nat,
      ∀ (entry : Frame.{u,0} w) (rest : List (Frame.{u,0} w))
        (charge : Frame.{u,0} w → Nat) (n : Nat),
        Fintype.card entry.Variable ≤ n →
        (entry :: rest).IsChain (fun current next => next.totalSize < current.totalSize) →
        (∀ current ∈ entry :: rest, charge current ≤ localBudget.eval n) →
        ((entry :: rest).map charge).sum ≤ budget.eval n

end PassBudgets
section RestartSchedule

/-- A continuing local pass accepts a normalizable restart below the current
total domain size and at no greater rank. -/
def RestartStep {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (current next : Frame.{u,0} w) : Prop :=
  ∃ raw, stage terminate data current call = .restart raw ∧ raw.normalize = some next ∧
    next.totalSize < current.totalSize ∧
    RankLE (next.rank data.arityBound) (current.rank data.arityBound)

def restartStepType := FrameEncodingSpec.declarationType (@RestartStep)

def normalizedRestartChainType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (n : Nat) (entry : Frame.{u,0} w)
    (rest : List (Frame.{u,0} w)),
    NormalizedFrame data.arityBound n entry →
    (entry :: rest).IsChain (RestartStep data terminate call) →
    (entry :: rest).IsChain (fun current next => next.totalSize < current.totalSize) ∧
      ∀ current ∈ entry :: rest, NormalizedFrame data.arityBound n current

/-- The actual pass logs across all accepted local restarts are jointly
polynomial in the original input length. -/
def restartChainEventsBoundType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w),
    0 < Fintype.card A →
    ∃ budget : Polynomial Nat,
      ∀ (terminate : ExplicitTermination.{u,0}) (call : Frame.{u,0} w → Bool)
        (n : Nat) (entry : Frame.{u,0} w) (rest : List (Frame.{u,0} w)),
        NormalizedFrame data.arityBound n entry →
        (entry :: rest).IsChain (RestartStep data terminate call) →
        let charge := fun S =>
          (ConsistencyStageSpec.referenceLog data S call).length +
            match ConsistencyStageSpec.referenceOutcome data S call with
            | .affine current => (AffineStageSpec.affineLog terminate data current call).length
            | _ => 0
        ((entry :: rest).map charge).sum ≤ budget.eval n

end RestartSchedule
section InstalledPassBudget

/-- One installation supplies the ordered consistency run and the checked
affine run selected by it, with common bounds on local steps and bit work. -/
def installedPassStepBudgetType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (recordSize tableCount : Polynomial Nat),
    ∃ (cp : ConsistencyStageSpec.Program) (ci : ConsistencyStageSpec.Installed cp)
      (am : AffineStageSpec.Machine)
      (af : AffineStageSpec.FieldMachine am m (data.arityBound * Fintype.card A))
      (consistencySize affineSize steps workBudget : Polynomial Nat),
      ∀ (terminate : ExplicitTermination.{u,0}) (call : Frame.{u,0} w → Bool)
        (S : Frame.{u,0} w) (n : Nat),
        NormalizedFrame data.arityBound n S →
        let input := FrameEncodingSpec.frameWord number S
        let out := ConsistencyStageSpec.referenceOutcome data S call
        let log := ConsistencyStageSpec.referenceLog data S call
        input.length ≤ recordSize.eval n → S.tables.length ≤ tableCount.eval n →
        ∃ cWork,
          let consistencyWork := ConsistencyStageSpec.routineCharge input (cp.start input)
            (ci.start.work input) + cWork
          ConsistencyStageSpec.Runs ci number (consistencySize.eval input.length)
            (cp.start input) log out cWork ∧
          log.length + 1 ≤ steps.eval n ∧ consistencyWork ≤ workBudget.eval n ∧
          match out with
          | .affine current =>
            let affineInput := FrameEncodingSpec.frameWord number current
            let saved := am.entry affineInput
            let size := affineSize.eval (n + tableCount.eval n)
            ∃ count work,
              AffineStageSpec.AuditedRuns af size saved (affineStage terminate data current call)
                ((AffineStageSpec.affineAudit terminate data current call).flatMap
                  (AffineStageSpec.auditWords number)) count work ∧
              log.length + 1 + count ≤ steps.eval n ∧
              consistencyWork + (OracleDriverSpec.callCost affineInput saved
                (am.entryCode.work affineInput) + work) ≤ workBudget.eval n
          | _ => True

end InstalledPassBudget

end TopicsUA.CSP.Runtime.InvocationBoundsSpec
