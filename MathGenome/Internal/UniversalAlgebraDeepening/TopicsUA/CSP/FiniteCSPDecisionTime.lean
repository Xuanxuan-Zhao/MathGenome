import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.InvocationBounds
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.InvocationControl
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.StageSplice
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ConsistencyStage
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineStage
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec FiniteDecisionTimeSpec
open ConsistencyStageSpec (Event Log)
set_option linter.unusedSectionVars false

universe u v

section DriverAssembly

open TimeModelSpec (Word)

theorem DriverLog.append {A : Type u} [Fintype A] [LinearOrder A]
    {m : ℕ} {w : (Fin m → A) → A}
    {data : FixedData w} {S : Frame.{u,0} w}
    {number : A ≃ Fin (Fintype.card A)} {level size : ℕ}
    {descend : ℕ → Frame.{u,0} w → List OracleDriverSpec.Event → Prop}
    {left right : Log w} {first last : List OracleDriverSpec.Event}
    (hleft : DriverLog data S number level size descend left first)
    (hright : DriverLog data S number level size descend right last) :
    DriverLog data S number level size descend (left ++ right) (first ++ last) := by
  induction hleft with
  | done => simpa only [List.nil_append] using hright
  | observe localEvent _ ih =>
    simpa only [List.cons_append, List.append_assoc] using DriverLog.observe localEvent ih
  | direct noChild bounded _ ih =>
    simpa only [List.cons_append] using DriverLog.direct noChild bounded ih
  | child normalized lower fits bounded invocation _ ih =>
    simpa only [List.cons_append] using DriverLog.child normalized lower fits bounded invocation ih

variable {L : Signature} {B : Template.{0,u} L} [LinearOrder B.Carrier]
  {m : ℕ} {w : (Fin m → B.Carrier) → B.Carrier}

theorem driver_decides (e : TimeModelSpec.SymbolEnumeration L)
    (rel : ExplicitCSPTablesSpec.RelationData B) (data : FixedData w)
    (terminate : Affine.LearningSpec.ExplicitTermination.{u,0})
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (p : OracleDriverSpec.Program (invocationDepth (Fintype.card B.Carrier) data.arityBound))
    (calls eventCount querySize : Polynomial ℕ)
    (h : DriverCorrespondence e B rel data terminate number p calls eventCount querySize) :
    OracleDriverSpec.decide p calls = decideWord e B rel data terminate := by
  funext input
  have corresponds := h input
  unfold OracleDriverSpec.decide
  cases decoded : TimeModelSpec.decodeInstance e input with
  | none =>
    have start : p.start input = .direct false := by simpa [decoded] using corresponds
    simp [OracleDriverSpec.interpretInput, start, decideWord, decoded]
  | some I =>
    cases normalized : (templateFrame B rel (w := w) I).normalize with
    | none =>
      have start : p.start input = .direct false := by
        simpa [decoded, normalized] using corresponds
      simp [OracleDriverSpec.interpretInput, start, decideWord, decoded, decideWith, normalized]
    | some S =>
      simp only [decoded, Option.bind_some, normalized] at corresponds
      obtain ⟨_, events, run, _⟩ := corresponds
      simp [run]

/-- The semantic log matches the very events whose exact entry, return, and
resume windows occur in the execution history of the installed machine. -/
theorem scheduledDecisionLog
    (e : TimeModelSpec.SymbolEnumeration L)
    (rel : ExplicitCSPTablesSpec.RelationData B) (data : FixedData w)
    (terminate : Affine.LearningSpec.ExplicitTermination.{u,0})
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (p : OracleDriverSpec.Program (invocationDepth (Fintype.card B.Carrier) data.arityBound))
    (r : OracleDriver.Installed p)
    (calls eventCount querySize setupTime localTime : Polynomial ℕ)
    (corresponds : DriverCorrespondence e B rel data terminate number p calls eventCount querySize)
    (input : Word) (steps : ℕ) (S : Frame.{u,0} w)
    (normalized : (TimeModelSpec.decodeInstance e input).bind
      (fun I => (templateFrame B rel (w := w) I).normalize) = some S)
    (history : OracleDriverSpec.History r calls setupTime localTime input steps) :
    let depth := invocationDepth (Fintype.card B.Carrier) data.arityBound
    ∃ events begin finish cost,
      DriverInvocation data terminate number (eventCount.eval input.length)
        (querySize.eval input.length) (depth + 1) depth S events ∧
      begin = OracleDriverSpec.startCost r input + 1 ∧ steps = finish + 2 ∧
      begin + (steps - finish) ≤ setupTime.eval input.length ∧
      1 + cost ≤ localTime.eval input.length ∧
      OracleDriverSpec.Scheduled r input (localTime.eval input.length)
        (fun _ => none) (OracleDriverSpec.root depth) (fun _ => [])
        (driverEntryWord number S) (decideWord e B rel data terminate input)
        events (begin + 1) finish cost := by
  have hinput := corresponds input
  rw [normalized] at hinput
  obtain ⟨starts, semanticEvents, semanticRun, semanticLog⟩ := hinput
  simp only [OracleDriverSpec.History, starts] at history
  obtain ⟨events, begin, finish, cost, driverRun, hbegin, hfinish, _, _, _, setup, localSteps, schedule, _⟩ :=
    history
  rw [semanticRun] at driverRun
  obtain ⟨answerEq, eventsEq⟩ := Prod.mk.inj (Option.some.inj driverRun)
  rw [← answerEq, ← eventsEq] at schedule
  exact ⟨semanticEvents, begin, finish, cost, semanticLog, hbegin, hfinish, setup, localSteps, schedule⟩

/-- The accepted driver verifies and installs the same program whose
actual interpreter trace corresponds to the encoded decision. -/
theorem installDecisionDriver
    (e : TimeModelSpec.SymbolEnumeration L)
    (rel : ExplicitCSPTablesSpec.RelationData B) (data : FixedData w)
    (terminate : Affine.LearningSpec.ExplicitTermination.{u,0})
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (p : OracleDriverSpec.Program (invocationDepth (Fintype.card B.Carrier) data.arityBound))
    (sizes calls eventCount querySize : Polynomial ℕ)
    (verified : OracleDriverSpec.Verified p) (bounded : OracleDriverSpec.Bounded p sizes calls)
    (corresponds : DriverCorrespondence e B rel data terminate number p calls eventCount querySize) :
    ∃ (r : OracleDriver.Installed p) (totalTime setupTime localTime : Polynomial ℕ),
      let tm := OracleDriver.driverMachine r.bankFamily
      Nonempty (∀ k, Fintype (tm.Γ k)) ∧
      DriverCorrespondence e B rel data terminate number p calls eventCount querySize ∧
      ∃ runs : ∀ input : Word, Turing.TM2OutputsInTime tm input
          (some [OracleDriverSpec.decide p calls input]) (totalTime.eval input.length),
        ∀ input, OracleDriverSpec.History r calls setupTime localTime input (runs input).steps := by
  obtain ⟨r, totalTime, setupTime, localTime, finite, runs, history⟩ :=
    OracleDriver.driver_time p sizes calls verified bounded
  exact ⟨r, totalTime, setupTime, localTime, finite, corresponds, runs, history⟩

open _root_.TopicsUA.CSP.Runtime

/-- Use the very audited passes supplied to the parent restart and rank
induction. Splicing the audited run preserves its internal field steps. -/
theorem auditedAffineSimulation_of_passRuns
    (e : TimeModelSpec.SymbolEnumeration L)
    (rel : ExplicitCSPTablesSpec.RelationData B) (data : FixedData w)
    (terminate : Affine.LearningSpec.ExplicitTermination.{u,0})
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (cp : ConsistencyStageSpec.Program) (ci : ConsistencyStageSpec.Installed cp)
    (am : AffineStageSpec.Machine)
    (af : AffineStageSpec.FieldMachine am m (data.arityBound * Fintype.card B.Carrier))
    (recordSize tableCount consistencySize affineSize steps workBudget : Polynomial ℕ)
    (hFrames : ∀ (S : Frame.{u,0} w) (n : ℕ),
      InvocationBoundsSpec.NormalizedFrame data.arityBound n S →
      S.tables.length ≤ tableCount.eval n ∧
      (FrameEncodingSpec.frameWord number S).length ≤ recordSize.eval n)
    (hPass : ∀ (call : Frame.{u,0} w → Bool) (S : Frame.{u,0} w) (n : ℕ),
      InvocationBoundsSpec.NormalizedFrame data.arityBound n S →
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
        | _ => True) :
    AuditedAffineSimulation e B rel data terminate number cp ci am af := by
  refine ⟨consistencySize, affineSize.comp (Polynomial.X + tableCount), steps, workBudget, ?_⟩
  intro entry current n normalized call input out log
  obtain ⟨hTables, hSize⟩ := hFrames current n normalized
  obtain ⟨cWork, cRun, cSteps, cTime, audit⟩ := hPass call current n normalized hSize hTables
  refine ⟨cWork, cRun, cSteps, cTime, ?_⟩
  dsimp only at audit ⊢
  cases outcome : ConsistencyStageSpec.referenceOutcome data current call with
  | answer _ => simp only [out, outcome]
  | restart _ => simp only [out, outcome]
  | affine S =>
    simp only [out, outcome] at audit ⊢
    obtain ⟨count, work, auditRun, hSteps, hWork⟩ := audit
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    refine ⟨count, work, auditRun, hSteps, hWork, ?_⟩
    intro l size allowance events fits trace
    simpa only [InvocationControlSpec.decisionProgram, Nat.add_zero] using
      StageSplice.auditedAffineSplice
        (FrameEncodingSpec.initialFrame B number w rel e)
        (FrameEncodingSpec.queryFrame number w data.arityBound)
        (FrameEncodingSpec.restartFrame number w data.arityBound)
        cp am af l (FrameEncodingSpec.frameWord number entry) (fuel := 0) fits auditRun trace

theorem polyTime_of_decisionTime (h : DecisionTime.{u})
    (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{0,u} L) [LinearOrder B.Carrier] {m : ℕ}
    (w : (Fin m → B.Carrier) → B.Carrier)
    (hw : OperationIdentitiesSpec.specialWNU w) (hp : ExplicitCSPTablesSpec.preserves B w)
    (rel : ExplicitCSPTablesSpec.RelationData B) (hr : ExplicitCSPTablesSpec.represents B rel)
    (data : FixedData w) (hk : TimeModelSpec.maxArity L ≤ data.arityBound)
    (terminate : Affine.LearningSpec.ExplicitTermination.{u,0}) :
    TimeModelSpec.polyTime id TimeModelSpec.decisionBit (decideWord e B rel data terminate) := by
  obtain ⟨number, cp, _, am, _, r, calls, events, queries, totalTime, _, _,
    finite, corresponds, _, runs, _⟩ :=
    h e B w hw hp rel hr data hk terminate
  let p := InvocationControlSpec.decisionProgram B e w rel number data.arityBound
    (invocationDepth (Fintype.card B.Carrier) data.arityBound) cp am
  rw [← driver_decides e rel data terminate number p calls events queries corresponds]
  exact ⟨r.toPolyTime calls totalTime runs, finite⟩

end DriverAssembly

section RestartShape

open private stage_restart_cap from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.InvocationBounds

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

theorem stage_restart_raw_arity (data : FixedData w) (S raw : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) (termination : Affine.LearningSpec.ExplicitTermination.{u,0})
    (k : ℕ) (arity : arityBounded k S)
    (restart : stage termination data S call = .restart raw) : arityBounded k raw := by
  obtain ⟨C, hC⟩ := stage_restart_cap data termination call S raw restart
  exact (FrameEncoding.capShape S raw C k hC arity).1

end RestartShape

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec FiniteDecisionTimeSpec
open ConsistencyStageSpec (Event Log)
open Affine.LearningSpec (ExplicitTermination)

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

/-- Continue at the current frame while keeping the oracle relative to the
original normalized entry. -/
def passAnswer (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (current : Frame.{u,0} w) : Bool :=
  (measure Frame.totalSize).wf.fix (fun current again =>
    match stage terminate data current call with
    | .answer b => b
    | .restart raw =>
      match raw.normalize with
      | none => false
      | some next =>
        if h : next.totalSize < current.totalSize then
          if RankLE (next.rank data.arityBound) (current.rank data.arityBound) then again next h
          else false
        else false) current

/-- Restart guards are tested against the current pass. The raw-query guard
instead compares with the normalized entry of the entire invocation. -/
def acceptedRestart (data : FixedData w) (current raw : Frame.{u,0} w) :
    Option (Frame.{u,0} w) :=
  raw.normalize.filter fun next => decide (next.totalSize < current.totalSize ∧
    RankLE (next.rank data.arityBound) (current.rank data.arityBound))

theorem passAnswer_eq (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (current : Frame.{u,0} w) :
    passAnswer data terminate call current =
      match stage terminate data current call with
      | .answer b => b
      | .restart raw =>
        ((acceptedRestart data current raw).map (passAnswer data terminate call)).getD false := by
  conv_lhs => unfold passAnswer; rw [WellFounded.fix_eq]
  cases e : stage terminate data current call with
  | answer b => rfl
  | restart raw =>
    simp only [acceptedRestart]
    cases h : raw.normalize with
    | none => rfl
    | some next =>
      by_cases hs : next.totalSize < current.totalSize <;>
        by_cases hr : RankLE (next.rank data.arityBound) (current.rank data.arityBound) <;>
        simp [Option.filter_some, hs, hr, passAnswer]

theorem passLog_eq (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (current : Frame.{u,0} w) :
    passLog data terminate call current = stageLog current data call terminate ++
      match stage terminate data current call with
      | .answer _ => []
      | .restart raw =>
        ((acceptedRestart data current raw).map (passLog data terminate call)).getD [] := by
  conv_lhs => unfold passLog; rw [WellFounded.fix_eq]
  cases e : stage terminate data current call with
  | answer b => simp
  | restart raw =>
    simp only [acceptedRestart]
    cases h : raw.normalize with
    | none => simp
    | some next =>
      by_cases hs : next.totalSize < current.totalSize <;>
        by_cases hr : RankLE (next.rank data.arityBound) (current.rank data.arityBound) <;>
        simp [Option.filter_some, hs, hr, passLog]

theorem normalizedAnswer_eq (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (entry : Frame.{u,0} w) :
    (edge_wf data).fix (invocation terminate data) entry =
      passAnswer data terminate (replyBelow data terminate entry) entry := by
  rw [WellFounded.fix_eq]
  rfl

theorem childEntry_eq_some_iff (data : FixedData w) (entry raw next : Frame.{u,0} w) :
    childEntry data entry raw = some next ↔
      raw.normalize = some next ∧ next.baseCase = none ∧ Edge data next entry := by
  unfold childEntry
  cases raw.normalize with
  | none => simp
  | some S =>
    change (if S.baseCase.isNone ∧ Edge data S entry then some S else none) = some next ↔ _
    by_cases h : S.baseCase = none ∧ Edge data S entry
    · constructor
      · intro out
        have eq : S = next := by simpa [h] using out
        exact ⟨congrArg some eq, eq ▸ h⟩
      · rintro ⟨out, _⟩
        simpa [h] using out
    · simp only [Option.isNone_iff_eq_none, ite_eq_right h, reduceCtorEq, false_iff]
      rintro ⟨out, next⟩
      exact h ((Option.some.inj out).symm ▸ next)

theorem childReply_eq (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (entry raw next : Frame.{u,0} w)
    (child : childEntry data entry raw = some next) :
    replyBelow data terminate entry raw =
      passAnswer data terminate (replyBelow data terminate next) next := by
  obtain ⟨norm, base, edge⟩ := (childEntry_eq_some_iff data entry raw next).1 child
  simpa only [replyBelow, callBelow, norm, base, dite_eq_left edge] using normalizedAnswer_eq data terminate next

theorem decodeAnswer_eq {L : Signature} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{0,u} L) [LinearOrder B.Carrier]
    {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : ExplicitCSPTablesSpec.RelationData B) (data : FixedData w)
    (terminate : ExplicitTermination.{u,0}) (input : TimeModelSpec.Word) :
    decideWord e B rel data terminate input =
      (((TimeModelSpec.decodeInstance e input).bind
          (fun I => (templateFrame B rel (w := w) I).normalize)).map
          (fun S => passAnswer data terminate (replyBelow data terminate S) S)).getD false := by
  cases dec : TimeModelSpec.decodeInstance e input with
  | none => simp [decideWord, dec]
  | some I =>
    cases norm : (templateFrame B rel (w := w) I).normalize with
    | none => simp [decideWord, decideWith, dec, norm]
    | some S => simpa only [decideWord, decideWith, dec, Option.bind_some, norm,
        Option.map_some, Option.getD_some] using normalizedAnswer_eq data terminate S

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec TimeModelSpec
open Polynomial

universe u

/-- One word cap covers the encoded start, continuation, query packet, and
reply at every physical level. The stage bounds already include the
corresponding plain stage arguments and results. -/
structure AssemblySizeFits (size depth inputSize frameCap consistencyCap affineCap : ℕ) : Prop where
  input : inputSize ≤ size
  start : 2 + frameCap ≤ size
  fresh : 7 + 4 * frameCap + consistencyCap ≤ size
  consistency : 12 + 6 * frameCap + 2 * consistencyCap ≤ size
  affine : 12 + 4 * frameCap + 3 * (affineCap + 3) ≤ size
  child : 3 + depth + frameCap ≤ size
  packet : 4 + 3 * frameCap ≤ size

noncomputable def assemblySize
    (frameSize tableCount consistencySize affineSize : Polynomial ℕ)
    (depth : ℕ) : Polynomial ℕ :=
  C (depth + 24) + X + C 6 * frameSize + C 2 * consistencySize.comp frameSize +
    C 3 * affineSize.comp (X + tableCount)

theorem assemblySize_fits (frameSize tableCount consistencySize affineSize : Polynomial ℕ)
    (depth n : ℕ) :
    AssemblySizeFits ((assemblySize frameSize tableCount consistencySize affineSize depth).eval n)
      depth n (frameSize.eval n) (consistencySize.eval (frameSize.eval n))
      (affineSize.eval (n + tableCount.eval n)) := by
  simp only [assemblySize, eval_add, eval_mul, eval_comp, eval_X, eval_C]
  constructor <;> omega

theorem AssemblySizeFits.consistency_bound
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap)
    {origin current stageSize : ℕ} (hOrigin : origin ≤ frameCap)
    (hCurrent : current ≤ frameCap) (hStage : stageSize ≤ consistencyCap) :
    12 + 4 * origin + 2 * current + 2 * stageSize ≤ size := by
  have := fits.consistency
  omega

theorem AssemblySizeFits.affine_bound
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap)
    {origin stageSize : ℕ} (hOrigin : origin ≤ frameCap) (hStage : stageSize ≤ affineCap) :
    12 + 4 * origin + 3 * (stageSize + 3) ≤ size := by
  have := fits.affine
  omega

theorem AssemblySizeFits.fresh_bound
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap)
    {origin start : ℕ} (hOrigin : origin ≤ frameCap) (hStart : start ≤ consistencyCap) :
    7 + 4 * origin + start ≤ size := by
  have := fits.fresh
  omega

theorem AssemblySizeFits.restart_bound
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap)
    {origin next start : ℕ} (hOrigin : origin ≤ frameCap) (hNext : next ≤ frameCap)
    (hStart : start ≤ consistencyCap) : 7 + 2 * origin + 2 * next + start ≤ size := by
  have := fits.fresh
  omega

theorem AssemblySizeFits.child_bound
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap)
    {level next : ℕ} (hLevel : level ≤ depth) (hNext : next ≤ frameCap) :
    3 + (level - 1) + next ≤ size := by
  have := fits.child
  omega

theorem AssemblySizeFits.packet_bound
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap)
    {origin raw : ℕ} (hOrigin : origin ≤ frameCap) (hRaw : raw ≤ frameCap) :
    4 + 2 * raw + origin ≤ size := by
  have := fits.packet
  omega

theorem AssemblySizeFits.start_bound
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap)
    {origin : ℕ} (hOrigin : origin ≤ frameCap) : 2 + origin ≤ size := by
  have := fits.start
  omega

theorem AssemblySizeFits.two_le
    {size depth n frameCap consistencyCap affineCap : ℕ}
    (fits : AssemblySizeFits size depth n frameCap consistencyCap affineCap) : 2 ≤ size :=
  fits.start_bound (Nat.zero_le _)

theorem assemblyEval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y h
    simpa only [eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial n c =>
    intro x y h
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- Local passes count down the current frame's domain size. The uniform
allowance includes all those passes and the fresh-entry transition. -/
def passFuel (stepBudget totalSize : ℕ) : ℕ := (totalSize + 1) * stepBudget

noncomputable def assemblyFuel (steps : Polynomial ℕ) (d : ℕ) : Polynomial ℕ :=
  1 + (X * C d + 1) * steps

theorem passFuel_cap {stepBudget totalSize spent : ℕ} (h : spent ≤ stepBudget) :
    spent ≤ passFuel stepBudget totalSize := by
  exact h.trans (by
    unfold passFuel
    rw [Nat.add_mul, Nat.one_mul]
    omega)

theorem passFuel_restart {stepBudget smaller totalSize spent : ℕ}
    (hSpent : spent ≤ stepBudget) (hLess : smaller < totalSize) :
    spent + passFuel stepBudget smaller ≤ passFuel stepBudget totalSize := by
  calc
    _ ≤ stepBudget + (smaller + 1) * stepBudget :=
      Nat.add_le_add_right hSpent _
    _ = (smaller + 1 + 1) * stepBudget := by simp only [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem assemblyFuel_fits (steps : Polynomial ℕ) {d n totalSize : ℕ}
    (h : totalSize ≤ n * d) :
    1 + passFuel (steps.eval n) totalSize ≤ (assemblyFuel steps d).eval n := by
  simp only [assemblyFuel, passFuel, eval_add, eval_mul, eval_one, eval_X, eval_C]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)) _

noncomputable def assemblyEventCount (events : Polynomial ℕ) (d : ℕ) : Polynomial ℕ :=
  C 2 * (X * C d + 1) * events

theorem assemblyEventCount_fits (events : Polynomial ℕ) {d n totalSize count : ℕ}
    (h : totalSize ≤ n * d) (hc : count ≤ passFuel (events.eval n) totalSize) :
    2 * count ≤ (assemblyEventCount events d).eval n := by
  simp only [assemblyEventCount, eval_add, eval_mul, eval_one, eval_X, eval_C]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)))

section RunInputs

open TopicsUA.CSP.Runtime

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

theorem consistencyRun_inputSize {p : ConsistencyStageSpec.Program}
    {r : ConsistencyStageSpec.Installed p} {number : A ≃ Fin (Fintype.card A)}
    {size : ℕ} {state : Word} {log : ConsistencyStageSpec.Log w}
    {out : ConsistencyStageSpec.Outcome w} {cost : ℕ}
    (run : ConsistencyStageSpec.Runs r number size state log out cost) :
    state.length ≤ size := by
  cases run with
  | finish _ h _ => exact h
  | observe _ _ h _ _ => exact h
  | query _ h _ _ _ _ => exact h

theorem affineRun_inputSize {M : AffineStageSpec.Machine} {arity bound : ℕ}
    {F : AffineStageSpec.FieldMachine M arity bound} {size : ℕ} {state : Word}
    {answer : Bool} {log : List AffineStageSpec.Checkpoint} {count work : ℕ}
    (run : AffineStageSpec.AuditedRuns F size state answer log count work) :
    state.length ≤ size := by
  cases run with
  | «return» _ h _ => exact h
  | «continue» _ h _ _ => exact h
  | query _ h _ _ _ _ => exact h
  | field _ _ _ _ _ h _ _ _ _ => exact h

end RunInputs

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec FiniteDecisionTimeSpec
open Affine.LearningSpec (ExplicitTermination)
open TimeModelSpec (Word)
open _root_.TopicsUA.CSP.Runtime
open ConsistencyStageSpec (Log Event)

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- A real route and its matching semantic event use the same child execution. -/
theorem routeAndLog (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (number : A ≃ Fin (Fintype.card A)) {depth : Nat}
    (l : OracleDriverSpec.Level depth) (size allowance : Nat)
    (initial restart : Word → Word) (cp : ConsistencyStageSpec.Program)
    (am : Runtime.AffineStageSpec.Machine) (entry raw : Frame.{u,0} w)
    (descend : Nat → Frame.{u,0} w → List OracleDriverSpec.Event → Prop)
    (entryArity : arityBounded data.arityBound entry)
    (rawArity : arityBounded data.arityBound raw)
    (fits : 2 ≤ size) (packetFits : (driverQueryWord number entry raw).length ≤ size) :
    let p := InvocationControlSpec.program initial
      (FrameEncodingSpec.queryFrame number w data.arityBound) restart cp am depth
    let reply := replyBelow data terminate entry raw
    (∀ T, raw.normalize = some T → T.baseCase = none → Edge data T entry →
      ∃ (lower : Fin l.val) (childEvents : List OracleDriverSpec.Event),
        lower.val = l.val - 1 ∧ invocationLevel data.arityBound T ≤ lower.val ∧
        (OracleDriverSpec.routeWord (.child lower (driverEntryWord number T))).length ≤ size ∧
        OracleDriverSpec.Executes p size allowance ⟨lower.val, by omega⟩ allowance
          (driverEntryWord number T) (passAnswer data terminate (replyBelow data terminate T) T)
          childEvents ∧ descend lower.val T childEvents) →
    ∃ event,
      StageSpliceSpec.RouteWitness p size allowance l (driverQueryWord number entry raw) reply event ∧
      DriverLog data entry number l.val size descend [.query raw reply] [event] := by
  intro p reply childRun
  have hroute := Runtime.InvocationControl.routeFrame number data.arityBound depth l
    entry raw entryArity rawArity
  change p.route l (driverQueryWord number entry raw) = _ at hroute
  have direct (route : p.route l (driverQueryWord number entry raw) = .direct reply)
      (noChild : childEntry data entry raw = none) : ∃ event,
      StageSpliceSpec.RouteWitness p size allowance l (driverQueryWord number entry raw) reply event ∧
      DriverLog data entry number l.val size descend [.query raw reply] [event] :=
    ⟨_, .direct route fits, .direct noChild packetFits .done⟩
  cases hNorm : raw.normalize with
  | none =>
    apply direct
    · simpa only [reply, replyBelow, callBelow, hNorm] using hroute
    · simp [childEntry, hNorm]
  | some T =>
    cases hBase : T.baseCase with
    | some b =>
      apply direct
      · simpa only [reply, replyBelow, callBelow, hNorm, hBase] using hroute
      · simp [childEntry, hNorm, hBase]
    | none =>
      by_cases edge : Edge data T entry
      · obtain ⟨lower, childEvents, level, rankFit, width, run, trace⟩ :=
          childRun T hNorm hBase edge
        have down := lower.isLt
        have positive : 0 < l.val := by omega
        have rank : RankLess (T.rank data.arityBound) (entry.rank data.arityBound) := edge
        have child : childEntry data entry raw = some T :=
          (childEntry_eq_some_iff data entry raw T).2 ⟨hNorm, hBase, edge⟩
        have h : p.route l (driverQueryWord number entry raw) =
            .child lower (driverEntryWord number T) := by
          have eq : (⟨l.val - 1, by omega⟩ : Fin l.val) = lower := Fin.ext level.symm
          simpa only [hNorm, hBase, ite_eq_left rank, dite_eq_left positive, eq, driverEntryWord] using hroute
        rw [← childReply_eq data terminate entry raw T child] at run
        exact ⟨_, .child h width run, .child child down rankFit packetFits trace .done⟩
      · have rank : ¬ RankLess (T.rank data.arityBound) (entry.rank data.arityBound) := edge
        apply direct
        · simpa only [reply, replyBelow, callBelow, hNorm, hBase, dite_eq_right edge,
            ite_eq_right rank] using hroute
        · simp [childEntry, hNorm, hBase, edge]

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec FiniteDecisionTimeSpec
open ConsistencyStageSpec (Event Log)
open Affine.LearningSpec (ExplicitTermination)
open TopicsUA.CSP.Runtime

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

/-- A closure contributes two driver observations. Every other semantic
event contributes at most one driver event at the current level. -/
theorem DriverLog.length_le {data : FixedData w} {S : Frame.{u,0} w}
    {number : A ≃ Fin (Fintype.card A)} {level size : ℕ}
    {descend : ℕ → Frame.{u,0} w → List OracleDriverSpec.Event → Prop}
    {log : Log w} {events : List OracleDriverSpec.Event}
    (matchLog : DriverLog data S number level size descend log events) :
    events.length ≤ 2 * log.length := by
  induction matchLog with
  | done => simp
  | @observe event tail events _ _ ih =>
    have obs : (driverObservations number event).length ≤ 2 := by
      cases event <;> simp [driverObservations, ConsistencyStageSpec.eventObservations]
    simp only [List.length_append, List.length_map, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
  | direct _ _ _ ih =>
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
  | child _ _ _ _ _ _ ih =>
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem stageLog_length (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) :
    (stageLog S data call terminate).length =
      (ConsistencyStageSpec.referenceLog data S call).length +
        (match ConsistencyStageSpec.referenceOutcome data S call with
          | .affine current => (AffineStageSpec.affineLog terminate data current call).length
          | _ => 0) := by
  simp only [stageLog, List.length_append]
  cases h : ConsistencyStageSpec.referenceOutcome data S call <;> simp

/-- A bound for one pass also bounds the entire semantic log after multiplying
by one plus the total number of values in the first current frame. -/
theorem passLog_length_le
    (restartShape : InvocationBoundsSpec.normalizedRestartType.{u})
    (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (n budget : ℕ)
    (localBound : ∀ S : Frame.{u,0} w, InvocationBoundsSpec.NormalizedFrame data.arityBound n S →
      (stageLog S data call terminate).length ≤ budget)
    (S : Frame.{u,0} w) (normalized : InvocationBoundsSpec.NormalizedFrame data.arityBound n S) :
    (passLog data terminate call S).length ≤ passFuel budget S.totalSize := by
  induction S using (measure Frame.totalSize).wf.induction with
  | h S ih =>
    have localFits := localBound S normalized
    rw [passLog_eq]
    cases result : stage terminate data S call with
    | answer b =>
      simpa only [List.append_nil] using passFuel_cap (totalSize := S.totalSize) localFits
    | restart raw =>
      cases norm : raw.normalize with
      | none =>
        simpa only [acceptedRestart, norm, Option.filter_none, Option.map_none,
          Option.getD_none, List.append_nil] using passFuel_cap (totalSize := S.totalSize) localFits
      | some next =>
        by_cases hSize : next.totalSize < S.totalSize
        · by_cases hRank : RankLE (next.rank data.arityBound) (S.rank data.arityBound)
          · simp only [acceptedRestart, norm, Option.filter_some, hSize, hRank, and_self,
              decide_true, ite_true, Option.map_some, Option.getD_some, List.length_append]
            have hNext := (restartShape data terminate call normalized result norm).1
            have hTail := ih next (show next.totalSize < S.totalSize from hSize) hNext
            exact (Nat.add_le_add_left hTail _).trans (passFuel_restart localFits hSize)
          · simpa [acceptedRestart, norm, Option.filter_some, hRank] using
              passFuel_cap (totalSize := S.totalSize) localFits
        · simpa [acceptedRestart, norm, Option.filter_some, hSize] using
            passFuel_cap (totalSize := S.totalSize) localFits

/-- Specialize the arbitrary local bound to the stage event polynomial
obtained from the actual consistency and affine passes. -/
theorem passLog_length_of_polynomial
    (restartShape : InvocationBoundsSpec.normalizedRestartType.{u})
    (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (n : ℕ) (budget : Polynomial ℕ)
    (localBound : ∀ S : Frame.{u,0} w, InvocationBoundsSpec.NormalizedFrame data.arityBound n S →
      (ConsistencyStageSpec.referenceLog data S call).length +
        (match ConsistencyStageSpec.referenceOutcome data S call with
          | .affine current => (AffineStageSpec.affineLog terminate data current call).length
          | _ => 0) ≤ budget.eval n)
    (S : Frame.{u,0} w) (normalized : InvocationBoundsSpec.NormalizedFrame data.arityBound n S) :
    (passLog data terminate call S).length ≤ passFuel (budget.eval n) S.totalSize := by
  apply passLog_length_le restartShape data terminate call n _ _ S normalized
  intro T hT
  rw [stageLog_length]
  exact localBound T hT

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec FiniteDecisionTimeSpec
open TimeModelSpec (Word)
open ConsistencyStageSpec (Event Log)
open _root_.TopicsUA.CSP.Runtime
open Affine.LearningSpec (ExplicitTermination)

universe u

section StageTraces

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {depth : Nat} {P : OracleDriverSpec.Program depth} {size allowance querySize : Nat}
  {level : OracleDriverSpec.Level depth}
variable {data : FixedData w} {entry : Frame.{u,0} w}
  {number : A ≃ Fin (Fintype.card A)}
  {descend : Nat → Frame.{u,0} w → List OracleDriverSpec.Event → Prop}

abbrev DriverQueryTrace (raw : Frame.{u,0} w) (reply : Bool) : Prop :=
  ∃ event, StageSpliceSpec.RouteWitness P size allowance level
      (InvocationControlSpec.queryPacket (FrameEncodingSpec.frameWord number entry)
        (ConsistencyStageSpec.rawQueryWord number raw)) reply event ∧
    DriverLog data entry number level.val querySize descend [.query raw reply] [event]

/-- Build the scheduler and semantic views of the consistency stage together,
using the same route witness at each query occurrence. -/
theorem consistencyTrace_of (log : Log w)
    (query : ∀ raw reply, Event.query raw reply ∈ log →
      DriverQueryTrace (P := P) (size := size) (allowance := allowance) (level := level)
        (data := data) (entry := entry) (number := number) (querySize := querySize)
        (descend := descend) raw reply) :
    ∃ events, StageSpliceSpec.ConsistencyTrace P size allowance level number
        (FrameEncodingSpec.frameWord number entry) log events ∧
      DriverLog data entry number level.val querySize descend log events ∧
      events.length ≤ 2 * log.length := by
  induction log with
  | nil => exact ⟨[], .done, .done, by simp⟩
  | cons event tail ih =>
    obtain ⟨events, routeTail, logTail, hLen⟩ :=
      ih (fun raw reply hm => query raw reply (List.mem_cons_of_mem event hm))
    cases event with
    | query raw reply =>
      obtain ⟨e, route, trace⟩ := query raw reply (List.mem_cons_self ..)
      exact ⟨e :: events, .query route routeTail, DriverLog.append trace logTail,
        by simp only [List.length_cons] at *; omega⟩
    | _ =>
      refine ⟨(driverObservations number _).map OracleDriverSpec.Event.observe ++ events,
        .observe (by intro raw reply h; cases h) routeTail,
        .observe (by intro raw reply h; cases h) logTail, ?_⟩
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
        driverObservations, ConsistencyStageSpec.eventObservations]
      omega

/-- The affine phase emits the same external closure reports as consistency.
Its internal field calls remain in the separate audited execution. -/
theorem affineTrace_of (log : AffineStageSpec.Log w)
    (query : ∀ raw reply, AffineStageSpec.Event.query raw reply ∈ log →
      DriverQueryTrace (P := P) (size := size) (allowance := allowance) (level := level)
        (data := data) (entry := entry) (number := number) (querySize := querySize)
        (descend := descend) raw reply) :
    ∃ events, StageSpliceSpec.AffineLog P size allowance level
        (FrameEncodingSpec.frameWord number entry) (log.flatMap (AffineStageSpec.eventWords number)) events ∧
      DriverLog data entry number level.val querySize descend (log.map affineEvent) events ∧
      events.length ≤ 2 * log.length := by
  induction log with
  | nil => exact ⟨[], .nil, .done, by simp⟩
  | cons event tail ih =>
    obtain ⟨events, routeTail, logTail, hLen⟩ :=
      ih (fun raw reply hm => query raw reply (List.mem_cons_of_mem event hm))
    cases event with
    | query raw reply =>
      obtain ⟨e, route, trace⟩ := query raw reply (List.mem_cons_self ..)
      exact ⟨e :: events, .query route routeTail, DriverLog.append trace logTail,
        by simp only [List.length_cons] at *; omega⟩
    | closure caps reply tuples =>
      refine ⟨(driverObservations number (.closure caps reply tuples)).map
          OracleDriverSpec.Event.observe ++ events, .observe (.observe routeTail),
        .observe (by intro raw reply h; cases h) logTail, ?_⟩
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
        driverObservations, ConsistencyStageSpec.eventObservations]
      omega

end StageTraces

private theorem consistencyScript_query_reply {A : Type u} {m : Nat} {w : (Fin m → A) → A}
    {X : Type*} (script : ConsistencyStageSpec.Script w X) (call : Frame.{u,0} w → Bool)
    (raw : Frame.{u,0} w) (reply : Bool)
    (hm : Event.query raw reply ∈ (script.run call).2) :
    reply = call raw := by
  induction script with
  | done _ => simp [ConsistencyStageSpec.Script.run] at hm
  | observe e localEvent next ih =>
    change Event.query raw reply ∈ e :: (next.run call).2 at hm
    rcases List.mem_cons.mp hm with eq | tail
    · exact (localEvent raw reply eq.symm).elim
    · exact ih tail
  | ask frame next ih =>
    change Event.query raw reply ∈ .query frame (call frame) :: ((next (call frame)).run call).2 at hm
    rcases List.mem_cons.mp hm with eq | tail
    · cases eq
      rfl
    · exact ih (call frame) tail

theorem consistencyLog_query_reply {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (data : FixedData w) (S raw : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) (reply : Bool)
    (hm : Event.query raw reply ∈ ConsistencyStageSpec.referenceLog data S call) :
    reply = call raw := by
  apply consistencyScript_query_reply (ConsistencyStageSpec.stageScript data S) call
  simpa only [ConsistencyStage.stageScript_run] using hm

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec WalksSpec
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open Affine.LearningSpec (ExplicitTermination)
open _root_.TopicsUA.CSP.Runtime
open AffineStageSpec

universe u

section AffineReplies

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def usesReply (call : Frame.{u,0} w → Bool) : AffineStageSpec.Event w → Prop
  | .closure _ _ _ => True
  | .query raw reply => reply = call raw

private theorem capVisit_replies (S : Frame.{u,0} w) (caps : ∀ x, Finset (S.D x))
    (call : Frame.{u,0} w → Bool) :
    ∀ e ∈ (capVisit S caps call).2, usesReply call e := by
  unfold capVisit
  split
  · split
    · simp [usesReply]
    · simp [usesReply]
  · simp

private theorem componentVisit_replies (S : Frame.{u,0} w) (caps : ∀ x, Finset (S.D x))
    (call : Frame.{u,0} w → Bool) :
    ∀ e ∈ (componentVisit S caps call).2, usesReply call e := by
  apply AffineStage.scan_forall
  intro root _
  exact capVisit_replies S _ call

private theorem nonlinkedLog_replies (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (s : Finset S.Variable)
    (cs : List (ExplicitTable fun x : s => S.D x.val))
    (call : Frame.{u,0} w → Bool) :
    ∀ e ∈ nonlinkedLog S F s cs call, usesReply call e := by
  let C := S.retained (fun x : s => x.val) cs
  let P := LearningSpec.componentProduct F s
  let visit := fun r t =>
    componentVisit C (scalarCaps (fun x : s => F.quotients x.val) P r t) call
  have valid (r) (t) := componentVisit_replies C
    (scalarCaps (fun x : s => F.quotients x.val) P r t) call
  intro e he
  change e ∈ (visit ∅ 0).2 ++
    (if (visit ∅ 0).1 then
      projectionLog visit (MembershipQuerySpec.coordinates P.space.toPrimeSpace) ∅
     else []) at he
  rcases List.mem_append.mp he with he | he
  · exact valid ∅ 0 e he
  · split at he
    · exact AffineStage.projectionLog_forall visit valid _ _ _ he
    · simp at he

private theorem weakeningLog_replies (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (call : Frame.{u,0} w → Bool)
    (terminate : ExplicitTermination.{u,0}) (hDom : ∀ x, Nonempty (S.D x)) :
    ∀ e ∈ (weakeningLog S F call terminate hDom).2, usesReply call e := by
  let order := occurrenceOrder (U := S.domains)
  let oracle := capOracle S call
  let wf := terminate S.operations order F oracle hDom
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  let trials (ts : List (ExplicitTable S.D)) :=
    scan (fun j =>
      let js := LearningSpec.replaceExplicit S.operations order ts j
      let frame := { S with tables := js }
      (seeds.all (liftQuery F (oracle js)), scan (liftVisit frame F call) false seeds))
      false (List.finRange ts.length)
  let body (ts : List (ExplicitTable S.D))
      (recur : ∀ next, LearningSpec.explicitWeakening order F oracle next ts →
        List (ExplicitTable S.D) × AffineStageSpec.Log w) :
      List (ExplicitTable S.D) × AffineStageSpec.Log w :=
    match h : LearningSpec.nextExplicit S.operations order F oracle ts with
    | none => (ts, trials ts)
    | some next =>
      let (out, rest) := recur next h
      (out, trials ts ++ rest)
  suffices main : ∀ ts : List (ExplicitTable S.D),
      ∀ e ∈ (wf.fix body ts).2, usesReply call e from main S.tables
  intro ts
  induction ts using wf.induction with
  | h ts ih =>
    have trial_replies : ∀ e ∈ trials ts, usesReply call e := by
      apply AffineStage.scan_forall
      intro j _
      dsimp only
      apply AffineStage.scan_forall
      intro x _
      exact capVisit_replies _ _ call
    rw [WellFounded.fix_eq]
    unfold body
    split
    · exact trial_replies
    · next next h =>
      intro e he
      change e ∈ trials ts ++ (wf.fix body next).2 at he
      exact (List.mem_append.mp he).elim (trial_replies e) (ih next h e)

private theorem roundLog_replies (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (call : Frame.{u,0} w → Bool)
    (terminate : ExplicitTermination.{u,0}) (hDom : ∀ x, Nonempty (S.D x)) :
    ∀ e ∈ roundLog S F call terminate hDom, usesReply call e := by
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  have scan_replies (J : Frame.{u,0} w) (G : ParameterFamily (domainAlgebras J.operations))
      (stop : Bool) :
      ∀ e ∈ scan (liftVisit J G call) stop (MembershipQuerySpec.seeds G.space.toPrimeSpace),
        usesReply call e :=
    AffineStage.scan_forall _ _ _ (fun _ _ => capVisit_replies J _ call)
  have hInit := scan_replies S F true
  let changeLog := weakeningLog S F call terminate hDom
  let js := changeLog.1
  let J : Frame.{u,0} w := { S with tables := js }
  let initial := scan (liftVisit S F call) true seeds
  let checked := scan (liftVisit J F call) false seeds
  let events := initial ++ changeLog.2 ++ checked
  have hPrior : ∀ e ∈ events, usesReply call e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (List.mem_append.mp he).elim (hInit e) (weakeningLog_replies S F call terminate hDom e)
    · exact scan_replies J F false e he
  intro e he
  unfold roundLog at he
  dsimp only at he
  split at he
  · exact hInit e he
  · split at he
    · exact hPrior e he
    · rename_i b _
      let part := fun root =>
        if LearningSpec.uses js root then
          let s := LearningSpec.usedComponent js root
          let C := S.retained (fun x : s => x.val) (LearningSpec.componentRows js root)
          let G := LearningSpec.restrictFamily F (fun x : s => x.val)
          let test := liftVisit C G call b
          (!test.1, test.2)
        else (false, [])
      have part_replies : ∀ e ∈ scan part true S.vars, usesReply call e := by
        apply AffineStage.scan_forall
        intro root _
        dsimp only [part]
        split
        · let s := LearningSpec.usedComponent js root
          let C := S.retained (fun x : s => x.val) (LearningSpec.componentRows js root)
          let G := LearningSpec.restrictFamily F (fun x : s => x.val)
          exact capVisit_replies C (fibers G b) call
        · simp
      let log := events ++ scan part true S.vars
      have prefix_replies : ∀ e ∈ log, usesReply call e := by
        intro e he
        exact (List.mem_append.mp he).elim (hPrior e) (part_replies e)
      split at he
      · exact prefix_replies e he
      · rename_i root _
        let s := LearningSpec.usedComponent js root
        let cs := LearningSpec.componentRows js root
        let C := S.retained (fun x : s => x.val) cs
        let G := LearningSpec.restrictFamily F (fun x : s => x.val)
        have linked_replies : ∀ e ∈ (recoveryVisit (liftVisit C G call)
            (MembershipQuerySpec.recoveryProgram F.space.toPrimeSpace)).2, usesReply call e :=
          AffineStage.recoveryVisit_forall _ _ (fun _ => capVisit_replies _ _ call)
        split at he
        · exact (List.mem_append.mp he).elim (prefix_replies e) (linked_replies e)
        · exact (List.mem_append.mp he).elim (prefix_replies e) (nonlinkedLog_replies S F s cs call e)

/-- Every affine query occurrence carries the bit from the supplied frame
oracle. In particular the same callback is used by all equation queries
and by every trial in a weakening round. -/
theorem affineLog_query_reply (terminate : ExplicitTermination.{u,0}) (data : FixedData w)
    (S raw : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) (reply : Bool)
    (hm : AffineStageSpec.Event.query raw reply ∈ affineLog terminate data S call) :
    reply = call raw :=
  AffineStage.affineLog_forall terminate data S call
    (fun hDom F => roundLog_replies S F call terminate hDom) _ hm

/-- Erasing field checkpoints preserves the affine stage's external events. -/
theorem auditedExternal_eq (number : A ≃ Fin (Fintype.card A))
    (terminate : ExplicitTermination.{u,0}) (data : FixedData w)
    (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) :
    ((affineAudit terminate data S call).flatMap (auditWords number)).filterMap
        (fun | .external event => some event | .field _ _ => none) =
      (affineLog terminate data S call).flatMap (eventWords number) :=
  AffineStage.AuditErasure.externalWords_affineAudit
    (AffineStage.AuditErasure.nonlinkedTraceAgreement (w := w)) number terminate data S call

end AffineReplies

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec FiniteDecisionTimeSpec
open Affine.LearningSpec (ExplicitTermination)
open TimeModelSpec (Word)
open TopicsUA.CSP.Runtime
open OracleDriverSpec (Executes Program root)

universe u

/-- Transfer the normalized root execution to the exact external input. The
same interpreter derivation supplies the time model's boundedness and the
semantic trace certificate. -/
theorem linkedBoundsAndCorrespondence
    (initialNormalized : InvocationBoundsSpec.initialNormalizedType.{u,0})
    (startInitial : InvocationControlSpec.StartInitial.{u,0})
    (initialSize : StageSpliceSpec.InitialSize.{u,0})
    (interpreterCorrect : OracleDriverSpec.InterpreterCorrect)
    {L : Signature} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{0,u} L) [LinearOrder B.Carrier] {m : ℕ}
    {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : ExplicitCSPTablesSpec.RelationData B) (data : FixedData w)
    (terminate : ExplicitTermination.{u,0})
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (cp : ConsistencyStageSpec.Program) (am : AffineStageSpec.Machine)
    (sizes calls eventCount querySize : Polynomial ℕ)
    (arity : TimeModelSpec.maxArity L ≤ data.arityBound)
    (inputSize : ∀ n : ℕ, n ≤ sizes.eval n)
    (twoSize : ∀ n : ℕ, 2 ≤ sizes.eval n)
    (entrySize : ∀ (S : Frame.{u,0} w) (n : ℕ),
      InvocationBoundsSpec.NormalizedFrame data.arityBound n S →
      2 + (FrameEncodingSpec.frameWord number S).length ≤ sizes.eval n)
    (normalizedRoot :
      let depth := invocationDepth (Fintype.card B.Carrier) data.arityBound
      let p := InvocationControlSpec.decisionProgram B e w rel number data.arityBound depth cp am
      ∀ (S : Frame.{u,0} w) (n : ℕ),
        InvocationBoundsSpec.NormalizedFrame data.arityBound n S →
        ∃ events, Executes p (sizes.eval n) (calls.eval n) (root depth) (calls.eval n)
          (driverEntryWord number S) (passAnswer data terminate (replyBelow data terminate S) S)
          events ∧
          DriverInvocation data terminate number (eventCount.eval n) (querySize.eval n)
            (depth + 1) depth S events) :
    let depth := invocationDepth (Fintype.card B.Carrier) data.arityBound
    let p := InvocationControlSpec.decisionProgram B e w rel number data.arityBound depth cp am
    OracleDriverSpec.Bounded p sizes calls ∧
      DriverCorrespondence e B rel data terminate number p calls eventCount querySize := by
  intro depth p
  let norm := fun input : Word => (TimeModelSpec.decodeInstance e input).bind
    (fun I => (templateFrame B rel (w := w) I).normalize)
  have normFits {input : Word} {S : Frame.{u,0} w} (h : norm input = some S) :
      InvocationBoundsSpec.NormalizedFrame data.arityBound input.length S := by
    unfold norm at h
    obtain ⟨I, d, n⟩ := Option.bind_eq_some_iff.mp h
    exact initialNormalized B w rel e input I S arity d n
  have starts (input : Word) : p.start input = match norm input with
    | none => .direct false
    | some S => .invoke (driverEntryWord number S) :=
    startInitial B e w rel number input
  constructor
  · intro input
    have sizesFit := initialSize B e w rel number data.arityBound depth cp am input
      (sizes.eval input.length) (inputSize _) (twoSize _)
      (fun S hNorm => entrySize S _ (normFits hNorm))
    refine ⟨sizesFit.1, sizesFit.2, ?_⟩
    rw [starts]
    cases hNorm : norm input with
    | none => trivial
    | some S =>
      obtain ⟨events, run, _⟩ := normalizedRoot S input.length (normFits hNorm)
      exact ⟨_, events, run⟩
  · intro input
    change (match norm input with
      | none => p.start input = .direct false
      | some S => p.start input = .invoke (driverEntryWord number S) ∧
        ∃ events, OracleDriverSpec.interpretInput p (calls.eval input.length) input =
            some (decideWord e B rel data terminate input, events) ∧
          DriverInvocation data terminate number (eventCount.eval input.length)
            (querySize.eval input.length) (depth + 1) depth S events)
    cases hNorm : norm input with
    | none => simpa only [hNorm] using starts input
    | some S =>
      have hStart : p.start input = .invoke (driverEntryWord number S) := by
        simpa only [hNorm] using starts input
      have hAnswer : decideWord e B rel data terminate input =
          passAnswer data terminate (replyBelow data terminate S) S := by
        have answer := decodeAnswer_eq e B rel data terminate input
        change decideWord e B rel data terminate input =
          (((norm input).map (fun T => passAnswer data terminate (replyBelow data terminate T) T))).getD
            false at answer
        rwa [hNorm, Option.map_some, Option.getD_some] at answer
      obtain ⟨events, run, log⟩ := normalizedRoot S input.length (normFits hNorm)
      refine ⟨hStart, events, ?_, log⟩
      simpa only [OracleDriverSpec.interpretInput, hStart, hAnswer] using interpreterCorrect run

end TopicsUA.CSP.FiniteDecisionTime

namespace TopicsUA.CSP.FiniteDecisionTime

open FiniteDecisionSpec FiniteDecisionTimeSpec
open ConsistencyStageSpec (Event Log)
open Affine.LearningSpec (ExplicitTermination)
open _root_.TopicsUA.CSP.Runtime
open InvocationBoundsSpec (NormalizedFrame QueryOccurrence)
open TimeModelSpec (Word)

universe u

set_option maxHeartbeats 2500000 in
/-- The installed consistency and audited affine machines execute the
recursive decision procedure within the original external input budget. -/
theorem decisionTime : DecisionTime.{u} := by
  intro L e B order m w hw hp rel hr data hk terminate
  let d := Fintype.card B.Carrier
  let depth := invocationDepth d data.arityBound
  let number := Fintype.equivFin B.Carrier
  have hd : 0 < d := Fintype.card_pos
  obtain ⟨tables, records, resources⟩ := InvocationBounds.queryResources data hd
  obtain ⟨cp, ci, am, af, cSize, aSize, steps, work, passRun⟩ :=
    InvocationBounds.installedPassStepBudget data number records tables
  obtain ⟨eventBudget, passEvents⟩ := InvocationBounds.passEventBound data number records tables
  let initial := FrameEncodingSpec.initialFrame B number w rel e
  let query := FrameEncodingSpec.queryFrame number w data.arityBound
  let restart := FrameEncodingSpec.restartFrame number w data.arityBound
  let p := InvocationControlSpec.decisionProgram B e w rel number data.arityBound depth cp am
  let sizes := assemblySize records tables cSize aSize depth
  let calls := assemblyFuel steps d
  let eventCounts := assemblyEventCount eventBudget d
  have frames (S : Frame.{u,0} w) (n : ℕ) (shape : NormalizedFrame data.arityBound n S) :
      S.tables.length ≤ tables.eval n ∧
        (FrameEncodingSpec.frameWord number S).length ≤ records.eval n :=
    let h := resources terminate number (fun _ => false) shape
    ⟨h.1, h.2.1⟩
  have runEntries (n : ℕ) :
      ∀ (level : ℕ) (levelFit : level ≤ depth) (entry : Frame.{u,0} w),
        NormalizedFrame data.arityBound n entry → invocationLevel data.arityBound entry ≤ level →
        ∃ ev, OracleDriverSpec.Executes p (sizes.eval n) (calls.eval n)
            ⟨level, by exact Nat.lt_succ_of_le levelFit⟩ (calls.eval n)
            (driverEntryWord number entry) (passAnswer data terminate (replyBelow data terminate entry) entry) ev ∧
          DriverInvocation data terminate number (eventCounts.eval n) (sizes.eval n) (level + 1) level entry ev := by
    intro level
    induction level using Nat.strong_induction_on with
    | h level smaller =>
      intro levelFit entry entryShape rankFit
      let l : OracleDriverSpec.Level depth := ⟨level, Nat.lt_succ_of_le levelFit⟩
      let size := sizes.eval n
      let allowance := calls.eval n
      let eventCount := eventCounts.eval n
      let call := replyBelow data terminate entry
      let descend := DriverInvocation data terminate number eventCount size level
      let origin := FrameEncodingSpec.frameWord number entry
      let cCap := cSize.eval (records.eval n)
      let aCap := aSize.eval (n + tables.eval n)
      have width : AssemblySizeFits size depth n (records.eval n) cCap aCap :=
        assemblySize_fits records tables cSize aSize depth n
      have originFit : origin.length ≤ records.eval n := (frames entry n entryShape).2
      have queries (S : Frame.{u,0} w) (shape : NormalizedFrame data.arityBound n S)
          (raw : Frame.{u,0} w) (reply : Bool)
          (occurs : QueryOccurrence data terminate S call raw reply) (answer : reply = call raw) :
          ∃ ev, StageSpliceSpec.RouteWitness p size allowance l
            (driverQueryWord number entry raw) reply ev ∧
            DriverLog data entry number level size descend [.query raw reply] [ev] := by
        subst reply
        obtain ⟨rawArity, _, _, rawFit, childShape⟩ :=
          (resources terminate number call shape).2.2 occurs
        have packet : (driverQueryWord number entry raw).length ≤ size := by
          change (InvocationControlSpec.queryPacket origin (ConsistencyStageSpec.rawQueryWord number raw)).length ≤ size
          rw [InvocationControl.queryPacket_length]
          have rawLength : (ConsistencyStageSpec.rawQueryWord number raw).length =
              3 + (FrameEncodingSpec.frameWord number raw).length := by
            simp [ConsistencyStageSpec.rawQueryWord]
            omega
          rw [rawLength, Nat.add_sub_cancel_left]
          have cap := width.packet_bound originFit rawFit
          omega
        apply routeAndLog data terminate number l size allowance initial restart cp am entry raw descend
          entryShape.1 rawArity width.two_le packet
        intro T hnorm hbase edge
        have good := childShape T hnorm
        have rank : invocationLevel data.arityBound T < invocationLevel data.arityBound entry :=
          InvocationBounds.invocationLevelDecreases data T entry good.1 edge
        have lower : level - 1 < level := by omega
        have nextRank : invocationLevel data.arityBound T ≤ level - 1 := by omega
        obtain ⟨events, run, trace⟩ :=
          smaller (level - 1) lower (by omega) T good nextRank
        have childWidth := width.child_bound levelFit (frames T n good).2
        have lvl : level - 1 + 1 = level := by omega
        refine ⟨⟨level - 1, lower⟩, events, rfl, nextRank, ?_, run, ?_⟩
        · rw [InvocationControl.routeWord_length]
          simp only [driverEntryWord, InvocationControlSpec.entryWord, InvocationControlSpec.stateWord,
            List.length_cons]
          omega
        · simpa only [descend, lvl] using trace
      have runPasses (S : Frame.{u,0} w) (shape : NormalizedFrame data.arityBound n S) :
          ∃ events, OracleDriverSpec.Executes p size allowance l (passFuel (steps.eval n) S.totalSize)
              (InvocationControlSpec.stateWord (.consistency origin (FrameEncodingSpec.frameWord number S)
                (cp.start (FrameEncodingSpec.frameWord number S))))
              (passAnswer data terminate call S) events ∧
            DriverLog data entry number level size descend (passLog data terminate call S) events := by
        induction S using (measure Frame.totalSize).wf.induction with
        | h S smallerPass =>
          let current := FrameEncodingSpec.frameWord number S
          let clog := ConsistencyStageSpec.referenceLog data S call
          let stageSize := cSize.eval current.length
          obtain ⟨hTables, hSize⟩ := frames S n shape
          have cc : stageSize ≤ cCap := assemblyEval_mono cSize hSize
          have cw := width.consistency_bound originFit hSize cc
          obtain ⟨cWork, cRun, hSteps, _, aRun⟩ :=
            passRun terminate call S n shape hSize hTables
          obtain ⟨cevents, cTrace, cLog, _⟩ := consistencyTrace_of (data := data) (entry := entry) (number := number)
            (level := l) (size := size) (allowance := allowance) (P := p)
            (querySize := size) (descend := descend) clog (by
              intro raw reply occurrence
              have answer := consistencyLog_query_reply data S raw call reply occurrence
              exact queries S shape raw reply (.inl occurrence) answer)
          have control := ConsistencyStage.controlCorrespondence terminate data S call
          cases result : ConsistencyStageSpec.referenceOutcome data S call with
          | answer b =>
            rw [result] at cRun
            have stageResult : stage terminate data S call = .answer b := control.symm.trans
              (congrArg (ConsistencyStageSpec.Outcome.finish terminate data call) result)
            have ans : passAnswer data terminate call S = b := by
              rw [passAnswer_eq, stageResult]
            have log : passLog data terminate call S = clog := by
              simp [passLog_eq, stageLog, stageResult, result, clog]
            rw [ans, log]
            have run := StageSplice.consistencyAnswerPass number l size allowance stageSize
              initial query restart cp ci am origin current (cp.start current) clog b cWork 0 cevents
              cw cRun cTrace
            exact ⟨cevents, StageSplice.executesMono run le_rfl le_rfl
              (by simpa only [Nat.add_zero] using passFuel_cap (totalSize := S.totalSize) hSteps),
              cLog⟩
          | affine T =>
            rw [result] at cRun aRun
            obtain ⟨count, aWork, aChecked, aSteps, _⟩ := aRun
            let alog := AffineStageSpec.affineLog terminate data T call
            obtain ⟨aevents, aTrace, aLog, _⟩ := affineTrace_of (data := data) (entry := entry) (number := number)
              (level := l) (size := size) (allowance := allowance) (P := p)
              (querySize := size) (descend := descend) alog (by
                intro raw reply occurrence
                have answer := affineLog_query_reply terminate data T raw call reply occurrence
                exact queries S shape raw reply (.inr ⟨T, result, occurrence⟩) answer)
            have aExt := auditedExternal_eq number terminate data T call
            have stageResult : stage terminate data S call = .answer (affineStage terminate data T call) :=
              control.symm.trans (congrArg (ConsistencyStageSpec.Outcome.finish terminate data call) result)
            have ans : passAnswer data terminate call S = affineStage terminate data T call := by
              rw [passAnswer_eq, stageResult]
            have log : passLog data terminate call S = clog ++ alog.map affineEvent := by
              simp [passLog_eq, stageLog, stageResult, result, clog, alog]
            rw [ans, log]
            have run := StageSplice.consistencyAffinePass number l size allowance stageSize aCap
              initial query restart cp ci am af origin current (cp.start current) T clog
              ((AffineStageSpec.affineAudit terminate data T call).flatMap (AffineStageSpec.auditWords number))
              cWork count aWork 0 (affineStage terminate data T call) cevents aevents
              cw (width.affine_bound originFit le_rfl) (affineRun_inputSize aChecked)
              cRun cTrace aChecked
              ((congrArg (fun log => StageSpliceSpec.AffineLog p size allowance l origin log aevents) aExt).mpr aTrace)
            exact ⟨cevents ++ aevents, StageSplice.executesMono run le_rfl le_rfl
              (by simpa only [Nat.add_zero] using passFuel_cap (totalSize := S.totalSize) aSteps),
              DriverLog.append cLog aLog⟩
          | restart raw =>
            rw [result] at cRun
            have stageResult : stage terminate data S call = .restart raw := control.symm.trans
              (congrArg (ConsistencyStageSpec.Outcome.finish terminate data call) result)
            have rawArity := stage_restart_raw_arity data S raw call terminate data.arityBound shape.1 stageResult
            have ans : passAnswer data terminate call S =
                ((acceptedRestart data S raw).map (passAnswer data terminate call)).getD false := by
              rw [passAnswer_eq, stageResult]
            have log : passLog data terminate call S =
                clog ++ ((acceptedRestart data S raw).map (passLog data terminate call)).getD [] := by
              simp [passLog_eq, stageLog, stageResult, result, clog]
            have splice (fuel : ℕ) := StageSplice.consistencyRestartPass number l size allowance
              stageSize initial query cp ci am data.arityBound origin (cp.start current) S raw clog cWork
              fuel cevents shape.1 rawArity cw cRun cTrace
            rw [ans, log]
            cases norm : raw.normalize with
            | none =>
              simp only [acceptedRestart, norm, Option.filter_none, Option.map_none,
                Option.getD_none, List.append_nil]
              have run := splice 0
              rw [norm] at run
              exact ⟨cevents, StageSplice.executesMono run le_rfl le_rfl
                (by simpa only [Nat.add_zero] using passFuel_cap (totalSize := S.totalSize) hSteps), cLog⟩
            | some next =>
              by_cases guard : next.totalSize < S.totalSize ∧
                  RankLE (next.rank data.arityBound) (S.rank data.arityBound)
              · have nextGood := (InvocationBounds.normalizedRestart data terminate call
                    shape stageResult norm).1
                obtain ⟨tailEvents, tailRun, tailLog⟩ := smallerPass next guard.1 nextGood
                obtain ⟨nextTables, nextSize⟩ := frames next n nextGood
                obtain ⟨_, nextRun, _, _, _⟩ := passRun terminate call next n nextGood nextSize nextTables
                let fuel := passFuel (steps.eval n) next.totalSize
                have run := splice fuel
                simp only [norm, ite_eq_left guard] at run
                have resultRun := run (width.restart_bound originFit nextSize
                  ((consistencyRun_inputSize nextRun).trans (assemblyEval_mono cSize nextSize))) tailRun
                simp only [acceptedRestart, norm, Option.filter_some, decide_eq_true guard,
                  ite_true, Option.map_some, Option.getD_some]
                exact ⟨cevents ++ tailEvents, StageSplice.executesMono resultRun le_rfl le_rfl
                  (passFuel_restart hSteps guard.1), DriverLog.append cLog tailLog⟩
              · have run := splice 0
                simp only [norm, ite_eq_right guard] at run
                simp only [acceptedRestart, norm, Option.filter_some, decide_eq_false_iff_not.mpr guard,
                  Bool.false_eq_true, ite_false, Option.map_none, Option.getD_none, List.append_nil]
                exact ⟨cevents, StageSplice.executesMono run le_rfl le_rfl
                  (by simpa only [Nat.add_zero] using passFuel_cap (totalSize := S.totalSize) hSteps), cLog⟩
      obtain ⟨events, passes, log⟩ := runPasses entry entryShape
      obtain ⟨entryTables, entrySize⟩ := frames entry n entryShape
      obtain ⟨_, initialRun, _, _, _⟩ := passRun terminate call entry n entryShape entrySize entryTables
      have fresh := StageSplice.freshEntry l size allowance initial query restart cp am origin
        (width.fresh_bound originFit
          ((consistencyRun_inputSize initialRun).trans (assemblyEval_mono cSize entrySize)))
      have actual := StageSplice.prefixSplice fresh passes
      have total := InvocationBounds.totalSizeBound entry entryShape.2.2
      have actualPadded := StageSplice.executesMono actual le_rfl le_rfl (assemblyFuel_fits steps total)
      have eventBound : events.length ≤ eventCount := by
        apply (DriverLog.length_le log).trans
        apply assemblyEventCount_fits eventBudget total
        apply passLog_length_of_polynomial InvocationBounds.normalizedRestart data terminate call
          n eventBudget _ entry entryShape
        intro S shape
        obtain ⟨hTables, hSize⟩ := frames S n shape
        exact passEvents S call terminate n shape hSize hTables
      exact ⟨events, actualPadded, eventBound, log⟩
  obtain ⟨bounded, correspondence⟩ := linkedBoundsAndCorrespondence
    InvocationBounds.initialNormalized InvocationControl.startInitial StageSplice.initialSize
    OracleDriver.interpreter_correct e B rel data terminate number cp am sizes calls eventCounts sizes hk
    (fun n => (assemblySize_fits records tables cSize aSize depth n).input)
    (fun n => (assemblySize_fits records tables cSize aSize depth n).two_le)
    (fun S n good => (assemblySize_fits records tables cSize aSize depth n).start_bound (frames S n good).2)
    (fun S n good => runEntries n depth le_rfl S good
      (InvocationBounds.invocationLevelRange data.arityBound S good.1).le)
  have checked := InvocationControl.decisionProgramVerified B e w rel number data.arityBound depth cp ci am
  obtain ⟨r, totalTime, setupTime, localTime, finite, correspondence, runs, history⟩ :=
    installDecisionDriver e rel data terminate number p sizes calls eventCounts sizes checked bounded correspondence
  have audited := auditedAffineSimulation_of_passRuns e rel data terminate number cp ci am af
    records tables cSize aSize steps work frames (by
      intro call S n shape
      dsimp only
      intro frameWidth tableBound
      obtain ⟨cost, run, stepBound, workBound, affineRun⟩ :=
        passRun terminate call S n shape frameWidth tableBound
      refine ⟨cost, run, stepBound, workBound, ?_⟩
      cases h : ConsistencyStageSpec.referenceOutcome data S call with
      | answer _ => trivial
      | restart _ => trivial
      | affine _ => simpa only [h] using affineRun)
  exact ⟨number, cp, ci, am, af, r, calls, eventCounts, sizes, totalTime, setupTime, localTime,
    finite, correspondence, audited, runs, history⟩

end TopicsUA.CSP.FiniteDecisionTime
