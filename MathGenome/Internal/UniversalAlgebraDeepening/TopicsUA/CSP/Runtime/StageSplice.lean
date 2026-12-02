import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.StageSplice
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.InvocationControl

namespace TopicsUA.CSP.Runtime.StageSplice

open TimeModelSpec (Word)
open OracleDriverSpec (Level Event Executes transitionWord observationFields replyArgument)
open FiniteDecisionSpec (arityBounded)
open StageSpliceSpec

theorem executesMono : StageSpliceSpec.ExecutesMono := by
  intro depth size size' allowance allowance' fuel fuel' p l state answer events
    run sizeBound allowanceBound fuelBound
  induction run generalizing fuel' with
  | «return» step inputSize outputSize =>
    cases fuel' with
    | zero => omega
    | succ => exact .return step (inputSize.trans sizeBound) (outputSize.trans sizeBound)
  | «continue» step inputSize outputSize _ ih =>
    cases fuel' with
    | zero => omega
    | succ =>
      exact .continue step (inputSize.trans sizeBound) (outputSize.trans sizeBound) (ih (by omega))
  | direct step route inputSize outputSize querySize routeSize replySize _ ih =>
    cases fuel' with
    | zero => omega
    | succ =>
      exact .direct step route (inputSize.trans sizeBound) (outputSize.trans sizeBound)
        (querySize.trans sizeBound) (routeSize.trans sizeBound) (replySize.trans sizeBound)
        (ih (by omega))
  | child step route inputSize outputSize querySize routeSize replySize _ _ childIH nextIH =>
    cases fuel' with
    | zero => omega
    | succ =>
      exact .child step route (inputSize.trans sizeBound) (outputSize.trans sizeBound)
        (querySize.trans sizeBound) (routeSize.trans sizeBound) (replySize.trans sizeBound)
        (childIH allowanceBound) (nextIH (by omega))

private theorem queryStepExecute {depth size allowance fuel : Nat}
    {p : OracleDriverSpec.Program depth} {l : OracleDriverSpec.Level depth}
    {state raw saved : TimeModelSpec.Word} {reply answer : Bool}
    {event : OracleDriverSpec.Event} {tail : List OracleDriverSpec.Event}
    (checked : QueryStep p size allowance l state raw saved reply event)
    (next : OracleDriverSpec.Executes p size allowance l fuel (p.resume l (reply, saved)) answer tail) :
    OracleDriverSpec.Executes p size allowance l (fuel + 1) state answer (event :: tail) := by
  obtain ⟨step, inputSize, outputSize, querySize, replySize, route⟩ := checked
  cases route with
  | direct route routeSize =>
    exact .direct step route inputSize outputSize querySize routeSize replySize next
  | child route routeSize invoke =>
    exact .child step route inputSize outputSize querySize routeSize replySize invoke next

theorem prefixSplice : StageSpliceSpec.PrefixSplice := by
  intro depth size allowance steps fuel p l state saved b events tailEvents pre
  induction pre with
  | done =>
    intro tail
    simpa only [Nat.zero_add, List.nil_append] using tail
  | @«continue» n state os saved final events step inputSize outputSize _ ih =>
    intro tail
    rw [Nat.add_right_comm n 1 fuel, List.append_assoc]
    exact .continue step inputSize outputSize (ih tail)
  | @query n state raw saved reply event final events checked _ ih =>
    intro tail
    rw [Nat.add_right_comm n 1 fuel, List.cons_append]
    exact queryStepExecute checked (ih tail)

theorem prefixAppend : StageSpliceSpec.PrefixAppend := by
  intro depth size allowance steps nextSteps p l state middle final events tailEvents pre
  induction pre with
  | done =>
    intro tail
    simpa only [Nat.zero_add, List.nil_append] using tail
  | @«continue» n state os saved middle events step inputSize outputSize _ ih =>
    intro tail
    rw [Nat.add_right_comm n 1 nextSteps, List.append_assoc]
    exact .continue step inputSize outputSize (ih tail)
  | @query n state raw saved reply event middle events checked _ ih =>
    intro tail
    rw [Nat.add_right_comm n 1 nextSteps, List.cons_append]
    exact .query checked (ih tail)

section Consistency

open TimeModelSpec (Word)
open OracleDriverSpec (Executes transitionWord observationFields replyArgument)
open FiniteDecisionSpec (RankLE)
open StageSpliceSpec

theorem consistencyPrefix.{u} : StageSpliceSpec.ConsistencyPrefix.{u} := by
  intro A _ _ m w number depth l size allowance stageSize initial query restart p r M
    origin current state log out cost
  dsimp only
  intro budget run
  rcases InvocationControl.wordLengths with ⟨_, stateLength, _, _, packetLength, _, continueLength, queryLength,
    replyLength, _⟩
  induction run with
  | finish step inputSize _ =>
    intro events trace
    cases trace
    exact ⟨_, .done, step, by rw [stateLength]; omega⟩
  | @observe state saved event log out cost localEvent step inputSize outputSize rest ih =>
    intro events trace
    cases trace with
    | query _ _ => exact (localEvent _ _ rfl).elim
    | observe _ trace =>
      obtain ⟨final, stagePrefix, finish, finalSize⟩ := ih _ trace
      refine ⟨final, Prefix.continue ?_ ?_ ?_ stagePrefix, finish, finalSize⟩
      · change InvocationControlSpec.step p M restart _ = _
        rw [InvocationControl.stepConsistency p M restart, step]
      · rw [stateLength]
        omega
      · rw [step, ConsistencyStageSpec.transitionWord, continueLength] at outputSize
        rw [continueLength, stateLength]
        omega
  | @query state saved raw reply log out cost step inputSize outputSize rawSize replySize rest ih =>
    intro events trace
    cases trace with
    | observe localEvent _ => exact (localEvent _ _ rfl).elim
    | @query _ _ _ event events route trace =>
      obtain ⟨final, stagePrefix, finish, finalSize⟩ := ih _ trace
      let savedWord := InvocationControlSpec.stateWord (.consistency origin current saved)
      let packet := InvocationControlSpec.queryPacket origin
        (ConsistencyStageSpec.rawQueryWord number raw)
      have resumed :
          (InvocationControlSpec.program initial query restart p M depth).resume l
              (reply, savedWord) =
            InvocationControlSpec.stateWord (.consistency origin current (p.resume (reply, saved))) :=
        InvocationControl.resumeConsistency p M origin current saved reply
      have checked : QueryStep (InvocationControlSpec.program initial query restart p M depth)
          size allowance l (InvocationControlSpec.stateWord (.consistency origin current state))
          packet savedWord reply event := by
        refine ⟨?_, ?_, ?_, ?_, ?_, route⟩
        · change InvocationControlSpec.step p M restart _ = _
          rw [InvocationControl.stepConsistency p M restart, step]
        · rw [stateLength]
          omega
        · rw [step, ConsistencyStageSpec.transitionWord, queryLength] at outputSize
          have packetBound := packetLength origin (ConsistencyStageSpec.rawQueryWord number raw)
          dsimp only [packet, savedWord]
          rw [queryLength, stateLength]
          omega
        · have packetBound := packetLength origin (ConsistencyStageSpec.rawQueryWord number raw)
          dsimp only [packet]
          omega
        · dsimp only [savedWord]
          rw [replyLength, stateLength]
          rw [replyLength] at replySize
          omega
      refine ⟨final, Prefix.query checked ?_, finish, finalSize⟩
      rw [resumed]
      exact stagePrefix

theorem consistencyFinishAnswer : StageSpliceSpec.ConsistencyFinishAnswer := by
  intro depth l size allowance fuel initial query restart p M origin current saved answer
  dsimp only
  intro step inputSize outputSize
  apply Executes.return (inputSize := inputSize) (outputSize := outputSize)
  change InvocationControlSpec.step p M restart _ = _
  rw [InvocationControl.stepConsistency p M restart, step]
  exact InvocationControl.finishAnswer p M restart origin current answer

theorem consistencyFinishAffine.{u} : StageSpliceSpec.ConsistencyFinishAffine.{u} := by
  intro A _ _ m w number depth l size allowance initial query restart p M origin current saved S
  dsimp only
  intro step inputSize outputSize
  rcases InvocationControl.wordLengths with ⟨_, _, stateLength, _, _, _, continueLength, _, _, _⟩
  have hTransition :
      (InvocationControlSpec.program initial query restart p M depth).step l
          (InvocationControlSpec.stateWord (.consistency origin current saved)) =
        .continue [] (InvocationControlSpec.stateWord (.affine origin
          (M.entry (FrameEncodingSpec.frameWord number S)))) := by
    change InvocationControlSpec.step p M restart _ = _
    rw [InvocationControl.stepConsistency p M restart, step]
    exact InvocationControl.finishAffine number p M restart origin current S
  exact Prefix.continue hTransition inputSize
    (by rw [continueLength, stateLength]; simp only [observationFields, List.length_cons, List.length_nil]; omega) .done

theorem consistencyFinishRestart.{u} : StageSpliceSpec.ConsistencyFinishRestart.{u} := by
  intro A _ _ m w number depth l size allowance initial query p M k origin saved S raw
  dsimp only
  intro hS hRaw step inputSize outputSize
  rcases InvocationControl.wordLengths with ⟨_, stateLength, _, _, _, _, continueLength, _, _, _⟩
  have hTransition :
      (InvocationControlSpec.program initial query (FrameEncodingSpec.restartFrame number w k)
        p M depth).step l
          (InvocationControlSpec.stateWord
            (.consistency origin (FrameEncodingSpec.frameWord number S) saved)) =
        match raw.normalize with
        | none => .return false
        | some T =>
          if T.totalSize < S.totalSize ∧ RankLE (T.rank k) (S.rank k) then
            let next := FrameEncodingSpec.frameWord number T
            .continue [] (InvocationControlSpec.stateWord (.consistency origin next (p.start next)))
          else .return false := by
    change InvocationControlSpec.step p M (FrameEncodingSpec.restartFrame number w k) _ = _
    rw [InvocationControl.stepConsistency p M _, step]
    exact InvocationControl.finishRestart number p M k origin S raw hS hRaw
  cases h : raw.normalize with
  | none =>
    simp only [h] at hTransition ⊢
    exact fun _ => Executes.return hTransition inputSize outputSize
  | some T =>
    simp only [h] at hTransition ⊢
    by_cases descend : T.totalSize < S.totalSize ∧ RankLE (T.rank k) (S.rank k)
    · simp only [descend] at hTransition ⊢
      intro bound
      exact Prefix.continue hTransition inputSize
        (by rw [continueLength, stateLength]; simp only [observationFields, List.length_cons, List.length_nil]; omega) .done
    · simp only [descend, ite_false] at hTransition ⊢
      exact fun _ => Executes.return hTransition inputSize outputSize

end Consistency

private theorem affineLog_observations
    {depth : Nat} {p : OracleDriverSpec.Program depth} {size allowance : Nat}
    {l : OracleDriverSpec.Level depth} {origin : Word}
    {os : List OracleDriverSpec.Observation} {log : List AffineStageSpec.WordEvent}
    {events : List OracleDriverSpec.Event}
    (matchLog : StageSpliceSpec.AffineLog p size allowance l origin
      (os.map AffineStageSpec.WordEvent.observe ++ log) events) :
    ∃ tail, events = os.map OracleDriverSpec.Event.observe ++ tail ∧
      StageSpliceSpec.AffineLog p size allowance l origin log tail := by
  induction os generalizing events with
  | nil => exact ⟨events, rfl, matchLog⟩
  | cons o os ih =>
    cases matchLog with
    | observe tail =>
      obtain ⟨rest, rfl, logTail⟩ := ih tail
      exact ⟨rest, rfl, logTail⟩

section AffineExecution

open OracleDriverSpec (Executes Event Observation Transition Level transitionWord replyArgument)
open InvocationControlSpec (program stateWord queryPacket)

variable {depth : Nat} {initial query restart : Word → Word}
  {consistency : ConsistencyStageSpec.Program} {M : AffineStageSpec.Machine}
  {l : Level depth} {origin : Word} {stageSize size allowance fuel : Nat}

private theorem affineReturnExecute
    (hSize : 12 + 4 * origin.length + 3 * stageSize ≤ size)
    {state : Word} {answer : Bool} (step : M.step state = .return answer)
    (inputSize : state.length ≤ stageSize)
    (outputSize : (transitionWord (.return answer)).length ≤ stageSize) :
    Executes (program initial query restart consistency M depth) size allowance l (fuel + 1)
      (stateWord (.affine origin state)) answer [] := by
  rcases InvocationControl.wordLengths with ⟨_, _, affineLen, _, _, _, _, _, _, _⟩
  exact Executes.return (by
    change InvocationControlSpec.step consistency M restart _ = _
    rw [InvocationControl.stepAffine consistency M restart origin state, step])
    (by rw [affineLen]; omega) (outputSize.trans (by omega))

private theorem affineContinueExecute
    (hSize : 12 + 4 * origin.length + 3 * stageSize ≤ size)
    {state saved : Word} {os : List Observation} {answer : Bool} {events : List Event}
    (step : M.step state = .continue os saved)
    (inputSize : state.length ≤ stageSize)
    (outputSize : (transitionWord (.continue os saved)).length ≤ stageSize)
    (next : Executes (program initial query restart consistency M depth) size allowance l fuel
      (stateWord (.affine origin saved)) answer events) :
    Executes (program initial query restart consistency M depth) size allowance l (fuel + 1)
      (stateWord (.affine origin state)) answer (os.map Event.observe ++ events) := by
  rcases InvocationControl.wordLengths with ⟨_, _, affineLen, _, _, _, continueLen, _, _, _⟩
  have hOut : (transitionWord (.continue os (stateWord (.affine origin saved)))).length ≤ size := by
    rw [continueLen, affineLen]
    rw [continueLen] at outputSize
    omega
  exact Executes.continue (by
    change InvocationControlSpec.step consistency M restart _ = _
    rw [InvocationControl.stepAffine consistency M restart origin state, step])
    (by rw [affineLen]; omega) hOut next

private theorem affineQueryExecute
    (hSize : 12 + 4 * origin.length + 3 * stageSize ≤ size)
    {state raw saved : Word} {reply answer : Bool} {event : Event} {events : List Event}
    (step : M.step state = .query raw saved)
    (inputSize : state.length ≤ stageSize)
    (outputSize : (transitionWord (.query raw saved)).length ≤ stageSize)
    (rawSize : raw.length ≤ stageSize)
    (replySize : (replyArgument (reply, saved)).length ≤ stageSize)
    (route : StageSpliceSpec.RouteWitness (program initial query restart consistency M depth)
      size allowance l (queryPacket origin raw) reply event)
    (next : Executes (program initial query restart consistency M depth) size allowance l fuel
      (stateWord (.affine origin (M.resume (reply, saved)))) answer events) :
    Executes (program initial query restart consistency M depth) size allowance l (fuel + 1)
      (stateWord (.affine origin state)) answer (event :: events) := by
  rcases InvocationControl.wordLengths with ⟨_, _, affineLen, _, packetLen, _, _, queryLen, replyLen, _⟩
  let p := program initial query restart consistency M depth
  have hStep : p.step l (stateWord (.affine origin state)) =
      .query (queryPacket origin raw) (stateWord (.affine origin saved)) := by
    change InvocationControlSpec.step consistency M restart _ = _
    rw [InvocationControl.stepAffine consistency M restart origin state, step]
  have packetBound := packetLen origin raw
  have hOut : (transitionWord
      (.query (queryPacket origin raw) (stateWord (.affine origin saved)))).length ≤ size := by
    rw [queryLen, affineLen]
    rw [queryLen] at outputSize
    omega
  have hReply : (replyArgument (reply, stateWord (.affine origin saved))).length ≤ size := by
    rw [replyLen, affineLen]
    rw [replyLen] at replySize
    omega
  have hResume : p.resume l (reply, stateWord (.affine origin saved)) =
      stateWord (.affine origin (M.resume (reply, saved))) :=
    InvocationControl.resumeAffine consistency M origin saved reply
  rw [← hResume] at next
  exact queryStepExecute ⟨hStep, by rw [affineLen]; omega, hOut, by omega, hReply, route⟩ next

end AffineExecution

theorem affineSplice : StageSpliceSpec.AffineSplice := by
  intro depth initial query restart consistency M l origin stageSize size allowance count
    work fuel saved answer log events hSize run
  dsimp only
  intro matchLog
  induction run generalizing events with
  | «return» step inputSize outputSize =>
    cases matchLog
    rw [Nat.add_comm 1 fuel]
    exact affineReturnExecute hSize step inputSize outputSize
  | @«continue» state os saved answer rest count work step inputSize outputSize next ih =>
    obtain ⟨tail, rfl, logTail⟩ := affineLog_observations matchLog
    rw [Nat.add_right_comm count 1 fuel]
    exact affineContinueExecute hSize step inputSize outputSize (ih logTail)
  | @query state raw saved reply answer rest count work step inputSize outputSize rawSize
      replySize next ih =>
    cases matchLog with
    | query route logTail =>
      rw [Nat.add_right_comm count 1 fuel]
      exact affineQueryExecute hSize step inputSize
        outputSize rawSize replySize route (ih logTail)

theorem auditedAffineSplice : StageSpliceSpec.AuditedAffineSplice := by
  intro depth initial query restart consistency M m bound F l origin stageSize size allowance
    count work fuel saved answer log events hSize run
  dsimp only
  intro matchLog
  induction run generalizing events with
  | @«return» state answer step inputSize outputSize =>
    cases matchLog
    rw [Nat.add_comm 1 fuel]
    have actual : M.step state = .return answer := by rw [F.installed, step]
    simp only [AffineStageSpec.controlWord, List.length_cons] at outputSize
    exact affineReturnExecute hSize actual (by omega) (by omega)
  | @«continue» state os saved answer rest count work step inputSize outputSize next ih =>
    have observations :
        (os.map (AffineStageSpec.Checkpoint.external ∘ AffineStageSpec.WordEvent.observe)).filterMap
          (fun | .external event => some event | .field _ _ => none) =
          os.map AffineStageSpec.WordEvent.observe := by
      induction os with
      | nil => rfl
      | cons => simp
    rw [List.filterMap_append] at matchLog
    erw [observations] at matchLog
    obtain ⟨tail, rfl, logTail⟩ := affineLog_observations matchLog
    rw [Nat.add_right_comm count 1 fuel]
    have actual : M.step state = .continue os saved := by rw [F.installed, step]
    simp only [AffineStageSpec.controlWord, List.length_cons] at outputSize
    exact affineContinueExecute hSize actual (by omega) (by omega)
      (ih logTail)
  | @query state raw saved reply answer rest count work step inputSize outputSize rawSize
      replySize next ih =>
    cases matchLog with
    | query route logTail =>
      rw [Nat.add_right_comm count 1 fuel]
      have actual : M.step state = .query raw saved := by rw [F.installed, step]
      simp only [AffineStageSpec.controlWord, List.length_cons] at outputSize
      exact affineQueryExecute hSize actual (by omega)
        (by omega) (by omega) (by omega) route (ih logTail)
  | @field state saved answer rest count work request result step valid agrees inputSize
      outputSize requestSize resultSize next ih =>
    rw [Nat.add_right_comm count 1 fuel]
    have actual : M.step state = .continue [] (F.receive (result, saved)) := by
      rw [F.installed, step]
      exact congrArg (fun output => OracleDriverSpec.Transition.continue [] (F.receive (output, saved)))
        agrees
    have receiverSize : (F.receive (result, saved)).length ≤ stageSize := by
      cases next <;> assumption
    have silentSize : (OracleDriverSpec.transitionWord
        (.continue [] (F.receive (result, saved)))).length ≤ stageSize + 3 := by
      simp only [OracleDriverSpec.transitionWord, OracleDriverSpec.observationFields,
        List.length_cons, List.length_append, List.length_nil]
      omega
    exact affineContinueExecute hSize actual (by omega) silentSize
      (ih matchLog)

section Invocation

open FiniteDecisionSpec (Frame FixedData Edge RankLess arityBounded callBelow)

theorem freshEntry : StageSpliceSpec.FreshEntry := by
  intro depth l size allowance initial query restart p M origin budget
  obtain ⟨entryLength, consistencyLength, _, _, _, _, continueLength, _, _, _⟩ := InvocationControl.wordLengths
  have hStep :
      (InvocationControlSpec.program initial query restart p M depth).step l
          (InvocationControlSpec.entryWord origin) =
        .continue [] (InvocationControlSpec.stateWord (.consistency origin origin (p.start origin))) :=
    InvocationControl.stepEntry p M restart origin
  refine Prefix.continue hStep ?_ ?_ Prefix.done
  · rw [entryLength]
    omega
  · rw [continueLength, consistencyLength]
    simp only [OracleDriverSpec.observationFields, List.length_cons, List.length_nil]
    omega

theorem initialSize.{a,b} : StageSpliceSpec.InitialSize.{a,b} := by
  intro L B order symbols m w rel number k depth p M input size
  dsimp only
  intro inputSize directSize frameSize
  have hStart := InvocationControl.startInitial B symbols w rel number input
  change (InvocationControlSpec.decisionProgram B symbols w rel number k depth p M).start input =
    _ at hStart
  refine ⟨inputSize, ?_⟩
  rw [hStart]
  split
  · exact directSize
  · rename_i S hNorm
    obtain ⟨_, _, _, _, _, startLength, _, _, _, _⟩ := InvocationControl.wordLengths
    rw [startLength]
    exact frameSize S hNorm

theorem frameQueryWitness.{a} : StageSpliceSpec.FrameQueryWitness.{a} := by
  intro A card order m w number data depth l size allowance initial restart p M origin raw recur
  dsimp only
  intro originBound rawBound directSize childRun
  let P := InvocationControlSpec.program initial
    (FrameEncodingSpec.queryFrame number w data.arityBound) restart p M depth
  let packet := InvocationControlSpec.queryPacket (FrameEncodingSpec.frameWord number origin)
    (ConsistencyStageSpec.rawQueryWord number raw)
  have hRoute := InvocationControl.routeFrame number data.arityBound depth l origin raw originBound rawBound
  change P.route l packet = _ at hRoute
  have direct (answer : Bool) (h : P.route l packet = .direct answer) :
      ∃ event, RouteWitness P size allowance l packet answer event :=
    ⟨_, RouteWitness.direct h directSize⟩
  change ∃ event, RouteWitness P size allowance l packet (callBelow data origin recur raw) event
  cases hNorm : raw.normalize with
  | none =>
    simp only [callBelow, hNorm]
    exact direct false (by simpa only [hNorm] using hRoute)
  | some T =>
    cases hBase : T.baseCase with
    | some answer =>
      simp only [callBelow, hNorm, hBase]
      exact direct answer (by simpa only [hNorm, hBase] using hRoute)
    | none =>
      by_cases hRank : Edge data T origin
      · obtain ⟨positive, routeSize, events, invoke⟩ := childRun T hNorm hBase hRank
        obtain ⟨_, _, _, _, _, _, _, _, _, childLength⟩ := InvocationControl.wordLengths
        let lower : Fin l.val := ⟨l.val - 1, by omega⟩
        have rank : RankLess (T.rank data.arityBound) (origin.rank data.arityBound) := hRank
        have route : P.route l packet =
            .child lower (InvocationControlSpec.entryWord (FrameEncodingSpec.frameWord number T)) := by
          simpa only [hNorm, hBase, ite_eq_left rank, dite_eq_left positive] using hRoute
        simp only [callBelow, hNorm, hBase, dite_eq_left hRank]
        refine ⟨_, RouteWitness.child route ?_ invoke⟩
        rw [childLength]
        exact routeSize
      · have rank : ¬ RankLess (T.rank data.arityBound) (origin.rank data.arityBound) := hRank
        simp only [callBelow, hNorm, hBase, dite_eq_right hRank]
        exact direct false (by simpa only [hNorm, hBase, ite_eq_right rank] using hRoute)

theorem consistencyAffinePass.{a} : StageSpliceSpec.ConsistencyAffinePass.{a} := by
  intro A card order m w number depth l size allowance consistencySize affineSize initial query
    restart p r M bound F origin current state S clog alog consistencyCost count affineWork fuel
    answer consistencyEvents affineEvents
  dsimp only
  intro consistencyBudget affineBudget savedSize consistencyRun consistencyTrace affineRun affineTrace
  obtain ⟨final, pass, finish, finalSize⟩ :=
    consistencyPrefix number l size allowance
      consistencySize initial query restart p r M origin current state clog (.affine S)
      consistencyCost consistencyBudget consistencyRun consistencyEvents consistencyTrace
  have handoff := consistencyFinishAffine number
    l size allowance initial query restart p M origin current final S finish finalSize (by omega)
  have audited := auditedAffineSplice initial query
    restart p M F l origin (fuel := fuel) affineBudget affineRun affineTrace
  have run := prefixSplice (prefixAppend pass handoff) audited
  simpa only [List.append_nil, Nat.add_assoc] using run

end Invocation

theorem consistencyAnswerPass.{a} : StageSpliceSpec.ConsistencyAnswerPass.{a} := by
  intro A _ _ m w number depth l size allowance stageSize initial query restart p r M
    origin current state log answer cost fuel events
  dsimp only
  intro budget run trace
  obtain ⟨_, pass, finish, finalSize⟩ := consistencyPrefix number l size allowance stageSize initial query restart p r M origin current state log
    (.answer answer) cost budget run events trace
  have terminal := consistencyFinishAnswer l size allowance fuel
    initial query restart p M origin current _ answer finish finalSize (by omega)
  simpa only [List.append_nil, Nat.add_assoc, Nat.add_comm 1 fuel] using prefixSplice pass terminal

theorem consistencyRestartPass.{a} : StageSpliceSpec.ConsistencyRestartPass.{a} := by
  intro A _ _ m w number depth l size allowance stageSize initial query p r M
    k origin state S raw log cost fuel events
  dsimp only
  intro hS hRaw budget run trace
  obtain ⟨_, pass, finish, finalSize⟩ := consistencyPrefix number l size allowance stageSize initial query (FrameEncodingSpec.restartFrame number w k)
    p r M origin (FrameEncodingSpec.frameWord number S) state log (.restart raw) cost
    budget run events trace
  have terminal := consistencyFinishRestart number l size allowance
    initial query p M k origin _ S raw hS hRaw finish finalSize (by omega)
  dsimp only at terminal
  cases h : raw.normalize with
  | none =>
    rw [h] at terminal
    simpa only [List.append_nil, Nat.add_assoc, Nat.add_comm 1 fuel] using
      prefixSplice pass (terminal fuel)
  | some T =>
    rw [h] at terminal
    by_cases descend : T.totalSize < S.totalSize ∧ FiniteDecisionSpec.RankLE (T.rank k) (S.rank k)
    · simp only [ite_eq_left descend] at terminal ⊢
      intro handoffSize answer tailEvents next
      have combined := prefixAppend pass (terminal handoffSize)
      simpa only [List.append_nil] using prefixSplice combined next
    · simp only [ite_eq_right descend] at terminal ⊢
      simpa only [List.append_nil, Nat.add_assoc, Nat.add_comm 1 fuel] using
        prefixSplice pass (terminal fuel)

end TopicsUA.CSP.Runtime.StageSplice
