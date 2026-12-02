import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.PairPropagationWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ConsistencyTableWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.ConsistencyStage

open ConsistencyStageSpec
open FiniteDecisionSpec
open IrreducibilityQueriesSpec (FailedPin Query preparePin)
open TimeModelSpec (Word unary)
open scoped BigOperators

universe u v

private theorem finish_restartOutcome {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (terminate : Affine.LearningSpec.ExplicitTermination.{u,0})
    (data : FixedData w) (call : Frame.{u,0} w → Bool) (out : Option (Frame.{u,0} w)) :
    (restartOutcome out).finish terminate data call = restart out := by
  cases out <;> rfl

theorem controlCorrespondence : ConsistencyStageSpec.ControlCorrespondence.{u} := by
  intro A instFinite instOrder m w terminate data S call
  cases base : S.baseCase with
  | some b => simp [referenceOutcome, stage, base, Outcome.finish]
  | none =>
    cases pair : PairPropagation.Recipe.test S.tables with
    | reject => simp [referenceOutcome, stage, base, pair, Outcome.finish]
    | restrict allowed =>
      simp only [referenceOutcome, stage, base, pair, finish_restartOutcome]
    | certify =>
      cases classes : irreducibilityTest S call with
      | some out =>
        simp only [referenceOutcome, stage, base, pair, classes, finish_restartOutcome]
      | none =>
        cases weakened : subdirectTest S call with
        | some out =>
          simp only [referenceOutcome, stage, base, pair, classes, weakened, finish_restartOutcome]
        | none =>
          cases nonlinear : (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
          | none => simp only [referenceOutcome, stage, base, pair, classes, weakened, nonlinear, Outcome.finish]
          | some p =>
            obtain ⟨x, caps⟩ := p
            simp only [referenceOutcome, stage, base, pair, classes, weakened, nonlinear,
              finish_restartOutcome]

section Script

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

@[simp] theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.run_pure {X : Type*} (call : Frame.{u,0} w → Bool) (x : X) :
    (pure x : Script w X).run call = (x, []) := rfl

@[simp] theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.run_bind {X : Type*} {Y : Type*} (call : Frame.{u,0} w → Bool)
    (p : Script w X) (k : X → Script w Y) :
    (p.bind k).run call =
      (((k (p.run call).1).run call).1, (p.run call).2 ++ ((k (p.run call).1).run call).2) := by
  induction p with
  | done x => simp [Script.bind, Script.run]
  | observe e localEvent p ih => simp [Script.bind, Script.run, ih]
  | ask raw next ih => simp [Script.bind, Script.run, ih]

@[simp] theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.run_monad_bind {X Y : Type v} (call : Frame.{u,0} w → Bool)
    (p : Script w X) (k : X → Script w Y) :
    (p >>= k).run call =
      (((k (p.run call).1).run call).1, (p.run call).2 ++ ((k (p.run call).1).run call).2) :=
  Script.run_bind call p k

@[simp] theorem run_report (call : Frame.{u,0} w → Bool) (event : Event w)
    (localEvent : ∀ raw reply, event ≠ .query raw reply) :
    (report event localEvent).run call = (PUnit.unit, [event]) := rfl

open private ConsistencyStageSpec.request from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage

theorem run_request (call : Frame.{u,0} w → Bool) (q : Option (Frame.{u,0} w)) :
    (requestScript q).run call =
      ConsistencyStageSpec.request call q := by
  cases q <;> rfl

end Script



section Verification

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

open private closureLog capAtLog cachedLog completeLog firstPinLog
  irreducibilityLog pinLog weakenedLog scan ConsistencyStageSpec.request
  from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage

omit [Fintype A] in
@[simp] theorem reportCap_run (S : Frame.{u,0} w) (caps : ∀ x, Finset (S.D x))
    (call : Frame.{u,0} w → Bool) :
    (reportCap S caps).run call = (PUnit.unit, closureLog S caps) := rfl

omit [Fintype A] in
@[simp] theorem reportCapAt_run (S : Frame.{u,0} w) (x : S.Variable)
    (caps : Finset (S.D x)) (call : Frame.{u,0} w → Bool) :
    (reportCapAt S x caps).run call = (PUnit.unit, capAtLog S x caps) := by
  unfold reportCapAt capAtLog
  split <;> simp

@[simp] theorem runCachedPin_run (S : Frame.{u,0} w) (q : Query S.D) (seen : PinCache S)
    (call : Frame.{u,0} w → Bool) :
    (runCachedPin S q seen).run call = cachedLog S q seen call := by
  unfold runCachedPin cachedLog cachedReply
  cases e : seen.find? (fun a => FiniteDecisionSpec.Query.same S a.1 q) with
  | some a => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split <;> rename_i singleton
    · simp [IrreducibilityQueriesSpec.Query.reply, singleton]
    · simp only [Script.run_bind, run_request, Script.run_pure]
      cases raw : FiniteDecisionSpec.queryFrame S q <;>
        simp [IrreducibilityQueriesSpec.Query.reply, singleton, raw, ConsistencyStageSpec.request] <;>
        rfl

private theorem cachedLog_result (S : Frame.{u,0} w) (q : Query S.D) (seen : PinCache S)
    (call : Frame.{u,0} w → Bool) :
    (cachedLog S q seen call).1 =
      cachedReply S (fun q => ((FiniteDecisionSpec.queryFrame S q).map call).getD false) q seen := by
  unfold cachedLog
  split
  · rfl
  · split <;> rfl

private theorem completeClassPins_fold (S : Frame.{u,0} w) {d : Nat} (rec : FailedPin S.D d)
    (call : Frame.{u,0} w → Bool) (xs : List (S.D rec.tested.val))
    (state : Finset (S.D rec.tested.val) × PinCache S) (history : Log w) :
    let step := fun (state : Finset (S.D rec.tested.val) × PinCache S) (a : S.D rec.tested.val) =>
      let (allowed, cache) := state
      (runCachedPin S (rec.repin a) cache).bind fun (b, next) =>
        (report (.pinReply a.val b)).bind fun _ =>
          pure (if b then insert a allowed else allowed, next)
    let result := (xs.foldlM step state).run call
    let core := fun (state : Finset (S.D rec.tested.val) × PinCache S) (a : S.D rec.tested.val) =>
      let (allowed, cache) := state
      let (b, next) := cachedReply S (fun q => ((FiniteDecisionSpec.queryFrame S q).map call).getD false)
        (rec.repin a) cache
      (if b then insert a allowed else allowed, next)
    let observed := fun (state : PinCache S × Log w) (a : S.D rec.tested.val) =>
      let (cache, log) := state
      let ((b, next), more) := cachedLog S (rec.repin a) cache call
      (next, log ++ more ++ [.pinReply a.val b])
    (result.1, history ++ result.2) =
      (xs.foldl core state, (xs.foldl observed (state.2, history)).2) := by
  induction xs generalizing state history with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨allowed, seen⟩ := state
    have hresult := cachedLog_result S (rec.repin a) seen call
    cases cached : cachedLog S (rec.repin a) seen call with
    | mk answer log =>
      obtain ⟨b, next⟩ := answer
      rw [cached] at hresult
      simp only [List.foldlM_cons, List.foldl_cons]
      simp only [Script.run_monad_bind, Script.run_bind, runCachedPin_run, cached, run_report,
        Script.run_pure, List.append_nil, ← hresult]
      rw [← List.append_assoc history (log ++ [Event.pinReply a.val b]),
        ← List.append_assoc history log [Event.pinReply a.val b]]
      exact ih (if b then insert a allowed else allowed, next) (history ++ log ++ [.pinReply a.val b])

@[simp] theorem completeClassPins_run (S : Frame.{u,0} w) {d : Nat} (rec : FailedPin S.D d)
    (seen : PinCache S) (call : Frame.{u,0} w → Bool) :
    (completeClassPins S rec seen).run call =
      (completePin S rec (fun q => ((FiniteDecisionSpec.queryFrame S q).map call).getD false) seen,
        completeLog S rec seen call) := by
  have folded := completeClassPins_fold S rec call (S.values rec.tested.val) (∅, seen) []
  simp only [List.nil_append] at folded
  unfold completeClassPins completePin completeLog
  simp only [Script.run_bind, run_report, Script.run_pure, List.append_nil]
  exact congrArg (fun result : (Finset (S.D rec.tested.val) × PinCache S) × Log w =>
    (result.1.1, Event.classPins (S.vars.idxOf rec.tested.val) (S.values rec.tested.val).length ::
      result.2)) folded

@[simp] theorem scanClassPins_run (S : Frame.{u,0} w) (d componentRoot : Nat) (call : Frame.{u,0} w → Bool)
    (pins : List (IrreducibilityQueriesSpec.Pin S.D d)) (seen : PinCache S) :
    let oracle := fun q => ((FiniteDecisionSpec.queryFrame S q).map call).getD false
    (scanClassPins S d componentRoot pins seen).run call =
      ((firstFailed S d oracle pins seen).map fun (rec, cache) =>
        ⟨rec.tested.val, completePin S rec oracle cache⟩, firstPinLog S d componentRoot call pins seen) := by
  induction pins generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    cases prepared : preparePin S.vars S.tables p with
    | none => simpa only [scanClassPins, firstFailed, firstPinLog, prepared] using ih seen
    | some rec =>
      have answer := cachedLog_result S (rec.repin rec.value) seen call
      cases cacheLog : cachedLog S (rec.repin rec.value) seen call with
      | mk result log =>
        obtain ⟨b, next⟩ := result
        rw [cacheLog] at answer
        cases b <;>
          simp [scanClassPins, firstFailed, firstPinLog, prepared, cacheLog, ← answer,
            Script.run_bind, ih]

theorem scanComponents_run (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    (roots : List S.Variable) :
    (scanComponents S roots).run call =
      (roots.findSome? (fun root =>
        let C := testComponent S root
        let oracle := fun q => ((FiniteDecisionSpec.queryFrame C q).map call).getD false
        (firstFailed C (Fintype.card A) oracle (orderedPins C (Fintype.card A)) []).map
          fun (rec, seen) => capAt S rec.tested.val.val (completePin C rec oracle seen)),
       scan (fun root =>
        let C := testComponent S root
        let d := Fintype.card A
        let pins := orderedPins C d
        let oracle := fun q => ((FiniteDecisionSpec.queryFrame C q).map call).getD false
        let start := firstPinLog C d (S.vars.idxOf root) call pins []
        match firstFailed C d oracle pins [] with
        | none => (false, start)
        | some (rec, seen) =>
          let allowed := completePin C rec oracle seen
          (true, start ++ capAtLog S rec.tested.val.val allowed)) true roots) := by
  induction roots with
  | nil => rfl
  | cons root roots ih =>
    simp only [scanComponents, Script.run_bind, scanClassPins_run, List.findSome?_cons, scan]
    cases firstFailed (testComponent S root) (Fintype.card A)
      (fun q => ((FiniteDecisionSpec.queryFrame (testComponent S root) q).map call).getD false)
      (orderedPins (testComponent S root) (Fintype.card A)) [] with
    | none => simp [ih]
    | some failure =>
      rcases failure with ⟨rec, seen⟩
      simp
      exact congrArg Prod.snd (reportCapAt_run S rec.tested.val.val _ call)

private theorem pinLog_result (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x)
    (call : Frame.{u,0} w → Bool) :
    (pinLog S x a call).1 = ((pinAt S x a).map call).getD false := by
  unfold pinLog
  cases pinAt S x a <;> rfl

@[simp] theorem runWeakenedPin_run (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x)
    (call : Frame.{u,0} w → Bool) :
    (runWeakenedPin S x a).run call =
      let (b, log) := pinLog S x a call
      (b, log ++ [.pinReply a.val b]) := by
  simp only [runWeakenedPin, Script.run_bind, reportCap_run, run_request, run_report,
    Script.run_pure, List.append_nil, pinLog]
  cases pinAt S x a <;> rfl

private theorem runWeakenedPins_fold (J : Frame.{u,0} w) (x : J.Variable)
    (call : Frame.{u,0} w → Bool) (xs : List (J.D x)) (allowed : Finset (J.D x)) :
    let step := fun (acc : Finset (J.D x)) a => (runWeakenedPin J x a).bind fun b =>
      pure (if b then insert a acc else acc)
    (xs.foldlM step allowed).run call =
      (allowed ∪ xs.toFinset.filter (fun a => ((pinAt J x a).map call).getD false),
       xs.flatMap fun a => let (b, log) := pinLog J x a call
                           log ++ [Event.pinReply a.val b]) := by
  induction xs generalizing allowed with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldlM_cons]
    change (Script.bind _ _).run call = _
    have bit := pinLog_result J x a call
    cases h : pinLog J x a call with
    | mk b log =>
      rw [h] at bit
      simp only [Script.run_bind, runWeakenedPin_run, h, Script.run_pure, List.append_nil, ih,
        List.flatMap_cons, Prod.mk.injEq, and_true]
      rw [List.toFinset_cons, Finset.filter_insert]
      change b = ((pinAt J x a).map call).getD false at bit
      rw [← bit]
      cases b <;> simp [Finset.union_insert, Finset.insert_union]

omit [Fintype A] in
private theorem values_toFinset (S : Frame.{u,0} w) (x : S.Variable) :
    (S.values x).toFinset = Finset.univ := by simp [Frame.values]

theorem scanWeakened_run (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    (vars : List S.Variable) :
    let J := allWeakened S
    let allowed := fun x : S.Variable =>
      Finset.univ.filter fun a : S.D x => ((pinAt J x a).map call).getD false
    (scanWeakened S vars).run call =
      (vars.findSome? fun x => if allowed x = Finset.univ then none else some (capAt S x (allowed x)),
       scan (fun x =>
        let group := [Event.weakenedPins (S.vars.idxOf x) (S.values x).length]
        let visits := (S.values x).flatMap fun a =>
          let (b, log) := pinLog J x a call
          log ++ [.pinReply a.val b]
        (decide (allowed x ≠ Finset.univ), group ++ visits ++ capAtLog S x (allowed x))) true vars) := by
  induction vars with
  | nil => rfl
  | cons x xs ih =>
    have folded := runWeakenedPins_fold (allWeakened S) x call (S.values x) ∅
    dsimp only at folded ih ⊢
    erw [values_toFinset S x, Finset.empty_union] at folded
    simp only [scanWeakened, Script.run_bind, run_report, List.findSome?_cons, scan]
    erw [folded]
    dsimp only
    let allowed : Finset (S.D x) := Finset.univ.filter fun a =>
      ((pinAt (allWeakened S) x a).map call).getD false
    split <;> rename_i full
    · change allowed = Finset.univ at full
      have hc : capAtLog S x allowed = [] := by rw [full]; simp [capAtLog]
      have stop : decide (allowed ≠ Finset.univ) = false := decide_eq_false (not_not_intro full)
      erw [ite_eq_left full, stop, hc]
      simp only [List.append_nil, ih, List.singleton_append]
      rfl
    · change allowed ≠ Finset.univ at full
      have stop : decide (allowed ≠ Finset.univ) = true := decide_eq_true full
      erw [ite_eq_right full, stop]
      simp only [Script.run_bind, Script.run_pure, List.append_nil, List.singleton_append]
      erw [reportCapAt_run S x allowed call]
      rfl

private theorem componentResult_eq (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) :
    ((scanComponents S (componentRoots S)).run call).1 = irreducibilityTest S call := by
  rw [scanComponents_run]
  unfold irreducibilityTest
  dsimp only
  apply congrArg (fun f => (componentRoots S).findSome? f)
  funext root
  split <;> rename_i heq <;> rw [heq] <;> rfl

private theorem components_run (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) :
    (scanComponents S (componentRoots S)).run call =
      (irreducibilityTest S call, irreducibilityLog S call) := by
  apply Prod.ext
  · exact componentResult_eq S call
  · rw [scanComponents_run, irreducibilityLog]
    rfl

private theorem weakened_run (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) :
    (scanWeakened S S.vars).run call = (subdirectTest S call, weakenedLog S call) := by
  rw [scanWeakened_run, subdirectTest, weakenedLog]
  rfl

/-- The structured script has the same output and chronological observations
as the reference for every raw-frame callback. -/
theorem stageScript_run (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) :
    (stageScript data S).run call = (referenceOutcome data S call, referenceLog data S call) := by
  cases hb : S.baseCase with
  | some b =>
    simp [stageScript, referenceOutcome, referenceLog, hb]
  | none =>
    cases hp : PairPropagation.Recipe.test S.tables with
    | reject => simp [stageScript, referenceOutcome, referenceLog, hb, hp]
    | restrict allowed =>
      simp [stageScript, referenceOutcome, referenceLog, hb, hp]
    | certify =>
      cases hc : irreducibilityTest S call with
      | some out =>
        simp [stageScript, referenceOutcome, referenceLog, hb, hp, components_run, hc]
      | none =>
        cases hw : subdirectTest S call with
        | some out =>
          simp [stageScript, referenceOutcome, referenceLog, hb, hp, components_run, hc,
            weakened_run, hw]
        | none =>
          cases hn : (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
          | none =>
            simp only [stageScript, referenceOutcome, referenceLog, hb, hp, Script.run_bind,
              run_report, components_run, hc, weakened_run, hw, hn, Script.run_pure,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil,
              List.singleton_append]
          | some pin =>
            obtain ⟨x, C⟩ := pin
            simp only [stageScript, referenceOutcome, referenceLog, hb, hp, Script.run_bind,
              run_report, components_run, hc, weakened_run, hw, hn, reportCapAt_run,
              Script.run_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil,
              List.singleton_append]

end Verification

section OrderedReference

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

private theorem queryReplies_of_local (event : Event w) (tail : Log w)
    (localEvent : ∀ raw reply, event ≠ .query raw reply) :
    queryReplies (event :: tail) = queryReplies tail := by
  cases event with
  | query raw reply => exact (localEvent raw reply rfl).elim
  | _ => rfl

theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.runOrdinal_eq_run {X : Type*}
    (p : Script w X) (call : Frame.{u,0} w → Bool) (replies : Nat → Bool) (start : Nat)
    (agrees : ∀ i b, (queryReplies (p.run call).2)[i]? = some b → replies (start + i) = b) :
    p.runOrdinal replies start = p.run call := by
  induction p generalizing start with
  | done x => rfl
  | observe event localEvent next ih =>
    simp only [Script.run, queryReplies_of_local event _ localEvent] at agrees
    simp [Script.runOrdinal, Script.run, ih start agrees]
  | ask raw next ih =>
    simp only [Script.run, queryReplies] at agrees
    have reply : replies start = call raw := by
      simpa only [Nat.add_zero] using agrees 0 (call raw) rfl
    have nextMatches (i : Nat) (b : Bool)
        (mem : (queryReplies ((next (call raw)).run call).2)[i]? = some b) :
        replies (start + 1 + i) = b := by
      have equal : start + 1 + i = start + (i + 1) := by omega
      rw [equal]
      exact agrees (i + 1) b mem
    simp [Script.runOrdinal, Script.run, reply, ih _ (start + 1) nextMatches]

variable [Fintype A] [LinearOrder A]

/-- A stream extending the chronological oracle replies produces the ordinary
stage result and its full log. Only actual query events constrain the stream. -/
theorem referenceRun_of_replyPrefix (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) (replies : Nat → Bool)
    (agrees : ∀ i b, (queryReplies (referenceLog data S call))[i]? = some b → replies i = b) :
    referenceRun data S replies = (referenceOutcome data S call, referenceLog data S call) := by
  have scriptMatches := stageScript_run data S call
  have matchesPrefix : ∀ i b, (queryReplies ((stageScript data S).run call).2)[i]? = some b →
      replies (0 + i) = b := by
    simpa only [scriptMatches, Nat.zero_add] using agrees
  exact (Script.runOrdinal_eq_run (stageScript data S) call replies 0 matchesPrefix).trans scriptMatches

theorem orderedControlCorrespondence : ConsistencyStageSpec.OrderedControlCorrespondence.{u} :=
  fun data S call replies agrees => referenceRun_of_replyPrefix data S call replies agrees

/-- For the stream of replies supplied by a frame oracle, the chronological
reference recovers both the ordinary stage prefix and its complete log. -/
theorem referenceRun_of_frameOracle (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) :
    referenceRun data S (fun i => ((queryReplies (referenceLog data S call))[i]?).getD false) =
      (referenceOutcome data S call, referenceLog data S call) := by
  apply referenceRun_of_replyPrefix
  intro i b eq
  simp only [eq, Option.getD_some]

end OrderedReference

section Budget

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

open private closureLog capAtLog cachedLog completeLog firstPinLog
  irreducibilityLog pinLog weakenedLog scan ConsistencyStageSpec.request
  from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage

theorem pinFamilySize_le (S : Frame.{u,v} w) (x : S.Variable) :
    (S.values x).length ≤ Fintype.card A := by
  simpa [Frame.values] using Finset.card_le_univ (S.domains x)

omit [LinearOrder A] in
/-- The closure test visits the m-tuples in the capped domain. -/
theorem pinClosureSize_le (U : Finset A) :
    Fintype.card (Fin m → ↥U) ≤ Fintype.card A ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.pow_le_pow_left (Finset.card_le_univ U) _

private theorem length_flatMap_le {X : Type*} {Y : Type*} (xs : List X) (g : X → List Y)
    (k : ℕ) (h : ∀ x ∈ xs, (g x).length ≤ k) :
    (xs.flatMap g).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h x (by simp)) (ih (fun v hv => h v (by simp [hv])))).trans_eq
      (Nat.add_comm _ _)

theorem orderedSeeds_length_le (S : Frame.{u,v} w) (d : ℕ) :
    (orderedSeeds S d).length ≤ Fintype.card S.Variable * (d + 1) ^ Fintype.card A := by
  unfold orderedSeeds
  simpa only [Frame.vars, Finset.length_sort, Finset.card_univ] using
    (length_flatMap_le S.vars _ ((d + 1) ^ Fintype.card A) (fun x _ => by
      rw [List.length_map]
      unfold orderedBy
      rw [Finset.length_sort]
      unfold IrreducibilityQueriesSpec.maximalSeeds IrreducibilityQueriesSpec.candidates
      apply (Finset.card_filter_le _ _).trans
      apply (Finset.card_filter_le _ _).trans
      rw [Finset.card_univ]
      change Fintype.card (S.D x → Fin (d + 1)) ≤ _
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (by simpa using Finset.card_le_univ (S.domains x))))

theorem orderedPins_length_le (S : Frame.{u,v} w) (d : ℕ) :
    (orderedPins S d).length ≤
      (Fintype.card S.Variable * (d + 1) ^ Fintype.card A) *
        (Fintype.card S.Variable * Fintype.card A) := by
  unfold orderedPins
  refine (length_flatMap_le _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (orderedSeeds_length_le S d))
  intro seed _
  simpa only [Frame.vars, Finset.length_sort, Finset.card_univ] using
    (length_flatMap_le S.vars (fun x => (S.values x).map fun a => (seed, (⟨x, a⟩ : Σ y, S.D y)))
      (Fintype.card A) (by
        intro x _
        rw [List.length_map]
        exact pinFamilySize_le S x))

omit [Fintype A] [LinearOrder A] in
private theorem request_length_le (call : Frame.{u,0} w → Bool) (q : Option (Frame.{u,0} w)) :
    (ConsistencyStageSpec.request call q).2.length ≤ 1 := by cases q <;> simp [ConsistencyStageSpec.request]

omit [Fintype A] in
private theorem capAt_length_le (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    (capAtLog S x C).length ≤ 1 := by
  unfold capAtLog
  split <;> simp

private theorem cachedLog_length_le (C : Frame.{u,0} w) (q : IrreducibilityQueriesSpec.Query C.D)
    (cache : PinCache C) (call : Frame.{u,0} w → Bool) :
    (cachedLog C q cache call).2.length ≤ 2 := by
  unfold cachedLog
  split
  · simp
  · split
    · simp
    · simp only [List.length_append, closureLog, List.length_cons, List.length_nil, Nat.zero_add]
      have := request_length_le call (queryFrame C q)
      omega

omit [Fintype A] [LinearOrder A] in
private theorem scan_length_le {X : Type*} (work : X → Bool × Log w) (stop : Bool)
    (xs : List X) (bound : ℕ) (h : ∀ x ∈ xs, (work x).2.length ≤ bound) :
    (scan work stop xs).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp [scan]
  | cons a xs ih =>
    cases e : work a with
    | mk b log =>
      have ha := h a (by simp)
      rw [e] at ha
      rw [scan, e]
      simp only [List.length_cons, Nat.succ_mul]
      split
      · exact ha.trans (Nat.le_add_left _ _)
      · rw [List.length_append]
        exact (Nat.add_le_add ha (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))).trans_eq
          (Nat.add_comm _ _)

private def finishFamilyBound (d : ℕ) := 1 + 3 * d

theorem completeLog_length_le (C : Frame.{u,0} w) {d : ℕ}
    (rec : IrreducibilityQueriesSpec.FailedPin C.D d) (cache : PinCache C)
    (call : Frame.{u,0} w → Bool) :
    (completeLog C rec cache call).length ≤ finishFamilyBound (Fintype.card A) := by
  let step : PinCache C × Log w → C.D rec.tested.val → PinCache C × Log w :=
    fun (cache, log) a =>
      let ((b, next), more) := cachedLog C (rec.repin a) cache call
      (next, log ++ more ++ [Event.pinReply a.val b])
  have fold (xs : List (C.D rec.tested.val)) (pair : PinCache C × Log w) :
      (xs.foldl step pair).2.length ≤ pair.2.length + 3 * xs.length := by
    induction xs generalizing pair with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons]
      obtain ⟨cache, log⟩ := pair
      have hnext := ih (step (cache, log) a)
      have hcache := cachedLog_length_le C (rec.repin a) cache call
      simp only [step, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hnext ⊢
      exact hnext.trans (by omega)
  change (Event.classPins _ _ :: ((C.values rec.tested.val).foldl step (cache, [])).2).length ≤ _
  rw [List.length_cons]
  have hf := fold (C.values rec.tested.val) (cache, [])
  have hc := pinFamilySize_le C rec.tested.val
  simp only [finishFamilyBound, List.length_nil, Nat.zero_add] at hf ⊢
  omega

theorem firstPinLog_length_le (C : Frame.{u,0} w) (d componentRoot : ℕ) (call : Frame.{u,0} w → Bool)
    (pins : List (IrreducibilityQueriesSpec.Pin C.D d)) (cache : PinCache C) :
    (firstPinLog C d componentRoot call pins cache).length ≤ 3 * pins.length + finishFamilyBound (Fintype.card A) := by
  induction pins generalizing cache with
  | nil => simp [firstPinLog]
  | cons p ps ih =>
    rw [firstPinLog]
    cases e : IrreducibilityQueriesSpec.preparePin C.vars C.tables p with
    | none =>
      simp only [List.length_cons]
      exact (ih cache).trans (by omega)
    | some rec =>
      have hc := cachedLog_length_le C (rec.repin rec.value) cache call
      cases cached : cachedLog C (rec.repin rec.value) cache call with
      | mk result log =>
        obtain ⟨reply, next⟩ := result
        rw [cached] at hc
        simp only [List.length_cons] at hc ⊢
        cases reply
        · have hb := completeLog_length_le C rec next call
          simp [cached, List.length_append]
          omega
        · have hb := ih next
          simp [cached, List.length_append]
          omega

theorem irreducibilityLog_length_le (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) :
    let n := Fintype.card S.Variable
    let d := Fintype.card A
    (irreducibilityLog S call).length ≤ n *
      (3 * ((n * (d + 1) ^ d) * (n * d)) + finishFamilyBound d + 1) := by
  dsimp
  unfold irreducibilityLog
  refine (scan_length_le _ _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (by
      unfold componentRoots
      exact (List.length_filter_le _ _).trans (by simp [Frame.vars])))
  intro root _
  let C := testComponent S root
  let d := Fintype.card A
  have hn : Fintype.card C.Variable ≤ Fintype.card S.Variable := Fintype.card_subtype_le _
  have hp := orderedPins_length_le C d
  have hp' : (orderedPins C d).length ≤
      (Fintype.card S.Variable * (d + 1) ^ d) * (Fintype.card S.Variable * d) := by
    exact hp.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul_right _ hn))
  have hl := firstPinLog_length_le C d (S.vars.idxOf root) call (orderedPins C d) []
  change (match firstFailed C d (fun q => ((queryFrame C q).map call).getD false) (orderedPins C d) [] with
    | none => (false, firstPinLog C d (S.vars.idxOf root) call (orderedPins C d) [])
    | some (rec, seen) => (true, firstPinLog C d (S.vars.idxOf root) call (orderedPins C d) [] ++
        capAtLog S rec.tested.val.val
          (completePin C rec (fun q => ((queryFrame C q).map call).getD false) seen))).2.length ≤ _
  dsimp only [d] at hl hp' ⊢
  split
  · exact hl.trans (by omega)
  · rename_i rec seen hfail
    simp only [List.length_append]
    have hc := capAt_length_le S rec.tested.val.val
      (completePin C rec (fun q => ((queryFrame C q).map call).getD false) seen)
    omega

theorem weakenedLog_length_le (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) :
    (weakenedLog S call).length ≤ Fintype.card S.Variable * (2 + 3 * Fintype.card A) := by
  unfold weakenedLog
  rw [show Fintype.card S.Variable = S.vars.length by simp [Frame.vars]]
  apply scan_length_le
  intro x _
  let visit : S.D x → Log w := fun a =>
    let (b, log) := pinLog (allWeakened S) x a call
    log ++ [Event.pinReply a.val b]
  have hvisit (a : S.D x) : (visit a).length ≤ 3 := by
    unfold visit pinLog
    generalize eq : ConsistencyStageSpec.request call (pinAt (allWeakened S) x a) = result
    obtain ⟨b, log⟩ := result
    have hlog := request_length_le call (pinAt (allWeakened S) x a)
    rw [eq] at hlog
    simp only [closureLog, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at *
    omega
  let allowed : Finset (S.D x) :=
    Finset.univ.filter fun a => ((pinAt (allWeakened S) x a).map call).getD false
  change ([Event.weakenedPins _ _] ++ (S.values x).flatMap visit ++ capAtLog S x allowed).length ≤ _
  have hflat := length_flatMap_le (S.values x) visit 3 (fun a _ => hvisit a)
  have hc := capAt_length_le S x allowed
  have hd := pinFamilySize_le S x
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  omega

/-- A bound independent of every recursive reply. It counts a transition
for the terminal result as well as each local or query checkpoint. -/
theorem referenceLog_steps_le (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) :
    let n := Fintype.card S.Variable
    let d := Fintype.card A
    (referenceLog data S call).length + 1 ≤
      3 + n * (3 * ((n * (d + 1) ^ d) * (n * d)) + finishFamilyBound d + 1) +
        n * (2 + 3 * d) := by
  have classes := irreducibilityLog_length_le S call
  have weakened := weakenedLog_length_le S call
  dsimp only at classes ⊢
  unfold referenceLog
  simp only [List.singleton_append, List.length_cons]
  split
  · simp
    omega
  · split
    · simp
      omega
    · simp [closureLog]
      omega
    · split
      · simp only [List.length_append, List.length_nil]
        omega
      · split
        · simp only [List.length_append, List.length_nil]
          omega
        · split
          · rename_i x caps _
            have hcap := capAt_length_le S x caps
            simp only [List.length_append]
            omega
          · simp only [List.length_append, List.length_nil]
            omega

/-- The count is polynomial in the word entering the pass. -/
noncomputable def transitionBound (d : Nat) : Polynomial Nat :=
  let n : Polynomial Nat := Polynomial.X
  3 + n * (3 * ((n * Polynomial.C ((d + 1) ^ d)) * (n * Polynomial.C d)) +
    Polynomial.C (finishFamilyBound d) + 1) + n * Polynomial.C (2 + 3 * d)

omit [Fintype A] [LinearOrder A] in
private theorem vars_length_eq (S : Frame.{u,0} w) :
    S.vars.length = Fintype.card S.Variable := by simp [Frame.vars]

theorem frameWord_vars_le (S : Frame.{u,0} w) (number : A ≃ Fin (Fintype.card A)) :
    Fintype.card S.Variable ≤ (FrameEncodingSpec.frameWord number S).length := by
  simp only [FrameEncodingSpec.frameWord, FrameEncodingSpec.writeRecord, FrameEncodingSpec.writeList,
    FrameEncodingSpec.recordOf, List.length_append, List.length_map, unary, List.length_replicate,
    List.length_cons, List.length_nil, vars_length_eq]
  omega

theorem referenceLog_polynomial (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) (number : A ≃ Fin (Fintype.card A)) :
    (referenceLog data S call).length + 1 ≤
      (transitionBound (Fintype.card A)).eval (FrameEncodingSpec.frameWord number S).length := by
  refine (referenceLog_steps_le data S call).trans ?_
  dsimp [transitionBound]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  gcongr <;> exact frameWord_vars_le S number

end Budget

section OrdinalBudget

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

/-- Count the longest branch of local checkpoints and queries. -/
def _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.height {X : Type*} : Script w X → Nat
  | .done _ => 0
  | .observe _ _ next => next.height + 1
  | .ask _ next => max (next false).height (next true).height + 1

@[simp] theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.height_pure {X : Type*} (x : X) :
    (pure x : Script w X).height = 0 := rfl

private theorem ordinal_length_le_height {X : Type*} (p : Script w X)
    (reply : Nat → Bool) (first : Nat) :
    (p.runOrdinal reply first).2.length ≤ p.height := by
  induction p generalizing first with
  | done => simp [Script.runOrdinal, Script.height]
  | observe event localEvent next ih =>
    simpa only [Script.runOrdinal, List.length_cons, Script.height] using
      Nat.succ_le_succ (ih first)
  | ask raw next ih =>
    cases h : reply first
    · simpa only [Script.runOrdinal, h, List.length_cons, Script.height] using
        Nat.succ_le_succ ((ih false (first + 1)).trans (Nat.le_max_left _ _))
    · simpa only [Script.runOrdinal, h, List.length_cons, Script.height] using
        Nat.succ_le_succ ((ih true (first + 1)).trans (Nat.le_max_right _ _))

private theorem bind_height_le {X Y : Type*} (p : Script w X) (k : X → Script w Y)
    (rest : Nat) (hk : ∀ x, (k x).height ≤ rest) :
    (p.bind k).height ≤ p.height + rest := by
  induction p with
  | done x => simpa [Script.bind, Script.height] using hk x
  | observe event localEvent next ih =>
    simp only [Script.bind, Script.height]
    omega
  | ask raw next ih =>
    simp only [Script.bind, Script.height]
    have hf := ih false
    have ht := ih true
    omega

private theorem bind_height_bound {X Y : Type*} {p : Script w X} {k : X → Script w Y}
    {before rest : Nat} (hp : p.height ≤ before) (hk : ∀ x, (k x).height ≤ rest) :
    (p.bind k).height ≤ before + rest :=
  (bind_height_le p k rest hk).trans (Nat.add_le_add_right hp _)

private theorem bind_pure_height_bound {X Y : Type*} {p : Script w X} {f : X → Y}
    {n : Nat} (hp : p.height ≤ n) :
    (p.bind fun x => pure (f x)).height ≤ n := by
  simpa using bind_height_bound (k := fun x => pure (f x)) hp (rest := 0)
    (fun _ => Nat.zero_le 0)

private theorem foldlM_height_le {X Y : Type*} (f : X → Y → Script w X)
    (ys : List Y) (acc : X) (each : Nat) (h : ∀ a y, (f a y).height ≤ each) :
    (ys.foldlM f acc).height ≤ each * ys.length := by
  induction ys generalizing acc with
  | nil => simp
  | cons y ys ih =>
    change ((f acc y).bind fun a => ys.foldlM f a).height ≤ each * (y :: ys).length
    simpa only [List.length_cons, Nat.mul_succ, Nat.add_comm] using bind_height_bound (h acc y) ih

private theorem height_report (e : Event w) (localEvent : ∀ raw reply, e ≠ .query raw reply) :
    (report e localEvent).height = 1 := rfl

private theorem height_request (q : Option (Frame.{u,0} w)) :
    (requestScript q).height ≤ 1 := by
  cases q
  · exact Nat.zero_le _
  · exact le_rfl

variable [Fintype A] [LinearOrder A]

omit [Fintype A] in
private theorem height_capAt (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    (reportCapAt S x C).height ≤ 1 := by
  unfold reportCapAt
  split
  · exact le_rfl
  · simp

private theorem height_cachedPin (S : Frame.{u,0} w) (q : Query S.D) (seen : PinCache S) :
    (runCachedPin S q seen).height ≤ 2 := by
  unfold runCachedPin
  split
  · simp
  · split
    · simp
    · apply bind_height_bound (before := 1) (rest := 1) le_rfl
      intro _
      exact (bind_height_bound (height_request _) (fun _ => Nat.zero_le 0)).trans (by simp)

private theorem height_completeClassPins (S : Frame.{u,0} w) {d : Nat}
    (rec : FailedPin S.D d) (seen : PinCache S) :
    (completeClassPins S rec seen).height ≤ 1 + 3 * Fintype.card A := by
  let f : Finset (S.D rec.tested.val) × PinCache S → S.D rec.tested.val →
      Script w (Finset (S.D rec.tested.val) × PinCache S) := fun (allowed, cache) a =>
    (runCachedPin S (rec.repin a) cache).bind fun (bit, next) =>
      (report (.pinReply a.val bit)).bind fun _ =>
        pure (if bit then insert a allowed else allowed, next)
  have hf acc a : (f acc a).height ≤ 3 := by
    obtain ⟨allowed, cache⟩ := acc
    apply bind_height_bound (before := 2) (rest := 1) (height_cachedPin _ _ _)
    rintro ⟨bit, next⟩
    exact bind_height_bound (before := 1) (rest := 0) le_rfl (fun _ => Nat.zero_le 0)
  have hfold := foldlM_height_le f (S.values rec.tested.val) (∅, seen) 3 hf
  have values := pinFamilySize_le S rec.tested.val
  have hmain : (completeClassPins S rec seen).height ≤ 1 + 3 * (S.values rec.tested.val).length := by
    unfold completeClassPins
    apply bind_height_bound (before := 1) (rest := 3 * (S.values rec.tested.val).length) le_rfl
    intro _
    exact (bind_height_bound hfold (fun _ => Nat.zero_le 0)).trans (by simp)
  exact hmain.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ values) 1)

private theorem height_scanClassPins (S : Frame.{u,0} w) (d root : Nat)
    (pins : List (IrreducibilityQueriesSpec.Pin S.D d)) (seen : PinCache S) :
    (scanClassPins S d root pins seen).height ≤ 3 * pins.length + (1 + 3 * Fintype.card A) := by
  induction pins generalizing seen with
  | nil => simp [scanClassPins]
  | cons p ps ih =>
    unfold scanClassPins
    split
    · simpa only [List.length_cons] using (ih seen).trans (by omega)
    · rename_i rec eq
      refine (bind_height_bound (height_cachedPin S (rec.repin rec.value) seen)
          (rest := 1 + (3 * ps.length + (1 + 3 * Fintype.card A))) ?_).trans
        (by simp only [List.length_cons]; omega)
      rintro ⟨bit, next⟩
      apply bind_height_bound (before := 1) le_rfl
      intro _
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply bind_pure_height_bound
        exact (height_completeClassPins S rec next).trans (Nat.le_add_left _ _)
      · simpa only [↓reduceIte] using ih next

private def componentEventBound (n d : Nat) : Nat :=
  3 * ((n * (d + 1) ^ d) * (n * d)) + (1 + 3 * d) + 1

private theorem height_scanComponents (S : Frame.{u,0} w) (roots : List S.Variable) :
    (scanComponents S roots).height ≤ roots.length *
      componentEventBound (Fintype.card S.Variable) (Fintype.card A) := by
  let n := Fintype.card S.Variable
  let d := Fintype.card A
  let bound := componentEventBound n d
  change (scanComponents S roots).height ≤ roots.length * bound
  have hpositive : 1 ≤ bound := by dsimp [bound, componentEventBound]; omega
  induction roots with
  | nil => simp [scanComponents]
  | cons root roots ih =>
    let C := testComponent S root
    have hn : Fintype.card C.Variable ≤ n := Fintype.card_subtype_le _
    have hp := (orderedPins_length_le C d).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hn) (Nat.mul_le_mul_right _ hn))
    have hc := height_scanClassPins C d (S.vars.idxOf root) (orderedPins C d) []
    have hc' : (scanClassPins C d (S.vars.idxOf root) (orderedPins C d) []).height ≤ componentEventBound n d - 1 := by
      unfold componentEventBound
      change (orderedPins C d).length ≤ ((n * (d + 1) ^ d) * (n * d)) at hp
      change (scanClassPins C d (S.vars.idxOf root) (orderedPins C d) []).height ≤
        3 * (orderedPins C d).length + (1 + 3 * d) at hc
      omega
    unfold scanComponents
    change ((scanClassPins C d (S.vars.idxOf root) (orderedPins C d) []).bind _).height ≤ _
    refine (bind_height_bound hc' (rest := roots.length * bound + 1) ?_).trans ?_
    · intro result
      cases result with
      | none => exact ih.trans (Nat.le_add_right _ _)
      | some r =>
        obtain ⟨x, allowed⟩ := r
        apply bind_pure_height_bound
        exact (height_capAt S x.val allowed).trans (Nat.le_add_left _ _)
    · simp only [List.length_cons, Nat.succ_mul]
      change bound - 1 + (roots.length * bound + 1) ≤ roots.length * bound + bound
      omega

private theorem height_weakenedPin (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x) :
    (runWeakenedPin S x a).height ≤ 3 := by
  unfold runWeakenedPin
  apply bind_height_bound (before := 1) (rest := 2) le_rfl
  intro _
  apply bind_height_bound (before := 1) (rest := 1) (height_request _)
  intro _
  exact bind_pure_height_bound le_rfl

private theorem height_scanWeakened (S : Frame.{u,0} w) (xs : List S.Variable) :
    (scanWeakened S xs).height ≤ xs.length * (2 + 3 * Fintype.card A) := by
  let k := 2 + 3 * Fintype.card A
  change (scanWeakened S xs).height ≤ xs.length * k
  induction xs with
  | nil => simp [scanWeakened]
  | cons x xs ih =>
    let J := allWeakened S
    let f : Finset (S.D x) → S.D x → Script w (Finset (S.D x)) :=
      fun acc a => (runWeakenedPin J x a).bind fun b => pure (if b then insert a acc else acc)
    have fBound (acc : Finset (S.D x)) (a : S.D x) : (f acc a).height ≤ 3 :=
      bind_pure_height_bound (height_weakenedPin J x a)
    have hfold : (List.foldlM f ∅ (S.values x)).height ≤ 3 * Fintype.card A :=
      (foldlM_height_le f (S.values x) ∅ 3 fBound).trans
        (Nat.mul_le_mul_left _ (pinFamilySize_le S x))
    unfold scanWeakened
    refine (bind_height_bound (before := 1) (rest := 3 * Fintype.card A + (xs.length * k + 1))
      le_rfl ?_).trans ?_
    · intro _
      refine bind_height_bound (p := List.foldlM f ∅ (S.values x)) hfold ?_
      intro allowed
      split
      · exact ih.trans (Nat.le_add_right _ _)
      · apply bind_pure_height_bound
        exact (height_capAt S x allowed).trans (Nat.le_add_left _ _)
    · simp only [List.length_cons, Nat.succ_mul]
      have hk : k = 2 + 3 * Fintype.card A := rfl
      omega

private theorem height_stage (data : FixedData w) (S : Frame.{u,0} w) :
    let n := Fintype.card S.Variable
    let d := Fintype.card A
    (stageScript data S).height + 1 ≤ 3 + n * componentEventBound n d + n * (2 + 3 * d) := by
  let n := Fintype.card S.Variable
  let d := Fintype.card A
  have roots : (componentRoots S).length ≤ n := by
    unfold componentRoots
    exact (List.length_filter_le _ _).trans (by simp [Frame.vars, n])
  have hc := (height_scanComponents S (componentRoots S)).trans
    (Nat.mul_le_mul_right _ roots)
  have hw := height_scanWeakened S S.vars
  rw [vars_length_eq] at hw
  change (scanComponents S (componentRoots S)).height ≤ n * componentEventBound n d at hc
  change (scanWeakened S S.vars).height ≤ n * (2 + 3 * d) at hw
  have h : (stageScript data S).height ≤
      1 + (n * componentEventBound n d + (n * (2 + 3 * d) + 1)) := by
    unfold stageScript
    apply bind_height_bound (before := 1) le_rfl
    intro _
    cases hb : S.baseCase with
    | some b => simp
    | none =>
      cases hp : PairPropagation.Recipe.test S.tables with
      | reject => simp
      | restrict allowed =>
        apply bind_pure_height_bound (n := n * componentEventBound n d + (n * (2 + 3 * d) + 1))
        exact Nat.le_add_left _ _ |>.trans (Nat.le_add_left _ _)
      | certify =>
        apply bind_height_bound hc
        intro ans
        cases ans with
        | some out => simp
        | none =>
          apply bind_height_bound hw
          intro ans
          cases ans with
          | some out => simp
          | none =>
            cases hpin : (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
            | none => simp
            | some pin =>
              obtain ⟨x, caps⟩ := pin
              exact bind_pure_height_bound (height_capAt S x caps)
  change (stageScript data S).height + 1 ≤
    3 + n * componentEventBound n d + n * (2 + 3 * d)
  omega

noncomputable def ordinalTransitionBound (d : Nat) : Polynomial Nat :=
  let n : Polynomial Nat := Polynomial.X
  3 + n * (3 * ((n * Polynomial.C ((d + 1) ^ d)) * (n * Polynomial.C d)) +
    Polynomial.C (1 + 3 * d) + 1) + n * Polynomial.C (2 + 3 * d)

theorem referenceRun_polynomial (data : FixedData w) (S : Frame.{u,0} w)
    (reply : Nat → Bool) (number : A ≃ Fin (Fintype.card A)) :
    (referenceRun data S reply).2.length + 1 ≤
      (ordinalTransitionBound (Fintype.card A)).eval (FrameEncodingSpec.frameWord number S).length := by
  have h := ordinal_length_le_height (stageScript data S) reply 0
  refine (Nat.add_le_add_right h 1).trans ((height_stage data S).trans ?_)
  dsimp [ordinalTransitionBound, componentEventBound]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  gcongr <;> exact frameWord_vars_le S number

end OrdinalBudget

section Words

open TimeModelSpec (pairWords unpairWords readUnary)
open OracleDriverSpec (replyArgument)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- The first word of a pass carries only the canonical frame. The other
tags distinguish a continued local observation from a returned query bit. -/
def startWord (entry : Word) : Word := false :: false :: entry

def saveCursor (entry : Word) (cursor : Nat) (reverseReplies : Word) : Word :=
  pairWords entry (unary cursor ++ reverseReplies)

def observeWord (entry : Word) (cursor : Nat) (reverseReplies : Word) : Word :=
  false :: true :: false :: saveCursor entry cursor reverseReplies

def suspendWord (entry : Word) (cursor : Nat) (reverseReplies : Word) : Word :=
  true :: true :: saveCursor entry cursor reverseReplies

def resumeWord (reply : Bool × Word) : Word := replyArgument reply

def readCursor (body : Word) : Option (Word × Nat × Word) := do
  let (entry, bits) ← unpairWords body
  let (cursor, replies) ← readUnary bits
  pure (entry, cursor, replies)

def readState : Word → Option (Word × Nat × Word)
  | false :: false :: entry => some (entry, 0, [])
  | false :: true :: false :: body => readCursor body
  | b :: true :: true :: body =>
      (readCursor body).map fun (entry, cursor, history) => (entry, cursor, b :: history)
  | _ => none

@[simp] theorem readCursor_saveCursor (entry : Word) (cursor : Nat) (history : Word) :
    readCursor (saveCursor entry cursor history) = some (entry, cursor, history) := by
  rw [readCursor, saveCursor, TopicsUA.CSP.unpairWords_pair]
  change (readUnary (unary cursor ++ history)).bind _ = _
  rw [readUnary_encode]
  rfl

@[simp] theorem readState_startWord (entry : Word) :
    readState (startWord entry) = some (entry, 0, []) := rfl

@[simp] theorem readState_observeWord (entry : Word) (cursor : Nat) (history : Word) :
    readState (observeWord entry cursor history) = some (entry, cursor, history) := by
  rw [observeWord, readState, readCursor_saveCursor]

@[simp] theorem readState_resumeWord (entry : Word) (cursor : Nat) (history : Word) (b : Bool) :
    readState (resumeWord (b, suspendWord entry cursor history)) =
      some (entry, cursor, b :: history) := by
  cases b <;> simp [resumeWord, replyArgument, suspendWord, readState]

noncomputable def resumeRoutine : OracleDriver.WordRoutine replyArgument id resumeWord where
  code := {
    tm := Turing.idComputer Bool
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun pair => (Turing.idComputableInPolyTime replyArgument).outputsFun pair
  }
  finiteAlphabet _ := inferInstanceAs (Fintype Bool)

private abbrev startMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Unit
  initialState := ()
  m
    | false => .push () (fun _ => false) (.push () (fun _ => false) (.goto (fun _ => true)))
    | true => .halt

noncomputable def startRoutine : OracleDriver.WordRoutine id id startWord where
  code := {
    tm := startMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2
    outputsFun := fun input => {
      steps := 2
      evals_in_steps := by rfl
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem saveCursor_length (entry history : Word) (cursor : Nat) :
    (saveCursor entry cursor history).length = 2 * entry.length + 2 + cursor + history.length := by
  simp [saveCursor, TopicsUA.CSP.pairWords_length, unary]
  omega

end Words

section StateDecoding

open TimeModelSpec (Word unary readUnary unpairWords splitPrefix separatePair optionalPair)
open Turing (FinTM2)
open Turing.TM2.Stmt

/-- Encode the parsed entry plus its unary event cursor and reverse reply history. -/
def parsedStateWord : Option (Word × Nat × Word) → Word
  | none => []
  | some (entry, cursor, replies) => true :: separatePair (entry, unary cursor ++ replies)

namespace StateParser

private inductive Stack where
  | input | count | buffer | output
  deriving DecidableEq

private inductive Phase where
  | dispatch | start | count | split | cursor | replies | reverse
  | discardInput | discardCount | discardBuffer
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .count, .buffer, .output}, by intro k; cases k <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.dispatch, .start, .count, .split, .cursor, .replies, .reverse,
    .discardInput, .discardCount, .discardBuffer}, by intro p; cases p <;> simp⟩

private abbrev Register := Option Bool × Option Bool
private abbrev Stmt := Turing.TM2.Stmt (fun _ : Stack => Bool) Phase Register

private def jump (p : Phase) : Stmt := goto fun _ => p
private def finish : Stmt := load (fun _ => (none, none)) halt
private def bit (r : Register) : Bool := r.1.getD false
private def popBit (k : Stack) (present empty : Stmt) : Stmt :=
  pop k (fun s b => (b, s.2)) (branch (fun s => s.1.isSome) present empty)
private def saveReply : Stmt → Stmt := load fun s => (s.1, s.1)
private def clearReply : Stmt → Stmt := load fun s => (s.1, none)
private def discard := jump .discardInput

private def program : Phase → Stmt
  | .dispatch =>
    popBit .input
      (saveReply (popBit .input
        (branch bit
          (popBit .input
            (branch bit (jump .count)
              (branch (fun r => r.2.getD false) discard (clearReply (jump .count))))
            discard)
          (branch (fun r => r.2.getD false) discard (clearReply (jump .start))))
        discard))
      discard
  | .start =>
    popBit .input
      (push .buffer (fun _ => true) (push .buffer bit (jump .start)))
      (push .buffer (fun _ => false) (push .buffer (fun _ => false) (jump .reverse)))
  | .count =>
    popBit .input
      (branch bit (push .count (fun _ => true) (jump .count)) (jump .split))
      discard
  | .split =>
    popBit .count
      (popBit .input (push .buffer (fun _ => true) (push .buffer bit (jump .split))) discard)
      (push .buffer (fun _ => false) (jump .cursor))
  | .cursor =>
    popBit .input
      (branch bit
        (push .buffer (fun _ => true) (jump .cursor))
        (push .buffer (fun _ => false)
          (branch (fun r => r.2.isSome)
            (push .buffer (fun r => r.2.getD false) (jump .replies)) (jump .replies))))
      discard
  | .replies =>
    popBit .input (push .buffer bit (jump .replies)) (jump .reverse)
  | .reverse =>
    popBit .buffer (push .output bit (jump .reverse)) (push .output (fun _ => true) finish)
  | .discardInput => popBit .input discard (jump .discardCount)
  | .discardCount => popBit .count (jump .discardCount) (jump .discardBuffer)
  | .discardBuffer => popBit .buffer (jump .discardBuffer) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Phase
  main := .dispatch
  σ := Register
  initialState := (none, none)
  m := program

private abbrev Cfg := Turing.TM2.Cfg (fun _ : Stack => Bool) Phase Register

private def stackWords (input count buffer output : Word) : Stack → Word
  | .input => input
  | .count => count
  | .buffer => buffer
  | .output => output

private def cfg (p : Option Phase) (v : Register) (input count buffer output : Word) : Cfg :=
  ⟨p, v, stackWords input count buffer output⟩

private abbrev atPhase (p : Phase) := cfg (some p)
private abbrev halted (output : Word) := cfg none (none, none) [] [] [] output

@[simp] private theorem stackWords_input (i c b o : Word) : stackWords i c b o .input = i := rfl
@[simp] private theorem stackWords_count (i c b o : Word) : stackWords i c b o .count = c := rfl
@[simp] private theorem stackWords_buffer (i c b o : Word) : stackWords i c b o .buffer = b := rfl
@[simp] private theorem stackWords_output (i c b o : Word) : stackWords i c b o .output = o := rfl

@[simp] private theorem update_input (i c b o x : Word) :
    Function.update (stackWords i c b o) Stack.input x = stackWords x c b o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_count (i c b o x : Word) :
    Function.update (stackWords i c b o) Stack.count x = stackWords i x b o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_buffer (i c b o x : Word) :
    Function.update (stackWords i c b o) Stack.buffer x = stackWords i c x o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_output (i c b o x : Word) :
    Function.update (stackWords i c b o) Stack.output x = stackWords i c b x := by
  funext k; cases k <;> rfl

private abbrev step := Turing.TM2.step program

private def Runs (a b : Cfg) (n : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime step a b n)

private theorem Runs.one {a b : Cfg} (h : step a = some b) : Runs a b 1 := by
  exact ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem Runs.append {a b c : Cfg} {m n : Nat} (h : Runs a b m)
    (h' : Runs b c n) : Runs a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans step _ _ _ _ _ h h'⟩

private theorem Runs.weaken {a b : Cfg} {m n : Nat} (r : Runs a b m)
    (budget : m ≤ n) : Runs a b n := by
  obtain ⟨h⟩ := r
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans budget⟩⟩

private theorem Runs.next {a b c : Cfg} {m n : Nat} (s : step a = some b)
    (r : Runs b c m) (budget : 1 + m ≤ n) : Runs a c n :=
  ((Runs.one s).append r).weaken budget

local macro "parse_step" : tactic =>
  `(tactic| simp [step, cfg, program, popBit, jump, finish, bit, discard, saveReply, clearReply,
    List.replicate_succ])

private theorem discardBuffer_runs (v : Register) (b : Word) :
    Runs (atPhase .discardBuffer v [] [] b []) (halted []) (b.length + 1) := by
  induction b generalizing v with
  | nil => exact Runs.one (by parse_step)
  | cons x b ih =>
    refine Runs.next (b := atPhase .discardBuffer (some x, v.2) [] [] b [])
      (by parse_step) (ih _) ?_
    simp [Nat.add_left_comm]

private theorem discardCount_runs (v : Register) (c b : Word) :
    Runs (atPhase .discardCount v [] c b []) (halted []) (c.length + b.length + 2) := by
  induction c generalizing v with
  | nil =>
    refine Runs.next (b := atPhase .discardBuffer (none, v.2) [] [] b [])
      (by parse_step) (discardBuffer_runs _ b) ?_
    simp [Nat.add_left_comm]
  | cons x c ih =>
    refine Runs.next (b := atPhase .discardCount (some x, v.2) [] c b [])
      (by parse_step) (ih _) ?_
    simp [Nat.add_left_comm, Nat.add_assoc]

private theorem discardInput_runs (v : Register) (i c b : Word) :
    Runs (atPhase .discardInput v i c b []) (halted []) (i.length + c.length + b.length + 3) := by
  induction i generalizing v with
  | nil =>
    refine Runs.next (b := atPhase .discardCount (none, v.2) [] c b [])
      (by parse_step) (discardCount_runs _ c b) ?_
    simp [Nat.add_left_comm]
  | cons x i ih =>
    refine Runs.next (b := atPhase .discardInput (some x, v.2) i c b [])
      (by parse_step) (ih _) ?_
    simp [Nat.add_left_comm, Nat.add_assoc]

private theorem reverse_runs (v : Register) (b o : Word) :
    Runs (atPhase .reverse v [] [] b o) (halted (true :: (b.reverse ++ o))) (b.length + 1) := by
  induction b generalizing v o with
  | nil => exact Runs.one (by parse_step)
  | cons x b ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Runs.next (b := atPhase .reverse (some x, v.2) [] [] b (x :: o))
      (by parse_step) (ih _ _) ?_
    simp [Nat.add_left_comm]

private theorem replies_runs (v : Register) (i b : Word) :
    Runs (atPhase .replies v i [] b []) (halted (true :: (b.reverse ++ i)))
      (2 * i.length + b.length + 2) := by
  induction i generalizing v b with
  | nil =>
    simp only [List.append_nil]
    refine Runs.next (b := atPhase .reverse (none, v.2) [] [] b [])
      (by parse_step) (by simpa using reverse_runs (none, v.2) b []) (by simp; omega)
  | cons x i ih =>
    have rest := ih (some x, v.2) (x :: b)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at rest
    exact Runs.next (b := atPhase .replies (some x, v.2) i [] (x :: b) [])
      (by parse_step) rest (by simp only [List.length_cons]; omega)

private def startResult (b i : Word) : Word :=
  true :: (b.reverse ++ separatePair (i, [false]))

private theorem start_runs (v : Register) (i b : Word) :
    Runs (atPhase .start v i [] b []) (halted (startResult b i))
      (3 * i.length + b.length + 4) := by
  induction i generalizing v b with
  | nil =>
    have rest := reverse_runs (none, v.2) (false :: false :: b) []
    simp [startResult, separatePair, List.reverse_cons, List.append_assoc] at rest ⊢
    exact Runs.next (b := atPhase .reverse (none, v.2) [] [] (false :: false :: b) [])
      (by parse_step) rest (by omega)
  | cons x i ih =>
    have rest := ih (some x, v.2) (x :: true :: b)
    have eq : startResult (x :: true :: b) i = startResult b (x :: i) := by
      simp [startResult, separatePair, List.reverse_cons, List.append_assoc]
    rw [eq] at rest
    exact Runs.next (b := atPhase .start (some x, v.2) i [] (x :: true :: b) [])
      (by parse_step) rest (by simp only [List.length_cons]; omega)

private def prependReply (r : Option Bool) (bits : Word) : Word :=
  match r with
  | none => bits
  | some bit => bit :: bits

private def cursorResult (r : Option Bool) (b i : Word) : Word :=
  match readUnary i with
  | none => []
  | some (n, bits) => true :: (b.reverse ++ unary n ++ prependReply r bits)

private theorem cursor_runs (v : Register) (i b : Word) :
    Runs (atPhase .cursor v i [] b []) (halted (cursorResult v.2 b i))
      (2 * i.length + b.length + 5) := by
  induction i generalizing v b with
  | nil =>
    refine Runs.next (b := atPhase .discardInput (none, v.2) [] [] b [])
      (by parse_step) (discardInput_runs _ [] [] b) (by simp; omega)
  | cons x i ih =>
    cases x with
    | false =>
      rcases v with ⟨v, reply⟩
      cases reply with
      | none =>
        have rest := replies_runs (some false, none) i (false :: b)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at rest
        have rest' : Runs (atPhase .replies (some false, none) i [] (false :: b) [])
            (halted (cursorResult none b (false :: i))) (2 * i.length + (b.length + 1) + 2) := by
          simpa [cursorResult, readUnary, unary, prependReply] using rest
        exact Runs.next (by parse_step) rest' (by simp only [List.length_cons]; omega)
      | some reply =>
        have rest := replies_runs (some false, some reply) i (reply :: false :: b)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at rest
        have rest' : Runs (atPhase .replies (some false, some reply) i [] (reply :: false :: b) [])
            (halted (cursorResult (some reply) b (false :: i)))
            (2 * i.length + (b.length + 1 + 1) + 2) := by
          simpa [cursorResult, readUnary, unary, prependReply] using rest
        exact Runs.next (by parse_step) rest' (by simp only [List.length_cons]; omega)
    | true =>
      have rest := ih (some true, v.2) (true :: b)
      have heq : cursorResult v.2 (true :: b) i = cursorResult v.2 b (true :: i) := by
        cases h : readUnary i with
        | none => simp [cursorResult, readUnary, h]
        | some p =>
          obtain ⟨n, bits⟩ := p
          simp [cursorResult, readUnary, h, unary, List.replicate_succ,
            List.reverse_cons, List.append_assoc]
      rw [heq] at rest
      exact Runs.next (b := atPhase .cursor (some true, v.2) i [] (true :: b) [])
        (by parse_step) rest (by simp only [List.length_cons]; omega)


private def splitResult (reply : Option Bool) (b : Word) (n : Nat) (i : Word) : Word :=
  match splitPrefix n i with
  | none => []
  | some (entry, rest) =>
    match readUnary rest with
    | none => []
    | some (cursor, bits) =>
      true :: (b.reverse ++ separatePair (entry, unary cursor ++ prependReply reply bits))

private theorem split_runs (v : Register) (i b : Word) (n : Nat) :
    Runs (atPhase .split v i (List.replicate n true) b [])
      (halted (splitResult v.2 b n i)) (2 * i.length + 2 * n + b.length + 7) := by
  induction n generalizing v i b with
  | zero =>
    have rest := cursor_runs (none, v.2) i (false :: b)
    have heq : cursorResult v.2 (false :: b) i = splitResult v.2 b 0 i := by
      cases h : readUnary i with
      | none => simp [cursorResult, splitResult, splitPrefix, h]
      | some p =>
        obtain ⟨cursor, bits⟩ := p
        simp [cursorResult, splitResult, splitPrefix, h, separatePair, List.reverse_cons,
          List.append_assoc]
    rw [heq] at rest
    exact Runs.next (b := atPhase .cursor (none, v.2) i [] (false :: b) [])
      (by parse_step) rest (by simp only [List.length_cons, Nat.mul_zero]; omega)
  | succ n ih =>
    cases i with
    | nil =>
      have rest := discardInput_runs (none, v.2) [] (List.replicate n true) b
      simp only [List.length_nil, List.length_replicate] at rest
      exact Runs.next (b := atPhase .discardInput (none, v.2) []
          (List.replicate n true) b []) (by parse_step) rest
        (by simp only [List.length_nil]; omega)
    | cons x i =>
      have rest := ih (some x, v.2) i (x :: true :: b)
      have heq : splitResult v.2 (x :: true :: b) n i = splitResult v.2 b (n + 1) (x :: i) := by
        cases h : splitPrefix n i with
        | none => simp [splitResult, splitPrefix, h]
        | some p =>
          obtain ⟨entry, rest⟩ := p
          cases hcursor : readUnary rest with
          | none => simp [splitResult, splitPrefix, h, hcursor]
          | some p =>
            obtain ⟨cursor, bits⟩ := p
            simp [splitResult, splitPrefix, h, hcursor, separatePair, List.reverse_cons,
              List.append_assoc]
      rw [heq] at rest
      exact Runs.next (b := atPhase .split (some x, v.2) i (List.replicate n true)
          (x :: true :: b) []) (by parse_step) rest
        (by simp only [List.length_cons]; omega)

private def countResult (reply : Option Bool) (n : Nat) (i : Word) : Word :=
  match readUnary i with
  | none => []
  | some (l, rest) => splitResult reply [] (l + n) rest

private theorem count_runs (v : Register) (i : Word) (n : Nat) :
    Runs (atPhase .count v i (List.replicate n true) [] [])
      (halted (countResult v.2 n i)) (5 * i.length + 2 * n + 8) := by
  induction i generalizing v n with
  | nil =>
    have rest := discardInput_runs (none, v.2) [] (List.replicate n true) []
    exact Runs.next (b := atPhase .discardInput (none, v.2) [] (List.replicate n true) [] [])
      (by parse_step) rest (by simp [List.length_replicate]; omega)
  | cons x i ih =>
    cases x with
    | false =>
      have rest := split_runs (some false, v.2) i [] n
      have heq : splitResult v.2 [] n i = countResult v.2 n (false :: i) := by
        simp [countResult, readUnary]
      rw [heq] at rest
      exact Runs.next (b := atPhase .split (some false, v.2) i (List.replicate n true) [] [])
        (by parse_step) rest (by simp only [List.length_nil, List.length_cons]; omega)
    | true =>
      have rest := ih (some true, v.2) (n + 1)
      have heq : countResult v.2 (n + 1) i = countResult v.2 n (true :: i) := by
        cases h : readUnary i with
        | none => simp [countResult, readUnary, h]
        | some p =>
          obtain ⟨cursor, bits⟩ := p
          simp only [countResult, readUnary, h, Option.map_some]
          congr 1
          omega
      rw [heq] at rest
      exact Runs.next (b := atPhase .count (some true, v.2) i (List.replicate (n + 1) true) [] [])
        (by parse_step) rest (by simp only [List.length_cons]; omega)

private theorem countResult_decode (reply : Option Bool) (i : Word) :
    countResult reply 0 i = parsedStateWord
      ((readCursor i).map fun (entry, cursor, bits) => (entry, cursor, prependReply reply bits)) := by
  cases h : readUnary i with
  | none => simp [countResult, readCursor, TimeModelSpec.unpairWords, h, parsedStateWord]
  | some p =>
    obtain ⟨n, tail⟩ := p
    cases hs : splitPrefix n tail with
    | none => simp [countResult, readCursor, TimeModelSpec.unpairWords, h, hs, splitResult, parsedStateWord]
    | some p =>
      obtain ⟨entry, rest⟩ := p
      cases hc : readUnary rest with
      | none => simp [countResult, readCursor, TimeModelSpec.unpairWords, h, hs, hc, splitResult, parsedStateWord]
      | some p =>
        obtain ⟨cursor, bits⟩ := p
        simp [countResult, readCursor, TimeModelSpec.unpairWords, h, hs, hc, splitResult, parsedStateWord]

private theorem countResult_decode_none (i : Word) :
    countResult none 0 i = parsedStateWord (readCursor i) := by
  rw [countResult_decode]
  cases h : readCursor i with
  | none => rfl
  | some p => obtain ⟨entry, cursor, bits⟩ := p; rfl

private theorem runStart (i : Word) :
    Runs (atPhase .dispatch (none, none) (false :: false :: i) [] [] [])
      (halted (parsedStateWord (readState (false :: false :: i))))
      (5 * (false :: false :: i).length + 10) := by
  have rest : Runs (atPhase .start (some false, none) i [] [] [])
      (halted (parsedStateWord (readState (false :: false :: i)))) (3 * i.length + 4) := by
    simpa [startResult, readState, parsedStateWord, unary] using start_runs (some false, none) i []
  exact Runs.next (by parse_step) rest (by simp only [List.length_cons]; omega)

private theorem runObservation (i : Word) :
    Runs (atPhase .dispatch (none, none) (false :: true :: false :: i) [] [] [])
      (halted (parsedStateWord (readState (false :: true :: false :: i))))
      (5 * (false :: true :: false :: i).length + 10) := by
  have rest : Runs (atPhase .count (some false, none) i [] [] [])
      (halted (parsedStateWord (readState (false :: true :: false :: i)))) (5 * i.length + 8) := by
    simpa [readState, countResult_decode_none] using count_runs (some false, none) i 0
  exact Runs.next (by parse_step) rest (by simp only [List.length_cons]; omega)

private theorem runReply (reply : Bool) (i : Word) :
    Runs (atPhase .dispatch (none, none) (reply :: true :: true :: i) [] [] [])
      (halted (parsedStateWord (readState (reply :: true :: true :: i))))
      (5 * (reply :: true :: true :: i).length + 10) := by
  have rest : Runs (atPhase .count (some true, some reply) i [] [] [])
      (halted (parsedStateWord (readState (reply :: true :: true :: i)))) (5 * i.length + 8) := by
    simpa [readState, countResult_decode, prependReply] using count_runs (some true, some reply) i 0
  exact Runs.next (by parse_step) rest (by simp only [List.length_cons]; omega)

private theorem dispatch_runs (i : Word) :
    Runs (atPhase .dispatch (none, none) i [] [] []) (halted (parsedStateWord (readState i)))
      (5 * i.length + 10) := by
  rcases i with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · exact Runs.next (b := atPhase .discardInput (none, none) [] [] [] [])
      (by parse_step) (discardInput_runs _ _ _ _) (by decide)
  · exact Runs.next (b := atPhase .discardInput (none, some a) [] [] [] [])
      (by cases a <;> parse_step) (by cases a <;> exact discardInput_runs _ _ _ _) (by cases a <;> decide)
  · cases b
    · cases a
      · exact runStart tail
      · exact Runs.next (b := atPhase .discardInput (some false, some true) tail [] [] [])
          (by parse_step) (discardInput_runs _ _ _ _) (by simp; omega)
    · rcases tail with _ | ⟨c, tail⟩
      · exact Runs.next (b := atPhase .discardInput (none, some a) [] [] [] [])
          (by cases a <;> parse_step) (by cases a <;> exact discardInput_runs _ _ _ _) (by cases a <;> decide)
      · cases c
        · cases a
          · exact runObservation tail
          · exact Runs.next (b := atPhase .discardInput (some false, some true) tail [] [] [])
              (by parse_step) (discardInput_runs _ _ _ _) (by simp; omega)
        · exact runReply a tail

private theorem init_eq (input : Word) :
    Turing.initList machine input = atPhase .dispatch (none, none) input [] [] [] := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (output : Word) :
    Turing.haltList machine output = halted output := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

/-- Decode a suspension word by a linear scan. Bad tags, truncated frame
fields, and absent cursor delimiters are rejected by a complete halting run. -/
noncomputable def routine : OracleDriver.WordRoutine id parsedStateWord readState where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 5 * Polynomial.X + 10
    outputsFun := fun input => by
      change StateTransition.EvalsToInTime step (Turing.initList machine (input.map id))
        (some (Turing.haltList machine ((parsedStateWord (readState input)).map id))) _
      simp only [List.map_id_fun, init_eq, halt_eq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      exact Classical.choice (dispatch_runs input)
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end StateParser

end StateDecoding

namespace RoutineComposition

open OracleDriver Turing Turing.TM2.Stmt
open Function (update)

private def statementPushes {K : Type} {Γ : K → Type} {L S : Type} :
    TM2.Stmt Γ L S → Nat
  | .push _ _ next => statementPushes next + 1
  | .peek _ _ next => statementPushes next
  | .pop _ _ next => statementPushes next
  | .load _ next => statementPushes next
  | .branch _ left right => max (statementPushes left) (statementPushes right)
  | .goto _ | .halt => 0

private theorem stepAux_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {L S : Type}
    (stmt : TM2.Stmt Γ L S) (store : S) (words : (k : K) → List (Γ k)) (k : K) :
    ((TM2.stepAux stmt store words).stk k).length ≤ (words k).length + statementPushes stmt := by
  induction stmt generalizing store words with
  | push i f next ih =>
    simp only [TM2.stepAux, statementPushes]
    apply (ih _ _).trans
    by_cases h : k = i
    · subst k
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek i f next ih => exact ih _ _
  | pop i f next ih =>
    simp only [TM2.stepAux, statementPushes]
    apply (ih _ _).trans
    apply Nat.add_le_add_right
    by_cases h : k = i
    · subst k
      simp
    · simp [Function.update_of_ne h]
  | load f next ih => exact ih _ _
  | branch f left right ihLeft ihRight =>
    cases h : f store
    · simpa [TM2.stepAux, h, statementPushes] using
        (ihRight store words).trans (Nat.add_le_add_left (Nat.le_max_right
          (statementPushes left) (statementPushes right)) _)
    · simpa [TM2.stepAux, h, statementPushes] using
        (ihLeft store words).trans (Nat.add_le_add_left (Nat.le_max_left
          (statementPushes left) (statementPushes right)) _)
  | goto _ => simp [statementPushes]
  | halt => simp [statementPushes]

private noncomputable def growth (tm : FinTM2) : Nat :=
  letI : Fintype tm.Λ := tm.ΛFin
  ∑ l, statementPushes (tm.m l)

private theorem step_length_le (tm : FinTM2) (k : tm.K) {a b : tm.Cfg}
    (step : tm.step a = some b) : (b.stk k).length ≤ (a.stk k).length + growth tm := by
  rcases a with ⟨l | l, store, words⟩
  · simp at step
  · simp only [FinTM2.step, TM2.step] at step
    injection step with eq
    subst b
    apply (stepAux_length_le (tm.m l) store words k).trans
    apply Nat.add_le_add_left
    let _ : Fintype tm.Λ := tm.ΛFin
    exact Finset.single_le_sum (f := fun l => statementPushes (tm.m l))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

private theorem exactRun_length_le (tm : FinTM2) (k : tm.K) {a b : tm.Cfg} {n : Nat}
    (run : ExactRun tm.step a b n) : (b.stk k).length ≤ (a.stk k).length + growth tm * n := by
  induction n generalizing a with
  | zero =>
    have h : a = b := Option.some.inj run
    subst b
    simp
  | succ n ih =>
    unfold ExactRun at run
    rw [Function.iterate_succ_apply] at run
    change (flip Option.bind tm.step)^[n] (tm.step a) = some b at run
    cases h : tm.step a with
    | none =>
      have hn : (flip Option.bind tm.step)^[n] none = none :=
        Function.iterate_fixed (show flip Option.bind tm.step none = none from rfl) n
      rw [h, hn] at run
      cases run
    | some c =>
      rw [h] at run
      have hc := step_length_le tm k h
      have hb := ih run
      rw [Nat.mul_succ]
      omega

/-- A finite stack machine can add only a fixed number of symbols per
transition. The polynomial for its run therefore also bounds output growth. -/
noncomputable def outputLengthBound {X Y : Type} {src : X → Word} {dst : Y → Word}
    {f : X → Y} (routine : WordRoutine src dst f) : Polynomial Nat :=
  Polynomial.X + Polynomial.C (growth routine.code.tm) * routine.code.time

theorem outputLength_le {X Y : Type} {src : X → Word} {dst : Y → Word}
    {f : X → Y} (routine : WordRoutine src dst f) (x : X) :
    (dst (f x)).length ≤ (outputLengthBound routine).eval (src x).length := by
  let tm := routine.code.tm
  let a := (src x).map routine.code.inputAlphabet.symm
  let b := (dst (f x)).map routine.code.outputAlphabet.symm
  let proof := routine.code.outputsFun x
  have run : ExactRun tm.step (initList tm a) (haltList tm b) proof.steps := proof.evals_in_steps
  have outLen : ((haltList tm b).stk tm.k₁).length = (dst (f x)).length := by
    simp [haltList, b]
  have inLen (k : tm.K) : ((initList tm a).stk k).length ≤ (src x).length := by
    by_cases h : k = tm.k₀
    · subst k
      simp [initList, a]
    · simp [initList, h]
  have hw : proof.steps ≤ routine.code.time.eval (src x).length := proof.steps_le_m
  have hlo := (exactRun_length_le tm tm.k₁ run).trans
    (Nat.add_le_add (inLen tm.k₁) (Nat.mul_le_mul_left (growth tm) hw))
  rw [outLen] at hlo
  simpa only [outputLengthBound, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] using hlo

variable {X Y Z : Type} {input : X → Word} {middle : Y → Word} {output : Z → Word}
  {f : X → Y} {g : Y → Z}
  (first : WordRoutine input middle f) (second : WordRoutine middle output g)

private def banks : Bool → Routine
  | false => first.bank
  | true => second.bank

private def driver : Option Bool → Stmt (K := Unit) (L := Option Bool) (banks first second)
  | none => enterCall (banks first second) none false () () (some false)
  | some false => enterCall (banks first second) (some false) true () () (some true)
  | some true => halt

private abbrev tm : FinTM2 :=
  machine (banks first second) (driver first second) () () none

private def words (input : Word) : Option Unit → Word
  | none => []
  | some _ => input

private theorem update_words (a b : Word) :
    update (update (words a) (some ()) []) (some ())
      (b ++ update (words a) (some ()) [] (some ())) = words b := by
  funext k
  cases k with
  | none => simp [words]
  | some k => cases k; simp [words]

private theorem init_eq (word : Word) :
    initList (tm first second) word = quiet (banks first second) none (words word) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k; rfl
  | inr k => rfl

private theorem halt_eq (word : Word) :
    haltList (tm first second) word =
      (⟨none, initialStore (banks first second), joinedWords (banks first second) (words word)⟩ :
        (tm first second).Cfg) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k; rfl
  | inr k => rfl

private theorem halt_step (word : Word) :
    (tm first second).step (quiet (banks first second) (some true) (words word)) =
      some (haltList (tm first second) word) := by
  rw [halt_eq]
  rfl

private theorem compose_run (x : X) :
    ExactRun (tm first second).step (initList (tm first second) (input x))
      (haltList (tm first second) (output (g (f x))))
      (OracleDriverSpec.callCost (input x) (middle (f x)) (first.work x) +
        OracleDriverSpec.callCost (middle (f x)) (output (g (f x))) (second.work (f x)) + 1) := by
  have hf := (first.code.outputsFun x).evals_in_steps
  change ExactRun ((banks first second false).tm.step)
    (initList (banks first second false).tm ((input x).map (banks first second false).inputAlphabet.symm))
    (haltList (banks first second false).tm ((middle (f x)).map (banks first second false).outputAlphabet.symm))
    (first.work x) at hf
  have hg := (second.code.outputsFun (f x)).evals_in_steps
  change ExactRun ((banks first second true).tm.step)
    (initList (banks first second true).tm ((middle (f x)).map (banks first second true).inputAlphabet.symm))
    (haltList (banks first second true).tm ((output (g (f x))).map (banks first second true).outputAlphabet.symm))
    (second.work (f x)) at hg
  have stepF := call_exact (banks first second) (driver first second) false () () none (some false)
    rfl (words (input x)) rfl (middle (f x)) hf
  rw [update_words] at stepF
  have stepG := call_exact (banks first second) (driver first second) true () () (some false) (some true)
    rfl (words (middle (f x))) rfl (output (g (f x))) hg
  rw [update_words] at stepG
  rw [init_eq]
  exact (stepF.append stepG).append (ExactRun.one (halt_step first second _))

private theorem eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro n m h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (ihp h) (ihq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

private noncomputable def bound (mSize oSize : Polynomial Nat) : Polynomial Nat :=
  2 * Polynomial.X + 4 * mSize + 2 * oSize.comp mSize +
    first.code.time + second.code.time.comp mSize + 9

/-- Install two routines in separate banks and execute them in sequence,
charging the transfers of the encoded input, intermediate, and final words. -/
noncomputable def composeWithBounds (mSize oSize : Polynomial Nat)
    (mBound : ∀ x, (middle (f x)).length ≤ mSize.eval (input x).length)
    (oBound : ∀ y, (output (g y)).length ≤ oSize.eval (middle y).length) :
    WordRoutine input output (g ∘ f) where
  code := {
    tm := tm first second
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound first second mSize oSize
    outputsFun := fun x => {
      steps := OracleDriverSpec.callCost (input x) (middle (f x)) (first.work x) +
        OracleDriverSpec.callCost (middle (f x)) (output (g (f x))) (second.work (f x)) + 1
      evals_in_steps := by
        change ExactRun (tm first second).step _ _
          (OracleDriverSpec.callCost (input x) (middle (f x)) (first.work x) +
            OracleDriverSpec.callCost (middle (f x)) (output (g (f x))) (second.work (f x)) + 1)
        simpa only [Function.comp_apply, Equiv.refl, List.map_id_fun, id_eq] using compose_run first second x
      steps_le_m := by
        have hm := mBound x
        have ho : (output (g (f x))).length ≤ oSize.eval (mSize.eval (input x).length) :=
          (oBound (f x)).trans (eval_mono oSize hm)
        have hwf : first.work x ≤ first.code.time.eval (input x).length :=
          (first.code.outputsFun x).steps_le_m
        have hwg : second.work (f x) ≤ second.code.time.eval (mSize.eval (input x).length) :=
          ((second.code.outputsFun (f x)).steps_le_m).trans (eval_mono second.code.time hm)
        simp only [bound, OracleDriverSpec.callCost, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_comp]
        omega
    }
  }
  finiteAlphabet := Classical.choice (machine_finiteAlphabet (banks first second) (driver first second) () () none)

/-- Compose two installed routines using their intrinsic output-length bounds. -/
noncomputable def compose : WordRoutine input output (g ∘ f) :=
  composeWithBounds first second (outputLengthBound first) (outputLengthBound second)
    (outputLength_le first) (outputLength_le second)

end RoutineComposition

section PrefixReplay

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

/-- Replay exactly the consumed event count, reading a history bit only
when crossing a suspended query. The next query remains unanswered. -/
def _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.replay {X : Type*} : Script w X → Nat → Word → Option (Script w X)
  | p, 0, [] => some p
  | .observe _ _ next, n + 1, bits => next.replay n bits
  | .ask _ next, n + 1, b :: bits => (next b).replay n bits
  | _, _, _ => none

def _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.replyPrefix {X : Type*}
    (replies : Nat → Bool) : Script w X → Nat → Nat → Option Word
  | _, _, 0 => some []
  | .done _, _, _ + 1 => none
  | .observe _ _ next, start, n + 1 => next.replyPrefix replies start n
  | .ask _ next, start, n + 1 =>
      let b := replies start
      ((next b).replyPrefix replies (start + 1) n).map (List.cons b)

theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.replay_correct {X : Type*}
    (replies : Nat → Bool) (p : Script w X) (start cursor : Nat)
    (valid : cursor ≤ (p.runOrdinal replies start).2.length) :
    ∃ history residual,
      p.replyPrefix replies start cursor = some history ∧
      p.replay cursor history = some residual ∧
      history.length ≤ cursor ∧
      residual.runOrdinal replies (start + history.length) =
        ((p.runOrdinal replies start).1, (p.runOrdinal replies start).2.drop cursor) := by
  induction p generalizing start cursor with
  | done x =>
    have zero : cursor = 0 := by simpa [Script.runOrdinal] using valid
    subst cursor
    exact ⟨[], .done x, rfl, rfl, le_rfl, rfl⟩
  | observe e localEvent next ih =>
    cases cursor with
    | zero => exact ⟨[], .observe e localEvent next, rfl, rfl, le_rfl, rfl⟩
    | succ cursor =>
      have hnext : cursor ≤ (next.runOrdinal replies start).2.length := by
        simpa [Script.runOrdinal] using valid
      obtain ⟨history, res, hr, hp, hlen, hrun⟩ := ih start cursor hnext
      exact ⟨history, res, hr, hp, hlen.trans (Nat.le_succ _), hrun⟩
  | ask raw next ih =>
    cases cursor with
    | zero => exact ⟨[], .ask raw next, rfl, rfl, le_rfl, rfl⟩
    | succ cursor =>
      let b := replies start
      have hnext : cursor ≤ ((next b).runOrdinal replies (start + 1)).2.length := by
        simpa [b, Script.runOrdinal] using valid
      obtain ⟨history, res, hr, hp, hlen, hrun⟩ := ih b (start + 1) cursor hnext
      refine ⟨b :: history, res, by simp [Script.replyPrefix, b, hr], hp,
        Nat.succ_le_succ hlen, ?_⟩
      simpa [Script.runOrdinal, b, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun

@[simp] theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.replay_initial {X : Type*} (p : Script w X) :
    p.replay 0 [] = some p := by
  cases p <;> rfl

theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.replay_after_observation {X : Type*} (p : Script w X)
    (cursor : Nat) (history : Word) {event : Event w}
    {localEvent : ∀ raw reply, event ≠ .query raw reply} {next : Script w X}
    (h : p.replay cursor history = some (.observe event localEvent next)) :
    p.replay (cursor + 1) history = some next := by
  induction cursor generalizing p history with
  | zero =>
    cases history with
    | nil =>
      rw [Script.replay_initial] at h
      cases h
      simp [Script.replay]
    | cons b rest => cases p <;> simp [Script.replay] at h
  | succ cursor ih =>
    cases p with
    | done x => simp [Script.replay] at h
    | observe e localEvent p => exact ih p history h
    | ask raw branch =>
      cases history with
      | nil => simp [Script.replay] at h
      | cons b rest => exact ih (branch b) rest h

theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.replay_after_query {X : Type*} (p : Script w X)
    (cursor : Nat) (history : Word) {raw : Frame.{u,0} w} {next : Bool → Script w X}
    (h : p.replay cursor history = some (.ask raw next)) (b : Bool) :
    p.replay (cursor + 1) (history ++ [b]) = some (next b) := by
  induction cursor generalizing p history with
  | zero =>
    cases history with
    | nil =>
      rw [Script.replay_initial] at h
      cases h
      simp [Script.replay]
    | cons c rest => cases p <;> simp [Script.replay] at h
  | succ cursor ih =>
    cases p with
    | done x => simp [Script.replay] at h
    | observe e localEvent p => exact ih p history h
    | ask raw branch =>
      cases history with
      | nil => simp [Script.replay] at h
      | cons c rest => exact ih (branch c) rest h

namespace StageEntry

open TimeModelSpec (Word unary)
open OracleDriver (ExactRun)
open OracleDriverSpec (Observation)
open Turing Turing.TM2.Stmt

/-- The stage checkpoint is a tag followed by the canonical input frame. -/
def observation (entry : Word) : Observation := ⟨[true, false, true] ++ entry, 0⟩

/-- The next state carries the same entry at event cursor one and no replies. -/
def continuation (entry : Word) : Word :=
  [false, true, false] ++ TimeModelSpec.pairWords entry (unary 1)

/-- The first event can be rendered by a linear scan of the frame word. -/
def output (entry : Word) : Word :=
  OracleDriverSpec.transitionWord (.continue [observation entry] (continuation entry))

private inductive Stack | input | entry | count | tagged | output
  deriving DecidableEq

private inductive Phase | start | scan | emitEntry | emitCount | emitTagged
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .entry, .count, .tagged, .output}, fun k => by cases k <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.start, .scan, .emitEntry, .emitCount, .emitTagged}, fun k => by cases k <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := goto (fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (b : Option Bool) : Bool := b.getD false

private def popBit (k : Stack) (present empty : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present empty)

private def prepend (bits : Word) (next : Stmt) : Stmt :=
  bits.foldl (fun more b => push .output (fun _ => b) more) next

private def emit (source : Stack) (again : Phase) (next : Stmt) : Stmt :=
  popBit source (push .output bit (jump again)) next

private def header : Word := [false, false, true, true, true, true, false, true, true]
private def separator : Word := [false, false, false, false, true, false]

private def program : Phase → Stmt
  | .start => pop .input (fun _ _ => none) (pop .input (fun _ _ => none) (jump .scan))
  | .scan =>
    popBit .input
      (push .entry bit
        (push .count (fun _ => true)
          (push .tagged (fun _ => true) (push .tagged bit (jump .scan)))))
      (prepend [true, false] (jump .emitEntry))
  | .emitEntry => emit .entry .emitEntry (prepend [false] (jump .emitCount))
  | .emitCount => emit .count .emitCount (prepend separator (jump .emitTagged))
  | .emitTagged => emit .tagged .emitTagged (prepend header finish)

private abbrev tm (phase : Phase := .scan) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := phase
  σ := Option Bool
  initialState := none
  m := program

private def words (i e n t o : Word) : Stack → Word
  | .input => i
  | .entry => e
  | .count => n
  | .tagged => t
  | .output => o

private def cfg (phase : Option Phase) (store : Option Bool) (i e n t o : Word) : tm.Cfg :=
  ⟨phase, store, words i e n t o⟩

private abbrev atPhase (phase : Phase) := cfg (some phase)

@[simp] private theorem update_input (i e n t o x : Word) :
    Function.update (words i e n t o) Stack.input x = words x e n t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_entry (i e n t o x : Word) :
    Function.update (words i e n t o) Stack.entry x = words i x n t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_count (i e n t o x : Word) :
    Function.update (words i e n t o) Stack.count x = words i e x t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_tagged (i e n t o x : Word) :
    Function.update (words i e n t o) Stack.tagged x = words i e n x o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i e n t o x : Word) :
    Function.update (words i e n t o) Stack.output x = words i e n t x := by
  funext k
  cases k <;> rfl

local macro "machine_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, prepend, emit,
    popBit, jump, finish, bit, header, separator, words] <;> rfl)

private def tagBits (w : Word) : Word := w.flatMap (fun b => [true, b])

private theorem input_cons (b : Bool) (i e n t : Word) (store : Option Bool) :
    tm.step (atPhase .scan store (b :: i) e n t []) =
      some (atPhase .scan (some b) i (b :: e) (true :: n) (b :: true :: t) []) := by
  machine_step

private theorem input_nil (e n t : Word) (store : Option Bool) :
    tm.step (atPhase .scan store [] e n t []) =
      some (atPhase .emitEntry none [] e n t [true, false]) := by
  machine_step

private theorem scan_run (i e n t : Word) (store : Option Bool) :
    ExactRun tm.step (atPhase .scan store i e n t [])
      (atPhase .emitEntry none [] (i.reverse ++ e) (List.replicate i.length true ++ n)
        ((tagBits i).reverse ++ t) [true, false]) (i.length + 1) := by
  induction i generalizing e n t store with
  | nil => exact ExactRun.one (input_nil e n t store)
  | cons b i ih =>
    have h := (ExactRun.one (input_cons b i e n t store)).append
      (ih (b :: e) (true :: n) (b :: true :: t) (some b))
    simpa [tagBits, List.reverse_cons, List.replicate_succ', Nat.add_comm 1] using h

private theorem emitEntry_run (e n t o : Word) (store : Option Bool) :
    ExactRun tm.step (atPhase .emitEntry store [] e n t o)
      (atPhase .emitCount none [] [] n t (false :: e.reverse ++ o)) (e.length + 1) := by
  induction e generalizing o store with
  | nil => exact ExactRun.one (by machine_step)
  | cons b e ih =>
    have h : tm.step (atPhase .emitEntry store [] (b :: e) n t o) =
        some (atPhase .emitEntry (some b) [] e n t (b :: o)) := by machine_step
    simpa [List.reverse_cons, Nat.add_comm 1] using (ExactRun.one h).append (ih (b :: o) (some b))

private theorem emitCount_run (n t o : Word) (store : Option Bool) :
    ExactRun tm.step (atPhase .emitCount store [] [] n t o)
      (atPhase .emitTagged none [] [] [] t (separator ++ n.reverse ++ o)) (n.length + 1) := by
  induction n generalizing o store with
  | nil => exact ExactRun.one (by machine_step)
  | cons b n ih =>
    have h : tm.step (atPhase .emitCount store [] [] (b :: n) t o) =
        some (atPhase .emitCount (some b) [] [] n t (b :: o)) := by machine_step
    simpa [List.reverse_cons, Nat.add_comm 1] using (ExactRun.one h).append (ih (b :: o) (some b))

private theorem emitTagged_run (t o : Word) (store : Option Bool) :
    ExactRun tm.step (atPhase .emitTagged store [] [] [] t o)
      (cfg none none [] [] [] [] (header ++ t.reverse ++ o)) (t.length + 1) := by
  induction t generalizing o store with
  | nil => exact ExactRun.one (by machine_step)
  | cons b t ih =>
    have h : tm.step (atPhase .emitTagged store [] [] [] (b :: t) o) =
        some (atPhase .emitTagged (some b) [] [] [] t (b :: o)) := by machine_step
    simpa [List.reverse_cons, Nat.add_comm 1] using (ExactRun.one h).append (ih (b :: o) (some b))

private theorem tagged_length (x : Word) : (tagBits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [tagBits, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    have h : (x.flatMap fun b => [true, b]).length = 2 * x.length := ih
    omega

private theorem output_eq (x : Word) :
    output x = header ++ tagBits x ++ separator ++ List.replicate x.length true ++
      false :: x ++ [true, false] := by
  simp [output, observation, continuation, OracleDriverSpec.transitionWord,
    OracleDriverSpec.observationFields, OracleDriverSpec.field, TimeModelSpec.pairWords, unary, tagBits, header,
    separator]

private theorem init_eq (x : Word) : initList tm x = atPhase .scan none x [] [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (x : Word) : haltList tm x = cfg none none [] [] [] [] x := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem run (x : Word) :
    ExactRun tm.step (initList tm x) (haltList tm (output x)) (5 * x.length + 4) := by
  rw [init_eq, halt_eq, output_eq]
  have scan := scan_run x [] [] [] none
  simp only [List.append_nil] at scan
  have emitE := emitEntry_run x.reverse (List.replicate x.length true) (tagBits x).reverse
    [true, false] none
  have emitN := emitCount_run (List.replicate x.length true) (tagBits x).reverse
    (false :: x ++ [true, false]) none
  have emitT := emitTagged_run (tagBits x).reverse
    (separator ++ List.replicate x.length true ++ (false :: x ++ [true, false])) none
  simp only [List.reverse_reverse, List.reverse_replicate, List.length_reverse,
    List.length_replicate, tagged_length] at emitE emitN emitT
  have h := ((scan.append emitE).append emitN).append emitT
  rw [show 5 * x.length + 4 = x.length + 1 + (x.length + 1) + (x.length + 1) +
    (2 * x.length + 1) by omega]
  simpa only [List.append_assoc] using h

/-- Install the stage-entry transition as an actual Boolean-stack routine.
The output records the stage frame and the exact continuation, with both
copies produced in the charged run. -/
noncomputable def routine : OracleDriver.WordRoutine id id output where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 5 * Polynomial.X + 4
    outputsFun := fun x => {
      steps := 5 * x.length + 4
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact run x
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)


/-- The native kickoff also accepts the stage program's two-bit start tag. -/
noncomputable def taggedRoutine :
    OracleDriver.WordRoutine (fun x : Word => false :: false :: x) id output where
  code := {
    tm := tm .start
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 5 * Polynomial.X + 5
    outputsFun := fun x => {
      steps := 1 + (5 * x.length + 4)
      evals_in_steps := by
        have first : (tm .start).step (initList (tm .start) (false :: false :: x)) =
            some (initList tm x) := by
          have init : initList (tm .start) (false :: false :: x) =
              atPhase .start none (false :: false :: x) [] [] [] [] := by
            change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
            congr 1
            funext k
            cases k <;> rfl
          rw [init, init_eq]
          change tm.step (atPhase .start none (false :: false :: x) [] [] [] []) = _
          machine_step
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (ExactRun.one first).append (run x)
      steps_le_m := by
        simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        omega
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end StageEntry

section WordProgram

variable [Fintype A] [LinearOrder A]

def render (number : A ≃ Fin (Fintype.card A)) (entry : Word)
    (cursor : Nat) (history : Word) : Script w (Outcome w) → Transition
  | .done result => .finish (outcomeWord number result)
  | .observe e _ _ => .continue (eventObservations number e) (observeWord entry (cursor + 1) history)
  | .ask raw _ => .query (rawQueryWord number raw) (suspendWord entry (cursor + 1) history)

def wordStepDecoded (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    Option (Word × Nat × Word) → Transition
  | none => .finish [false, false]
  | some (entry, cursor, history) =>
    match FrameEncodingSpec.parseFrame number w data.arityBound entry with
    | none => .finish [false, false]
    | some S =>
      match (stageScript data S).replay cursor history.reverse with
      | none => .finish [false, false]
      | some residual => render number entry cursor history residual

def wordStep (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) (state : Word) :
    Transition := wordStepDecoded data number (readState state)

def wordProgram (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) : Program where
  start := startWord
  step := wordStep data number
  resume := resumeWord

/-- Combine the verified continuation parser with the evaluator of parsed
continuations. Both argument and result copies are included in the routine. -/
noncomputable def wordStepRoutine_of_decoded (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A))
    (evaluator : OracleDriver.WordRoutine parsedStateWord transitionWord (wordStepDecoded data number)) :
    OracleDriver.WordRoutine id transitionWord (wordStep data number) :=
  RoutineComposition.compose StateParser.routine evaluator

theorem wordStep_replay (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    {state entry : Word} {cursor : Nat} {history : Word} {S : Frame.{u,0} w}
    {residual : Script w (Outcome w)}
    (decode : readState state = some (entry, cursor, history.reverse))
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (replayed : (stageScript data S).replay cursor history = some residual) :
    wordStep data number state = render number entry cursor history.reverse residual := by
  simp [wordStep, wordStepDecoded, decode, parsed, replayed]

/-- A parsed entry starts with the same checkpoint and continuation as the
independently installed linear stage-entry scan. -/
theorem wordStep_entry
    (parseExact : FrameEncodingSpec.ParseExact (w := w))
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    {entry : Word} {S : Frame.{u,0} w}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S) :
    transitionWord (wordStep data number (startWord entry)) = StageEntry.output entry := by
  have entryEq := (parseExact number data.arityBound entry S parsed).1
  rw [wordStep, readState_startWord, wordStepDecoded, parsed, List.reverse_nil]
  simp only [Script.replay_initial, stageScript, report, Script.bind, render, eventObservations, entryEq]
  rfl

/-- On valid parsed entries the stage program has the native linear
implementation of its first transition on the actual tagged start word. -/
noncomputable def entryStepRoutine
    (parseExact : FrameEncodingSpec.ParseExact (w := w))
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    let Valid := {entry : Word //
      ∃ S, FrameEncodingSpec.parseFrame number w data.arityBound entry = some S}
    OracleDriver.WordRoutine
      (fun entry : Valid => startWord entry.val) transitionWord
      (fun entry => wordStep data number (startWord entry.val)) := by
  let r := StageEntry.taggedRoutine
  exact {
    code := {
      tm := r.code.tm
      inputAlphabet := r.code.inputAlphabet
      outputAlphabet := r.code.outputAlphabet
      time := r.code.time
      outputsFun := fun entry => by
        have eq : transitionWord (wordStep data number (startWord entry.val)) =
            StageEntry.output entry.val := by
          obtain ⟨S, parsed⟩ := entry.property
          exact wordStep_entry parseExact data number parsed
        rw [eq]
        exact r.code.outputsFun entry.val
    }
    finiteAlphabet := r.finiteAlphabet
  }

/-- On a parsed canonical frame the word program consumes precisely the bits
from the consumed prefix, with the reference control and trace still ahead. -/
theorem wordStep_reference_prefix (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    {state entry : Word} {cursor : Nat} {history : Word} {S : Frame.{u,0} w}
    (replies : Nat → Bool)
    (decode : readState state = some (entry, cursor, history.reverse))
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (bits : (stageScript data S).replyPrefix replies 0 cursor = some history)
    (valid : cursor ≤ (referenceRun data S replies).2.length) :
    ∃ residual,
      wordStep data number state = render number entry cursor history.reverse residual ∧
      history.length ≤ cursor ∧
      residual.runOrdinal replies history.length =
        ((referenceRun data S replies).1, (referenceRun data S replies).2.drop cursor) := by
  obtain ⟨observed, residual, hprefix, hreplay, hlen, hrun⟩ :=
    Script.replay_correct replies (stageScript data S) 0 cursor valid
  rw [bits] at hprefix
  cases hprefix
  exact ⟨residual, wordStep_replay data number decode parsed hreplay, hlen, by simpa [referenceRun] using hrun⟩

theorem observationState_length_le (entry history : Word) (cursor : Nat)
    (h : history.length ≤ cursor) :
    (observeWord entry cursor history).length ≤ 2 * entry.length + 2 * cursor + 5 := by
  simp only [observeWord, List.length_cons, saveCursor_length]
  omega

theorem replyState_length_le (entry history : Word) (cursor : Nat) (bit : Bool)
    (h : history.length ≤ cursor) :
    (resumeWord (bit, suspendWord entry cursor history)).length ≤
      2 * entry.length + 2 * cursor + 5 := by
  simp only [resumeWord, OracleDriverSpec.replyArgument, suspendWord, List.length_cons, saveCursor_length]
  omega


/-- Exact word-level transitions with replies supplied by the indicated
chronological log. Encoding a frame and executing the elementary step scans
are separate from this correspondence. -/
inductive Follows (p : Program) (number : A ≃ Fin (Fintype.card A)) :
    Word → Log w → Outcome w → Prop
  | finish {state out}
      (step : p.step state = .finish (outcomeWord number out)) :
      Follows p number state [] out
  | observe {state saved event tail out}
      (localEvent : ∀ raw reply, event ≠ .query raw reply)
      (step : p.step state = .continue (eventObservations number event) saved)
      (rest : Follows p number saved tail out) :
      Follows p number state (event :: tail) out
  | query {state saved raw reply tail out}
      (step : p.step state = .query (rawQueryWord number raw) saved)
      (rest : Follows p number (p.resume (reply, saved)) tail out) :
      Follows p number state (.query raw reply :: tail) out

theorem wordProgram_follows_replay (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    {entry : Word} {S : Frame.{u,0} w}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (replies : Nat → Bool) (residual : Script w (Outcome w))
    {state : Word} {cursor : Nat} {history : Word}
    (decode : readState state = some (entry, cursor, history.reverse))
    (replayed : (stageScript data S).replay cursor history = some residual) :
    Follows (wordProgram data number) number state (residual.runOrdinal replies history.length).2 (residual.runOrdinal replies history.length).1 := by
  induction residual generalizing state cursor history with
  | done out =>
    exact .finish (wordStep_replay data number decode parsed replayed)
  | observe event localEvent next ih =>
    apply Follows.observe localEvent (wordStep_replay data number decode parsed replayed)
    exact ih (readState_observeWord entry (cursor + 1) history.reverse)
      (Script.replay_after_observation _ _ _ replayed)
  | ask raw next ih =>
    apply Follows.query (wordStep_replay data number decode parsed replayed)
    let b := replies history.length
    have resume :
        readState (resumeWord (b, suspendWord entry (cursor + 1) history.reverse)) =
          some (entry, cursor + 1, (history ++ [b]).reverse) := by
      simp
    simpa [b, Script.runOrdinal, wordProgram] using
      ih b resume (Script.replay_after_query _ _ _ replayed b)

theorem wordProgram_follows_parsed (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    {entry : Word} {S : Frame.{u,0} w}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (replies : Nat → Bool) :
    Follows (wordProgram data number) number ((wordProgram data number).start entry)
      (referenceRun data S replies).2 (referenceRun data S replies).1 := by
  change Follows (wordProgram data number) number (startWord entry) _ _
  have run := wordProgram_follows_replay data number parsed replies (stageScript data S)
    (history := []) (readState_startWord entry) (Script.replay_initial _)
  exact run

end WordProgram

end PrefixReplay

section QueryShape

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.RawFrames {X : Type*} (P : Frame.{u,0} w → Prop) : Script w X → Prop
  | .done _ => True
  | .observe _ _ next => next.RawFrames P
  | .ask raw next => P raw ∧ ∀ b, (next b).RawFrames P

omit [Fintype A] [LinearOrder A] in
theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.RawFrames.bind {X : Type*} {Y : Type*} {P : Frame.{u,0} w → Prop}
    {p : Script w X} {k : X → Script w Y} (hp : p.RawFrames P)
    (hk : ∀ x, (k x).RawFrames P) :
    (p.bind k).RawFrames P := by
  induction p with
  | done x => exact hk x
  | observe event localEvent next ih => exact ih hp
  | ask raw next ih =>
    exact ⟨hp.1, fun b => ih b (hp.2 b)⟩

omit [Fintype A] [LinearOrder A] in
private theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.RawFrames.foldlM {X : Type*} {Y : Type*} {P : Frame.{u,0} w → Prop}
    (step : X → Y → Script w X) (hs : ∀ x y, (step x y).RawFrames P) (xs : List Y) (x : X) :
    (xs.foldlM step x).RawFrames P := by
  induction xs generalizing x with
  | nil => trivial
  | cons a xs ih => exact (hs x a).bind ih

omit [Fintype A] [LinearOrder A] in
theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.RawFrames.of_mem {X : Type*} {P : Frame.{u,0} w → Prop} {s : Script w X}
    (h : s.RawFrames P) (call : Frame.{u,0} w → Bool)
    {q : Frame.{u,0} w} {b : Bool} (mem : Event.query q b ∈ (s.run call).2) : P q := by
  induction s with
  | done x => simp [Script.run] at mem
  | observe e localEvent next ih =>
    change Event.query q b ∈ e :: (next.run call).2 at mem
    rcases List.mem_cons.mp mem with eq | tail
    · exact False.elim (localEvent q b eq.symm)
    · exact ih h tail
  | ask raw next ih =>
    change Event.query q b ∈ .query raw (call raw) :: ((next (call raw)).run call).2 at mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact h.1
    · exact ih (call raw) (h.2 (call raw)) tail

omit [Fintype A] [LinearOrder A] in
private theorem request_RawFrames {P : Frame.{u,0} w → Prop} (q : Option (Frame.{u,0} w))
    (hq : ∀ raw, q = some raw → P raw) : (requestScript q).RawFrames P := by
  cases q with
  | none => trivial
  | some raw => exact ⟨hq raw rfl, fun _ => trivial⟩

omit [Fintype A] in
private theorem reportCapAt_RawFrames {P : Frame.{u,0} w → Prop} (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) : (reportCapAt S x C).RawFrames P := by
  unfold reportCapAt
  split <;> trivial

private theorem runCachedPin_RawFrames {P : Frame.{u,0} w → Prop} (S : Frame.{u,0} w)
    (q : Query S.D) (cache : PinCache S)
    (hq : ∀ raw, FiniteDecisionSpec.queryFrame S q = some raw → P raw) :
    (runCachedPin S q cache).RawFrames P := by
  unfold runCachedPin
  split
  · trivial
  · split
    · trivial
    · apply Script.RawFrames.bind
      · trivial
      · exact fun _ => (request_RawFrames _ hq).bind (fun _ => trivial)

private theorem completeClassPins_RawFrames {P : Frame.{u,0} w → Prop}
    (S : Frame.{u,0} w) {d : Nat} (rec : FailedPin S.D d) (cache : PinCache S)
    (hq : ∀ a raw, FiniteDecisionSpec.queryFrame S (rec.repin a) = some raw → P raw) :
    (completeClassPins S rec cache).RawFrames P := by
  unfold completeClassPins
  apply Script.RawFrames.bind
  · trivial
  intro _
  apply Script.RawFrames.bind
  swap
  · intro _
    trivial
  apply Script.RawFrames.foldlM
  rintro ⟨allowed, seen⟩ a
  apply (runCachedPin_RawFrames S (rec.repin a) seen (hq a)).bind
  rintro ⟨b, next⟩
  apply Script.RawFrames.bind
  · trivial
  · intro _
    trivial

private theorem scanClassPins_RawFrames {P : Frame.{u,0} w → Prop}
    (S : Frame.{u,0} w) (d componentRoot : Nat) (pins : List (IrreducibilityQueriesSpec.Pin S.D d))
    (h : ∀ p ∈ pins, ∀ rec, preparePin S.vars S.tables p = some rec →
      ∀ a raw, FiniteDecisionSpec.queryFrame S (rec.repin a) = some raw → P raw)
    (cache : PinCache S) : (scanClassPins S d componentRoot pins cache).RawFrames P := by
  induction pins generalizing cache with
  | nil => trivial
  | cons p ps ih =>
    have tail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [scanClassPins]
    split
    · exact tail cache
    · rename_i rec hr
      have recShape := h p (by simp) rec hr
      apply (runCachedPin_RawFrames S (rec.repin rec.value) cache (recShape rec.value)).bind
      rintro ⟨b, next⟩
      apply Script.RawFrames.bind
      · trivial
      intro _
      cases b
      · exact (completeClassPins_RawFrames S rec next recShape).bind fun _ => trivial
      · exact tail next

private theorem scanComponents_RawFrames {P : Frame.{u,0} w → Prop}
    (S : Frame.{u,0} w) (roots : List S.Variable)
    (h : ∀ root ∈ roots,
      let C := testComponent S root
      ∀ (p : IrreducibilityQueriesSpec.Pin C.D (Fintype.card A)) rec,
        preparePin C.vars C.tables p = some rec → ∀ a raw,
        FiniteDecisionSpec.queryFrame C (rec.repin a) = some raw → P raw) :
    (scanComponents S roots).RawFrames P := by
  induction roots with
  | nil => trivial
  | cons root roots ih =>
    rw [scanComponents]
    apply (scanClassPins_RawFrames _ _ _ _ (fun p _ => h root (by simp) p) []).bind
    rintro (_ | ⟨x, allowed⟩)
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    · exact (reportCapAt_RawFrames S x.val allowed).bind fun _ => trivial

private theorem scanWeakened_RawFrames {P : Frame.{u,0} w → Prop}
    (S : Frame.{u,0} w) (vars : List S.Variable)
    (h : ∀ x ∈ vars, ∀ a raw, pinAt (allWeakened S) x a = some raw → P raw) :
    (scanWeakened S vars).RawFrames P := by
  induction vars with
  | nil => trivial
  | cons x xs ih =>
    rw [scanWeakened]
    apply Script.RawFrames.bind
    · trivial
    intro _
    apply Script.RawFrames.bind (Script.RawFrames.foldlM _ ?_ _ _)
    · intro allowed
      split
      · exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      · exact (reportCapAt_RawFrames S x allowed).bind fun _ => trivial
    · intro allowed a
      apply Script.RawFrames.bind
      swap
      · intro _
        trivial
      unfold runWeakenedPin
      apply Script.RawFrames.bind
      · trivial
      · intro _
        apply (request_RawFrames _ (h x (by simp) a)).bind
        intro b
        apply Script.RawFrames.bind
        · trivial
        · intro _
          trivial

private theorem stageScript_RawFrames {P : Frame.{u,0} w → Prop}
    (data : FixedData w) (S : Frame.{u,0} w)
    (classes : ∀ root,
      let C := testComponent S root
      ∀ (p : IrreducibilityQueriesSpec.Pin C.D (Fintype.card A)) rec,
        preparePin C.vars C.tables p = some rec → ∀ a raw,
          FiniteDecisionSpec.queryFrame C (rec.repin a) = some raw → P raw)
    (weakened : ∀ x a raw, pinAt (allWeakened S) x a = some raw → P raw) :
    (stageScript data S).RawFrames P := by
  unfold stageScript
  apply Script.RawFrames.bind
  · trivial
  intro _
  split
  · trivial
  · split
    · trivial
    · apply Script.RawFrames.bind
      · trivial
      · intro _
        trivial
    · apply (scanComponents_RawFrames S _ (fun root _ => classes root)).bind
      rintro (_ | out)
      · apply (scanWeakened_RawFrames S _ (fun x _ => weakened x)).bind
        rintro (_ | out)
        · rcases (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true)
            with _ | ⟨x, caps⟩
          · trivial
          · exact (reportCapAt_RawFrames S x caps).bind fun _ => trivial
        · trivial
      · trivial

end QueryShape

section Charge

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem driverField_length (bits : Word) :
    (OracleDriverSpec.field bits).length = 2 * bits.length + 1 := by
  unfold OracleDriverSpec.field
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  congr 1
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem observationCharge_le_fields (os : List OracleDriverSpec.Observation) :
    observationCharge os ≤ 32 * (OracleDriverSpec.observationFields os).length := by
  induction os with
  | nil => simp [observationCharge]
  | cons o os ih =>
    change (16 * (o.word.length + 1) + o.delay + 16) + observationCharge os ≤ _
    simp only [OracleDriverSpec.observationFields, List.length_cons, List.length_append,
      driverField_length, unary, List.length_replicate]
    omega

private theorem monotoneNatEval (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro n m h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (ihp h) (ihq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

/-- An upper bound for one local event, including delivery of the encoded
observation or delivery of a query and invocation of the reply routine. -/
def eventWorkBound {p : Program} (r : Installed p) (size : Nat) : Nat :=
  64 * (size + 1) + r.step.code.time.eval size + r.resume.code.time.eval size

theorem Follows.runs_bound {p : Program} {number : A ≃ Fin (Fintype.card A)}
    {state : Word} {events : Log w} {out : Outcome w}
    (execution : Follows p number state events out) (r : Installed p) (size : Nat)
    (good : Word → Log w → Outcome w → Prop)
    (sizes : ∀ s es o, good s es o → s.length ≤ size ∧
      (transitionWord (p.step s)).length ≤ size)
    (afterObservation : ∀ s saved e es o, good s (e :: es) o →
      p.step s = .continue (eventObservations number e) saved → good saved es o)
    (afterQuery : ∀ s saved raw bit es o, good s (.query raw bit :: es) o →
      p.step s = .query (rawQueryWord number raw) saved → good (p.resume (bit, saved)) es o)
    (start : good state events out) :
    ∃ cost, Runs r number size state events out cost ∧
      cost ≤ (events.length + 1) * eventWorkBound r size := by
  have stepCost (s : Word) (hi : s.length ≤ size)
      (ho : (transitionWord (p.step s)).length ≤ size) :
      routineCharge s (transitionWord (p.step s)) (r.step.work s) ≤
        4 * (size + 1) + r.step.code.time.eval size := by
    have hw : r.step.work s ≤ r.step.code.time.eval size :=
      ((r.step.code.outputsFun s).steps_le_m).trans (monotoneNatEval _ hi)
    unfold routineCharge OracleDriverSpec.callCost
    omega
  induction execution with
  | @finish state out step =>
    obtain ⟨hi, ho⟩ := sizes _ _ _ start
    refine ⟨_, .finish step hi ho, ?_⟩
    have hstep := stepCost state hi ho
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, eventWorkBound]
    omega
  | @observe state saved event tail out localEvent step rest ih =>
    obtain ⟨hi, ho⟩ := sizes _ _ _ start
    obtain ⟨cost, hrun, hcost⟩ := ih (afterObservation _ _ _ _ _ start step)
    refine ⟨_, .observe localEvent step hi ho hrun, ?_⟩
    have hstep := stepCost state hi ho
    have hfields : (OracleDriverSpec.observationFields (eventObservations number event)).length ≤ size := by
      simp only [step, transitionWord, OracleDriverSpec.transitionWord,
        List.length_cons, List.length_append] at ho
      omega
    have hcharge := (observationCharge_le_fields (eventObservations number event)).trans
      (Nat.mul_le_mul_left 32 hfields)
    have head :
        routineCharge state (transitionWord (p.step state)) (r.step.work state) +
          observationCharge (eventObservations number event) ≤ eventWorkBound r size := by
      unfold eventWorkBound
      omega
    simpa only [List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_mul, Nat.one_mul] using Nat.add_le_add head hcost
  | @query state saved raw bit tail out step rest ih =>
    obtain ⟨hi, ho⟩ := sizes _ _ _ start
    have next := afterQuery _ _ _ _ _ _ start step
    have hout := (sizes _ _ _ next).1
    obtain ⟨cost, hrun, hcost⟩ := ih next
    have hencoded := ho
    simp only [step, transitionWord, OracleDriverSpec.transitionWord,
      List.length_cons, List.length_append, driverField_length] at hencoded
    have hraw : (rawQueryWord number raw).length ≤ size := by omega
    have hreply : (OracleDriverSpec.replyArgument (bit, saved)).length ≤ size := by
      simp only [OracleDriverSpec.replyArgument, List.length_cons]
      omega
    refine ⟨_, .query step hi ho hraw hreply hrun, ?_⟩
    have hstep := stepCost state hi ho
    have hw : r.resume.work (bit, saved) ≤ r.resume.code.time.eval size :=
      ((r.resume.code.outputsFun (bit, saved)).steps_le_m).trans (monotoneNatEval _ hreply)
    have hresume : routineCharge (OracleDriverSpec.replyArgument (bit, saved))
        (p.resume (bit, saved)) (r.resume.work (bit, saved)) ≤
        4 * (size + 1) + r.resume.code.time.eval size := by
      unfold routineCharge OracleDriverSpec.callCost
      omega
    have head :
        routineCharge state (transitionWord (p.step state)) (r.step.work state) +
          16 * ((rawQueryWord number raw).length + 1) +
          routineCharge (OracleDriverSpec.replyArgument (bit, saved))
            (p.resume (bit, saved)) (r.resume.work (bit, saved)) ≤ eventWorkBound r size := by
      unfold eventWorkBound
      omega
    simpa only [List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_mul, Nat.one_mul] using Nat.add_le_add head hcost


/-- The local invocation bound obtained by composing the retained routine
bounds with the word-size bound. -/
noncomputable def invocationWorkBound {p : Program} (r : Installed p)
    (sizes steps : Polynomial Nat) : Polynomial Nat :=
  r.start.code.time + Polynomial.C 4 * (sizes + 1) +
    steps * (Polynomial.C 64 * (sizes + 1) +
      r.step.code.time.comp sizes + r.resume.code.time.comp sizes)

theorem Follows.polynomial_run {p : Program} {number : A ≃ Fin (Fintype.card A)}
    {entry : Word} {events : Log w} {out : Outcome w}
    (execution : Follows p number (p.start entry) events out)
    (r : Installed p) (sizes steps : Polynomial Nat)
    (good : Word → Log w → Outcome w → Prop)
    (entrySize : entry.length ≤ sizes.eval entry.length)
    (stepBound : events.length + 1 ≤ steps.eval entry.length)
    (wordBounds : ∀ s es o, good s es o → s.length ≤ sizes.eval entry.length ∧
      (transitionWord (p.step s)).length ≤ sizes.eval entry.length)
    (afterObservation : ∀ s saved e es o, good s (e :: es) o →
      p.step s = .continue (eventObservations number e) saved → good saved es o)
    (afterQuery : ∀ s saved raw bit es o, good s (.query raw bit :: es) o →
      p.step s = .query (rawQueryWord number raw) saved → good (p.resume (bit, saved)) es o)
    (start : good (p.start entry) events out) :
    (p.start entry).length ≤ sizes.eval entry.length ∧
      ∃ cost, Runs r number (sizes.eval entry.length) (p.start entry) events out cost ∧
        routineCharge entry (p.start entry) (r.start.work entry) + cost ≤
          (invocationWorkBound r sizes steps).eval entry.length := by
  have startSize := (wordBounds _ _ _ start).1
  refine ⟨startSize, ?_⟩
  obtain ⟨cost, runs, hcost⟩ :=
    execution.runs_bound r _ good wordBounds afterObservation afterQuery start
  refine ⟨cost, runs, ?_⟩
  have hw : r.start.work entry ≤ r.start.code.time.eval entry.length :=
    (r.start.code.outputsFun entry).steps_le_m
  have startCost : routineCharge entry (p.start entry) (r.start.work entry) ≤
      r.start.code.time.eval entry.length + 4 * (sizes.eval entry.length + 1) := by
    unfold routineCharge OracleDriverSpec.callCost
    omega
  have paid := Nat.add_le_add startCost
    (hcost.trans (Nat.mul_le_mul_right (eventWorkBound r (sizes.eval entry.length)) stepBound))
  simpa only [invocationWorkBound, eventWorkBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_comp] using paid

end Charge

section Payload

open IrreducibilityQueriesSpec (projectTable)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem preparedClassQueryShape (capShape : FrameEncodingSpec.CapShape (w := w))
    (S : Frame.{u,0} w) {d k : Nat} (hS : arityBounded k S)
    (p : IrreducibilityQueriesSpec.Pin S.D d) (rec : FailedPin S.D d)
    (prep : preparePin S.vars S.tables p = some rec)
    (a : S.D rec.tested.val) (raw : Frame.{u,0} w)
    (h : queryFrame S (rec.repin a) = some raw) :
    arityBounded k raw ∧ Fintype.card raw.Variable ≤ Fintype.card S.Variable ∧
      raw.tables.length = S.tables.length := by
  dsimp [preparePin] at prep
  split at prep
  · cases prep
    let U := IrreducibilityQueriesSpec.reached (IrreducibilityQueriesSpec.run S.vars S.tables p.1)
    let R := S.retained (fun x : U => x.val) (S.tables.map (projectTable U))
    have hR : arityBounded k R := by
      intro T hT
      change T ∈ S.tables.map (projectTable U) at hT
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
      exact (Finset.card_subtype _ _).le.trans ((Finset.card_filter_le _ _).trans (hS T' hT'))
    have cap := capShape R raw _ k h hR
    exact ⟨cap.1, cap.2.2.le.trans (by
      change Fintype.card ↥U ≤ Fintype.card S.Variable
      rw [Fintype.card_coe]
      exact Finset.card_le_univ _), by
        rw [cap.2.1]
        exact List.length_map _⟩
  · cases prep

private theorem classQueryShape (capShape : FrameEncodingSpec.CapShape (w := w))
    (componentShape : FrameEncodingSpec.ComponentShape (w := w))
    (S : Frame.{u,0} w) {d k : Nat} (hS : arityBounded k S) (x : S.Variable)
    (p : IrreducibilityQueriesSpec.Pin (testComponent S x).D d)
    (rec : FailedPin (testComponent S x).D d)
    (prep : preparePin (testComponent S x).vars (testComponent S x).tables p = some rec)
    (a : (testComponent S x).D rec.tested.val) (raw : Frame.{u,0} w)
    (h : queryFrame (testComponent S x) (rec.repin a) = some raw) :
    arityBounded k raw ∧ Fintype.card raw.Variable ≤ Fintype.card S.Variable ∧
      raw.tables.length = S.tables.length := by
  have comp := componentShape S x k hS
  have query := preparedClassQueryShape capShape (testComponent S x) comp.1 p rec prep a raw h
  exact ⟨query.1, query.2.1.trans comp.2.1, query.2.2.trans comp.2.2⟩

private theorem weakenedQueryShape (capShape : FrameEncodingSpec.CapShape (w := w))
    (weakeningShape : FrameEncodingSpec.WeakeningShape (w := w))
    (S : Frame.{u,0} w) {k : Nat} (hS : arityBounded k S) (hd : 0 < Fintype.card A)
    (x : (allWeakened S).Variable) (a : (allWeakened S).D x) (raw : Frame.{u,0} w)
    (h : pinAt (allWeakened S) x a = some raw) :
    arityBounded k raw ∧ Fintype.card raw.Variable = Fintype.card S.Variable ∧
      raw.tables.length ≤ S.tables.length * 2 ^ (Fintype.card A ^ k) := by
  have weakened := weakeningShape S k hd hS
  have cap := capShape (allWeakened S) raw _ k h weakened.1
  exact ⟨cap.1, cap.2.2.trans weakened.2.1, cap.2.1.le.trans weakened.2.2⟩

theorem frameWord_tables_le (S : Frame.{u,0} w) (number : A ≃ Fin (Fintype.card A)) :
    S.tables.length ≤ (FrameEncodingSpec.frameWord number S).length := by
  simp only [FrameEncodingSpec.frameWord, FrameEncodingSpec.writeRecord, FrameEncodingSpec.writeList,
    FrameEncodingSpec.recordOf, List.length_append, List.length_map, unary, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

omit [LinearOrder A] in
private theorem emptyCarrier_baseCase_some (S : Frame.{u,0} w) (hd : Fintype.card A = 0) :
    ∃ b, S.baseCase = some b := by
  have h : S.maximumSize ≤ 1 := by
    unfold Frame.maximumSize
    apply Finset.sup_le
    intro x hx
    have := Finset.card_le_univ (S.domains x)
    omega
  by_cases e : S.tables.isEmpty
  · simp [Frame.baseCase, e]
  · simp [Frame.baseCase, e, h]


private theorem capAt_rawCap (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x))
    {raw : Frame.{u,0} w} (h : capAt S x C = some raw) :
    ∃ caps : ∀ y, Finset (S.D y), S.cap caps = some raw := by
  unfold capAt at h
  split at h
  · exact ⟨_, h⟩
  · contradiction

private theorem recordBound_mono (d k : Nat) {n n' t t' : Nat}
    (hn : n ≤ n') (ht : t ≤ t') :
    FrameEncodingSpec.recordBound d k n t ≤ FrameEncodingSpec.recordBound d k n' t' := by
  dsimp [FrameEncodingSpec.recordBound]
  gcongr

/-- Upper bound on the encoding of a frame reached by a prefix transition,
including one tag of at most three bits. -/
noncomputable def framePayloadBound (d k : Nat) : Polynomial Nat :=
  let n := Polynomial.X
  let t := Polynomial.C (2 ^ (d ^ k)) * n
  let v : Nat → Nat := fun l => l + 1 + l * d
  3 + (n + 1 + n * Polynomial.C (v d) + (t + 1) +
    t * (Polynomial.C (k + 1) + Polynomial.C k * (n + 1) +
      Polynomial.C (d ^ k + 1) + Polynomial.C (d ^ k * v k)))

theorem eval_framePayloadBound (d k n : Nat) :
    (framePayloadBound d k).eval n =
      3 + FrameEncodingSpec.recordBound d k n (2 ^ (d ^ k) * n) := by
  simp [framePayloadBound, FrameEncodingSpec.recordBound]

private theorem framePayload_le (rawSize : FrameEncodingSpec.RawSizeBound (w := w))
    (number : A ≃ Fin (Fintype.card A)) {k n : Nat} {raw : Frame.{u,0} w}
    (hd : 0 < Fintype.card A) (hraw : arityBounded k raw)
    (hvars : Fintype.card raw.Variable ≤ n)
    (htables : raw.tables.length ≤ 2 ^ (Fintype.card A ^ k) * n) :
    3 + (FrameEncodingSpec.frameWord number raw).length ≤
      (framePayloadBound (Fintype.card A) k).eval n := by
  rw [eval_framePayloadBound]
  exact Nat.add_le_add_left ((rawSize number raw k hd hraw).trans
    (recordBound_mono _ _ hvars htables)) _

private theorem tableCount_le (d k t n : Nat) (ht : t ≤ n) :
    t ≤ 2 ^ (d ^ k) * n := by
  have hb : 1 ≤ 2 ^ (d ^ k) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  simpa using Nat.mul_le_mul hb ht

private def _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.AllResults {X : Type*} (P : X → Prop) : Script w X → Prop
  | .done result => P result
  | .observe _ _ next => next.AllResults P
  | .ask _ next => ∀ b, (next b).AllResults P

omit [Fintype A] [LinearOrder A] in
private theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.AllResults.bind {X Y : Type*} {P : Y → Prop}
    {p : Script w X} {k : X → Script w Y} (hk : ∀ x, (k x).AllResults P) :
    (p.bind k).AllResults P := by
  induction p with
  | done x => exact hk x
  | observe _ _ _ ih => exact ih
  | ask _ _ ih => exact ih

omit [Fintype A] [LinearOrder A] in
private theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.AllResults.bind_of {X Y : Type*} {Q : X → Prop} {P : Y → Prop}
    {p : Script w X} {k : X → Script w Y} (hp : p.AllResults Q)
    (hk : ∀ x, Q x → (k x).AllResults P) : (p.bind k).AllResults P := by
  induction p with
  | done x => exact hk x hp
  | observe _ _ _ ih => exact ih hp
  | ask _ _ ih => exact fun b => ih b (hp b)

omit [Fintype A] [LinearOrder A] in
private theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.AllResults.runOrdinal {X : Type*} {P : X → Prop} {p : Script w X}
    (hp : p.AllResults P) (replies : Nat → Bool) (cursor : Nat) :
    P (p.runOrdinal replies cursor).1 := by
  induction p generalizing cursor with
  | done x => exact hp
  | observe _ _ _ ih => exact ih hp cursor
  | ask _ _ ih => exact ih (replies cursor) (hp (replies cursor)) (cursor + 1)

private def CapResult (S : Frame.{u,0} w) : Option (Frame.{u,0} w) → Prop
  | none => True
  | some raw => ∃ caps : ∀ y, Finset (S.D y), S.cap caps = some raw

private theorem capResult_cap (S : Frame.{u,0} w) (caps : ∀ y, Finset (S.D y)) :
    CapResult S (S.cap caps) := by
  cases h : S.cap caps with
  | none => trivial
  | some raw => exact ⟨caps, h⟩

private theorem capResult_capAt (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    CapResult S (capAt S x C) := by
  cases h : capAt S x C with
  | none => trivial
  | some raw => exact capAt_rawCap S x C h

private def ScanResult (S : Frame.{u,0} w) : Option (Option (Frame.{u,0} w)) → Prop
  | none => True
  | some result => CapResult S result

private theorem scanComponents_allResults (S : Frame.{u,0} w) (roots : List S.Variable) :
    (scanComponents S roots).AllResults (ScanResult S) := by
  induction roots with
  | nil => trivial
  | cons root roots ih =>
    rw [scanComponents]
    apply Script.AllResults.bind
    rintro (_ | ⟨x, allowed⟩)
    · exact ih
    · apply Script.AllResults.bind
      intro _
      exact capResult_capAt S x.val allowed

private theorem scanWeakened_allResults (S : Frame.{u,0} w) (vars : List S.Variable) :
    (scanWeakened S vars).AllResults (ScanResult S) := by
  induction vars with
  | nil => trivial
  | cons x xs ih =>
    rw [scanWeakened]
    apply Script.AllResults.bind
    intro _
    apply Script.AllResults.bind
    intro allowed
    split
    · exact ih
    · apply Script.AllResults.bind
      intro _
      exact capResult_capAt S x allowed

private def OutcomeShape (S : Frame.{u,0} w) : Outcome w → Prop
  | .answer _ => True
  | .affine T => T = S
  | .restart raw => CapResult S (some raw)

private theorem restartOutcome_shape (S : Frame.{u,0} w) (result : Option (Frame.{u,0} w))
    (h : CapResult S result) : OutcomeShape S (restartOutcome result) := by
  cases result <;> exact h

private theorem stageScript_allResults (data : FixedData w) (S : Frame.{u,0} w) :
    (stageScript data S).AllResults (OutcomeShape S) := by
  unfold stageScript
  apply Script.AllResults.bind
  intro _
  split
  · trivial
  · split
    · trivial
    · apply Script.AllResults.bind
      intro _
      exact restartOutcome_shape S _ (capResult_cap S _)
    · apply (scanComponents_allResults S _).bind_of
      intro result hresult
      cases result with
      | some out => exact restartOutcome_shape S out hresult
      | none =>
        apply (scanWeakened_allResults S _).bind_of
        intro result hresult
        cases result with
        | some out => exact restartOutcome_shape S out hresult
        | none =>
          rcases (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true)
            with _ | ⟨x, caps⟩
          · rfl
          · apply Script.AllResults.bind
            intro _
            exact restartOutcome_shape S _ (capResult_capAt S x caps)

private theorem emptyCarrier_referenceRun (data : FixedData w) (S : Frame.{u,0} w)
    (replies : Nat → Bool) (hd : Fintype.card A = 0) :
    ∃ b, referenceRun data S replies = (.answer b, [.stage S]) := by
  obtain ⟨b, hb⟩ := emptyCarrier_baseCase_some S hd
  refine ⟨b, ?_⟩
  simp only [referenceRun, stageScript, hb, report, Script.bind, Script.runOrdinal]
  rfl

theorem referenceOutcomeWord_length_le (capShape : FrameEncodingSpec.CapShape (w := w))
    (rawSize : FrameEncodingSpec.RawSizeBound (w := w))
    (data : FixedData w) (S : Frame.{u,0} w) (hS : arityBounded data.arityBound S)
    (number : A ≃ Fin (Fintype.card A)) (replies : Nat → Bool) :
    (outcomeWord number (referenceRun data S replies).1).length ≤
      (framePayloadBound (Fintype.card A) data.arityBound).eval
        (FrameEncodingSpec.frameWord number S).length := by
  have hn := frameWord_vars_le S number
  have ht := tableCount_le (Fintype.card A) data.arityBound _ _ (frameWord_tables_le S number)
  have hb : 3 ≤ (framePayloadBound (Fintype.card A) data.arityBound).eval
      (FrameEncodingSpec.frameWord number S).length := by
    rw [eval_framePayloadBound]
    omega
  have answer (b : Bool) : (outcomeWord number (Outcome.answer (w := w) b)).length = 2 := rfl
  by_cases hd : 0 < Fintype.card A
  · have hs : OutcomeShape S (referenceRun data S replies).1 :=
      (stageScript_allResults data S).runOrdinal replies 0
    cases eq : (referenceRun data S replies).1 with
    | answer b => simpa only [answer] using (by omega : 2 ≤ _)
    | affine T =>
      rw [eq] at hs
      change T = S at hs
      subst T
      have h := framePayload_le rawSize number hd hS hn ht
      simp [outcomeWord]
      omega
    | restart T =>
      rw [eq] at hs
      obtain ⟨caps, hc⟩ := hs
      obtain ⟨hT, hTs, hTv⟩ := capShape S T caps data.arityBound hc hS
      have h := framePayload_le rawSize number hd hT (hTv.le.trans hn) (hTs.le.trans ht)
      simp [outcomeWord]
      omega
  · obtain ⟨b, hrun⟩ := emptyCarrier_referenceRun data S replies (by omega)
    simp only [hrun, answer]
    omega

omit [Fintype A] [LinearOrder A] in
private theorem Script.RawFrames.of_mem_ordinal {X : Type*} {P : Frame.{u,0} w → Prop}
    {s : Script w X} (h : s.RawFrames P) (replies : Nat → Bool) (cursor : Nat)
    {raw : Frame.{u,0} w} {bit : Bool}
    (hm : Event.query raw bit ∈ (s.runOrdinal replies cursor).2) : P raw := by
  induction s generalizing cursor with
  | done _ => simp [Script.runOrdinal] at hm
  | observe e localEvent next ih =>
    change Event.query raw bit ∈ e :: (next.runOrdinal replies cursor).2 at hm
    rcases List.mem_cons.mp hm with eq | tail
    · exact False.elim (localEvent raw bit eq.symm)
    · exact ih h cursor tail
  | ask frame next ih =>
    change Event.query raw bit ∈ .query frame (replies cursor) ::
      ((next (replies cursor)).runOrdinal replies (cursor + 1)).2 at hm
    rcases List.mem_cons.mp hm with eq | tail
    · cases eq
      exact h.1
    · exact ih (replies cursor) (h.2 _) (cursor + 1) tail

theorem referenceQuery_length_le (capShape : FrameEncodingSpec.CapShape (w := w))
    (componentShape : FrameEncodingSpec.ComponentShape (w := w))
    (weakeningShape : FrameEncodingSpec.WeakeningShape (w := w))
    (rawSize : FrameEncodingSpec.RawSizeBound (w := w))
    (data : FixedData w) (S : Frame.{u,0} w) (hS : arityBounded data.arityBound S)
    (number : A ≃ Fin (Fintype.card A)) (replies : Nat → Bool)
    {raw : Frame.{u,0} w} {b : Bool} (h : Event.query raw b ∈ (referenceRun data S replies).2) :
    (rawQueryWord number raw).length ≤
      (framePayloadBound (Fintype.card A) data.arityBound).eval
        (FrameEncodingSpec.frameWord number S).length := by
  by_cases hd : 0 < Fintype.card A
  · let k := data.arityBound
    let n := (FrameEncodingSpec.frameWord number S).length
    let P := fun (R : Frame.{u,0} w) =>
      arityBounded k R ∧ Fintype.card R.Variable ≤ n ∧
        R.tables.length ≤ 2 ^ (Fintype.card A ^ k) * n
    have shape : (stageScript data S).RawFrames P := by
      apply stageScript_RawFrames
      · intro x
        dsimp only
        intro p rec prep a R hR
        obtain ⟨ha, hv, ht⟩ := classQueryShape capShape componentShape S hS x p rec prep a R hR
        exact ⟨ha, hv.trans (frameWord_vars_le S number),
          tableCount_le _ _ _ _ (ht.le.trans (frameWord_tables_le S number))⟩
      · intro x a R hR
        obtain ⟨ha, hv, ht⟩ := weakenedQueryShape capShape weakeningShape S hS hd x a R hR
        rw [Nat.mul_comm] at ht
        exact ⟨ha, hv.le.trans (frameWord_vars_le S number),
          ht.trans (Nat.mul_le_mul_left _ (frameWord_tables_le S number))⟩
    obtain ⟨ha, hv, ht⟩ := Script.RawFrames.of_mem_ordinal shape replies 0 h
    have fit := framePayload_le rawSize number hd ha hv ht
    dsimp [n, k] at fit
    simp only [rawQueryWord, List.length_append, List.length_cons, List.length_nil]
    omega
  · obtain ⟨bit, hrun⟩ := emptyCarrier_referenceRun data S replies (by omega)
    simp [hrun] at h

private def ObservationShape (entry : Frame.{u,0} w) (n : Nat) : Event w → Prop
  | .query _ _ => True
  | .stage S => S = entry
  | .classPins i count | .weakenedPins i count => i ≤ n ∧ count ≤ Fintype.card A
  | .pinReply _ _ => True
  | .classPinReply root seed labels tested _ _ =>
    root ≤ n ∧ seed ≤ n ∧ tested ≤ n ∧ labels.length ≤ Fintype.card A ∧
      (∀ l ∈ labels, l ≤ Fintype.card A)
  | .closure caps _ delay =>
    caps.length ≤ n ∧ (∀ cap ∈ caps, cap.length ≤ Fintype.card A) ∧
      delay ≤ n * Fintype.card A ^ m

private def _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.LocalEvents {X : Type*} (P : Event w → Prop) : Script w X → Prop
  | .done _ => True
  | .observe event _ next => P event ∧ next.LocalEvents P
  | .ask _ next => ∀ b, (next b).LocalEvents P

omit [Fintype A] [LinearOrder A] in
private theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.LocalEvents.bind {X Y : Type*} {P : Event w → Prop}
    {p : Script w X} {k : X → Script w Y} (hp : p.LocalEvents P)
    (hk : ∀ x, (k x).LocalEvents P) : (p.bind k).LocalEvents P := by
  induction p with
  | done x => exact hk x
  | observe event localEvent next ih => exact ⟨hp.1, ih hp.2⟩
  | ask raw next ih => exact fun b => ih b (hp b)

omit [Fintype A] [LinearOrder A] in
private theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.LocalEvents.foldlM {X Y : Type*} {P : Event w → Prop}
    (step : X → Y → Script w X) (hs : ∀ x y, (step x y).LocalEvents P) (xs : List Y) (x : X) :
    (xs.foldlM step x).LocalEvents P := by
  induction xs generalizing x with
  | nil => trivial
  | cons a xs ih => exact (hs x a).bind ih

omit [Fintype A] [LinearOrder A] in
private theorem _root_.TopicsUA.CSP.ConsistencyStageSpec.Script.LocalEvents.of_mem_ordinal {X : Type*} {P : Event w → Prop}
    (query : ∀ raw b, P (.query raw b)) {s : Script w X}
    (h : s.LocalEvents P) (replies : Nat → Bool) (cursor : Nat)
    {event : Event w} (mem : event ∈ (s.runOrdinal replies cursor).2) : P event := by
  induction s generalizing cursor with
  | done x => simp [Script.runOrdinal] at mem
  | observe e localEvent next ih =>
    change event ∈ e :: (next.runOrdinal replies cursor).2 at mem
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq ▸ h.1
    · exact ih h.2 cursor tail
  | ask raw next ih =>
    change event ∈ .query raw (replies cursor) ::
      ((next (replies cursor)).runOrdinal replies (cursor + 1)).2 at mem
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq ▸ query raw (replies cursor)
    · exact ih (replies cursor) (h (replies cursor)) (cursor + 1) tail

omit [Fintype A] [LinearOrder A] in
private theorem request_LocalEvents {P : Event w → Prop} (q : Option (Frame.{u,0} w)) :
    (requestScript q).LocalEvents P := by
  cases q with
  | none => trivial
  | some raw => exact fun _ => trivial

omit [Fintype A] [LinearOrder A] in
private theorem report_LocalEvents {P : Event w → Prop} {event : Event w}
    {localEvent : ∀ raw reply, event ≠ .query raw reply} (h : P event) :
    (report event localEvent).LocalEvents P := ⟨h, trivial⟩

private theorem closureMasks_shape (S : Frame.{u,0} w) {n : Nat}
    (hS : Fintype.card S.Variable ≤ n) (C : ∀ x, Finset (S.D x)) :
    let masks := S.vars.map fun x => (S.values x).filterMap fun a =>
      if a ∈ C x then some a.val else none
    masks.length ≤ n ∧ (∀ cap ∈ masks, cap.length ≤ Fintype.card A) := by
  dsimp only
  refine ⟨by simpa only [List.length_map, vars_length_eq] using hS, ?_⟩
  intro cap hcap
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcap
  exact (List.length_filterMap_le _ _).trans (pinFamilySize_le S x)

omit [LinearOrder A] in
private theorem capTupleCount_le (S : Frame.{u,0} w) (x : S.Variable)
    (C : Finset (S.D x)) : C.card ^ m ≤ Fintype.card A ^ m := by
  have h1 : C.card ≤ Fintype.card (S.D x) := Finset.card_le_univ _
  have h2 : Fintype.card (S.D x) ≤ Fintype.card A := by
    change Fintype.card ↥(S.domains x) ≤ Fintype.card A
    rw [Fintype.card_coe]
    exact Finset.card_le_univ _
  exact Nat.pow_le_pow_left (h1.trans h2) m

private theorem reportCap_LocalEvents {entry : Frame.{u,0} w} {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n) (C : ∀ x, Finset (S.D x)) :
    (reportCap S C).LocalEvents (ObservationShape entry n) := by
  apply report_LocalEvents
  obtain ⟨hlen, hcaps⟩ := closureMasks_shape S hS C
  refine ⟨hlen, hcaps, ?_⟩
  calc
    (∑ x, (C x).card ^ m) ≤ ∑ _ : S.Variable, Fintype.card A ^ m :=
      Finset.sum_le_sum fun x _ => capTupleCount_le S x (C x)
    _ = Fintype.card S.Variable * Fintype.card A ^ m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hS

private theorem reportCapAt_LocalEvents {entry : Frame.{u,0} w} {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n) (x : S.Variable)
    (C : Finset (S.D x)) : (reportCapAt S x C).LocalEvents (ObservationShape entry n) := by
  unfold reportCapAt
  split
  · apply report_LocalEvents
    obtain ⟨hlen, hcaps⟩ := closureMasks_shape S hS
      (fun y => if e : x = y then e ▸ C else Finset.univ)
    refine ⟨hlen, hcaps, (capTupleCount_le S x C).trans ?_⟩
    have hn : 1 ≤ n := (Fintype.card_pos_iff.mpr ⟨x⟩).trans_le hS
    simpa using Nat.mul_le_mul_right (Fintype.card A ^ m) hn
  · trivial

private theorem runCachedPin_LocalEvents {entry : Frame.{u,0} w} {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n) (q : Query S.D) (cache : PinCache S) :
    (runCachedPin S q cache).LocalEvents (ObservationShape entry n) := by
  unfold runCachedPin
  split
  · trivial
  · split
    · trivial
    · let C := S.retained (fun x : q.retained => x.val) q.tables
      have hC : Fintype.card C.Variable ≤ n := by
        change Fintype.card ↥q.retained ≤ n
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ _).trans hS
      exact (reportCap_LocalEvents C hC _).bind fun _ =>
        (request_LocalEvents _).bind fun _ => trivial

private theorem reportFamily_LocalEvents {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n) (x : S.Variable) :
    (S.vars.idxOf x ≤ n) ∧ (S.values x).length ≤ Fintype.card A := by
  have hidx : S.vars.idxOf x ≤ S.vars.length := List.idxOf_le_length
  exact ⟨hidx.trans (by simpa only [vars_length_eq] using hS), pinFamilySize_le S x⟩

private theorem completeClassPins_LocalEvents {entry : Frame.{u,0} w} {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n)
    {d : Nat} (rec : FailedPin S.D d) (cache : PinCache S) :
    (completeClassPins S rec cache).LocalEvents (ObservationShape entry n) := by
  unfold completeClassPins
  apply Script.LocalEvents.bind
  · apply report_LocalEvents
    exact reportFamily_LocalEvents S hS _
  intro _
  apply Script.LocalEvents.bind
  swap
  · intro _
    trivial
  apply Script.LocalEvents.foldlM
  rintro ⟨allowed, seen⟩ a
  apply (runCachedPin_LocalEvents S hS (rec.repin a) seen).bind
  rintro ⟨b, next⟩
  apply (report_LocalEvents (by trivial)).bind
  intro _
  trivial

private theorem scanClassPins_LocalEvents {entry : Frame.{u,0} w} {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n)
    (d componentRoot : Nat) (hd : d ≤ Fintype.card A) (hroot : componentRoot ≤ n)
    (pins : List (IrreducibilityQueriesSpec.Pin S.D d)) (cache : PinCache S) :
    (scanClassPins S d componentRoot pins cache).LocalEvents (ObservationShape entry n) := by
  induction pins generalizing cache with
  | nil => trivial
  | cons p ps ih =>
    rw [scanClassPins]
    split
    · exact ih cache
    · rename_i rec hr
      apply (runCachedPin_LocalEvents S hS (rec.repin rec.value) cache).bind
      rintro ⟨ok, next⟩
      apply Script.LocalEvents.bind
      · apply report_LocalEvents
        have hseed := reportFamily_LocalEvents S hS p.1.1
        have htested := reportFamily_LocalEvents S hS p.2.1
        refine ⟨hroot, hseed.1, htested.1, by simpa only [List.length_map] using hseed.2, ?_⟩
        intro label hl
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
        exact (Nat.le_of_lt_succ (p.1.2 a).isLt).trans hd
      · intro _
        cases ok
        · exact (completeClassPins_LocalEvents S hS rec next).bind fun _ => trivial
        · exact ih next

private theorem scanComponents_LocalEvents {entry : Frame.{u,0} w} {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n)
    (hC : ∀ root, Fintype.card (testComponent S root).Variable ≤ n) (roots : List S.Variable) :
    (scanComponents S roots).LocalEvents (ObservationShape entry n) := by
  induction roots with
  | nil => trivial
  | cons root roots ih =>
    rw [scanComponents]
    have hroot := (reportFamily_LocalEvents S hS root).1
    apply (scanClassPins_LocalEvents _ (hC root) _ _ le_rfl hroot _ []).bind
    rintro (_ | ⟨x, allowed⟩)
    · exact ih
    · exact (reportCapAt_LocalEvents S hS x.val allowed).bind fun _ => trivial

private theorem scanWeakened_LocalEvents {entry : Frame.{u,0} w} {n : Nat}
    (S : Frame.{u,0} w) (hS : Fintype.card S.Variable ≤ n) (vars : List S.Variable) :
    (scanWeakened S vars).LocalEvents (ObservationShape entry n) := by
  induction vars with
  | nil => trivial
  | cons x xs ih =>
    rw [scanWeakened]
    apply Script.LocalEvents.bind
    · apply report_LocalEvents
      exact reportFamily_LocalEvents S hS x
    intro _
    apply Script.LocalEvents.bind (Script.LocalEvents.foldlM _ ?_ _ _)
    · intro allowed
      split
      · exact ih
      · exact (reportCapAt_LocalEvents S hS x allowed).bind fun _ => trivial
    · intro allowed a
      apply Script.LocalEvents.bind
      swap
      · intro _
        trivial
      unfold runWeakenedPin
      apply Script.LocalEvents.bind
      · exact reportCap_LocalEvents (allWeakened S) hS _
      · intro _
        apply (request_LocalEvents _).bind
        intro b
        exact (report_LocalEvents (by trivial)).bind fun _ => trivial

private theorem stageScript_LocalEvents (data : FixedData w) (S : Frame.{u,0} w)
    {n : Nat} (hS : Fintype.card S.Variable ≤ n)
    (hC : ∀ root, Fintype.card (testComponent S root).Variable ≤ n) :
    (stageScript data S).LocalEvents (ObservationShape S n) := by
  unfold stageScript
  apply Script.LocalEvents.bind
  · exact report_LocalEvents rfl
  intro _
  split
  · trivial
  · split
    · trivial
    · exact (reportCap_LocalEvents S hS _).bind fun _ => trivial
    · apply (scanComponents_LocalEvents S hS hC _).bind
      rintro (_ | out)
      · apply (scanWeakened_LocalEvents S hS _).bind
        rintro (_ | out)
        · rcases (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true)
            with _ | ⟨x, caps⟩
          · trivial
          · exact (reportCapAt_LocalEvents S hS x caps).bind fun _ => trivial
        · trivial
      · trivial


private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private theorem observationFields_single_length (o : OracleDriverSpec.Observation) :
    (OracleDriverSpec.observationFields [o]).length = 2 * o.word.length + o.delay + 4 := by
  simp only [OracleDriverSpec.observationFields, List.length_cons, List.length_nil,
    List.length_append, driverField_length, unary_length]
  omega

private theorem observationFields_pair_length (o p : OracleDriverSpec.Observation) :
    (OracleDriverSpec.observationFields [o, p]).length =
      2 * o.word.length + o.delay + 2 * p.word.length + p.delay + 7 := by
  simp only [OracleDriverSpec.observationFields, List.length_cons, List.length_nil,
    List.length_append, driverField_length, unary_length]
  omega

private theorem writeList_length_le {X : Type*} (write : X → Word) (xs : List X) (k : Nat)
    (h : ∀ x ∈ xs, (write x).length ≤ k) :
    (FrameEncodingSpec.writeList write xs).length ≤ xs.length + 1 + xs.length * k := by
  simp only [FrameEncodingSpec.writeList, List.length_append, unary_length]
  exact Nat.add_le_add_left (length_flatMap_le xs write k h) _

/-- The tagged observations include unary index, count, and work fields. -/
noncomputable def observationPayloadBound (d m : Nat) : Polynomial Nat :=
  let n := Polynomial.X
  let caps := n + 1 + n * Polynomial.C (d + 1 + d * (d + 1))
  4 + 2 * (n + 3) + 2 * (5 + n + Polynomial.C d) + 2 * Polynomial.C (5 + d) +
    (2 * (3 + caps) + n * Polynomial.C (d ^ m) + 16) +
    2 * (8 + 3 * n + Polynomial.C (d + 1 + d * (d + 1) + d))

private theorem eval_observationPayloadBound (d m n : Nat) :
    (observationPayloadBound d m).eval n =
      4 + 2 * (n + 3) + 2 * (5 + n + d) + 2 * (5 + d) +
        (2 * (3 + (n + 1 + n * (d + 1 + d * (d + 1)))) + n * d ^ m + 16) +
        2 * (8 + 3 * n + (d + 1 + d * (d + 1) + d)) := by
  simp [observationPayloadBound]

private theorem observationShape_length_le (number : A ≃ Fin (Fintype.card A))
    {entry : Frame.{u,0} w} {n : Nat} (hentry : (FrameEncodingSpec.frameWord number entry).length ≤ n)
    {e : Event w} (shape : ObservationShape entry n e) :
    (OracleDriverSpec.observationFields (eventObservations number e)).length ≤
      (observationPayloadBound (Fintype.card A) m).eval n := by
  rw [eval_observationPayloadBound]
  cases e with
  | query _ _ =>
    change 1 ≤ _
    omega
  | stage S =>
    change S = entry at shape
    subst S
    simp only [eventObservations, observationFields_single_length, List.length_append,
      List.length_cons, List.length_nil]
    omega
  | classPins i count =>
    change i ≤ n ∧ count ≤ Fintype.card A at shape
    obtain ⟨hi, hc⟩ := shape
    simp only [eventObservations, observationFields_single_length,
      List.length_append, List.length_cons, List.length_nil, unary_length]
    omega
  | weakenedPins i count =>
    change i ≤ n ∧ count ≤ Fintype.card A at shape
    obtain ⟨hi, hc⟩ := shape
    simp only [eventObservations, observationFields_single_length,
      List.length_append, List.length_cons, List.length_nil, unary_length]
    omega
  | classPinReply root seed labels tested a b =>
    obtain ⟨hroot, hseed, htested, hlabels, hlabel⟩ := shape
    have hnum := (number a).isLt
    let d := Fintype.card A
    have hlen := writeList_length_le unary labels (d + 1) (fun l hl => by
      rw [unary_length]
      exact Nat.add_le_add_right (hlabel l hl) 1)
    have hlabels' : (FrameEncodingSpec.writeList unary labels).length ≤ d + 1 + d * (d + 1) :=
      hlen.trans (Nat.add_le_add (Nat.add_le_add_right hlabels 1) (Nat.mul_le_mul_right _ hlabels))
    dsimp [d] at hlabels'
    simp only [eventObservations, observationFields_single_length,
      List.length_append, List.length_cons, List.length_nil, unary_length]
    omega
  | pinReply a b =>
    have hnum := (number a).isLt
    simp only [eventObservations, observationFields_single_length,
      List.length_append, List.length_cons, List.length_nil, unary_length]
    omega
  | closure caps b delay =>
    let d := Fintype.card A
    let write := fun a : A => unary (number a).val
    change caps.length ≤ n ∧ (∀ cap ∈ caps, cap.length ≤ d) ∧ delay ≤ n * d ^ m at shape
    obtain ⟨hcaps, hc, hdelay⟩ := shape
    have encodeCap (cap : List A) (hcap : cap ∈ caps) :
        (FrameEncodingSpec.writeList write cap).length ≤ d + 1 + d * (d + 1) := by
      have h := writeList_length_le write cap (d + 1) (fun a _ => by
        dsimp only [write]
        rw [unary_length]
        exact Nat.add_le_add_right (number a).isLt.le 1)
      exact h.trans (Nat.add_le_add (Nat.add_le_add_right (hc cap hcap) 1)
        (Nat.mul_le_mul_right _ (hc cap hcap)))
    have total := writeList_length_le _ caps _ encodeCap
    have capWord :
        (FrameEncodingSpec.writeList (FrameEncodingSpec.writeList write) caps).length ≤
          n + 1 + n * (d + 1 + d * (d + 1)) :=
      total.trans (Nat.add_le_add (Nat.add_le_add_right hcaps 1)
        (Nat.mul_le_mul_right _ hcaps))
    simp only [eventObservations, observationFields_pair_length,
      List.length_append, List.length_cons, List.length_nil]
    dsimp [d, write] at capWord hdelay
    omega

theorem referenceObservation_length_le (componentShape : FrameEncodingSpec.ComponentShape (w := w))
    (data : FixedData w) (S : Frame.{u,0} w) (hS : arityBounded data.arityBound S)
    (number : A ≃ Fin (Fintype.card A)) (replies : Nat → Bool)
    {event : Event w} (h : event ∈ (referenceRun data S replies).2) :
    (OracleDriverSpec.observationFields (eventObservations number event)).length ≤
      (observationPayloadBound (Fintype.card A) m).eval
        (FrameEncodingSpec.frameWord number S).length := by
  have hn := frameWord_vars_le S number
  have shape := stageScript_LocalEvents data S hn
    (fun root => (componentShape S root data.arityBound hS).2.1.trans hn)
  exact observationShape_length_le number (Nat.le_refl _)
    (shape.of_mem_ordinal (by intros; trivial) replies 0 h)

end Payload

section ReplayBudget

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private structure ReplayState (data : FixedData w) (S : Frame.{u,0} w)
    (replies : Nat → Bool) (entry state : Word) (events : Log w) (out : Outcome w) : Prop where
  reached : ∃ (cursor : Nat) (history : Word) (residual : Script w (Outcome w)),
    readState state = some (entry, cursor, history.reverse) ∧
    (stageScript data S).replay cursor history = some residual ∧
    residual.runOrdinal replies history.length = (out, events) ∧
    events <:+ (referenceRun data S replies).2 ∧
    out = (referenceRun data S replies).1 ∧
    cursor + events.length ≤ ((referenceRun data S replies).2).length ∧
    history.length ≤ cursor ∧
    state.length ≤ 2 * entry.length + 2 * cursor + 5 ∧
    (state = startWord entry ∨ 0 < cursor)

private theorem ReplayState.initial (data : FixedData w) (S : Frame.{u,0} w)
    (replies : Nat → Bool) (entry : Word) :
    ReplayState data S replies entry (startWord entry) ((referenceRun data S replies).2)
      ((referenceRun data S replies).1) := by
  refine ⟨⟨0, [], stageScript data S, readState_startWord entry, Script.replay_initial _,
    rfl, List.suffix_refl _, rfl, by simp, by simp, ?_, Or.inl rfl⟩⟩
  simp only [startWord, List.length_cons, Nat.mul_zero, Nat.add_zero]
  omega

private theorem ReplayState.afterObservation {data : FixedData w} {S : Frame.{u,0} w}
    {replies : Nat → Bool} {number : A ≃ Fin (Fintype.card A)}
    {entry state saved : Word} {event : Event w} {events : Log w} {out : Outcome w}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (h : ReplayState data S replies entry state (event :: events) out)
    (step : wordStep data number state = .continue (eventObservations number event) saved) :
    ReplayState data S replies entry saved events out := by
  obtain ⟨cursor, history, residual, decode, replayed, run, suffix, outcome, count, bits, _, _⟩ := h.reached
  rw [wordStep_replay data number decode parsed replayed] at step
  cases residual with
  | done result => cases step
  | ask raw branch => cases step
  | observe observed proper next =>
    simp only [Script.runOrdinal] at run
    simp only [Prod.mk.injEq, List.cons.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    cases step
    refine ⟨⟨cursor + 1, history, next, readState_observeWord _ _ _,
      Script.replay_after_observation _ _ _ replayed, rfl,
      (List.suffix_cons _ _).trans suffix, outcome, ?_, bits.trans (Nat.le_succ _),
      observationState_length_le _ _ _ (by simpa using bits.trans (Nat.le_succ cursor)),
      Or.inr (Nat.zero_lt_succ cursor)⟩⟩
    simp only [List.length_cons] at count
    omega

private theorem ReplayState.afterQuery {data : FixedData w} {S : Frame.{u,0} w}
    {replies : Nat → Bool} {number : A ≃ Fin (Fintype.card A)}
    {entry state saved : Word} {raw : Frame.{u,0} w} {bit : Bool}
    {events : Log w} {out : Outcome w}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (h : ReplayState data S replies entry state (.query raw bit :: events) out)
    (step : wordStep data number state = .query (rawQueryWord number raw) saved) :
    ReplayState data S replies entry (resumeWord (bit, saved)) events out := by
  obtain ⟨cursor, history, residual, decode, replayed, run, suffix, outcome, count, bits, _, _⟩ := h.reached
  rw [wordStep_replay data number decode parsed replayed] at step
  cases residual with
  | done result => cases step
  | observe observed proper next => cases step
  | ask asked next =>
    simp only [Script.runOrdinal] at run
    simp only [Prod.mk.injEq, List.cons.injEq, Event.query.injEq] at run
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := run
    cases step
    refine ⟨⟨cursor + 1, history ++ [replies history.length], next (replies history.length), by simp,
      Script.replay_after_query _ _ _ replayed _, by simp,
      (List.suffix_cons _ _).trans suffix, outcome, ?_, ?_,
      replyState_length_le _ _ _ _ (by simpa using bits.trans (Nat.le_succ cursor)),
      Or.inr (Nat.zero_lt_succ cursor)⟩⟩
    · simp only [List.length_cons] at count
      omega
    · simpa using Nat.succ_le_succ bits

private theorem ReplayState.size {data : FixedData w} {S : Frame.{u,0} w}
    {replies : Nat → Bool} {number : A ≃ Fin (Fintype.card A)}
    {entry state : Word} {events : Log w} {out : Outcome w}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (h : ReplayState data S replies entry state events out)
    (payload : Nat)
    (querySize : ∀ raw bit, Event.query raw bit ∈ (referenceRun data S replies).2 →
      (rawQueryWord number raw).length ≤ payload)
    (observationSize : ∀ e ∈ (referenceRun data S replies).2,
      (OracleDriverSpec.observationFields (eventObservations number e)).length ≤ payload)
    (outSize : (outcomeWord number ((referenceRun data S replies).1)).length ≤ payload) :
    let bound := 2 * entry.length + 2 * ((referenceRun data S replies).2).length + 2 * payload + 12
    state.length ≤ bound ∧ (transitionWord (wordStep data number state)).length ≤ bound := by
  obtain ⟨cursor, history, residual, decode, replayed, run, suffix, outcome, count, bits, input, _⟩ := h.reached
  dsimp only
  refine ⟨by omega, ?_⟩
  rw [wordStep_replay data number decode parsed replayed]
  have logBound : cursor ≤ ((referenceRun data S replies).2).length := by omega
  have hbits : history.reverse.length ≤ cursor + 1 := by simpa using bits.trans (Nat.le_succ cursor)
  cases residual with
  | done result =>
    have hresult : result = (referenceRun data S replies).1 := (congrArg Prod.fst run).trans outcome
    simp only [render, transitionWord, List.length_cons, hresult]
    omega
  | observe event localEvent next =>
    have present : event ∈ (referenceRun data S replies).2 := suffix.subset (by
      have eq : _ = events := congrArg Prod.snd run
      rw [← eq]
      simp [Script.runOrdinal])
    have os := observationSize event present
    have saved := observationState_length_le entry history.reverse (cursor + 1) hbits
    simp only [render, transitionWord, OracleDriverSpec.transitionWord, List.length_cons,
      List.length_append]
    omega
  | ask raw next =>
    have present : Event.query raw (replies history.length) ∈ (referenceRun data S replies).2 := suffix.subset (by
      have eq : _ = events := congrArg Prod.snd run
      rw [← eq]
      simp [Script.runOrdinal])
    have rawLen := querySize raw (replies history.length) present
    have saved := replyState_length_le entry history.reverse (cursor + 1) false hbits
    simp only [resumeWord, OracleDriverSpec.replyArgument, List.length_cons] at saved
    simp only [render, transitionWord, OracleDriverSpec.transitionWord, List.length_cons,
      List.length_append, driverField_length]
    omega

/-- The entry length, number of reference events, and event payload sizes
bound each encoded step input and result, including a resumed query's state. -/
noncomputable def replaySizeBound (steps payload : Polynomial Nat) : Polynomial Nat :=
  2 * Polynomial.X + 2 * steps + 2 * payload + 12


/-- A replacement for the step evaluator agrees wherever a parsed entry and
a consumed reply prefix produce a residual script in a reachable state. Its behavior on other
words may be chosen to make the machine total. -/
def ReplayStepAgrees (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (evaluate : Word → Transition) : Prop :=
  ∀ {entry state cursor history} {S : Frame.{u,0} w} {residual : Script w (Outcome w)},
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    readState state = some (entry, cursor, history.reverse) →
    (stageScript data S).replay cursor history = some residual →
    (state = startWord entry ∨ 0 < cursor) →
    evaluate state = wordStep data number state

/-- Install the given evaluator with the existing start and reply routines. -/
def replayProgram (evaluate : Word → Transition) : Program where
  start := startWord
  step := evaluate
  resume := resumeWord

private theorem ReplayState.step_agrees {data : FixedData w} {S : Frame.{u,0} w}
    {replies : Nat → Bool} {number : A ≃ Fin (Fintype.card A)}
    {entry state : Word} {events : Log w} {out : Outcome w} {evaluate : Word → Transition}
    (h : ReplayState data S replies entry state events out)
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (agree : ReplayStepAgrees data number evaluate) : evaluate state = wordStep data number state := by
  obtain ⟨_, _, _, decoded, replayed, _, _, _, _, _, _, reachable⟩ := ReplayState.reached h
  exact agree parsed decoded replayed reachable

private theorem follows_of_replayStepAgrees (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w} {entry : Word}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (replies : Nat → Bool) {evaluate : Word → Transition}
    (agree : ReplayStepAgrees data number evaluate) {state : Word} {events : Log w} {out : Outcome w}
    (run : Follows (wordProgram data number) number state events out)
    (reached : ReplayState data S replies entry state events out) :
    Follows (replayProgram evaluate) number state events out := by
  induction run with
  | finish step =>
    exact .finish ((reached.step_agrees parsed agree).trans step)
  | observe localEvent step _ ih =>
    exact .observe localEvent ((reached.step_agrees parsed agree).trans step)
      (ih (ReplayState.afterObservation parsed reached step))
  | query step _ ih =>
    exact .query ((reached.step_agrees parsed agree).trans step) (ih (ReplayState.afterQuery parsed reached step))

/-- Turn a routine for a reachable replay evaluator into a uniformly bounded
run on a parsed entry. The actual routine costs are used in the bound. -/
theorem replayProgram_polynomial_run_parsed (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {evaluate : Word → Transition}
    (agree : ReplayStepAgrees data number evaluate)
    (step : OracleDriver.WordRoutine id transitionWord evaluate)
    (steps payload : Polynomial Nat) (S : Frame.{u,0} w) (replies : Nat → Bool)
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound
      (FrameEncodingSpec.frameWord number S) = some S)
    (stepBound : (referenceRun data S replies).2.length + 1 ≤
      steps.eval (FrameEncodingSpec.frameWord number S).length)
    (querySize : ∀ raw bit, Event.query raw bit ∈ (referenceRun data S replies).2 →
      (rawQueryWord number raw).length ≤ payload.eval (FrameEncodingSpec.frameWord number S).length)
    (observationSize : ∀ e ∈ (referenceRun data S replies).2,
      (OracleDriverSpec.observationFields (eventObservations number e)).length ≤
        payload.eval (FrameEncodingSpec.frameWord number S).length)
    (outSize : (outcomeWord number ((referenceRun data S replies).1)).length ≤
      payload.eval (FrameEncodingSpec.frameWord number S).length) :
    let entry := FrameEncodingSpec.frameWord number S
    let sizes := replaySizeBound steps payload
    let p := replayProgram evaluate
    let r : Installed p := ⟨startRoutine, step, resumeRoutine⟩
    entry.length ≤ sizes.eval entry.length ∧
    (p.start entry).length ≤ sizes.eval entry.length ∧
    ((referenceRun data S replies).2).length + 1 ≤ steps.eval entry.length ∧
    ∃ cost, Runs r number (sizes.eval entry.length) (p.start entry) ((referenceRun data S replies).2)
      ((referenceRun data S replies).1) cost ∧
      routineCharge entry (p.start entry) (r.start.work entry) + cost ≤
        (invocationWorkBound r sizes steps).eval entry.length := by
  dsimp only
  let entry := FrameEncodingSpec.frameWord number S
  let sizes := replaySizeBound steps payload
  have hsize : sizes.eval entry.length =
      2 * entry.length + 2 * steps.eval entry.length + 2 * payload.eval entry.length + 12 := by
    simp [sizes, replaySizeBound]
  have hentry : entry.length ≤ sizes.eval entry.length := by rw [hsize]; omega
  have hsteps : (referenceRun data S replies).2.length + 1 ≤ steps.eval entry.length := stepBound
  have start := ReplayState.initial data S replies entry
  have run := follows_of_replayStepAgrees data number parsed replies agree
    (wordProgram_follows_parsed data number parsed replies) start
  obtain ⟨initial, rest⟩ := run.polynomial_run ⟨startRoutine, step, resumeRoutine⟩ sizes steps
    (ReplayState data S replies entry) hentry stepBound (fun state _ _ reached => by
      obtain ⟨input, output⟩ := ReplayState.size parsed reached (payload.eval entry.length)
        querySize observationSize outSize
      change state.length ≤ 2 * entry.length + 2 * ((referenceRun data S replies).2).length +
        2 * payload.eval entry.length + 12 at input
      change (transitionWord (wordStep data number state)).length ≤
        2 * entry.length + 2 * ((referenceRun data S replies).2).length +
          2 * payload.eval entry.length + 12 at output
      change state.length ≤ sizes.eval entry.length ∧
        (transitionWord (evaluate state)).length ≤ sizes.eval entry.length
      rw [reached.step_agrees parsed agree, hsize]
      exact ⟨by omega, by omega⟩)
    (fun _ _ _ _ _ reached transition => ReplayState.afterObservation parsed reached
      ((reached.step_agrees parsed agree).symm.trans transition))
    (fun _ _ _ _ _ _ reached transition => ReplayState.afterQuery parsed reached
      ((reached.step_agrees parsed agree).symm.trans transition))
    start
  exact ⟨hentry, initial, stepBound, rest⟩

theorem wordProgram_polynomial_run_parsed (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A))
    (step : OracleDriver.WordRoutine id transitionWord (wordStep data number))
    (steps payload : Polynomial Nat) (S : Frame.{u,0} w) (replies : Nat → Bool)
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound
      (FrameEncodingSpec.frameWord number S) = some S)
    (stepBound : (referenceRun data S replies).2.length + 1 ≤
      steps.eval (FrameEncodingSpec.frameWord number S).length)
    (querySize : ∀ raw bit, Event.query raw bit ∈ (referenceRun data S replies).2 →
      (rawQueryWord number raw).length ≤ payload.eval (FrameEncodingSpec.frameWord number S).length)
    (observationSize : ∀ e ∈ (referenceRun data S replies).2,
      (OracleDriverSpec.observationFields (eventObservations number e)).length ≤
        payload.eval (FrameEncodingSpec.frameWord number S).length)
    (outSize : (outcomeWord number ((referenceRun data S replies).1)).length ≤
      payload.eval (FrameEncodingSpec.frameWord number S).length) :
    let entry := FrameEncodingSpec.frameWord number S
    let sizes := replaySizeBound steps payload
    let p := wordProgram data number
    let r : Installed p := ⟨startRoutine, step, resumeRoutine⟩
    entry.length ≤ sizes.eval entry.length ∧
    (p.start entry).length ≤ sizes.eval entry.length ∧
    ((referenceRun data S replies).2).length + 1 ≤ steps.eval entry.length ∧
    ∃ cost, Runs r number (sizes.eval entry.length) (p.start entry) ((referenceRun data S replies).2)
      ((referenceRun data S replies).1) cost ∧
      routineCharge entry (p.start entry) (r.start.work entry) + cost ≤
        (invocationWorkBound r sizes steps).eval entry.length
  := replayProgram_polynomial_run_parsed data number (fun _ _ _ _ => rfl) step steps payload S
    replies parsed stepBound querySize observationSize outSize

end ReplayBudget

section FrameRenaming

open FiniteDecisionSpec FrameEncodingSpec TimeModelSpec


variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

private theorem map_idxOf {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (xs : List X) (x : X) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : x = y
    · subst y
      simp
    · have ne : f x ≠ f y := fun h => e (hf h)
      simp [Ne.symm e, Ne.symm ne, ih]

private theorem map_sort_univ {X Y : Type*} [Fintype X] [Fintype Y]
    [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) :
    (Finset.univ : Finset X).sort.map e = (Finset.univ : Finset Y).sort := by
  have hmap : (Finset.univ : Finset X).map e.toEquiv.toEmbedding = Finset.univ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact e.surjective y
  exact (Finset.map_sort e.toEquiv.toEmbedding Finset.univ (· ≤ ·) (· ≤ ·)
    (fun a _ b _ => (e.le_iff_le (x := a) (y := b)).symm)).trans (by rw [hmap])

omit [Fintype A] [LinearOrder A] in
theorem sameFrame_vars (S T : Frame.{u,0} w) (e : S.Variable ≃o T.Variable) :
    S.vars.map e = T.vars := map_sort_univ e

omit [Fintype A] [LinearOrder A] in
theorem sameFrame_idxOf (S T : Frame.{u,0} w) (e : S.Variable ≃o T.Variable)
    (x : S.Variable) : T.vars.idxOf (e x) = S.vars.idxOf x := by
  rw [← sameFrame_vars S T e]
  exact map_idxOf e e.injective _ _

omit [Fintype A] in
private theorem orderedDomainValues_eq {U V : Finset A} (h : U = V) :
    (Finset.univ : Finset ↥U).sort.map Subtype.val =
      (Finset.univ : Finset ↥V).sort.map Subtype.val := by
  cases h
  rfl

omit [Fintype A] in
theorem sameFrame_values (S T : Frame.{u,0} w) (e : S.Variable ≃o T.Variable)
    (dom : ∀ x, T.domains (e x) = S.domains x) (x : S.Variable) :
    (T.values (e x)).map Subtype.val = (S.values x).map Subtype.val :=
  orderedDomainValues_eq (dom x)

private theorem map_eq_of_forall₂ {X Y Z : Type*} {R : X → Y → Prop} {xs : List X} {ys : List Y}
    (h : List.Forall₂ R xs ys) (f : X → Z) (g : Y → Z)
    (eq : ∀ x y, R x y → f x = g y) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, eq _ _ h, ih]

theorem sameFrame_recordOf_eq (number : A ≃ Fin (Fintype.card A))
    {S T : Frame.{u,0} w} (h : SameFrame S T) : recordOf number S = recordOf number T := by
  obtain ⟨e, hd, ht⟩ := h
  simp only [recordOf, FrameRecord.mk.injEq]
  constructor
  · rw [← sameFrame_vars S T e, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    have hvals := congrArg (List.map fun a => (number a).val) (sameFrame_values S T e hd x)
    simpa only [List.map_map, Function.comp_def] using hvals.symm
  · apply map_eq_of_forall₂ ht
    intro P Q hPQ
    obtain ⟨hs, hr⟩ := hPQ
    simp only [TableRecord.mk.injEq]
    constructor
    · rw [← hs, List.map_map]
      apply List.map_congr_left
      intro x _
      exact (sameFrame_idxOf S T e x).symm
    · rw [hr]

theorem sameFrame_frameWord_eq (number : A ≃ Fin (Fintype.card A))
    {S T : Frame.{u,0} w} (h : SameFrame S T) : frameWord number S = frameWord number T :=
  congrArg writeRecord (sameFrame_recordOf_eq number h)

omit [Fintype A] [LinearOrder A] in
theorem sameFrame_maximumSize_eq (S T : Frame.{u,0} w) (e : S.Variable ≃o T.Variable)
    (dom : ∀ x, T.domains (e x) = S.domains x) : S.maximumSize = T.maximumSize := by
  unfold Frame.maximumSize
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [← dom x]
    exact Finset.le_sup (f := fun y => (T.domains y).card) (Finset.mem_univ (e x))
  · apply Finset.sup_le
    intro y _
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [dom x]
    exact Finset.le_sup (f := fun x => (S.domains x).card) (Finset.mem_univ x)

omit [Fintype A] in
private theorem tableRowsNonempty_iff {S : Frame.{u,0} w} (P : ExplicitTable S.D) :
    P.rows.Nonempty ↔ (ofLex (tableKey P)).2 ≠ [] := by
  simp [tableKey, Finset.length_sort, ← List.length_pos_iff, Finset.card_pos]

omit [Fintype A] in
theorem sameFrame_baseCase_eq {S T : Frame.{u,0} w} (h : SameFrame S T) :
    S.baseCase = T.baseCase := by
  obtain ⟨e, hd, ht⟩ := h
  have hlen := ht.length_eq
  have hempty : S.tables.isEmpty = T.tables.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff_length_eq_zero, hlen]
  have hall : (S.tables.all fun P => decide P.rows.Nonempty) =
      (T.tables.all fun P => decide P.rows.Nonempty) := by
    have hmap := map_eq_of_forall₂ ht (fun P => decide P.rows.Nonempty)
      (fun Q => decide Q.rows.Nonempty) (by
        intro P Q hPQ
        simp only [tableRowsNonempty_iff, hPQ.2])
    simpa only [List.all_map, Function.comp_def, id_eq] using congrArg (fun xs => xs.all id) hmap
  simp only [Frame.baseCase, hempty, sameFrame_maximumSize_eq S T e hd, hall]

/-- Scope membership is transported by the same increasing variable map as
occurrence positions in the frame record. -/
theorem sameFrame_scope_mem_iff {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) {p : Finset X} {q : Finset Y}
    (hs : p.sort.map e = q.sort) (x : X) : x ∈ p ↔ e x ∈ q := by
  rw [← Finset.mem_sort (s := q) (r := (· ≤ ·)), ← hs, List.mem_map]
  simp [e.injective.eq_iff]

/-- Restrict the order isomorphism to a matched pair of table scopes. -/
def sameFrame_scopeIso {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) {p : Finset X} {q : Finset Y}
    (hs : p.sort.map e = q.sort) : p ≃o q where
  toEquiv := e.toEquiv.subtypeEquiv (sameFrame_scope_mem_iff e hs)
  map_rel_iff' := e.le_iff_le

@[simp] theorem sameFrame_scopeIso_coe {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) {p : Finset X} {q : Finset Y} (hs : p.sort.map e = q.sort) (i : p) :
    ((sameFrame_scopeIso e hs i : q) : Y) = e i.val := rfl

section MatchedTables

variable {S T : Frame.{u,0} w} {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
  (e : S.Variable ≃o T.Variable) (hs : P.scope.sort.map e = Q.scope.sort)

omit [Fintype A] [LinearOrder A] in
theorem rowKeys_eq_iff (r : ScopeTuple S.D P.scope) (s : ScopeTuple T.D Q.scope) :
    rowKey r = rowKey s ↔ ∀ i, (r i).val = (s (sameFrame_scopeIso e hs i)).val := by
  unfold rowKey
  rw [← map_sort_univ (sameFrame_scopeIso e hs), List.map_map]
  constructor
  · intro h i
    exact List.map_inj_left.mp h i (by simp)
  · intro h
    exact List.map_congr_left (fun i _ => h i)

omit [Fintype A] [LinearOrder A] in
/-- Rename a row along the matched scopes while keeping carrier values. -/
def sameFrame_relabelRow (hd : ∀ x, T.domains (e x) = S.domains x)
    (r : ScopeTuple S.D P.scope) : ScopeTuple T.D Q.scope := fun j =>
  let i := (sameFrame_scopeIso e hs).symm j
  ⟨(r i).val, by
    have h : e i.val = j.val := congrArg Subtype.val ((sameFrame_scopeIso e hs).apply_symm_apply j)
    rw [← h, hd]
    exact (r i).property⟩

omit [Fintype A] [LinearOrder A] in
@[simp] theorem sameFrame_relabelRow_coe (hd : ∀ x, T.domains (e x) = S.domains x)
    (r : ScopeTuple S.D P.scope) (i : P.scope) :
    (sameFrame_relabelRow e hs hd r (sameFrame_scopeIso e hs i)).val = (r i).val := by
  exact congrArg (fun j => (r j).val) ((sameFrame_scopeIso e hs).symm_apply_apply i)

omit [Fintype A] in
private theorem rowKey_mem_iff {R : Frame.{u,0} w} (U : ExplicitTable R.D)
    (r : ScopeTuple R.D U.scope) : rowKey r ∈ (ofLex (tableKey U)).2 ↔ r ∈ U.rows := by
  simp [tableKey, Finset.mem_image, (rowKey_injective U.scope).eq_iff]

omit [Fintype A] in
theorem sameFrame_relabelRow_mem_iff (hd : ∀ x, T.domains (e x) = S.domains x)
    (hr : (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
    (r : ScopeTuple S.D P.scope) : r ∈ P.rows ↔ sameFrame_relabelRow e hs hd r ∈ Q.rows := by
  have hrows : rowKey r = rowKey (sameFrame_relabelRow e hs hd r) :=
    (rowKeys_eq_iff e hs _ _).mpr (by intro i; simp)
  rw [← rowKey_mem_iff P r, ← rowKey_mem_iff Q, hrows, hr]

end MatchedTables

end FrameRenaming

section TraceRenaming

open ConsistencyStageSpec FiniteDecisionSpec TimeModelSpec


variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

/-- The two versions of a logged event require the same program transition
and, for a query, the same resume argument. -/
inductive SameEncodedEvent (number : A ≃ Fin (Fintype.card A)) : Event w → Event w → Prop
  | localEvent {e e' : Event w} (left : ∀ raw reply, e ≠ .query raw reply)
      (right : ∀ raw reply, e' ≠ .query raw reply)
      (words : eventObservations number e = eventObservations number e') :
      SameEncodedEvent number e e'
  | query {raw raw' : Frame.{u,0} w} {reply : Bool}
      (word : rawQueryWord number raw = rawQueryWord number raw') :
      SameEncodedEvent number (.query raw reply) (.query raw' reply)

theorem Follows.of_sameEncodedEvents (p : Program) (number : A ≃ Fin (Fintype.card A))
    {state : Word} {log log' : Log w} {out out' : Outcome w}
    (run : Follows p number state log out)
    (events : List.Forall₂ (SameEncodedEvent number) log log')
    (result : outcomeWord number out = outcomeWord number out') :
    Follows p number state log' out' := by
  induction run generalizing log' with
  | finish step =>
    cases events
    exact .finish (step.trans (congrArg Transition.finish result))
  | observe localEvent step rest ih =>
    cases events with
    | cons event tail =>
      cases event with
      | localEvent _ right words =>
        exact .observe right (step.trans (congrArg (fun os => Transition.continue os _) words))
          (ih tail result)
      | query _ => exact (localEvent _ _ rfl).elim
  | query step rest ih =>
    cases events with
    | cons event tail =>
      cases event with
      | localEvent left _ _ => exact (left _ _ rfl).elim
      | query word =>
        exact .query (step.trans (congrArg (fun raw => Transition.query raw _) word)) (ih tail result)

theorem Runs.of_sameEncodedEvents {p : Program} (r : Installed p)
    (number : A ≃ Fin (Fintype.card A)) {size cost : Nat}
    {state : Word} {log log' : Log w} {out out' : Outcome w}
    (run : Runs r number size state log out cost)
    (events : List.Forall₂ (SameEncodedEvent number) log log')
    (result : outcomeWord number out = outcomeWord number out') :
    Runs r number size state log' out' cost := by
  induction run generalizing log' with
  | finish step inputSize outputSize =>
    cases events
    exact .finish (step.trans (congrArg Transition.finish result)) inputSize outputSize
  | observe localEvent step inputSize outputSize rest ih =>
    cases events with
    | cons event tail =>
      cases event with
      | localEvent _ right words =>
        rw [words]
        exact .observe right (step.trans (congrArg (fun os => Transition.continue os _) words))
          inputSize outputSize (ih tail result)
      | query _ => exact (localEvent _ _ rfl).elim
  | query step inputSize outputSize rawSize replySize rest ih =>
    cases events with
    | cons event tail =>
      cases event with
      | localEvent left _ _ => exact (left _ _ rfl).elim
      | query word =>
        rw [word] at rawSize ⊢
        exact .query (step.trans (congrArg (fun raw => Transition.query raw _) word))
          inputSize outputSize rawSize replySize (ih tail result)

end TraceRenaming

section PairRenaming

open FiniteDecisionSpec PairPropagation


variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

omit [Fintype A] [LinearOrder A] in
def sameFrame_valueIso (x : S.Variable) : S.D x ≃ T.D (e x) :=
  Equiv.subtypeEquivRight (by intro a; rw [hd x])

omit [Fintype A] [LinearOrder A] in
@[simp] theorem sameFrame_valueIso_coe (x : S.Variable) (a : S.D x) :
    (sameFrame_valueIso e hd x a).val = a.val := rfl

omit [Fintype A] [LinearOrder A] in
def sameFrame_valuesIso : Value S.D ≃ Value T.D :=
  Equiv.sigmaCongr e.toEquiv (sameFrame_valueIso e hd)

omit [Fintype A] [LinearOrder A] in
def sameFrame_pairIso : (Value S.D × Value S.D) ≃ (Value T.D × Value T.D) :=
  (sameFrame_valuesIso e hd).prodCongr (sameFrame_valuesIso e hd)

omit [Fintype A] [LinearOrder A] in
@[simp] theorem sameFrame_valuesIso_apply (x : S.Variable) (a : S.D x) :
    sameFrame_valuesIso e hd ⟨x, a⟩ = ⟨e x, sameFrame_valueIso e hd x a⟩ := rfl

omit [Fintype A] [LinearOrder A] in
@[simp] theorem sameFrame_pairIso_apply (a b : Value S.D) :
    sameFrame_pairIso e hd (a, b) = (sameFrame_valuesIso e hd a, sameFrame_valuesIso e hd b) := rfl

private abbrev Matches {X Y : Type*} (f : X ≃ Y) (s : Finset X) (t : Finset Y) : Prop :=
  ∀ x, x ∈ s ↔ f x ∈ t

private theorem Matches.map_eq {X Y : Type*} [DecidableEq Y] {f : X ≃ Y}
    {s : Finset X} {t : Finset Y} (h : Matches f s t) : s.map f.toEmbedding = t := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  simpa only [Equiv.coe_toEmbedding, Finset.mem_map_equiv, Equiv.symm_apply_apply] using h x

private theorem Matches.eq_iff {X Y : Type*} [DecidableEq Y] {f : X ≃ Y}
    {s s' : Finset X} {t t' : Finset Y} (h : Matches f s t) (h' : Matches f s' t') :
    s = s' ↔ t = t' := by
  rw [← h.map_eq, ← h'.map_eq]
  exact (Finset.map_injective f.toEmbedding).eq_iff.symm

omit [Fintype A] [LinearOrder A] in
private theorem supported_congr {L : Finset S.Variable} {M : Finset T.Variable}
    {P : PairTable S.D} {Q : PairTable T.D} (hm : Matches e.toEquiv L M)
    (hp : Matches (sameFrame_pairIso e hd) P Q) (p : Value S.D × Value S.D) :
    Recipe.supported L P p ↔ Recipe.supported M Q (sameFrame_pairIso e hd p) := by
  obtain ⟨a, b⟩ := p
  simp only [Recipe.supported, sameFrame_pairIso_apply]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨c, h₁, h₂⟩ := h x ((hm x).mpr hy)
    exact ⟨sameFrame_valueIso e hd x c, (hp (a, ⟨x, c⟩)).mp h₁, (hp (⟨x, c⟩, b)).mp h₂⟩
  · intro h x hx
    obtain ⟨b', h₁, h₂⟩ := h (e x) ((hm x).mp hx)
    obtain ⟨c, rfl⟩ := (sameFrame_valueIso e hd x).surjective b'
    exact ⟨c, (hp (a, ⟨x, c⟩)).mpr h₁, (hp (⟨x, c⟩, b)).mpr h₂⟩

omit [Fintype A] in
private theorem sweep_congr {L : Finset S.Variable} {M : Finset T.Variable}
    {P : PairTable S.D} {Q : PairTable T.D} (hm : Matches e.toEquiv L M)
    (hp : Matches (sameFrame_pairIso e hd) P Q) :
    Matches (sameFrame_pairIso e hd) (Recipe.sweep L P) (Recipe.sweep M Q) := by
  intro p
  simp only [Recipe.sweep, Finset.mem_filter, hp p, supported_congr e hd hm hp p]

omit [Fintype A] in
private theorem settle_congr {L : Finset S.Variable} {M : Finset T.Variable}
    (hm : Matches e.toEquiv L M) (fuel : ℕ) {P : PairTable S.D} {Q : PairTable T.D}
    (hp : Matches (sameFrame_pairIso e hd) P Q) :
    Matches (sameFrame_pairIso e hd) (Recipe.settle L fuel P).1 (Recipe.settle M fuel Q).1 := by
  induction fuel generalizing P Q with
  | zero => exact hp
  | succ fuel ih =>
    have h := sweep_congr e hd hm hp
    have hfix := h.eq_iff hp
    by_cases hle : Recipe.sweep L P = P
    · have hre := hfix.mp hle
      simpa only [Recipe.settle, ite_eq_left hle, ite_eq_left hre] using hp
    · have hre := fun eq => hle (hfix.mpr eq)
      simpa only [Recipe.settle, ite_eq_right hle, ite_eq_right hre] using ih h

omit [Fintype A] [LinearOrder A] in
private theorem badPair_congr {L : Finset S.Variable} {M : Finset T.Variable}
    {P : PairTable S.D} {Q : PairTable T.D} (hm : Matches e.toEquiv L M)
    (hp : Matches (sameFrame_pairIso e hd) P Q) :
    Recipe.badPair L P ↔ Recipe.badPair M Q := by
  have congr (x y : S.Variable) :
      (∃ (a : S.D x) (b : S.D y), (⟨x, a⟩, ⟨y, b⟩) ∈ P) ↔
        (∃ (a : T.D (e x)) (b : T.D (e y)), (⟨e x, a⟩, ⟨e y, b⟩) ∈ Q) := by
    constructor
    · rintro ⟨a, b, h⟩
      exact ⟨sameFrame_valueIso e hd x a, sameFrame_valueIso e hd y b, (hp _).mp h⟩
    · rintro ⟨a, b, h⟩
      obtain ⟨a, rfl⟩ := (sameFrame_valueIso e hd x).surjective a
      obtain ⟨b, rfl⟩ := (sameFrame_valueIso e hd y).surjective b
      exact ⟨a, b, (hp _).mpr h⟩
  unfold Recipe.badPair
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨e x, (hm x).mp hx, e y, (hm y).mp hy, mt (congr x y).mpr h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact ⟨x, (hm x).mpr hx, y, (hm y).mpr hy, mt (congr x y).mp h⟩

omit [Fintype A] in
private theorem allowed_congr {L : Finset S.Variable} {M : Finset T.Variable}
    {P : PairTable S.D} {Q : PairTable T.D} (hm : Matches e.toEquiv L M)
    (hp : Matches (sameFrame_pairIso e hd) P Q) :
    Matches (sameFrame_valuesIso e hd) (Recipe.allowed L P) (Recipe.allowed M Q) := by
  rintro ⟨x, a⟩
  simp only [Recipe.allowed, Finset.mem_filter, Finset.mem_univ, true_and,
    hp (⟨x, a⟩, ⟨x, a⟩), hm x, sameFrame_pairIso_apply, sameFrame_valuesIso_apply]
  rfl


private abbrev TableMatches (P : ExplicitTable S.D) (Q : ExplicitTable T.D) : Prop :=
  (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2

private theorem all_of_forall₂ {X Y : Type*} {R : X → Y → Prop} {xs : List X} {ys : List Y}
    (h : List.Forall₂ R xs ys) {p : X → Prop} {q : Y → Prop}
    (rel : ∀ x y, R x y → (p x ↔ q y)) :
    (∀ x ∈ xs, p x) ↔ (∀ y ∈ ys, q y) := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih => simp only [List.forall_mem_cons, rel x y hxy, ih]

private theorem exists_of_forall₂ {X Y : Type*} {R : X → Y → Prop} {xs : List X} {ys : List Y}
    (h : List.Forall₂ R xs ys) {p : X → Prop} {q : Y → Prop}
    (rel : ∀ x y, R x y → (p x ↔ q y)) :
    (∃ x ∈ xs, p x) ↔ (∃ y ∈ ys, q y) := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih => simp only [List.exists_mem_cons_iff, rel x y hxy, ih]

omit [Fintype A] in
private theorem scopeNonempty_congr {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatches e P Q) : P.scope.Nonempty ↔ Q.scope.Nonempty := by
  obtain ⟨hs, _⟩ := h
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, (sameFrame_scope_mem_iff e hs x).mp hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (sameFrame_scope_mem_iff e hs x).mpr hy⟩

omit [Fintype A] in
private theorem realTables_congr (h : List.Forall₂ (TableMatches e) S.tables T.tables) :
    List.Forall₂ (TableMatches e) (Recipe.realTables S.tables) (Recipe.realTables T.tables) := by
  apply List.rel_filter _ h
  intro P Q rel
  simpa only [decide_eq_true_eq] using scopeNonempty_congr e rel

omit [Fintype A] in
private theorem active_congr (h : List.Forall₂ (TableMatches e) S.tables T.tables) :
    Matches e.toEquiv (Recipe.activeVariables S.tables) (Recipe.activeVariables T.tables) := by
  intro x
  simp only [Recipe.activeVariables, Finset.mem_filter, Finset.mem_univ, true_and]
  apply exists_of_forall₂ (realTables_congr e h)
  intro P Q rel
  exact sameFrame_scope_mem_iff e rel.1 x

omit [Fintype A] [LinearOrder A] in
theorem sameFrame_relabelRow_surjective {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (hs : P.scope.sort.map e = Q.scope.sort) :
    Function.Surjective (sameFrame_relabelRow e hs hd) := by
  intro r
  let row : ScopeTuple S.D P.scope := fun i =>
    ⟨(r (sameFrame_scopeIso e hs i)).val, by
      rw [← hd i.val]
      exact (r (sameFrame_scopeIso e hs i)).property⟩
  refine ⟨row, ?_⟩
  funext j
  apply Subtype.ext
  change (r (sameFrame_scopeIso e hs ((sameFrame_scopeIso e hs).symm j))).val = (r j).val
  exact congrArg (fun i => (r i).val) ((sameFrame_scopeIso e hs).apply_symm_apply j)

include hd in
omit [Fintype A] in
private theorem tableRows_nonempty_congr {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatches e P Q) : P.rows.Nonempty ↔ Q.rows.Nonempty := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨_, (sameFrame_relabelRow_mem_iff e h.1 hd h.2 r).mp hr⟩
  · rintro ⟨s, hs⟩
    obtain ⟨r, rfl⟩ := sameFrame_relabelRow_surjective e hd h.1 s
    exact ⟨r, (sameFrame_relabelRow_mem_iff e h.1 hd h.2 r).mpr hs⟩

include hd in
omit [Fintype A] in
private theorem badInput_congr (h : List.Forall₂ (TableMatches e) S.tables T.tables) :
    Recipe.badInput S.tables ↔ Recipe.badInput T.tables := by
  simp only [Recipe.badInput, ← Finset.not_nonempty_iff_eq_empty]
  apply or_congr
  · constructor
    · rintro ⟨x, hx⟩
      exact ⟨e x, (Fintype.card_congr (sameFrame_valueIso e hd x)).symm.trans hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := e.surjective x
      exact ⟨y, (Fintype.card_congr (sameFrame_valueIso e hd y)).trans hx⟩
  · exact exists_of_forall₂ h (fun _ _ rel => not_congr (tableRows_nonempty_congr e hd rel))

private def tableFits {R : Frame.{u,0} w} (P : ExplicitTable R.D) (u v : Value R.D) : Prop :=
  ∀ (hu : u.1 ∈ P.scope) (hv : v.1 ∈ P.scope),
    ∃ r ∈ P.rows, r ⟨u.1, hu⟩ = u.2 ∧ r ⟨v.1, hv⟩ = v.2

omit [Fintype A] in
private theorem tableFits_congr {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (rel : TableMatches e P Q) (u v : Value S.D) :
    tableFits P u v ↔ tableFits Q (sameFrame_valuesIso e hd u) (sameFrame_valuesIso e hd v) := by
  obtain ⟨x, a⟩ := u
  obtain ⟨y, b⟩ := v
  obtain ⟨hs, hr⟩ := rel
  simp only [tableFits, sameFrame_valuesIso_apply]
  let xMem := sameFrame_scope_mem_iff e hs x
  let yMem := sameFrame_scope_mem_iff e hs y
  have projection (r : ScopeTuple S.D P.scope) (z : P.scope) (a : S.D z.val) :
      sameFrame_relabelRow e hs hd r (sameFrame_scopeIso e hs z) =
        sameFrame_valueIso e hd z.val a ↔ r z = a := by
    constructor <;> intro h <;> apply Subtype.ext <;>
      simpa only [sameFrame_relabelRow_coe, sameFrame_valueIso_coe] using congrArg Subtype.val h
  constructor
  · intro h hx hy
    obtain ⟨r, hmem, h₁, h₂⟩ := h (xMem.mpr hx) (yMem.mpr hy)
    exact ⟨_, (sameFrame_relabelRow_mem_iff e hs hd hr r).mp hmem,
      (projection r ⟨x, xMem.mpr hx⟩ a).mpr h₁, (projection r ⟨y, yMem.mpr hy⟩ b).mpr h₂⟩
  · intro h hx hy
    obtain ⟨s, hmem, h₁, h₂⟩ := h (xMem.mp hx) (yMem.mp hy)
    obtain ⟨r, rfl⟩ := sameFrame_relabelRow_surjective e hd hs s
    exact ⟨r, (sameFrame_relabelRow_mem_iff e hs hd hr r).mpr hmem,
      (projection r ⟨x, hx⟩ a).mp h₁, (projection r ⟨y, hy⟩ b).mp h₂⟩

omit [Fintype A] in
private theorem initial_congr (h : List.Forall₂ (TableMatches e) S.tables T.tables) :
    Matches (sameFrame_pairIso e hd) (Recipe.initial S.tables (Recipe.activeVariables S.tables))
      (Recipe.initial T.tables (Recipe.activeVariables T.tables)) := by
  rintro ⟨u, v⟩
  have active (x : S.Variable) : x ∈ Recipe.activeVariables S.tables ↔ e x ∈ Recipe.activeVariables T.tables :=
    active_congr e h x
  have eq : sameFrame_valuesIso e hd u = sameFrame_valuesIso e hd v ↔ u = v :=
    (sameFrame_valuesIso e hd).injective.eq_iff
  have scope : (∀ P ∈ Recipe.realTables S.tables, tableFits P u v) ↔
      (∀ Q ∈ Recipe.realTables T.tables,
        tableFits Q (sameFrame_valuesIso e hd u) (sameFrame_valuesIso e hd v)) :=
    all_of_forall₂ (realTables_congr e h) (fun _ _ rel => tableFits_congr e hd rel u v)
  have veq : u.1 = v.1 ↔ e u.1 = e v.1 := e.injective.eq_iff.symm
  simp only [Recipe.initial, sameFrame_pairIso_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr (active u.1) (and_congr (active v.1)
    (and_congr (or_congr eq.symm (not_congr veq)) scope))

omit [Fintype A] in
private theorem propagate_congr (h : List.Forall₂ (TableMatches e) S.tables T.tables) :
    Matches (sameFrame_pairIso e hd) (Recipe.propagate S.tables).1 (Recipe.propagate T.tables).1 := by
  have hi := initial_congr e hd h
  have hc := congrArg Finset.card hi.map_eq
  rw [Finset.card_map] at hc
  dsimp only [Recipe.propagate]
  rw [← hc]
  exact settle_congr e hd (active_congr e h) _ hi

/-- The rejection, restriction, and certification tags agree after
increasing renaming. In the restriction branch the allowed values are
exactly the transported allowed values of the original result. -/
def SamePairOutcome : PairPropagation.Outcome S.D → PairPropagation.Outcome T.D → Prop
  | .reject, .reject | .certify, .certify => True
  | .restrict s, .restrict t => Matches (sameFrame_valuesIso e hd) s t
  | _, _ => False

omit [Fintype A] in
theorem sameFrame_pairTest (h : List.Forall₂ (TableMatches e) S.tables T.tables) :
    SamePairOutcome e hd (Recipe.test S.tables) (Recipe.test T.tables) := by
  have hbad := badInput_congr e hd h
  unfold Recipe.test
  by_cases h₁ : Recipe.badInput S.tables
  · simp [h₁, hbad.mp h₁, SamePairOutcome]
  · simp only [ite_eq_right h₁, ite_eq_right (mt hbad.mpr h₁)]
    have ha := active_congr e h
    have hp := propagate_congr e hd h
    have hb := badPair_congr e hd ha hp
    by_cases h₂ : Recipe.badPair (Recipe.activeVariables S.tables) (Recipe.propagate S.tables).1
    · simp [h₂, hb.mp h₂, SamePairOutcome]
    · simp only [ite_eq_right h₂, ite_eq_right (mt hb.mpr h₂)]
      have hall := allowed_congr e hd ha hp
      have hu : Matches (sameFrame_valuesIso e hd) Finset.univ Finset.univ := fun _ => by simp
      have heq := hall.eq_iff hu
      by_cases h₃ : Recipe.allowed (Recipe.activeVariables S.tables) (Recipe.propagate S.tables).1 = Finset.univ
      · simp [h₃, heq.mp h₃, SamePairOutcome]
      · simpa only [ite_eq_right h₃, ite_eq_right (mt heq.mpr h₃), SamePairOutcome] using hall

end PairRenaming

section CapRenaming

open ConsistencyStageSpec FiniteDecisionSpec FrameEncodingSpec TimeModelSpec
open scoped BigOperators


variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)
variable {C : ∀ x, Finset (S.D x)} {D : ∀ y, Finset (T.D y)}

omit [Fintype A] [LinearOrder A] in
def SameCaps (C : ∀ x, Finset (S.D x)) (D : ∀ y, Finset (T.D y)) : Prop :=
  ∀ x a, a ∈ C x ↔ sameFrame_valueIso e hd x a ∈ D (e x)

omit [Fintype A] in
private theorem mem_eraseSubtype {U : Finset A} (C : Finset ↥U) (a : ↥U) :
    a.val ∈ Frame.eraseSubtype C ↔ a ∈ C := by
  simp [Frame.eraseSubtype, Finset.mem_image]

omit [Fintype A] in
theorem sameFrame_capDomains_eq (h : SameCaps e hd C D) (x : S.Variable) :
    Frame.eraseSubtype (D (e x)) = Frame.eraseSubtype (C x) := by
  apply Finset.ext
  intro a
  simp only [Frame.eraseSubtype, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := (sameFrame_valueIso e hd x).surjective b
    exact ⟨r, (h x r).mpr hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, (h x b).mp hb, rfl⟩

omit [Fintype A] in
theorem sameFrame_capClosed_iff (h : SameCaps e hd C D) :
    (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))) ↔
    (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (D y))) := by
  constructor
  · intro hc y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [sameFrame_capDomains_eq e hd h]
    exact hc x
  · intro hc x
    rw [← sameFrame_capDomains_eq e hd h x]
    exact hc (e x)

set_option maxHeartbeats 800000 in
omit [Fintype A] in
private theorem mem_capped_rowKeys {R : Frame.{u,0} w} (P : ExplicitTable R.D)
    (C : ∀ x, Finset (R.D x)) (key : List A) :
    key ∈ ((R.cappedTable C P).rows.image rowKey).sort ↔
      ∃ r ∈ P.rows, rowKey r = key ∧ ∀ i, r i ∈ C i.val := by
  rw [Finset.mem_sort, Finset.mem_image]
  let retype (s : ScopeTuple (fun x => ↥(C x)) P.scope) :
      ScopeTuple (Domains (fun x => Frame.eraseSubtype (C x))) P.scope :=
    fun i => Frame.retypeValue (s i)
  change (∃ r ∈ ((Finset.univ : Finset (ScopeTuple (fun x => ↥(C x)) P.scope)).filter
    (fun s => (fun i => (s i).val) ∈ P.rows)).image retype, rowKey r = key) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨s, hs, rfl⟩, hkey⟩
    exact ⟨fun i => (s i).val, hs, hkey, fun i => (s i).property⟩
  · rintro ⟨r, hr, hkey, cap⟩
    refine ⟨fun i => Frame.retypeValue ⟨r i, cap i⟩, ⟨fun i => ⟨r i, cap i⟩, hr, rfl⟩, hkey⟩

omit [Fintype A] in
private theorem capped_rowKeys_eq (h : SameCaps e hd C D)
    {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (hs : P.scope.sort.map e = Q.scope.sort)
    (hr : (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2) :
    ((S.cappedTable C P).rows.image rowKey).sort = ((T.cappedTable D Q).rows.image rowKey).sort := by
  congr 1
  apply Finset.ext
  intro key
  simp only [← Finset.mem_sort (s := (S.cappedTable C P).rows.image rowKey) (r := (· ≤ ·)),
    ← Finset.mem_sort (s := (T.cappedTable D Q).rows.image rowKey) (r := (· ≤ ·)), mem_capped_rowKeys]
  have capCongr (r : ScopeTuple S.D P.scope) (i : P.scope) :
      sameFrame_relabelRow e hs hd r (sameFrame_scopeIso e hs i) =
        sameFrame_valueIso e hd i.val (r i) := by
    apply Subtype.ext
    simp
  have capIff (r : ScopeTuple S.D P.scope) : (∀ i, r i ∈ C i.val) ↔
      (∀ j, sameFrame_relabelRow e hs hd r j ∈ D j.val) := by
    constructor
    · intro hcap j
      obtain ⟨i, rfl⟩ := (sameFrame_scopeIso e hs).surjective j
      rw [capCongr]
      exact (h i.val (r i)).mp (hcap i)
    · intro hcap i
      apply (h i.val (r i)).mpr
      have hs := hcap (sameFrame_scopeIso e hs i)
      change sameFrame_relabelRow e _ hd r (sameFrame_scopeIso e _ i) ∈ D (e i.val) at hs
      rwa [capCongr] at hs
  have rowKeyEq (r : ScopeTuple S.D P.scope) :
      rowKey r = rowKey (sameFrame_relabelRow e hs hd r) :=
    (rowKeys_eq_iff e hs _ _).mpr (by intro i; simp)
  constructor
  · rintro ⟨r, hmem, hkey, hcap⟩
    exact ⟨_, (sameFrame_relabelRow_mem_iff e hs hd hr r).mp hmem, (rowKeyEq r).symm.trans hkey,
      (capIff r).mp hcap⟩
  · rintro ⟨s, hmem, hkey, hcap⟩
    obtain ⟨r, rfl⟩ := sameFrame_relabelRow_surjective e hd hs s
    exact ⟨r, (sameFrame_relabelRow_mem_iff e hs hd hr r).mpr hmem, (rowKeyEq r).trans hkey,
      (capIff r).mpr hcap⟩

theorem sameFrame_cap (h : SameCaps e hd C D)
    (ht : List.Forall₂ (fun (P : ExplicitTable S.D) (Q : ExplicitTable T.D) =>
      (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
      S.tables T.tables) :
    Option.Rel SameFrame (S.cap C) (T.cap D) := by
  have hc := sameFrame_capClosed_iff e hd h
  by_cases hs : ∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))
  · simp only [Frame.cap, dite_eq_left hs, dite_eq_left (hc.mp hs)]
    apply Option.Rel.some
    refine ⟨e, sameFrame_capDomains_eq e hd h, ?_⟩
    apply List.rel_map _ ht
    intro P Q rel
    exact ⟨rel.1, capped_rowKeys_eq e hd h rel.1 rel.2⟩
  · simp only [Frame.cap, dite_eq_right hs, dite_eq_right (mt hc.mpr hs)]
    exact .none


omit [Fintype A] in
private theorem capMask_asValues (R : Frame.{u,0} w) (x : R.Variable) (C : Finset (R.D x)) :
    ((R.values x).filterMap fun a => if a ∈ C then some a.val else none) =
      ((R.values x).map Subtype.val).filterMap (fun a =>
        if a ∈ Frame.eraseSubtype C then some a else none) := by
  rw [List.filterMap_map]
  simp only [Function.comp_apply, mem_eraseSubtype]

omit [Fintype A] in
theorem sameFrame_capMasks_eq (h : SameCaps e hd C D) :
    (S.vars.map fun x => (S.values x).filterMap fun a => if a ∈ C x then some a.val else none) =
    (T.vars.map fun y => (T.values y).filterMap fun a => if a ∈ D y then some a.val else none) := by
  rw [← sameFrame_vars S T e, List.map_map]
  apply List.map_congr_left
  intro x _
  change ((S.values x).filterMap fun a => if a ∈ C x then some a.val else none) =
    ((T.values (e x)).filterMap fun a => if a ∈ D (e x) then some a.val else none)
  rw [capMask_asValues, capMask_asValues, sameFrame_values S T e hd x,
    sameFrame_capDomains_eq e hd h x]

omit [Fintype A] in
private theorem card_eraseSubtype {U : Finset A} (C : Finset ↥U) :
    (Frame.eraseSubtype C).card = C.card := by
  unfold Frame.eraseSubtype
  exact Finset.card_image_of_injective _ Subtype.val_injective

omit [Fintype A] in
theorem sameFrame_capCard_eq (h : SameCaps e hd C D) (x : S.Variable) :
    (C x).card = (D (e x)).card := by
  have hcard := congrArg Finset.card (sameFrame_capDomains_eq e hd h x)
  simpa only [card_eraseSubtype] using hcard.symm

omit [Fintype A] in
theorem sameFrame_capTupleCount_eq (h : SameCaps e hd C D) :
    (∑ x, (C x).card ^ m) = (∑ y, (D y).card ^ m) := by
  apply Fintype.sum_equiv e.toEquiv
  intro x
  rw [sameFrame_capCard_eq e hd h x]
  rfl

open private closureLog from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage

omit [Fintype A] in
theorem sameFrame_closureLog_eq (h : SameCaps e hd C D) :
    closureLog S C = closureLog T D := by
  have hclosed := Bool.decide_congr (sameFrame_capClosed_iff e hd h)
  unfold closureLog
  rw [sameFrame_capMasks_eq e hd h, hclosed, sameFrame_capTupleCount_eq e hd h]

end CapRenaming

section ComponentRenaming

open LinkedComponentsSpec (reachRound reachRounds)
open Affine

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)

private theorem reachRounds_rename {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X ≃ Y) {xs : Finset X} {ys : Finset Y} (vertices : Matches f xs ys)
    {edge : X → X → Bool} {edge' : Y → Y → Bool}
    (edges : ∀ x y, edge x y = edge' (f x) (f y)) (root : X) (rounds : Nat) :
    Matches f (reachRounds xs edge root rounds) (reachRounds ys edge' (f root) rounds) := by
  induction rounds with
  | zero => intro x; simp [reachRounds, f.injective.eq_iff]
  | succ rounds ih =>
    intro x
    simp only [reachRounds, reachRound, Finset.mem_filter]
    refine and_congr (vertices x) (or_congr (ih x) ?_)
    constructor
    · rintro ⟨y, hy, hxy, seen⟩
      exact ⟨f y, (vertices y).mp hy, (edges x y) ▸ hxy, (ih y).mp seen⟩
    · rintro ⟨y, hy, hxy, seen⟩
      obtain ⟨z, rfl⟩ := f.surjective y
      exact ⟨z, (vertices z).mpr hy, (edges x z).symm ▸ hxy, (ih z).mpr seen⟩

omit [Fintype A] in
private theorem sameFrame_uses_eq (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (x : S.Variable) : LearningSpec.uses S.tables x = LearningSpec.uses T.tables (e x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [LearningSpec.uses, List.any_eq_true, decide_eq_true_eq]
  exact exists_of_forall₂ tables (fun _ _ rel => sameFrame_scope_mem_iff e rel.1 x)

omit [Fintype A] in
private theorem sameFrame_scopeEdge_eq (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (x y : S.Variable) :
    LearningSpec.scopeEdge S.tables x y = LearningSpec.scopeEdge T.tables (e x) (e y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [LearningSpec.scopeEdge, Bool.and_eq_true,
    bne_iff_ne, List.any_eq_true, decide_eq_true_eq]
  exact and_congr (not_congr e.injective.eq_iff.symm)
    (exists_of_forall₂ tables (fun _ _ rel => and_congr
      (sameFrame_scope_mem_iff e rel.1 x) (sameFrame_scope_mem_iff e rel.1 y)))

omit [Fintype A] in
theorem sameFrame_reachedScope (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (root : S.Variable) : Matches e.toEquiv
      (LearningSpec.reachedScope S.tables root) (LearningSpec.reachedScope T.tables (e root)) := by
  unfold LearningSpec.reachedScope
  rw [Fintype.card_congr e.toEquiv]
  exact reachRounds_rename e.toEquiv (fun _ => by simp) (sameFrame_scopeEdge_eq e tables) root _

omit [Fintype A] in
private theorem sameFrame_reachedScope_sort (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (root : S.Variable) :
    ((LearningSpec.reachedScope S.tables root).sort (· ≤ ·)).map e =
      (LearningSpec.reachedScope T.tables (e root)).sort (· ≤ ·) := by
  have support := (sameFrame_reachedScope e tables root).map_eq
  rw [← support]
  exact Finset.map_sort e.toEquiv.toEmbedding _ _ _ (fun a _ b _ => (e.le_iff_le (x := a) (y := b)).symm)

omit [Fintype A] in
theorem sameFrame_componentRoots (tables : List.Forall₂ (TableMatches e) S.tables T.tables) :
    (componentRoots S).map e = componentRoots T := by
  unfold componentRoots
  rw [← sameFrame_vars S T e, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply]
  rw [sameFrame_uses_eq e tables x, ← sameFrame_reachedScope_sort e tables x, List.head?_map]
  congr 1
  cases top : ((LearningSpec.reachedScope S.tables x).sort (· ≤ ·)).head? with
  | none => simp
  | some top => simp [e.injective.eq_iff]

end ComponentRenaming

section ProjectionRenaming

open IrreducibilityQueriesSpec (projectTable)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)
variable {U : Finset S.Variable} {V : Finset T.Variable} (retained : ∀ x, x ∈ U ↔ e x ∈ V)

omit [Fintype A] [LinearOrder A] in
private def retainedOrderIso : U ≃o V where
  toEquiv := e.toEquiv.subtypeEquiv retained
  map_rel_iff' := e.le_iff_le

omit [Fintype A] in
private theorem projectionScope_eq {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : P.scope.sort.map e = Q.scope.sort) :
    (projectTable U P).scope.sort.map (retainedOrderIso e retained) =
      (projectTable V Q).scope.sort := by
  let er := retainedOrderIso e retained
  have hsorted := Finset.map_sort er.toEquiv.toEmbedding (projectTable U P).scope (· ≤ ·) (· ≤ ·)
    (fun i _ j _ => (er.le_iff_le (x := i) (y := j)).symm)
  change (projectTable U P).scope.sort.map er.toEquiv.toEmbedding = (projectTable V Q).scope.sort
  rw [hsorted]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := er.surjective y
  simp only [Finset.mem_map_equiv]
  change er.toEquiv.symm (er.toEquiv x) ∈ (projectTable U P).scope ↔
    er x ∈ (projectTable V Q).scope
  rw [Equiv.symm_apply_apply]
  simp only [projectTable, Finset.mem_subtype]
  exact sameFrame_scope_mem_iff e h x.val

omit [Fintype A] [LinearOrder A] in
private def projectFrame (R : Frame.{u,0} w) (W : Finset R.Variable) : Frame.{u,0} w :=
  R.retained (fun x : W => x.val) (R.tables.map (projectTable W))

include hd retained in
omit [Fintype A] in
private theorem projectionRowKeys_eq {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (hs : P.scope.sort.map e = Q.scope.sort)
    (hr : (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2) :
    (ofLex (tableKey (projectTable U P))).2 = (ofLex (tableKey (projectTable V Q))).2 := by
  have projectedScope := projectionScope_eq e retained hs
  let er := retainedOrderIso e retained
  let s : Frame.{u,0} w := projectFrame S U
  let t : Frame.{u,0} w := projectFrame T V
  have hkey (r : ScopeTuple S.D P.scope) :
      rowKey (U := fun x : U => S.domains x.val) (fun i : (projectTable U P).scope => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩) =
      rowKey (U := fun x : V => T.domains x.val) (fun i : (projectTable V Q).scope => (sameFrame_relabelRow e hs hd r)
        ⟨i.val.val, Finset.mem_subtype.mp i.property⟩) := by
    apply (rowKeys_eq_iff (S := s) (T := t) (P := projectTable U P) (Q := projectTable V Q)
      er projectedScope _ _).mpr
    intro i
    exact (sameFrame_relabelRow_coe e hs hd r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩).symm
  simp only [tableKey, ofLex_toLex]
  congr 1
  ext key
  simp only [projectTable, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨R, hR, rfl⟩, hkeyR⟩
    exact ⟨_, ⟨_, (sameFrame_relabelRow_mem_iff e hs hd hr R).mp hR, rfl⟩, (hkey R).symm.trans hkeyR⟩
  · rintro ⟨r, ⟨Rq, hRq, rfl⟩, hkeyRq⟩
    obtain ⟨Rp, rfl⟩ := sameFrame_relabelRow_surjective e hd hs Rq
    exact ⟨_, ⟨_, (sameFrame_relabelRow_mem_iff e hs hd hr Rp).mpr hRq, rfl⟩, (hkey Rp).trans hkeyRq⟩

include hd retained in
omit [Fintype A] in
/-- The retained frame preserves every projected occurrence in its original
position, including full nullary projections and duplicate tables. -/
theorem sameFrame_project (tables : List.Forall₂ (fun (P : ExplicitTable S.D) (Q : ExplicitTable T.D) =>
    (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
    S.tables T.tables) :
    FrameEncodingSpec.SameFrame (S.retained (fun x : U => x.val) (S.tables.map (projectTable U)))
      (T.retained (fun x : V => x.val) (T.tables.map (projectTable V))) := by
  refine ⟨retainedOrderIso e retained, fun x => hd x.val, ?_⟩
  apply List.rel_map _ tables
  intro P Q rel
  exact ⟨projectionScope_eq e retained rel.1, projectionRowKeys_eq e hd retained rel.1 rel.2⟩

end ProjectionRenaming

section LabelRenaming

open IrreducibilityQueriesSpec (Label transport)

variable {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
variable (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)

/-- Pull a label function to the renamed domain using its carrier values. -/
def renameLabel {d : Nat} (x : S.Variable) (label : Label d (S.D x)) : Label d (T.D (e x)) :=
  label ∘ (sameFrame_valueIso e hd x).symm

omit [LinearOrder A] in
@[simp] theorem renameLabel_apply {d : Nat} (x : S.Variable) (label : Label d (S.D x))
    (a : S.D x) : renameLabel e hd x label (sameFrame_valueIso e hd x a) = label a := by
  simp [renameLabel]

/-- The selected maximum label for each target value, and the check of all
source rows against that selection, commute with a matched table record. -/
theorem sameFrame_transportLabel {d : Nat} (matched : TableMatches e P Q)
    (i j : P.scope) (label : Label d (S.D i.val)) :
    (transport P i j label).map (renameLabel e hd j.val) =
      transport Q (sameFrame_scopeIso e matched.1 i) (sameFrame_scopeIso e matched.1 j)
        (renameLabel e hd i.val label) := by
  let i' := sameFrame_scopeIso e matched.1 i
  let j' := sameFrame_scopeIso e matched.1 j
  let f := sameFrame_valueIso e hd j.val
  let label' := renameLabel e hd i.val label
  let row := sameFrame_relabelRow e matched.1 hd
  have rowValue (r : ScopeTuple S.D P.scope) (x : P.scope) :
      row r (sameFrame_scopeIso e matched.1 x) = sameFrame_valueIso e hd x.val (r x) := by
    apply Subtype.ext
    exact sameFrame_relabelRow_coe e matched.1 hd r x
  let pairs := P.rows.image fun r => (r j, label (r i))
  let pairs' := Q.rows.image fun r => (r j', label' (r i'))
  have pairMatches (a : S.D j.val × Fin (d + 1)) :
      a ∈ pairs ↔ (f a.1, a.2) ∈ pairs' := by
    constructor
    · intro mem
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp mem
      refine Finset.mem_image.mpr ⟨row r, (sameFrame_relabelRow_mem_iff e matched.1 hd matched.2 r).mp hr, ?_⟩
      exact Prod.ext (rowValue r j) (by rw [rowValue r i]; exact renameLabel_apply e hd i.val label (r i))
    · intro mem
      obtain ⟨s, hs, eq⟩ := Finset.mem_image.mp mem
      obtain ⟨r, rfl⟩ := sameFrame_relabelRow_surjective e hd matched.1 s
      refine Finset.mem_image.mpr ⟨r, (sameFrame_relabelRow_mem_iff e matched.1 hd matched.2 r).mpr hs, ?_⟩
      have val := congrArg Prod.fst eq
      have lab := congrArg Prod.snd eq
      change row r j' = f a.1 at val
      change renameLabel e hd i.val label (row r i') = a.2 at lab
      rw [rowValue r j] at val
      rw [rowValue r i, renameLabel_apply] at lab
      exact Prod.ext (f.injective val) lab
  let choose := fun (b : S.D j.val) => (pairs.filter fun a => a.1 = b).sup Prod.snd
  let choose' := fun (b : T.D (e j.val)) => (pairs'.filter fun a => a.1 = b).sup Prod.snd
  have selected (b : S.D j.val) : choose b = choose' (f b) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      obtain ⟨hm, hval⟩ := Finset.mem_filter.mp ha
      refine Finset.le_sup (f := Prod.snd) (b := (f a.1, a.2)) ?_
      exact Finset.mem_filter.mpr ⟨(pairMatches a).mp hm, congrArg f hval⟩
    · apply Finset.sup_le
      rintro ⟨a, k⟩ ha
      simp only [Finset.mem_filter] at ha
      obtain ⟨old, rfl⟩ := f.surjective a
      obtain ⟨hm, hval⟩ := ha
      refine Finset.le_sup (f := Prod.snd) (b := (old, k)) ?_
      exact Finset.mem_filter.mpr ⟨(pairMatches (old, k)).mpr hm, f.injective hval⟩
  have rowCheck (r : ScopeTuple S.D P.scope) :
      label (r i) = choose (r j) ↔ label' (row r i') = choose' (row r j') := by
    change label (r i) = choose (r j) ↔
      renameLabel e hd i.val label (row r (sameFrame_scopeIso e matched.1 i)) =
        choose' (row r (sameFrame_scopeIso e matched.1 j))
    rw [rowValue, rowValue, renameLabel_apply, selected]
  have checks : (∀ r ∈ P.rows, label (r i) = choose (r j)) ↔
      (∀ r ∈ Q.rows, label' (r i') = choose' (r j')) := by
    constructor
    · intro h s hs
      obtain ⟨r, rfl⟩ := sameFrame_relabelRow_surjective e hd matched.1 s
      exact (rowCheck r).mp (h r ((sameFrame_relabelRow_mem_iff e matched.1 hd matched.2 r).mpr hs))
    · intro h r hr
      exact (rowCheck r).mpr (h (row r) ((sameFrame_relabelRow_mem_iff e matched.1 hd matched.2 r).mp hr))
  have labelEq : renameLabel e hd j.val choose = choose' := by
    funext b
    obtain ⟨a, rfl⟩ := f.surjective b
    exact (renameLabel_apply e hd j.val choose a).trans (selected a)
  simp only [transport]
  split
  · rename_i h
    split
    · exact congrArg some labelEq
    · rename_i h'
      exact (h' (checks.mp h)).elim
  · rename_i h
    split
    · rename_i h'
      exact (h (checks.mpr h')).elim
    · rfl

end LabelRenaming

section SeedRenaming

open IrreducibilityQueriesSpec
open Affine.LiftingQueriesSpec (domainOp)
open UniversalAlgebra

variable {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

private theorem sameFrame_values_map (x : S.Variable) :
    (S.values x).map (sameFrame_valueIso e hd x) = T.values (e x) := by
  let iso : S.D x ≃o T.D (e x) := ⟨sameFrame_valueIso e hd x, fun {_ _} => Iff.rfl⟩
  exact map_sort_univ iso

/-- A seed and its label vector transported to the corresponding variable. -/
def renameSeed {d : Nat} (seed : Run S.D d) : Run T.D d :=
  ⟨e seed.1, renameLabel e hd seed.1 seed.2⟩

/-- Transport both the seed and tested value of a class pin. -/
def renamePin {d : Nat} (pin : Pin S.D d) : Pin T.D d :=
  (renameSeed e hd pin.1, sameFrame_valuesIso e hd pin.2)

private theorem labelKey_injective {d : Nat} (U : Finset A) :
    Function.Injective (fun f : Label d ↥U => (Finset.univ : Finset ↥U).sort.map f) := by
  intro f g h
  funext a
  exact List.map_inj_left.mp h a (Finset.mem_sort _ |>.mpr (Finset.mem_univ _))

private def domainSeeds (d : Nat) (U : Finset A)
    (closed : IsSubuniverse (OperationIdentitiesSpec.algebra w) (U : Set A)) :
    List (Label d ↥U) :=
  orderedBy _ (labelKey_injective U) (maximalSeeds (domainOp w U closed))

private theorem domainSeeds_map {d : Nat} {U V : Finset A} (h : V = U)
    (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) (U : Set A))
    (hV : IsSubuniverse (OperationIdentitiesSpec.algebra w) (V : Set A)) :
    (domainSeeds d U hU).map (fun f => f ∘
      (Equiv.subtypeEquivRight (fun a => (show a ∈ U ↔ a ∈ V by rw [h]))).symm) =
      domainSeeds d V hV := by
  subst V
  have eq : (fun f : Label d ↥U => f ∘
      (Equiv.subtypeEquivRight (fun a => (show a ∈ U ↔ a ∈ U from Iff.rfl))).symm) = id := by
    funext f a
    rfl
  rw [eq, List.map_id]

/-- Deterministic seed order is preserved by the frame renaming. -/
theorem sameFrame_orderedSeeds (d : Nat) :
    (orderedSeeds S d).map (renameSeed e hd) = orderedSeeds T d := by
  simp only [orderedSeeds, List.map_flatMap]
  rw [← sameFrame_vars S T e, List.flatMap_map]
  congr 1
  funext x
  change ((domainSeeds d (S.domains x) (S.closed x)).map
      (fun g => (⟨x, g⟩ : Run S.D d))).map (renameSeed e hd) =
    (domainSeeds d (T.domains (e x)) (T.closed (e x))).map (fun g => ⟨e x, g⟩)
  have localSeeds := domainSeeds_map (d := d) (hd x) (S.closed x) (T.closed (e x))
  change (domainSeeds d (S.domains x) (S.closed x)).map (renameLabel e hd x) =
    domainSeeds d (T.domains (e x)) (T.closed (e x)) at localSeeds
  rw [← localSeeds, List.map_map, List.map_map]
  rfl

/-- Deterministic pin order is preserved by the frame renaming. -/
theorem sameFrame_orderedPins (d : Nat) :
    (orderedPins S d).map (renamePin e hd) = orderedPins T d := by
  simp only [orderedPins, List.map_flatMap]
  rw [← sameFrame_orderedSeeds e hd d, List.flatMap_map]
  congr 1
  funext seed
  rw [← sameFrame_vars S T e, List.flatMap_map]
  congr 1
  funext x
  rw [← sameFrame_values_map e hd x, List.map_map, List.map_map]
  rfl

theorem sameFrame_renameLabel_key {d : Nat} (x : S.Variable) (f : Label d (S.D x)) :
    (T.values (e x)).map (renameLabel e hd x f) = (S.values x).map f := by
  rw [← sameFrame_values_map e hd x, List.map_map]
  apply List.map_congr_left
  intro a _
  exact renameLabel_apply e hd x f a

/-- Each initial class-pin checkpoint keeps all of its encoded fields. -/
theorem sameFrame_classPinReplyEvent {d : Nat} (componentRoot : Nat)
    (p : Pin S.D d) (reply : Bool) :
    classPinReplyEvent S componentRoot p reply =
      classPinReplyEvent T componentRoot (renamePin e hd p) reply := by
  rcases p with ⟨⟨x, f⟩, ⟨y, a⟩⟩
  simp only [classPinReplyEvent, renamePin, renameSeed, sameFrame_valuesIso_apply,
    sameFrame_idxOf, sameFrame_valueIso_coe]
  rw [show (T.values (e x)).map (fun a => (renameLabel e hd x f a).val) =
      (S.values x).map (fun a => (f a).val) by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map Fin.val) (sameFrame_renameLabel_key e hd x f)]

end SeedRenaming

section PropagationRenaming

open IrreducibilityQueriesSpec

variable {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w}
variable (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)

def SameLabels {d : Nat} (s : Labels S.D d) (t : Labels T.D d) : Prop :=
  ∀ x, (s x).map (renameLabel e hd x) = t (e x)

private theorem sameFrame_tryEdge {d : Nat} {s : Labels S.D d} {t : Labels T.D d}
    (hs : SameLabels e hd s t)
    {P : ExplicitTable S.D} {Q : ExplicitTable T.D} (matched : TableMatches e P Q)
    (x y : S.Variable) :
    (tryEdge P s x y).map (renameLabel e hd y) = tryEdge Q t (e x) (e y) := by
  have hx := sameFrame_scope_mem_iff e matched.1 x
  have hy := sameFrame_scope_mem_iff e matched.1 y
  by_cases hxP : x ∈ P.scope
  · by_cases hyP : y ∈ P.scope
    · rw [tryEdge, dite_eq_left hxP, dite_eq_left hyP, tryEdge, dite_eq_left (hx.mp hxP), dite_eq_left (hy.mp hyP),
        ← hs x]
      cases h : s x with
      | none => rfl
      | some label =>
        simp only [Option.map_some, Option.bind]
        exact sameFrame_transportLabel e hd matched ⟨x, hxP⟩ ⟨y, hyP⟩ label
    · rw [tryEdge, dite_eq_left hxP, dite_eq_right hyP, tryEdge, dite_eq_left (hx.mp hxP), dite_eq_right (mt hy.mpr hyP)]
      rfl
  · rw [tryEdge, dite_eq_right hxP, tryEdge, dite_eq_right (mt hx.mpr hxP)]
    rfl

private theorem findSome_map_of_forall₂ {X Y U V : Type*} {R : X → Y → Prop}
    {xs : List X} {ys : List Y} (h : List.Forall₂ R xs ys)
    (f : X → Option U) (g : Y → Option V) (k : U → V)
    (hfg : ∀ x y, R x y → (f x).map k = g y) :
    (xs.findSome? f).map k = ys.findSome? g := by
  induction h with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    rw [List.findSome?_cons, List.findSome?_cons, ← hfg x y h]
    cases f x with
    | none => exact ih
    | some _ => rfl

private theorem sameFrame_nextLabel {d : Nat}
    {s : Labels S.D d} {t : Labels T.D d} (hs : SameLabels e hd s t)
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables) :
    SameLabels e hd (nextLabel S.vars S.tables s) (nextLabel T.vars T.tables t) := by
  intro y
  unfold nextLabel
  rw [← hs y]
  cases s y with
  | some f => rfl
  | none =>
    simp only [Option.map_none, Option.orElse_none]
    rw [← sameFrame_vars S T e, List.findSome?_map]
    rw [List.map_findSome?]
    apply congrArg (List.findSome? · S.vars)
    funext x
    exact findSome_map_of_forall₂ tables _ _ _ (fun _ _ h => sameFrame_tryEdge e hd hs h x y)

omit [LinearOrder A] in
private theorem sameFrame_initialLabel {d : Nat} (seed : Run S.D d) :
    SameLabels e hd (initialLabel seed) (initialLabel (renameSeed e hd seed)) := by
  intro x
  by_cases hx : seed.1 = x
  · subst x
    simp [initialLabel, renameSeed]
  · simp [initialLabel, renameSeed, hx, e.injective.ne hx]

private theorem lookupLabels_of_list {X : Type*} [DecidableEq X] {D : X → Type*}
    {d : Nat} {xs : List X} (s : Labels D d) {x : X} (hx : x ∈ xs) :
    lookupLabels (xs.map fun y => (⟨y, s y⟩ : Σ y, Option (Label d (D y)))) x = s x := by
  unfold lookupLabels
  rw [List.findSome?_map]
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases he : y = x
    · subst y
      simp
    · have htail : x ∈ ys := by simpa [Ne.symm he] using hx
      simpa [he] using ih htail

private theorem sameFrame_stages {d : Nat} (seed : Run S.D d)
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables) (k : Nat) :
    SameLabels e hd (stages S.vars S.tables seed k)
      (stages T.vars T.tables (renameSeed e hd seed) k) := by
  induction k with
  | zero =>
    intro x
    change (lookupLabels (S.vars.map fun y => ⟨y, initialLabel seed y⟩) x).map
        (renameLabel e hd x) =
      lookupLabels (T.vars.map fun y => ⟨y, initialLabel (renameSeed e hd seed) y⟩) (e x)
    rw [lookupLabels_of_list _ (by simp [Frame.vars]), lookupLabels_of_list _ (by simp [Frame.vars])]
    exact sameFrame_initialLabel e hd seed x
  | succ k ih =>
    intro x
    change (lookupLabels (S.vars.map fun y => ⟨y, nextLabel S.vars S.tables
          (stages S.vars S.tables seed k) y⟩) x).map (renameLabel e hd x) =
      lookupLabels (T.vars.map fun y => ⟨y, nextLabel T.vars T.tables
          (stages T.vars T.tables (renameSeed e hd seed) k) y⟩) (e x)
    rw [lookupLabels_of_list _ (by simp [Frame.vars]), lookupLabels_of_list _ (by simp [Frame.vars])]
    exact sameFrame_nextLabel e hd ih tables x

theorem sameFrame_runLabels {d : Nat} (seed : Run S.D d)
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables) :
    SameLabels e hd (run S.vars S.tables seed)
      (run T.vars T.tables (renameSeed e hd seed)) := by
  have len := congrArg List.length (sameFrame_vars S T e)
  simp only [List.length_map] at len
  change SameLabels e hd (stages S.vars S.tables seed S.vars.length)
    (stages T.vars T.tables (renameSeed e hd seed) T.vars.length)
  rw [← len]
  exact sameFrame_stages e hd seed tables _

omit [LinearOrder A] in
theorem sameFrame_reachedLabels {d : Nat}
    {s : Labels S.D d} {t : Labels T.D d} (h : SameLabels e hd s t) :
    Matches e.toEquiv (reached s) (reached t) := by
  intro x
  simp only [reached, Finset.mem_filter, Finset.mem_univ, true_and]
  change (s x).isSome = true ↔ (t (e x)).isSome = true
  rw [← h x, Option.isSome_map]

end PropagationRenaming

section TestComponentRenaming

open FrameEncodingSpec (SameFrame)
open IrreducibilityQueriesSpec (projectTable)

variable {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w}
variable (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)

def testComponentIso (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (root : S.Variable) :
    (testComponent S root).Variable ≃o (testComponent T (e root)).Variable :=
  retainedOrderIso e (sameFrame_reachedScope e tables root)

@[simp] theorem testComponentIso_coe (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (root : S.Variable) (x : (testComponent S root).Variable) :
    (testComponentIso e tables root x).val = e x.val := rfl

include hd in
theorem testComponent_domains (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (root : S.Variable) (x : (testComponent S root).Variable) :
    (testComponent T (e root)).domains (testComponentIso e tables root x) =
      (testComponent S root).domains x :=
  hd x.val

include hd in
/-- Every projected occurrence remains in its original position in component testing. -/
theorem testComponent_tableMatches (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (root : S.Variable) :
    List.Forall₂ (TableMatches (testComponentIso e tables root))
      (testComponent S root).tables (testComponent T (e root)).tables := by
  change List.Forall₂ _
    (S.tables.map (projectTable (Affine.LearningSpec.reachedScope S.tables root)))
    (T.tables.map (projectTable (Affine.LearningSpec.reachedScope T.tables (e root))))
  apply List.rel_map _ tables
  intro P Q rel
  let retained := sameFrame_reachedScope e tables root
  exact ⟨projectionScope_eq e retained rel.1, projectionRowKeys_eq e hd retained rel.1 rel.2⟩

include hd in
theorem sameFrame_testComponent (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (root : S.Variable) :
    SameFrame (testComponent S root) (testComponent T (e root)) :=
  ⟨testComponentIso e tables root, testComponent_domains e hd tables root,
    testComponent_tableMatches e hd tables root⟩

end TestComponentRenaming

open FrameEncodingSpec (SameFrame)

section EarlyTraceRenaming

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

private theorem restartOutcome_words (number : A ≃ Fin (Fintype.card A))
    {s t : Option (Frame.{u,0} w)} (rel : Option.Rel SameFrame s t) :
    outcomeWord number (restartOutcome t) = outcomeWord number (restartOutcome s) := by
  cases rel with
  | none => rfl
  | some h => simp only [restartOutcome, outcomeWord, sameFrame_frameWord_eq number h]

open private closureLog from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage

/-- Before component testing, order-preserving renaming preserves both the
terminal word and every encoded observation, for every reply stream. -/
theorem referenceRun_renaming_before_components (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {S T : Frame.{u,0} w} (same : SameFrame S T)
    (replies : Nat → Bool)
    (early : S.baseCase.isSome ∨ PairPropagation.Recipe.test S.tables ≠ .certify) :
    List.Forall₂ (SameEncodedEvent number) (referenceRun data T replies).2
      (referenceRun data S replies).2 ∧
    outcomeWord number (referenceRun data T replies).1 =
      outcomeWord number (referenceRun data S replies).1 := by
  have stageMarker : SameEncodedEvent number (.stage T) (.stage S) := by
    apply SameEncodedEvent.localEvent (by intro raw reply h; cases h) (by intro raw reply h; cases h)
    simp only [eventObservations, sameFrame_frameWord_eq number same]
  have hbase := sameFrame_baseCase_eq same
  cases hs : S.baseCase with
  | some b =>
    have hT : T.baseCase = some b := hbase.symm.trans hs
    simp only [referenceRun, stageScript, report, Script.bind, Script.runOrdinal, hs, hT]
    exact ⟨.cons stageMarker .nil, trivial⟩
  | none =>
    have hT : T.baseCase = none := hbase.symm.trans hs
    obtain ⟨e, hd, tables⟩ := same
    have pair := sameFrame_pairTest e hd tables
    cases pS : PairPropagation.Recipe.test S.tables with
    | certify => exact (early.resolve_left (by simp [hs]) pS).elim
    | reject =>
      have pT : PairPropagation.Recipe.test T.tables = .reject := by
        rw [pS] at pair
        cases eq : PairPropagation.Recipe.test T.tables <;> simp_all [SamePairOutcome]
      simp only [referenceRun, stageScript, report, Script.bind, Script.runOrdinal, hs, hT, pS, pT]
      exact ⟨.cons stageMarker .nil, trivial⟩
    | restrict fromS =>
      obtain ⟨fromT, pT⟩ : ∃ values, PairPropagation.Recipe.test T.tables = .restrict values := by
        rw [pS] at pair
        cases eq : PairPropagation.Recipe.test T.tables <;> simp_all [SamePairOutcome]
      rw [pS, pT] at pair
      let capsS : ∀ x, Finset (S.D x) := fun x => Finset.univ.filter fun a =>
        (⟨x, a⟩ : PairPropagation.Value S.D) ∈ fromS
      let capsT : ∀ x, Finset (T.D x) := fun x => Finset.univ.filter fun a =>
        (⟨x, a⟩ : PairPropagation.Value T.D) ∈ fromT
      have hc : SameCaps e hd capsS capsT := by
        intro x a
        simpa only [capsS, capsT, Finset.mem_filter, Finset.mem_univ, true_and,
          sameFrame_valuesIso_apply] using pair ⟨x, a⟩
      have out := restartOutcome_words number (sameFrame_cap e hd hc tables)
      have closure := sameFrame_closureLog_eq e hd hc
      simp only [referenceRun, stageScript, hs, hT, pS, pT, report, reportCap, Script.bind,
        Script.runOrdinal]
      refine ⟨.cons stageMarker (.cons ?_ .nil), out⟩
      simp only [closureLog, List.cons.injEq, and_true] at closure
      rw [closure]
      exact .localEvent (by intro raw reply h; cases h) (by intro raw reply h; cases h) rfl

end EarlyTraceRenaming

universe z v' z'

section ScriptMatching

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A))

/-- Relate scripts that issue the same encoded requests and observations in
the same order, including after either choice of reply at every request. -/
inductive ScriptMatches {X : Type v} {Y : Type z} (R : X → Y → Prop) :
    Script w X → Script w Y → Prop
  | done {x : X} {y : Y} (result : R x y) : ScriptMatches R (.done x) (.done y)
  | observe {left right : Event w} {p : Script w X} {q : Script w Y}
      {hleft : ∀ raw reply, left ≠ .query raw reply}
      {hright : ∀ raw reply, right ≠ .query raw reply}
      (event : eventObservations number left = eventObservations number right)
      (next : ScriptMatches R p q) :
      ScriptMatches R (.observe left hleft p) (.observe right hright q)
  | ask {raw raw' : Frame.{u,0} w} {p : Bool → Script w X} {q : Bool → Script w Y}
      (word : rawQueryWord number raw = rawQueryWord number raw')
      (next : ∀ b, ScriptMatches R (p b) (q b)) :
      ScriptMatches R (.ask raw p) (.ask raw' q)

variable {number}

theorem ScriptMatches.bind {X : Type v} {X' : Type v'} {Y : Type z} {Y' : Type z'} {R : X → Y → Prop}
    {R' : X' → Y' → Prop} {p : Script w X} {q : Script w Y}
    {k : X → Script w X'} {l : Y → Script w Y'} (h : ScriptMatches number R p q)
    (hk : ∀ x y, R x y → ScriptMatches number R' (k x) (l y)) :
    ScriptMatches number R' (p.bind k) (q.bind l) := by
  induction h with
  | done result => exact hk _ _ result
  | observe event _ ih => exact .observe event ih
  | ask word _ ih => exact .ask word ih

theorem ScriptMatches.runOrdinal {X : Type v} {Y : Type z} {R : X → Y → Prop}
    {p : Script w X} {q : Script w Y} (h : ScriptMatches number R p q)
    (reply : Nat → Bool) (cursor : Nat) :
    R (p.runOrdinal reply cursor).1 (q.runOrdinal reply cursor).1 ∧
    List.Forall₂ (SameEncodedEvent number) (p.runOrdinal reply cursor).2
      (q.runOrdinal reply cursor).2 := by
  induction h generalizing cursor with
  | done result => exact ⟨result, .nil⟩
  | @observe left right p q hleft hright event next ih =>
    obtain ⟨result, log⟩ := ih cursor
    exact ⟨result, .cons (.localEvent hleft hright event) log⟩
  | ask word _ ih =>
    obtain ⟨result, log⟩ := ih (reply cursor) (cursor + 1)
    exact ⟨result, .cons (.query word) log⟩

theorem SameEncodedEvent.symm {left right : Event w}
    (h : SameEncodedEvent number left right) : SameEncodedEvent number right left := by
  cases h with
  | localEvent hleft hright words => exact .localEvent hright hleft words.symm
  | query word => exact .query word.symm

end ScriptMatching

section PointedCaps

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)
variable {x : S.Variable} {C : Finset (S.D x)} {D : Finset (T.D (e x))}

/-- Correspondence of two cap masks at one matched variable. -/
abbrev SamePointedCap (e : S.Variable ≃o T.Variable)
    (hd : ∀ x, T.domains (e x) = S.domains x)
    {x : S.Variable} (C : Finset (S.D x)) (D : Finset (T.D (e x))) : Prop :=
  ∀ a, a ∈ C ↔ sameFrame_valueIso e hd x a ∈ D

omit [Fintype A] [LinearOrder A] in
theorem sameFrame_pointedCaps (h : SamePointedCap e hd C D) :
    SameCaps e hd
      (fun y => if r : x = y then r ▸ C else Finset.univ)
      (fun y => if r : e x = y then r ▸ D else Finset.univ) := by
  intro y a
  by_cases eq : x = y
  · subst y
    simpa using h a
  · simp [eq, e.injective.ne eq]

omit [Fintype A] [LinearOrder A] in
theorem samePointedCap_nonempty (h : SamePointedCap e hd C D) : C.Nonempty ↔ D.Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (h a).mp ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := (sameFrame_valueIso e hd x).surjective a
    exact ⟨_, (h b).mpr ha⟩

omit [Fintype A] [LinearOrder A] in
theorem samePointedCap_full (h : SamePointedCap e hd C D) : C = Finset.univ ↔ D = Finset.univ := by
  simp only [Finset.eq_univ_iff_forall]
  constructor
  · intro hC a
    obtain ⟨b, rfl⟩ := (sameFrame_valueIso e hd x).surjective a
    exact (h b).mp (hC b)
  · intro hD a
    exact (h a).mpr (hD _)

omit [Fintype A] [LinearOrder A] in
theorem samePointedCap_proper (h : SamePointedCap e hd C D) :
    (C.Nonempty ∧ C ⊂ Finset.univ) ↔ (D.Nonempty ∧ D ⊂ Finset.univ) := by
  simp only [Finset.ssubset_univ_iff]
  exact and_congr (samePointedCap_nonempty e hd h) (samePointedCap_full e hd h).not

theorem sameFrame_capAt (h : SamePointedCap e hd C D)
    (tables : List.Forall₂ (fun (P : ExplicitTable S.D) (Q : ExplicitTable T.D) =>
      (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
      S.tables T.tables) :
    Option.Rel SameFrame (capAt S x C) (capAt T (e x) D) := by
  have check := samePointedCap_proper e hd h
  by_cases hs : C.Nonempty ∧ C ⊂ Finset.univ
  · simpa only [capAt, ite_eq_left hs, ite_eq_left (check.mp hs)] using
      sameFrame_cap e hd (sameFrame_pointedCaps e hd h) tables
  · simp only [capAt, ite_eq_right hs, ite_eq_right (mt check.mpr hs)]
    exact .none

omit [Fintype A] in
theorem sameFrame_capAtClosureEvent (h : SamePointedCap e hd C D) :
    capAtClosureEvent S x C = capAtClosureEvent T (e x) D := by
  have caps := sameFrame_pointedCaps e hd h
  have masks := sameFrame_capMasks_eq e hd caps
  have erasures : Frame.eraseSubtype D = Frame.eraseSubtype C := by
    simpa using sameFrame_capDomains_eq e hd caps x
  have cards : C.card = D.card := by
    simpa using sameFrame_capCard_eq e hd caps x
  have closed : decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C)) =
      decide (Frame.operationClosed (w := w) (Frame.eraseSubtype D)) :=
    Bool.decide_congr (by rw [erasures])
  dsimp only [capAtClosureEvent]
  rw [masks, closed, cards]

theorem sameFrame_reportCapAt (h : SamePointedCap e hd C D)
    (number : A ≃ Fin (Fintype.card A)) :
    ScriptMatches number Eq (reportCapAt S x C) (reportCapAt T (e x) D) := by
  have check := samePointedCap_proper e hd h
  by_cases hs : C.Nonempty ∧ C ⊂ Finset.univ
  · simp only [reportCapAt, ite_eq_left hs, ite_eq_left (check.mp hs), report]
    exact .observe (congrArg (eventObservations number) (sameFrame_capAtClosureEvent e hd h)) (.done rfl)
  · simp only [reportCapAt, ite_eq_right hs, ite_eq_right (mt check.mpr hs)]
    exact .done rfl

end PointedCaps

section NonlinearRenaming

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

/-- Transport a chosen one-coordinate restriction and its mask together. -/
inductive SamePin : (Σ x : S.Variable, Finset (S.D x)) →
    (Σ y : T.Variable, Finset (T.D y)) → Prop
  | mk {x : S.Variable} {C : Finset (S.D x)} {D : Finset (T.D (e x))}
      (caps : SamePointedCap e hd C D) : SamePin ⟨x, C⟩ ⟨e x, D⟩

private theorem nonlinearPinOn_match (data : FixedData w) (pc : Bool) (xs : List S.Variable) :
    Option.Rel (SamePin e hd)
      (xs.findSome? fun x =>
        (data.lookupChoice (S.domains x) pc).map fun c =>
          let C := match c with | .ba C | .center C | .pc _ C => C
          ⟨x, Finset.univ.filter fun a => a.val ∈ C⟩)
      ((xs.map e).findSome? fun y =>
        (data.lookupChoice (T.domains y) pc).map fun c =>
          let C := match c with | .ba C | .center C | .pc _ C => C
          ⟨y, Finset.univ.filter fun a => a.val ∈ C⟩) := by
  induction xs with
  | nil => exact .none
  | cons x xs ih =>
    simp only [List.map_cons, List.findSome?_cons, hd]
    cases choice : data.lookupChoice (S.domains x) pc with
    | none => exact ih
    | some c =>
      simp only [Option.map_some]
      apply Option.Rel.some
      apply SamePin.mk
      intro a
      simp [sameFrame_valueIso]

theorem sameFrame_nonlinearPin (data : FixedData w) (pc : Bool) :
    Option.Rel (SamePin e hd) (nonlinearPin data S pc) (nonlinearPin data T pc) := by
  unfold nonlinearPin
  rw [← sameFrame_vars S T e]
  exact nonlinearPinOn_match e hd data pc S.vars

theorem sameFrame_nonlinearChoice (data : FixedData w) :
    Option.Rel (SamePin e hd)
      ((nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true))
      ((nonlinearPin data T false).orElse (fun _ => nonlinearPin data T true)) := by
  have first := sameFrame_nonlinearPin e hd data false
  generalize nonlinearPin data S false = left at first ⊢
  generalize nonlinearPin data T false = right at first ⊢
  cases first with
  | none => exact sameFrame_nonlinearPin e hd data true
  | some pin => exact .some pin

include hd in
theorem sameFrame_nonlinearStage (number : A ≃ Fin (Fintype.card A)) (data : FixedData w)
    (tables : List.Forall₂ (fun (P : ExplicitTable S.D) (Q : ExplicitTable T.D) =>
      (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
      S.tables T.tables) :
    ScriptMatches number (fun out out' => outcomeWord number out = outcomeWord number out')
      (match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
       | some ⟨x, C⟩ => (reportCapAt S x C).bind fun _ => pure (restartOutcome (capAt S x C))
       | none => pure (.affine S))
      (match (nonlinearPin data T false).orElse (fun _ => nonlinearPin data T true) with
       | some ⟨x, C⟩ => (reportCapAt T x C).bind fun _ => pure (restartOutcome (capAt T x C))
       | none => pure (.affine T)) := by
  have choice := sameFrame_nonlinearChoice e hd data
  generalize (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) = left at choice ⊢
  generalize (nonlinearPin data T false).orElse (fun _ => nonlinearPin data T true) = right at choice ⊢
  cases choice with
  | none =>
    exact .done (congrArg (fun bits => [true, true] ++ bits)
      (sameFrame_frameWord_eq number ⟨e, hd, tables⟩))
  | some pin =>
    cases pin with
    | mk caps =>
      apply (sameFrame_reportCapAt e hd caps number).bind
      intro _ _ _
      apply ScriptMatches.done
      have out := sameFrame_capAt e hd caps tables
      generalize capAt S _ _ = left at out ⊢
      generalize capAt T _ _ = right at out ⊢
      cases out with
      | none => rfl
      | some same =>
        exact congrArg (fun bits => [true, false] ++ bits) (sameFrame_frameWord_eq number same)

end NonlinearRenaming

section WeakenedScanRenaming

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem ScriptMatches.foldlM_map {X : Type v} {Y : Type z} {V : Type v'} {W : Type z'}
    {number : A ≃ Fin (Fintype.card A)} {R : X → Y → Prop}
    (rename : V → W) (f : X → V → Script w X) (g : Y → W → Script w Y)
    (visit : ∀ x y a, R x y → ScriptMatches number R (f x a) (g y (rename a)))
    (xs : List V) {start : X} {start' : Y} (h : R start start') :
    ScriptMatches number R (xs.foldlM f start) ((xs.map rename).foldlM g start') := by
  induction xs generalizing start start' with
  | nil => exact .done h
  | cons a xs ih =>
    exact (visit start start' a h).bind fun _ _ next => ih next

variable {S T : Frame.{u,0} w}
variable (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)

omit [Fintype A] in
theorem samePointedCap_insert {x : S.Variable} {C : Finset (S.D x)}
    {D : Finset (T.D (e x))} (h : SamePointedCap e hd C D) (a : S.D x) :
    SamePointedCap e hd (insert a C) (insert (sameFrame_valueIso e hd x a) D) := by
  intro b
  simp only [Finset.mem_insert, (sameFrame_valueIso e hd x).injective.eq_iff, h b]

theorem sameFrame_reportCap {C : ∀ x, Finset (S.D x)} {D : ∀ y, Finset (T.D y)}
    (h : SameCaps e hd C D) (number : A ≃ Fin (Fintype.card A)) :
    ScriptMatches number Eq (reportCap S C) (reportCap T D) := by
  simp only [reportCap, report]
  apply ScriptMatches.observe _ (.done rfl)
  have masks := sameFrame_capMasks_eq e hd h
  have closed := Bool.decide_congr (sameFrame_capClosed_iff e hd h)
  have count := sameFrame_capTupleCount_eq e hd h
  rw [masks, closed, count]

theorem requestScript_matches (number : A ≃ Fin (Fintype.card A))
    {s t : Option (Frame.{u,0} w)} (matchRequest : Option.Rel SameFrame s t) :
    ScriptMatches number Eq (requestScript s) (requestScript t) := by
  cases matchRequest with
  | none => exact .done rfl
  | some same =>
    exact .ask (congrArg (fun bits => [false, false, false] ++ bits)
      (sameFrame_frameWord_eq number same)) (fun _ => .done rfl)

omit [Fintype A] [LinearOrder A] in
private theorem singleton_matches (x : S.Variable) (a : S.D x) :
    SamePointedCap e hd ({a} : Finset (S.D x))
      ({sameFrame_valueIso e hd x a} : Finset (T.D (e x))) := by
  intro b
  simp only [Finset.mem_singleton, (sameFrame_valueIso e hd x).injective.eq_iff]

theorem sameFrame_runWeakenedPin (number : A ≃ Fin (Fintype.card A))
    (tables : List.Forall₂ (fun (P : ExplicitTable S.D) (Q : ExplicitTable T.D) =>
      (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
      S.tables T.tables) (x : S.Variable) (a : S.D x) :
    ScriptMatches number Eq (runWeakenedPin S x a)
      (runWeakenedPin T (e x) (sameFrame_valueIso e hd x a)) := by
  have caps': SameCaps e hd
      (fun y => if r : x = y then {r ▸ a} else Finset.univ)
      (fun y => if r : e x = y then {r ▸ sameFrame_valueIso e hd x a} else Finset.univ) := by
    intro y b
    by_cases eq : x = y
    · subst y
      simp
    · simp [eq, e.injective.ne eq]
  unfold runWeakenedPin
  apply (sameFrame_reportCap e hd caps' number).bind
  intro _ _ _
  apply (requestScript_matches number (sameFrame_cap e hd caps' tables)).bind
  rintro b _ rfl
  apply ScriptMatches.observe _ (.done rfl)
  simp only [sameFrame_valueIso_coe]

include hd in
/-- Relate the weakened tests once their simultaneous replacement tables
are known to match in the prescribed order. -/
theorem sameFrame_scanWeakened (number : A ≃ Fin (Fintype.card A))
    (tables : List.Forall₂ (fun (P : ExplicitTable S.D) (Q : ExplicitTable T.D) =>
      (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
      S.tables T.tables)
    (weakenedTables : List.Forall₂ (fun (P : ExplicitTable (allWeakened S).D)
      (Q : ExplicitTable (allWeakened T).D) =>
      (P.scope.sort.map e = Q.scope.sort) ∧ (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2)
      (allWeakened S).tables (allWeakened T).tables) (xs : List S.Variable) :
    ScriptMatches number (Option.Rel (Option.Rel SameFrame))
      (scanWeakened S xs) (scanWeakened T (xs.map e)) := by
  induction xs with
  | nil => exact .done .none
  | cons x xs ih =>
    simp only [scanWeakened, List.map_cons]
    apply ScriptMatches.observe
    · simp only [eventObservations, sameFrame_idxOf S T e x, ← sameFrame_values_map e hd x,
        List.length_map]
    rw [← sameFrame_values_map e hd x]
    apply (ScriptMatches.foldlM_map (number := number) (R := SamePointedCap e hd)
      (sameFrame_valueIso e hd x) _ _ ?_ (S.values x) (start := ∅) (start' := ∅) (by
        intro a
        simp)).bind
    · intro left right h
      by_cases full : left = Finset.univ
      · simp only [ite_eq_left full, ite_eq_left ((samePointedCap_full e hd h).mp full)]
        exact ih
      · simp only [ite_eq_right full, ite_eq_right (mt (samePointedCap_full e hd h).mpr full)]
        apply (sameFrame_reportCapAt e hd h number).bind
        intro _ _ _
        exact .done (.some (sameFrame_capAt e hd h tables))
    · intro left right a h
      apply (sameFrame_runWeakenedPin (S := allWeakened S) (T := allWeakened T)
        e hd number weakenedTables x a).bind
      rintro b _ rfl
      cases b
      · exact .done h
      · exact .done (samePointedCap_insert e hd h a)

end WeakenedScanRenaming

section WeakenedTableRenaming

open ExplicitCSPTablesSpec (closedRows supportTest project cylinder essentialScope isFull)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w}
variable (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)

private abbrev renameScope (p : Finset S.Variable) : Finset T.Variable :=
  p.map e.toEquiv.toEmbedding

omit [Fintype A] [LinearOrder A] in
private theorem renameScope_sort (p : Finset S.Variable) :
    p.sort.map e = (renameScope e p).sort := by
  exact Finset.map_sort e.toEquiv.toEmbedding p (· ≤ ·) (· ≤ ·)
    (fun i _ j _ => (e.le_iff_le (x := i) (y := j)).symm)

private noncomputable def renameRow (p : Finset S.Variable) :
    ScopeTuple S.D p ≃ ScopeTuple T.D (renameScope e p) := by
  let P : ExplicitTable S.D := ⟨p, ∅⟩
  let Q : ExplicitTable T.D := ⟨renameScope e p, ∅⟩
  have hs : P.scope.sort.map e = Q.scope.sort := renameScope_sort e p
  refine Equiv.ofBijective (sameFrame_relabelRow e hs hd) ⟨?_, sameFrame_relabelRow_surjective e hd hs⟩
  intro r r' eq
  funext i
  apply Subtype.ext
  have h := congrArg (fun r : ScopeTuple T.D Q.scope => (r (sameFrame_scopeIso e hs i)).val) eq
  simpa only [sameFrame_relabelRow_coe] using h

omit [Fintype A] [LinearOrder A] in
@[simp]
private theorem renameRow_coe (p : Finset S.Variable) (r : ScopeTuple S.D p)
    (i : p) :
    (renameRow e hd p r (sameFrame_scopeIso e (renameScope_sort e p) i)).val = (r i).val :=
  sameFrame_relabelRow_coe (P := ⟨p, ∅⟩) (Q := ⟨renameScope e p, ∅⟩) e _ hd r i

private noncomputable abbrev renameTable (P : ExplicitTable S.D) : ExplicitTable T.D :=
  ⟨renameScope e P.scope, P.rows.map (renameRow e hd P.scope).toEmbedding⟩

omit [Fintype A] in
private theorem renameTable_matches (P : ExplicitTable S.D) :
    TableMatches e P (renameTable e hd P) := by
  refine ⟨renameScope_sort e P.scope, ?_⟩
  simp only [tableKey, renameTable, ofLex_toLex]
  congr 1
  ext k
  simp only [Finset.mem_image, Finset.mem_map_equiv]
  have key (r : ScopeTuple S.D P.scope) :
      rowKey r = rowKey (renameRow e hd P.scope r) :=
    (rowKeys_eq_iff (P := P) (Q := renameTable e hd P) e (renameScope_sort e P.scope) _ _).mpr
      (by intro i; simp)
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, by simpa using hr, (key r).symm⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r, rfl⟩ := (renameRow e hd P.scope).surjective r
    exact ⟨_, by simpa using hr, key r⟩

omit [Fintype A] in
private theorem tableMatch_renameTable {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatches e P Q) : renameTable e hd P = Q := by
  apply tableKey_injective
  apply ofLex.injective
  exact Prod.ext ((renameTable_matches e hd P).1.symm.trans h.1)
    ((renameTable_matches e hd P).2.symm.trans h.2)

omit [Fintype A] [LinearOrder A] in
private theorem renameScope_injective : Function.Injective (renameScope (S := S) (T := T) e) :=
  Finset.map_injective _

omit [Fintype A] [LinearOrder A] in
private theorem renameTable_injective : Function.Injective (renameTable e hd) := by
  rintro ⟨p, R⟩ ⟨q, U⟩ h
  have hs : p = q := renameScope_injective e (congrArg ExplicitTable.scope h)
  subst q
  have hr : R.map (renameRow e hd p).toEmbedding = U.map (renameRow e hd p).toEmbedding := by
    simpa only [renameTable, ExplicitTable.mk.injEq, heq_eq_eq, true_and] using h
  exact congrArg (ExplicitTable.mk p) (Finset.map_injective _ hr)

omit [Fintype A] [LinearOrder A] in
private theorem renameTable_surjective : Function.Surjective (renameTable e hd) := by
  rintro ⟨q, U⟩
  obtain ⟨p, scope⟩ : ∃ p, renameScope e p = q := by
    refine ⟨renameScope e.symm q, ?_⟩
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [renameScope]
  subst q
  let g := renameRow e hd p
  refine ⟨⟨p, U.map g.symm.toEmbedding⟩, ?_⟩
  unfold renameTable
  congr 1
  ext r
  simp [g]

private noncomputable def tableEquiv : ExplicitTable S.D ≃ ExplicitTable T.D :=
  Equiv.ofBijective (renameTable e hd) ⟨renameTable_injective e hd, renameTable_surjective e hd⟩

omit [Fintype A] [LinearOrder A] in
@[simp]
private theorem renameTable_full (P : ExplicitTable S.D) :
    isFull (renameTable e hd P) ↔ isFull P := by
  unfold isFull renameTable
  constructor
  · intro h
    ext r
    have hr : renameRow e hd P.scope r ∈ (Finset.univ : Finset (ScopeTuple T.D (renameScope e P.scope))) :=
      Finset.mem_univ _
    rw [← h] at hr
    simpa using hr
  · intro h
    simp [h]

omit [Fintype A] [LinearOrder A] in
private theorem renameScope_subset {p q : Finset S.Variable} (h : p ⊆ q) :
    renameScope e p ⊆ renameScope e q := by
  intro j hj
  obtain ⟨i, rfl⟩ := e.surjective j
  simpa using h (show i ∈ p by simpa using hj)

omit [Fintype A] [LinearOrder A] in
private theorem restrict_renameRow {p q : Finset S.Variable} (h : p ⊆ q)
    (r : ScopeTuple S.D q) :
    renameRow e hd p (Table.restrictTupleSpec h r) =
      Table.restrictTupleSpec (renameScope_subset e h) (renameRow e hd q r) := by
  funext j
  obtain ⟨i, rfl⟩ := (sameFrame_scopeIso e (renameScope_sort e p)).surjective j
  apply Subtype.ext
  rw [renameRow_coe]
  change (r ⟨i.val, h i.property⟩).val =
    (renameRow e hd q r ⟨e i.val, _⟩).val
  exact (renameRow_coe e hd q r ⟨i.val, h i.property⟩).symm

omit [Fintype A] in
private theorem renameTable_project (P : ExplicitTable S.D) (p : Finset S.Variable)
    (hp : p ⊆ P.scope) :
    renameTable e hd (project P p hp) =
      project (renameTable e hd P) (renameScope e p) (renameScope_subset e hp) := by
  unfold renameTable project
  congr 1
  ext r
  obtain ⟨r, rfl⟩ := (renameRow e hd p).surjective r
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, by simpa using hs, (restrict_renameRow e hd hp s).symm⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨s, rfl⟩ := (renameRow e hd P.scope).surjective s
    rw [← restrict_renameRow e hd hp s] at he
    exact ⟨s, by simpa using hs, (renameRow e hd p).injective he⟩

omit [Fintype A] in
private theorem renameTable_cylinder (P : ExplicitTable S.D) (q : Finset S.Variable)
    (hp : P.scope ⊆ q) :
    renameTable e hd (cylinder P q hp) =
      cylinder (renameTable e hd P) (renameScope e q) (renameScope_subset e hp) := by
  unfold renameTable cylinder
  congr 1
  ext r
  obtain ⟨r, rfl⟩ := (renameRow e hd q).surjective r
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
    Finset.mem_univ, true_and, ← restrict_renameRow e hd hp r]

omit [Fintype A] in
private theorem renameTable_supportTest (P : ExplicitTable S.D) (p : Finset S.Variable)
    (hp : p ⊆ P.scope) :
    supportTest (renameTable e hd P) (renameScope e p) (renameScope_subset e hp) ↔
      supportTest P p hp := by
  unfold supportTest
  have scope : (project P p hp).scope ⊆ P.scope := hp
  have cylinderCongr {R Q : ExplicitTable T.D} {q : Finset T.Variable}
      (eq : R = Q) (hR : R.scope ⊆ q) (hQ : Q.scope ⊆ q) :
      cylinder R q hR = cylinder Q q hQ := by subst Q; rfl
  have eq := (renameTable_cylinder e hd (project P p hp) P.scope scope).trans
    (cylinderCongr (renameTable_project e hd P p hp)
      (renameScope_subset e hp) (renameScope_subset e hp))
  have rows : (renameTable e hd (cylinder (project P p hp) P.scope hp)).rows =
      (cylinder (project (renameTable e hd P) (renameScope e p) (renameScope_subset e hp))
        (renameScope e P.scope) (renameScope_subset e hp)).rows := by
    exact (ExplicitTable.mk.injEq _ _ _ _ |>.mp eq).2.eq
  rw [← rows]
  exact (Finset.map_injective _).eq_iff

omit [Fintype A] [LinearOrder A] in
private theorem renameScope_erase (p : Finset S.Variable) (x : S.Variable) :
    renameScope e (p.erase x) = (renameScope e p).erase (e x) := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp [renameScope, Finset.mem_erase]

omit [Fintype A] in
private theorem renameScope_essential (P : ExplicitTable S.D) :
    renameScope e (essentialScope P) = essentialScope (renameTable e hd P) := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  have test := renameTable_supportTest e hd P (P.scope.erase i) (Finset.erase_subset _ _)
  have scope := renameScope_erase e P.scope i
  -- The test's subset witness is dependent on the erased scope.
  have supports :
      supportTest (renameTable e hd P) ((renameTable e hd P).scope.erase (e i))
        (Finset.erase_subset _ _) ↔ supportTest P (P.scope.erase i) (Finset.erase_subset _ _) := by
    have supportsCongr {p q : Finset T.Variable} (eq : p = q)
        (hp : p ⊆ (renameTable e hd P).scope) (hq : q ⊆ (renameTable e hd P).scope) :
        supportTest (renameTable e hd P) p hp ↔ supportTest (renameTable e hd P) q hq := by
      subst q
      rfl
    exact (supportsCongr scope _ _).symm.trans test
  have mem (p : Finset S.Variable) : e i ∈ renameScope e p ↔ i ∈ p := by
    simp [renameScope]
  rw [mem, essentialScope, essentialScope, Finset.mem_filter, Finset.mem_filter]
  exact and_congr (mem P.scope).symm supports.not.symm

private theorem renameTable_normalize (P : ExplicitTable S.D) :
    renameTable e hd (ExplicitCSPTablesSpec.normalize P) =
      ExplicitCSPTablesSpec.normalize (renameTable e hd P) := by
  unfold ExplicitCSPTablesSpec.normalize
  have projectCongr {p q : Finset T.Variable} (eq : p = q)
      (hp : p ⊆ (renameTable e hd P).scope) (hq : q ⊆ (renameTable e hd P).scope) :
      project (renameTable e hd P) p hp = project (renameTable e hd P) q hq := by
    subst q
    rfl
  exact (renameTable_project e hd P _ (Finset.filter_subset _ _)).trans
    (projectCongr (renameScope_essential e hd P) _ _)

omit [Fintype A] [LinearOrder A] in
private theorem renameRow_mapOperation (p : Finset S.Variable)
    (input : Fin m → ScopeTuple S.D p) :
    renameRow e hd p (fun i => S.operations i.val (fun j => input j i)) =
      fun i => T.operations i.val (fun j => renameRow e hd p (input j) i) := by
  funext i
  obtain ⟨i, rfl⟩ := (sameFrame_scopeIso e (renameScope_sort e p)).surjective i
  apply Subtype.ext
  rw [renameRow_coe]
  change w (fun j => (input j i).val) =
    w (fun j => (renameRow e hd p (input j) (sameFrame_scopeIso e (renameScope_sort e p) i)).val)
  simp only [renameRow_coe]

omit [Fintype A] [LinearOrder A] in
private theorem renameTable_closedRows (P : ExplicitTable S.D) :
    closedRows T.operations (renameTable e hd P) ↔ closedRows S.operations P := by
  let g := renameRow e hd P.scope
  have mem (a : ScopeTuple S.D P.scope) : g a ∈ (renameTable e hd P).rows ↔ a ∈ P.rows := by
    simp [g]
  constructor
  · intro h a ha
    exact (mem _).mp (by
      change renameRow e hd P.scope _ ∈ _
      rw [renameRow_mapOperation e hd P.scope a]
      exact h (fun j => g (a j)) (fun j => (mem _).mpr (ha j)))
  · intro h a ha
    let b := fun j => g.symm (a j)
    have eq (j : Fin m) : g (b j) = a j := g.apply_symm_apply _
    have hb (j : Fin m) : b j ∈ P.rows := (mem _).mp (eq j ▸ ha j)
    have hout := (mem _).mpr (h b hb)
    change renameRow e hd P.scope _ ∈ _ at hout
    rw [renameRow_mapOperation e hd P.scope b] at hout
    simpa only [show renameRow e hd P.scope = g from rfl, eq] using hout

open ExplicitCSPTablesSpec (strictRows compatibleRows weakenings replaceAll) in
private theorem renameTable_weakenings_mem (P Q : ExplicitTable S.D) :
    renameTable e hd Q ∈ weakenings T.operations (renameTable e hd P) ↔
      Q ∈ weakenings S.operations P := by
  have strict (R : Finset (ScopeTuple S.D P.scope)) :
      R.map (renameRow e hd P.scope).toEmbedding ∈ strictRows T.operations (renameTable e hd P) ↔
        R ∈ strictRows S.operations P := by
    simp only [strictRows, compatibleRows, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    exact and_congr (renameTable_closedRows e hd ⟨P.scope, R⟩) (Finset.map_ssubset_map)
  rw [weakenings, weakenings, Finset.mem_filter, Finset.mem_filter, renameTable_full]
  apply and_congr_left'
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨R, hR, eq⟩
    let g := renameRow e hd P.scope
    obtain ⟨R, rfl⟩ : ∃ R' : Finset (ScopeTuple S.D P.scope), R'.map g.toEmbedding = R := by
      refine ⟨R.map g.symm.toEmbedding, ?_⟩
      ext a
      simp [g]
    have hq : renameTable e hd (ExplicitCSPTablesSpec.normalize
        (⟨P.scope, R⟩ : ExplicitTable S.D)) = renameTable e hd Q :=
      (renameTable_normalize e hd ⟨P.scope, R⟩).trans eq
    exact ⟨R, (strict R).mp hR, renameTable_injective e hd hq⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R.map (renameRow e hd P.scope).toEmbedding, (strict R).mpr hR,
      (renameTable_normalize e hd ⟨P.scope, R⟩).symm⟩

open ExplicitCSPTablesSpec (replaceAll weakenings) in
private theorem renameTable_replaceAll
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables) :
    (replaceAll S.operations S.tables).map (tableEquiv e hd).toEmbedding =
      replaceAll T.operations T.tables := by
  have mapped {ss : List (ExplicitTable S.D)} {ts : List (ExplicitTable T.D)}
      (rel : List.Forall₂ (TableMatches e) ss ts) : ss.map (renameTable e hd) = ts := by
    induction rel with
    | nil => rfl
    | cons hyp _ ih =>
      simp only [List.map_cons, ih, tableMatch_renameTable e hd hyp]
  have occurrences := mapped tables
  ext Q
  obtain ⟨Q, rfl⟩ := (tableEquiv e hd).surjective Q
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, replaceAll, Finset.mem_biUnion,
    List.mem_toFinset, ← occurrences, List.mem_map]
  constructor
  · rintro ⟨P, hP, mem⟩
    refine ⟨renameTable e hd P, ⟨P, hP, rfl⟩, ?_⟩
    exact (renameTable_weakenings_mem e hd P Q).mpr mem
  · rintro ⟨P, ⟨S, hS, rfl⟩, mem⟩
    exact ⟨S, hS, (renameTable_weakenings_mem e hd S Q).mp mem⟩

private theorem mapScope_lt {X Y : Type} [LinearOrder X] [LinearOrder Y] (f : X ≃o Y)
    {left right : List X} : left.map f < right.map f ↔ left < right := by
  have forward (xs ys : List X) (h : xs < ys) : xs.map f < ys.map f := by
    change List.Lex (· < ·) xs ys at h
    induction h with
    | nil => exact List.Lex.nil
    | cons _ ih => exact List.Lex.cons ih
    | rel h => exact List.Lex.rel (f.lt_iff_lt.mpr h)
  constructor
  · intro h
    rcases lt_trichotomy left right with (lt | rfl | gt)
    · exact lt
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (forward _ _ gt)).elim
  · exact forward _ _

omit [Fintype A] in
private theorem renameTable_key_le (P Q : ExplicitTable S.D) :
    tableKey P ≤ tableKey Q ↔ tableKey (renameTable e hd P) ≤ tableKey (renameTable e hd Q) := by
  have keysP := renameTable_matches e hd P
  have keysQ := renameTable_matches e hd Q
  simp only [Prod.Lex.le_iff, ← keysP.2, ← keysQ.2]
  change P.scope.sort < Q.scope.sort ∨ P.scope.sort = Q.scope.sort ∧ _ ↔
    (renameTable e hd P).scope.sort < (renameTable e hd Q).scope.sort ∨
      (renameTable e hd P).scope.sort = (renameTable e hd Q).scope.sort ∧ _
  rw [← keysP.1, ← keysQ.1, mapScope_lt]
  rw [(List.map_injective_iff.mpr e.injective).eq_iff]

open ExplicitCSPTablesSpec (replaceAll) in
include hd in
/-- The simultaneous replacement preserves the ordered weakening list under
the same variable renaming, including normalization and deduplication. -/
theorem sameFrame_allWeakened_tables
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables) :
    List.Forall₂ (TableMatches e) (allWeakened S).tables (allWeakened T).tables := by
  let left := replaceAll S.operations S.tables
  let right := replaceAll T.operations T.tables
  let _ : LinearOrder (ExplicitTable S.D) := LinearOrder.lift' tableKey tableKey_injective
  let _ : LinearOrder (ExplicitTable T.D) := LinearOrder.lift' tableKey tableKey_injective
  have order : (left.sort (· ≤ ·)).map (renameTable e hd) = right.sort (· ≤ ·) := by
    have h := Finset.map_sort (tableEquiv e hd).toEmbedding left (· ≤ ·) (· ≤ ·)
      (fun P _ Q _ => renameTable_key_le e hd P Q)
    rw [renameTable_replaceAll e hd tables] at h
    exact h
  change List.Forall₂ (TableMatches e) (left.sort (· ≤ ·)) (right.sort (· ≤ ·))
  rw [← order]
  generalize left.sort (· ≤ ·) = list
  induction list with
  | nil => exact .nil
  | cons P ps ih => exact .cons (renameTable_matches e hd P) ih

end WeakenedTableRenaming


section PreparedPinRenaming

open IrreducibilityQueriesSpec
open private closureLog from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage

variable {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

private theorem pinCaps_match {d : Nat} {s : Labels S.D d} {t : Labels T.D d}
    (h : ∀ x, (s x).map (renameLabel e hd x) = t (e x))
    (x y : reached s) (a : S.D x.val) (b : S.D y.val) :
    let er := retainedOrderIso e (sameFrame_reachedLabels e hd h)
    b ∈ pinCaps s x a y ↔
      sameFrame_valueIso e hd y.val b ∈ pinCaps t (er x) (sameFrame_valueIso e hd x.val a) (er y) := by
  let rename (z : reached s) : reached t :=
    ⟨e z.val, (sameFrame_reachedLabels e hd h z.val).mp z.property⟩
  change b ∈ pinCaps s x a y ↔
    sameFrame_valueIso e hd y.val b ∈
      pinCaps t (rename x) (sameFrame_valueIso e hd x.val a) (rename y)
  by_cases hxy : x = y
  · subst y
    simp [pinCaps]
  · have her : rename x ≠ rename y := by
      intro eq
      apply hxy
      exact Subtype.ext (e.injective (congrArg Subtype.val eq))
    rw [pinCaps, dite_eq_right hxy, pinCaps, dite_eq_right her]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have app (z : reached s) (c : S.D z.val) :
        (t (e z.val)).map (fun f => f (sameFrame_valueIso e hd z.val c)) =
        (s z.val).map (fun f => f c) := by
      rw [← h z.val, Option.map_map]
      apply congrArg (fun f => (s z.val).map f)
      funext f
      exact renameLabel_apply e hd z.val f c
    rw [app x a, app y b]

/-- Projected query frames before imposing their indicated caps. -/
private abbrev queryBase (S : Frame.{u,0} w) (q : Query S.D) : Frame.{u,0} w :=
  S.retained (fun x : q.retained => x.val) q.tables

/-- Both queries retain corresponding original variables, list the same projected
occurrences in order, and cap corresponding domains by the same carrier values. -/
structure SameQuery (q : Query S.D) (r : Query T.D) : Prop where
  retained : ∀ x, x ∈ q.retained ↔ e x ∈ r.retained
  tables : List.Forall₂ (TableMatches (S := queryBase S q) (T := queryBase T r)
    (retainedOrderIso e retained)) q.tables r.tables
  caps : SameCaps (S := queryBase S q) (T := queryBase T r)
    (retainedOrderIso e retained) (fun x => hd x.val) q.caps r.caps

/-- Equality of the tested variable and agreement of the saved propagation and
projected table data. This relation persists while completing the pin family. -/
structure SamePreparedPin {d : Nat} (p : FailedPin S.D d) (q : FailedPin T.D d) : Prop where
  labels : ∀ x, (p.labels x).map (renameLabel e hd x) = q.labels (e x)
  tested : e p.tested.val = q.tested.val
  value : p.value.val = q.value.val
  tables : List.Forall₂ (fun (P : ExplicitTable (fun x : reached p.labels => S.D x.val))
      (Q : ExplicitTable (fun x : reached q.labels => T.D x.val)) =>
    (P.scope.sort.map (retainedOrderIso e (sameFrame_reachedLabels e hd labels)) = Q.scope.sort) ∧
      (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2) p.tables q.tables

/-- Preparing corresponding endpoint tests either skips both tests or stores
corresponding propagation and projected occurrences. -/
theorem sameFrame_preparePin {d : Nat} (p : Pin S.D d)
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (h : ∀ x, (run S.vars S.tables p.1 x).map (renameLabel e hd x) =
      run T.vars T.tables (renamePin e hd p).1 (e x)) :
    Option.Rel (SamePreparedPin e hd) (preparePin S.vars S.tables p)
      (preparePin T.vars T.tables (renamePin e hd p)) := by
  have hp := sameFrame_reachedLabels e hd h p.2.1
  by_cases hin : p.2.1 ∈ reached (run S.vars S.tables p.1)
  · have hin' : (renamePin e hd p).2.1 ∈ reached (run T.vars T.tables (renamePin e hd p).1) :=
      hp.mp hin
    simp only [preparePin, dite_eq_left hin, dite_eq_left hin']
    apply Option.Rel.some
    refine ⟨h, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · apply List.rel_map _ tables
      intro P Q rel
      exact ⟨projectionScope_eq e (sameFrame_reachedLabels e hd h) rel.1,
        projectionRowKeys_eq e hd (sameFrame_reachedLabels e hd h) rel.1 rel.2⟩
  · have hin' : (renamePin e hd p).2.1 ∉ reached (run T.vars T.tables (renamePin e hd p).1) :=
      fun eq => hin (hp.mpr eq)
    simp only [preparePin, dite_eq_right hin, dite_eq_right hin']
    exact .none

/-- Completion at corresponding carrier values uses corresponding queries. -/
theorem sameFrame_repin {d : Nat} {p : FailedPin S.D d} {q : FailedPin T.D d}
    (h : SamePreparedPin e hd p q) (a : S.D p.tested.val) (b : T.D q.tested.val)
    (value : a.val = b.val) :
    SameQuery e hd (p.repin a) (q.repin b) := by
  let er := retainedOrderIso e (sameFrame_reachedLabels e hd h.labels)
  refine ⟨sameFrame_reachedLabels e hd h.labels, h.tables, ?_⟩
  intro y c
  change c ∈ pinCaps p.labels p.tested a y ↔
    sameFrame_valueIso e hd y.val c ∈ pinCaps q.labels q.tested b (er y)
  have eq : er p.tested = q.tested := Subtype.ext h.tested
  have move {x : reached q.labels} (b : T.D x.val) (test : er p.tested = x)
      (value : a.val = b.val) :
      c ∈ pinCaps p.labels p.tested a y ↔
        sameFrame_valueIso e hd y.val c ∈ pinCaps q.labels x b (er y) := by
    subst x
    have hval : sameFrame_valueIso e hd p.tested.val a = b := Subtype.ext value
    rw [← hval]
    exact pinCaps_match e hd h.labels p.tested y a c
  exact move b eq value

/-- Applying corresponding query caps yields either two local rejections or two
raw frames with identical records under the ordinal renaming. -/
theorem sameFrame_queryFrame [Fintype A] {q : Query S.D} {r : Query T.D} (h : SameQuery e hd q r) :
    Option.Rel FrameEncodingSpec.SameFrame (queryFrame S q) (queryFrame T r) := by
  change Option.Rel FrameEncodingSpec.SameFrame ((queryBase S q).cap q.caps) ((queryBase T r).cap r.caps)
  exact sameFrame_cap (S := queryBase S q) (T := queryBase T r) (retainedOrderIso e h.retained)
    (fun x : q.retained => hd x.val) h.caps h.tables

/-- Matching masks have the same cardinalities, including the directly decided
singleton-only case. -/
theorem sameFrame_querySingleton {q : Query S.D} {r : Query T.D} (h : SameQuery e hd q r) :
    q.singletonOnly ↔ r.singletonOnly := by
  let er := retainedOrderIso e h.retained
  have cards (x : q.retained) : (q.caps x).card = (r.caps (er x)).card :=
    sameFrame_capCard_eq (S := queryBase S q) (T := queryBase T r) er
      (fun y : q.retained => hd y.val) h.caps x
  constructor
  · intro hs y
    obtain ⟨x, rfl⟩ := er.surjective y
    rw [← cards x]
    exact hs x
  · intro ht x
    rw [cards x]
    exact ht (er x)

set_option backward.isDefEq.respectTransparency false in
private theorem sameFrame_queryRowsNonempty {q : Query S.D} {r : Query T.D} (h : SameQuery e hd q r)
    {P : ExplicitTable (queryBase S q).D} {Q : ExplicitTable (queryBase T r).D}
    (rel : TableMatches (S := queryBase S q) (T := queryBase T r)
      (retainedOrderIso e h.retained) P Q) :
    (q.Rows P).Nonempty ↔ (r.Rows Q).Nonempty := by
  let er := retainedOrderIso e h.retained
  let dr : ∀ x : (queryBase S q).Variable,
      (queryBase T r).domains (er x) = (queryBase S q).domains x := fun x => hd x.val
  let row (u : ScopeTuple (queryBase S q).D P.scope) :=
    sameFrame_relabelRow (S := queryBase S q) (T := queryBase T r) er rel.1 dr u
  have capCongr (u : ScopeTuple (queryBase S q).D P.scope) (i : P.scope) :
      row u (sameFrame_scopeIso er rel.1 i) = sameFrame_valueIso (S := queryBase S q) (T := queryBase T r) er dr i.val (u i) := by
    apply Subtype.ext
    exact sameFrame_relabelRow_coe (S := queryBase S q) (T := queryBase T r) er rel.1 dr u i
  have caps (u : ScopeTuple (queryBase S q).D P.scope) :
      (∀ i : P.scope, u i ∈ q.caps i.val) ↔ (∀ j : Q.scope, row u j ∈ r.caps j.val) := by
    constructor
    · intro hc j
      obtain ⟨i, rfl⟩ := (sameFrame_scopeIso er rel.1).surjective j
      rw [capCongr]
      exact (h.caps i.val (u i)).mp (hc i)
    · intro hc i
      apply (h.caps i.val (u i)).mpr
      have hi := hc (sameFrame_scopeIso er rel.1 i)
      change row u (sameFrame_scopeIso er rel.1 i) ∈ r.caps (er i.val) at hi
      rwa [capCongr] at hi
  have rows := sameFrame_relabelRow_mem_iff (S := queryBase S q) (T := queryBase T r) er rel.1 dr rel.2
  simp only [Query.Rows, Finset.Nonempty, Finset.mem_filter]
  constructor
  · rintro ⟨u, hm, hc⟩
    exact ⟨row u, (rows u).mp hm, (caps u).mp hc⟩
  · rintro ⟨v, hm, hc⟩
    obtain ⟨u, eq⟩ := sameFrame_relabelRow_surjective (S := queryBase S q) (T := queryBase T r)
      er dr rel.1 v
    change row u = v at eq
    subst v
    exact ⟨u, (rows u).mpr hm, (caps u).mpr hc⟩

/-- A singleton-only query has the same locally evaluated reply after renaming. -/
theorem sameFrame_singletonReply {q : Query S.D} {r : Query T.D} (h : SameQuery e hd q r)
    (hs : q.singletonOnly) :
    q.reply (fun _ => false) = r.reply (fun _ => false) := by
  let er := retainedOrderIso e h.retained
  have cards (x : q.retained) : (q.caps x).card = (r.caps (er x)).card :=
    sameFrame_capCard_eq (S := queryBase S q) (T := queryBase T r) er
      (fun y : q.retained => hd y.val) h.caps x
  have caps : (∀ x, (q.caps x).Nonempty) ↔ (∀ y, (r.caps y).Nonempty) := by
    simp only [← Finset.card_pos]
    constructor
    · intro hq y
      obtain ⟨x, rfl⟩ := er.surjective y
      rw [← cards x]
      exact hq x
    · intro hr x
      rw [cards x]
      exact hr (er x)
  have rows : (q.tables.all fun P => decide (q.Rows P).Nonempty) =
      (r.tables.all fun Q => decide (r.Rows Q).Nonempty) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact all_of_forall₂ h.tables (fun _ _ => sameFrame_queryRowsNonempty e hd h)
  simp only [Query.reply, ite_eq_left hs, ite_eq_left ((sameFrame_querySingleton e hd h).mp hs),
    decide_eq_decide.mpr caps, rows]

/-- A cap generated by a class query has the same exact mask, operation answer,
and tuple enumeration charge after renaming. -/
theorem sameFrame_queryClosure {q : Query S.D} {r : Query T.D} (h : SameQuery e hd q r) :
    closureLog (queryBase S q) q.caps = closureLog (queryBase T r) r.caps :=
  sameFrame_closureLog_eq (S := queryBase S q) (T := queryBase T r) (retainedOrderIso e h.retained)
    (fun x : q.retained => hd x.val) h.caps

theorem sameFrame_queryReportCap [Fintype A] {q : Query S.D} {r : Query T.D}
    (h : SameQuery e hd q r) :
    reportCap (queryBase S q) q.caps = reportCap (queryBase T r) r.caps := by
  have event := sameFrame_queryClosure e hd h
  simp only [closureLog, List.cons.injEq, and_true, Event.closure.injEq] at event
  obtain ⟨masks, answer, tuples⟩ := event
  let emit (masks : List (List A)) (answer : Bool) (tuples : Nat) : Script w PUnit.{1} :=
    report (.closure masks answer tuples)
  change emit _ _ _ = emit _ _ _
  rw [masks, answer, tuples]

end PreparedPinRenaming


section CacheRenaming

open IrreducibilityQueriesSpec
open private query_same_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure

variable {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

private theorem tableMatches_biUnique : Relator.BiUnique (TableMatches (S := S) (T := T) e) := by
  constructor
  · intro P Q R hP hQ
    apply tableKey_injective
    apply congrArg toLex
    apply Prod.ext
    · exact List.map_inj_right e.injective |>.mp (hP.1.trans hQ.1.symm)
    · exact hP.2.trans hQ.2.symm
  · intro P Q R hQ hR
    apply tableKey_injective
    apply congrArg toLex
    exact Prod.ext (hQ.1.symm.trans hR.1) (hQ.2.symm.trans hR.2)

private theorem sameQuery_biUnique : Relator.BiUnique (SameQuery e hd) := by
  constructor
  · intro q q' r h h'
    obtain ⟨U, tables, caps⟩ := q
    obtain ⟨U', tables', caps'⟩ := q'
    have hU : U = U' := Finset.ext fun x => (h.retained x).trans (h'.retained x).symm
    subst U'
    let er := retainedOrderIso e h.retained
    have eqTables : tables = tables' :=
      ((tableMatches_biUnique (S := queryBase S ⟨U, tables, caps⟩) (T := queryBase T r) er).1.forall₂)
        h.tables h'.tables
    have eqCaps : caps = caps' := by
      funext x
      ext a
      exact (h.caps x a).trans (h'.caps x a).symm
    subst tables' caps'
    rfl
  · intro q r r' h h'
    obtain ⟨V, tables, caps⟩ := r
    obtain ⟨V', tables', caps'⟩ := r'
    have hV : V = V' := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (h.retained x).symm.trans (h'.retained x)
    subst V'
    let er := retainedOrderIso e h.retained
    have eqTables : tables = tables' :=
      ((tableMatches_biUnique (S := queryBase S q) (T := queryBase T ⟨V, tables, caps⟩) er).2.forall₂)
        h.tables h'.tables
    have eqCaps : caps = caps' := by
      funext y
      obtain ⟨x, rfl⟩ := er.surjective y
      ext b
      obtain ⟨a, rfl⟩ := (sameFrame_valueIso (S := queryBase S q)
        (T := queryBase T ⟨V, tables, caps⟩) er (fun x => hd x.val) x).surjective b
      exact (h.caps x a).symm.trans (h'.caps x a)
    subst tables' caps'
    rfl

theorem sameFrame_querySame [Fintype A] {q q' : Query S.D} {r r' : Query T.D}
    (first : SameQuery e hd q r) (second : SameQuery e hd q' r') :
    FiniteDecisionSpec.Query.same S q q' = FiniteDecisionSpec.Query.same T r r' := by
  apply Bool.eq_iff_iff.mpr
  rw [query_same_iff, query_same_iff]
  constructor
  · rintro rfl
    exact (sameQuery_biUnique e hd).2 first second
  · rintro rfl
    exact (sameQuery_biUnique e hd).1 first second

/-- The ordered caches agree entry by entry on all fields used by a cache lookup. -/
def SamePinCache (seen : PinCache S) (seen' : PinCache T) : Prop :=
  List.Forall₂ (fun a b => SameQuery e hd a.1 b.1 ∧ a.2 = b.2) seen seen'

theorem sameFrame_findCachedPin [Fintype A] {q : Query S.D} {r : Query T.D}
    (query : SameQuery e hd q r) {seen : PinCache S} {seen' : PinCache T}
    (caches : SamePinCache e hd seen seen') :
    Option.Rel (fun a b => SameQuery e hd a.1 b.1 ∧ a.2 = b.2)
      (seen.find? (fun a => FiniteDecisionSpec.Query.same S a.1 q))
      (seen'.find? (fun b => FiniteDecisionSpec.Query.same T b.1 r)) := by
  induction caches with
  | nil => exact .none
  | @cons a b as bs entries _ ih =>
    rw [List.find?_cons, List.find?_cons, sameFrame_querySame e hd entries.1 query]
    cases FiniteDecisionSpec.Query.same T b.1 r
    · exact ih
    · exact .some entries

end CacheRenaming


section CachedPinRenaming

open IrreducibilityQueriesSpec

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

theorem sameFrame_runCachedPin (number : A ≃ Fin (Fintype.card A))
    {q : Query S.D} {r : Query T.D} (query : SameQuery e hd q r)
    {seen : PinCache S} {seen' : PinCache T} (caches : SamePinCache e hd seen seen') :
    ScriptMatches number (fun a b => a.1 = b.1 ∧ SamePinCache e hd a.2 b.2)
      (runCachedPin S q seen) (runCachedPin T r seen') := by
  unfold runCachedPin
  have lookups := sameFrame_findCachedPin e hd query caches
  generalize left : seen.find? (fun a => FiniteDecisionSpec.Query.same S a.1 q) = found at lookups ⊢
  generalize right : seen'.find? (fun b => FiniteDecisionSpec.Query.same T b.1 r) = found' at lookups ⊢
  cases lookups with
  | some related =>
    exact .done ⟨related.2, caches⟩
  | none =>
    simp only
    have single := sameFrame_querySingleton e hd query
    by_cases localDecision : q.singletonOnly
    · rw [ite_eq_left localDecision, ite_eq_left (single.mp localDecision)]
      have reply := sameFrame_singletonReply e hd query localDecision
      exact .done ⟨reply, .cons ⟨query, reply⟩ caches⟩
    · rw [ite_eq_right localDecision, ite_eq_right (mt single.mpr localDecision)]
      have closure : ScriptMatches number Eq
          (reportCap (queryBase S q) q.caps) (reportCap (queryBase T r) r.caps) := by
        rw [← sameFrame_queryReportCap e hd query]
        exact .observe rfl (.done rfl)
      apply closure.bind
      intro _ _ _
      apply (requestScript_matches number (sameFrame_queryFrame e hd query)).bind
      rintro b _ rfl
      exact .done ⟨rfl, .cons ⟨query, rfl⟩ caches⟩

end CachedPinRenaming


section ClassCompletionRenaming

open IrreducibilityQueriesSpec

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

/-- Completion visits the same carrier values in the same order and gathers
the same mask, provided the cached query step preserves the two caches. -/
theorem sameFrame_completeClassPins (number : A ≃ Fin (Fintype.card A))
    (CacheMatches : PinCache S → PinCache T → Prop)
    (cached : ∀ {q : Query S.D} {r : Query T.D}, SameQuery e hd q r →
      ∀ {seen : PinCache S} {seen' : PinCache T}, CacheMatches seen seen' →
        ScriptMatches number (fun a b => a.1 = b.1 ∧ CacheMatches a.2 b.2)
          (runCachedPin S q seen) (runCachedPin T r seen'))
    {d : Nat} {p : FailedPin S.D d} {q : FailedPin T.D d}
    (prepared : SamePreparedPin e hd p q) {seen : PinCache S} {seen' : PinCache T}
    (caches : CacheMatches seen seen') :
    ScriptMatches number (fun C D => Frame.eraseSubtype C = Frame.eraseSubtype D)
      (completeClassPins S p seen) (completeClassPins T q seen') := by
  let valueIso : S.D p.tested.val ≃ T.D q.tested.val := Equiv.subtypeEquivRight (by
    intro a
    rw [← prepared.tested, hd])
  have coe_value (a : S.D p.tested.val) : (valueIso a).val = a.val := rfl
  have values : (S.values p.tested.val).map valueIso = T.values q.tested.val := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    have keys := sameFrame_values S T e hd p.tested.val
    rw [prepared.tested] at keys
    simpa only [List.map_map, Function.comp_def, coe_value] using keys.symm
  let compatible (left : Finset (S.D p.tested.val) × PinCache S)
      (right : Finset (T.D q.tested.val) × PinCache T) : Prop :=
    (∀ a, a ∈ left.1 ↔ valueIso a ∈ right.1) ∧ CacheMatches left.2 right.2
  unfold completeClassPins
  apply ScriptMatches.observe
  · have idx : T.vars.idxOf q.tested.val = S.vars.idxOf p.tested.val := by
      rw [← prepared.tested]
      exact sameFrame_idxOf S T e p.tested.val
    simp only [eventObservations, ← values, List.length_map, idx]
  rw [← values]
  apply (ScriptMatches.foldlM_map (number := number) (R := compatible) valueIso _ _ ?_
    (S.values p.tested.val) (start := (∅, seen)) (start' := (∅, seen')) (by
      exact ⟨fun a => by simp, caches⟩)).bind
  · intro left right h
    apply ScriptMatches.done
    apply Finset.ext
    intro a
    simp only [Frame.eraseSubtype, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨valueIso b, (h.1 b).mp hb, coe_value b⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨c, rfl⟩ := valueIso.surjective b
      exact ⟨c, (h.1 c).mpr hb, (coe_value c).symm⟩
  · intro left right a h
    apply (cached (sameFrame_repin e hd prepared a (valueIso a) (coe_value a).symm) h.2).bind
    rintro ⟨b, next⟩ ⟨b', next'⟩ ⟨rfl, nextMatch⟩
    apply ScriptMatches.observe
    · simp only [eventObservations, coe_value]
    cases b with
    | false => exact .done ⟨h.1, nextMatch⟩
    | true =>
      apply ScriptMatches.done
      refine ⟨?_, nextMatch⟩
      intro c
      change c ∈ insert a left.1 ↔ valueIso c ∈ insert (valueIso a) right.1
      simp only [Finset.mem_insert, valueIso.injective.eq_iff, h.1 c]

end ClassCompletionRenaming


section ComponentScanRenaming

open IrreducibilityQueriesSpec

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
variable (hd : ∀ x, T.domains (e x) = S.domains x)

omit [Fintype A] in
private theorem samePin_of_mask {x : S.Variable} {y : T.Variable}
    (index : e x = y) (C : Finset (S.D x)) (D : Finset (T.D y))
    (mask : Frame.eraseSubtype C = Frame.eraseSubtype D) :
    SamePin e hd ⟨x, C⟩ ⟨y, D⟩ := by
  subst y
  apply SamePin.mk
  intro a
  rw [← mem_eraseSubtype C a, mask]
  exact mem_eraseSubtype D (sameFrame_valueIso e hd x a)

theorem sameFrame_scanClassPins (number : A ≃ Fin (Fintype.card A))
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    {d : Nat} (root : Nat) (pins : List (Pin S.D d)) {seen : PinCache S} {seen' : PinCache T}
    (caches : SamePinCache e hd seen seen') :
    ScriptMatches number (Option.Rel (SamePin e hd)) (scanClassPins S d root pins seen)
      (scanClassPins T d root (pins.map (renamePin e hd)) seen') := by
  induction pins generalizing seen seen' with
  | nil => exact .done .none
  | cons p ps ih =>
    simp only [List.map_cons, scanClassPins]
    have prepared := sameFrame_preparePin e hd p tables (sameFrame_runLabels e hd p.1 tables)
    generalize pS : preparePin S.vars S.tables p = record at prepared ⊢
    generalize pT : preparePin T.vars T.tables (renamePin e hd p) = record' at prepared ⊢
    cases prepared with
    | none => exact ih caches
    | @some left right related =>
      have queries := sameFrame_repin e hd related left.value right.value related.value
      apply (sameFrame_runCachedPin e hd number queries caches).bind
      rintro ⟨ok, cache⟩ ⟨ok', cache'⟩ ⟨rfl, same⟩
      apply ScriptMatches.observe
      · rw [sameFrame_classPinReplyEvent e hd root p ok]
      cases ok with
      | true => exact ih same
      | false =>
        apply (sameFrame_completeClassPins e hd number (SamePinCache e hd)
          (fun {_q _r} query {_seen _seen'} cacheMatch =>
            sameFrame_runCachedPin e hd number query cacheMatch)
          related same).bind
        intro C D covered
        exact .done (.some (samePin_of_mask e hd related.tested C D covered))

include hd in
set_option backward.isDefEq.respectTransparency false in
/-- Component roots, prepared class pins, cache hits and the completion of a
failed family all commute with order-preserving frame renaming. -/
theorem sameFrame_scanComponents (number : A ≃ Fin (Fintype.card A))
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables) (roots : List S.Variable) :
    ScriptMatches number (Option.Rel (Option.Rel SameFrame))
      (scanComponents S roots) (scanComponents T (roots.map e)) := by
  induction roots with
  | nil => exact .done .none
  | cons root roots ih =>
    simp only [List.map_cons, scanComponents]
    let er := testComponentIso e tables root
    let dr := testComponent_domains e hd tables root
    let d := Fintype.card A
    have scans := sameFrame_scanClassPins er dr number
      (testComponent_tableMatches e hd tables root) (d := d) (S.vars.idxOf root)
      (orderedPins (testComponent S root) d) (seen := []) (seen' := []) .nil
    rw [sameFrame_orderedPins er dr] at scans
    rw [sameFrame_idxOf S T e root]
    apply scans.bind
    intro left right outputs
    cases outputs with
    | none => exact ih
    | some restriction =>
      cases restriction with
      | @mk x C D cap =>
        have pointed : SamePointedCap e hd (x := x.val) C D := by
          intro a
          exact cap a
        apply (sameFrame_reportCapAt e hd pointed number).bind
        intro _ _ _
        exact .done (.some (sameFrame_capAt e hd pointed tables))

end ComponentScanRenaming

section StageTraceRenaming

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem sameFrame_stageScript (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {S T : Frame.{u,0} w}
    (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables) :
    ScriptMatches number (fun out out' => outcomeWord number out = outcomeWord number out')
      (stageScript data S) (stageScript data T) := by
  have same : SameFrame S T := ⟨e, hd, tables⟩
  refine ScriptMatches.observe ?_ ?_
  · simp only [eventObservations, sameFrame_frameWord_eq number same]
  change ScriptMatches number _
    (match S.baseCase with
     | some b => pure (Outcome.answer (w := w) b)
     | none => _)
    (match T.baseCase with
     | some b => pure (Outcome.answer (w := w) b)
     | none => _)
  rw [← sameFrame_baseCase_eq same]
  split
  · exact .done rfl
  have pair := sameFrame_pairTest e hd tables
  cases pS : PairPropagation.Recipe.test S.tables <;>
    cases pT : PairPropagation.Recipe.test T.tables <;>
    simp only [pS, pT, SamePairOutcome] at pair
  · exact .done rfl
  case restrict.restrict allowedS allowedT =>
    let capsS : ∀ x, Finset (S.D x) := fun x => Finset.univ.filter fun a =>
      (⟨x, a⟩ : PairPropagation.Value S.D) ∈ allowedS
    let capsT : ∀ x, Finset (T.D x) := fun x => Finset.univ.filter fun a =>
      (⟨x, a⟩ : PairPropagation.Value T.D) ∈ allowedT
    have caps : SameCaps e hd capsS capsT := by
      intro x a
      simpa only [capsS, capsT, Finset.mem_filter, Finset.mem_univ, true_and,
        sameFrame_valuesIso_apply] using pair ⟨x, a⟩
    apply (sameFrame_reportCap e hd caps number).bind
    intro _ _ _
    exact .done ((restartOutcome_words number (sameFrame_cap e hd caps tables)).symm)
  case certify.certify =>
    have components := sameFrame_scanComponents e hd number tables (componentRoots S)
    rw [sameFrame_componentRoots e tables] at components
    apply components.bind
    intro _ _ matched
    cases matched with
    | some same => exact .done ((restartOutcome_words number same).symm)
    | none =>
      have scan := sameFrame_scanWeakened e hd number tables
        (sameFrame_allWeakened_tables e hd tables) S.vars
      rw [sameFrame_vars S T e] at scan
      apply scan.bind
      intro _ _ matched
      cases matched with
      | none => exact sameFrame_nonlinearStage e hd number data tables
      | some same => exact .done ((restartOutcome_words number same).symm)

theorem referenceRun_renaming (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {S T : Frame.{u,0} w}
    (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)
    (tables : List.Forall₂ (TableMatches e) S.tables T.tables)
    (replies : Nat → Bool) :
    List.Forall₂ (SameEncodedEvent number)
      (referenceRun data T replies).2 (referenceRun data S replies).2 ∧
    outcomeWord number (referenceRun data T replies).1 =
      outcomeWord number (referenceRun data S replies).1 := by
  obtain ⟨out, log⟩ := (sameFrame_stageScript data number e hd tables).runOrdinal replies 0
  refine ⟨?_, out.symm⟩
  have swap {left right : Log w} (h : List.Forall₂ (SameEncodedEvent number) left right) :
      List.Forall₂ (SameEncodedEvent number) right left := by
    induction h with
    | nil => exact .nil
    | cons e _ ih => exact .cons e.symm ih
  exact swap log

end StageTraceRenaming

section Installation

/-- Transport the encoded reference from a parsed representative back to the
original frame. The order isomorphism must preserve the sequence of queries,
observations, and replies, as well as the terminal word. -/
def ReferenceRenaming : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (S T : Frame.{u,0} w), FrameEncodingSpec.SameFrame S T → ∀ replies : Nat → Bool,
      List.Forall₂ (SameEncodedEvent number)
        (referenceRun data T replies).2 (referenceRun data S replies).2 ∧
      outcomeWord number (referenceRun data T replies).1 =
        outcomeWord number (referenceRun data S replies).1

theorem referenceRenaming : ReferenceRenaming.{u} := by
  intro A finite order m w data number S T renamed replies
  obtain ⟨e, domains, tables⟩ := renamed
  exact referenceRun_renaming data number e domains tables replies

/-- Assemble the stage once its local step has been realized as a bit routine. -/
theorem consistencyTime_of_replayStep
    (capShape : FrameEncodingSpec.CapShapeStatement.{u})
    (componentShape : FrameEncodingSpec.ComponentShapeStatement.{u})
    (roundTrip : FrameEncodingSpec.FrameRoundTripStatement.{u})
    (parseExact : FrameEncodingSpec.ParseExactStatement.{u})
    (rawSize : FrameEncodingSpec.RawSizeBoundStatement.{u})
    (weakeningShape : FrameEncodingSpec.WeakeningShapeStatement.{u})
    (installEvaluator : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      {w : (Fin m → A) → A} (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
        ∃ evaluate : Word → Transition, ReplayStepAgrees data number evaluate ∧
          Nonempty (OracleDriver.WordRoutine id transitionWord evaluate)) :
    ConsistencyStageSpec.ConsistencyTime.{u} := by
  intro A finite order m w data number
  obtain ⟨evaluate, agree, ⟨step⟩⟩ := installEvaluator data number
  let p := replayProgram evaluate
  let r : Installed p := ⟨startRoutine, step, resumeRoutine⟩
  let steps := ordinalTransitionBound (Fintype.card A)
  let framePayload := framePayloadBound (Fintype.card A) data.arityBound
  let observationPayload := observationPayloadBound (Fintype.card A) m
  let payload := framePayload + observationPayload
  let sizes := replaySizeBound steps payload
  refine ⟨p, r, sizes, steps, invocationWorkBound r sizes steps, ?_⟩
  intro S hS replies
  let entry := FrameEncodingSpec.frameWord number S
  obtain ⟨T, parsed, _, same⟩ := roundTrip number data.arityBound S hS
  obtain ⟨entryEq, hT⟩ := parseExact number data.arityBound entry T parsed
  have canonical : FrameEncodingSpec.parseFrame number w data.arityBound
      (FrameEncodingSpec.frameWord number T) = some T := entryEq ▸ parsed
  obtain ⟨logs, outcome⟩ := referenceRenaming data number S T same replies
  have hrun := replayProgram_polynomial_run_parsed data number agree step steps payload T replies canonical
    (referenceRun_polynomial data T replies number)
    (fun raw bit mem => by
      simpa only [payload, Polynomial.eval_add] using
        (referenceQuery_length_le capShape componentShape weakeningShape rawSize
          data T hT number replies mem).trans (Nat.le_add_right _ _))
    (fun event mem => by
      simpa only [payload, Polynomial.eval_add] using
        (referenceObservation_length_le componentShape data T hT number replies mem).trans
          (Nat.le_add_left _ _))
    (by
      simpa only [payload, Polynomial.eval_add] using
        (referenceOutcomeWord_length_le capShape rawSize data T hT number replies).trans
          (Nat.le_add_right _ _))
  simp only [entryEq] at hrun
  obtain ⟨inputSize, startSize, stepSize, cost, run, time⟩ := hrun
  have trace := Runs.of_sameEncodedEvents r number run logs outcome
  have stepSize' : (referenceRun data S replies).2.length + 1 ≤ steps.eval entry.length := by
    rw [← logs.length_eq]
    exact stepSize
  cases h : referenceRun data S replies with
  | mk out log =>
    simp only [h] at trace stepSize' ⊢
    exact ⟨inputSize, startSize, stepSize', cost, trace, time⟩

theorem consistencyTime_of_wordStep
    (capShape : FrameEncodingSpec.CapShapeStatement.{u})
    (componentShape : FrameEncodingSpec.ComponentShapeStatement.{u})
    (roundTrip : FrameEncodingSpec.FrameRoundTripStatement.{u})
    (parseExact : FrameEncodingSpec.ParseExactStatement.{u})
    (rawSize : FrameEncodingSpec.RawSizeBoundStatement.{u})
    (weakeningShape : FrameEncodingSpec.WeakeningShapeStatement.{u})
    (installStep : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      {w : (Fin m → A) → A} (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
        Nonempty (OracleDriver.WordRoutine id transitionWord (wordStep data number))) :
    ConsistencyStageSpec.ConsistencyTime.{u} :=
  consistencyTime_of_replayStep capShape componentShape roundTrip parseExact rawSize weakeningShape
    (fun data number => ⟨wordStep data number, (fun _ _ _ _ => rfl), installStep data number⟩)

end Installation

namespace BaseCaseEncoding

open TimeModelSpec (Word)
open OracleDriver (ExactRun)
open Turing Turing.TM2.Stmt

private def Within {C : Type} (step : C → Option C) (initial final : C) (limit : Nat) : Prop :=
  ∃ ticks ≤ limit, ExactRun step initial final ticks

private theorem Within.one {C : Type} {step : C → Option C} {a b : C} {n : Nat}
    (h : step a = some b) (bound : 1 ≤ n) : Within step a b n :=
  ⟨1, bound, ExactRun.one h⟩

private theorem Within.next {C : Type} {step : C → Option C} {a b c : C} {n m : Nat}
    (h : step a = some b) (r : Within step b c n) (bound : 1 + n ≤ m) :
    Within step a c m := by
  obtain ⟨ticks, le, path⟩ := r
  exact ⟨1 + ticks, by omega, (ExactRun.one h).append path⟩

/-- Read the bit payloads tagged by true, stopping at a false delimiter. -/
def frameField : Word → Word
  | true :: b :: tail => b :: frameField tail
  | _ => []

/-- The parsed state encoding has a leading success tag before the frame field. -/
def entryFromParsed : Word → Word
  | true :: tail => frameField tail
  | _ => []

theorem entryFromParsed_field (entry rest : Word) :
    entryFromParsed (true :: TimeModelSpec.separatePair (entry, rest)) = entry := by
  unfold entryFromParsed TimeModelSpec.separatePair
  induction entry with
  | nil => rfl
  | cons b tail ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, frameField, ih]

/-- Translate the retaining machine's base-case response to a stage terminal
outcome. Any other tag gives the fallback false result. -/
def finishFromRetained : Word → Word
  | true :: _ :: tail => finishFromRetained tail
  | false :: false :: b :: _ => [true, false, b]
  | _ => [true, false, false]

theorem finishFromRetained_field (entry : Word) (b : Bool) :
    finishFromRetained (TimeModelSpec.separatePair (entry, [false, b])) = [true, false, b] := by
  unfold TimeModelSpec.separatePair
  induction entry with
  | nil => rfl
  | cons bit tail ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, finishFromRetained, ih]

private inductive Stack | input | buffer | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .output}, fun k => by cases k <;> simp⟩

private def contents (input buffer output : Word) : Stack → Word
  | .input => input
  | .buffer => buffer
  | .output => output

@[simp] private theorem update_input (i b o x : Word) :
    Function.update (contents i b o) Stack.input x = contents x b o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_buffer (i b o x : Word) :
    Function.update (contents i b o) Stack.buffer x = contents i x o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i b o x : Word) :
    Function.update (contents i b o) Stack.output x = contents i b x := by
  funext k
  cases k <;> rfl

private abbrev Stmt (P : Type) := TM2.Stmt (fun _ : Stack => Bool) P (Option Bool)
private def jump {P : Type} (p : P) : Stmt P := goto (fun _ => p)
private def bit (b : Option Bool) : Bool := b.getD false
private def popBit {P : Type} (k : Stack) (present empty : Stmt P) : Stmt P :=
  pop k (fun _ b => b) (branch Option.isSome present empty)
private def finish {P : Type} : Stmt P := load (fun _ => none) halt

private abbrev machine {P : Type} [Fintype P] (program : P → Stmt P) (start : P) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := P
  main := start
  σ := Option Bool
  initialState := none
  m := program

private def cfg {P : Type} (p : Option P) (store : Option Bool) (input buffer output : Word) :
    TM2.Cfg (fun _ : Stack => Bool) P (Option Bool) :=
  ⟨p, store, contents input buffer output⟩

private abbrev atPhase {P : Type} (p : P) := cfg (some p)

private theorem init_eq {P : Type} [Fintype P] (program : P → Stmt P) (p : P) (w : Word) :
    initList (machine program p) w = atPhase p none w [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq {P : Type} [Fintype P] (program : P → Stmt P) (p : P) (w : Word) :
    haltList (machine program p) w = cfg none none [] [] w := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

namespace Extract

private inductive Phase | header | field | discard | reverse
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.header, .field, .discard, .reverse}, fun p => by cases p <;> simp⟩

private def program : Phase → Stmt Phase
  | .header => popBit .input
      (branch bit (jump .field) (jump .discard)) (jump .reverse)
  | .field => popBit .input
      (branch bit (popBit .input (push .buffer bit (jump .field)) (jump .reverse)) (jump .discard))
      (jump .reverse)
  | .discard => popBit .input (jump .discard) (jump .reverse)
  | .reverse => popBit .buffer (push .output bit (jump .reverse)) finish

private abbrev tm := machine program .header

local macro "extract_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program,
    popBit, jump, finish, bit, contents] <;> rfl)

private theorem reverse_run (saved out : Word) (store : Option Bool) :
    Within tm.step (atPhase .reverse store [] saved out)
      (cfg none none [] [] (saved.reverse ++ out)) (saved.length + 1) := by
  induction saved generalizing out store with
  | nil => exact Within.one (by extract_step) (by simp)
  | cons b saved ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact Within.next (step := tm.step) (b := atPhase .reverse (some b) [] saved (b :: out))
      (by extract_step) (ih (b :: out) (some b)) (by simp only [List.length_cons]; omega)

private theorem discard_run (input saved : Word) (store : Option Bool) :
    Within tm.step (atPhase .discard store input saved [])
      (cfg none none [] [] saved.reverse) (input.length + saved.length + 2) := by
  induction input generalizing store with
  | nil =>
    apply Within.next (step := tm.step) (b := atPhase .reverse none [] saved []) (by extract_step)
    · simpa using reverse_run saved [] none
    · simp; omega
  | cons b input ih =>
    exact Within.next (step := tm.step) (b := atPhase .discard (some b) input saved []) (by extract_step)
      (ih (some b)) (by simp only [List.length_cons]; omega)

private theorem field_run (input saved : Word) (store : Option Bool) :
    Within tm.step (atPhase .field store input saved [])
      (cfg none none [] [] (saved.reverse ++ frameField input))
      (2 * input.length + saved.length + 2) := by
  induction input using frameField.induct generalizing saved store with
  | case1 b tail ih =>
    simp only [frameField, List.length_cons]
    exact Within.next (step := tm.step) (b := atPhase .field (some b) tail (b :: saved) []) (by extract_step)
      (by simpa using ih (b :: saved) (some b)) (by omega)
  | case2 input notTwo =>
    cases input with
    | nil =>
      apply Within.next (step := tm.step) (b := atPhase .reverse none [] saved []) (by extract_step)
      · simpa [frameField] using reverse_run saved [] none
      · omega
    | cons b tail =>
      cases b with
      | false =>
        apply Within.next (step := tm.step) (b := atPhase .discard (some false) tail saved []) (by extract_step)
        · simpa [frameField] using discard_run tail saved (some false)
        · simp only [List.length_cons]; omega
      | true =>
        cases tail with
        | nil =>
          apply Within.next (step := tm.step) (b := atPhase .reverse none [] saved []) (by extract_step)
          · simpa [frameField] using reverse_run saved [] none
          · omega
        | cons b tail => exact (notTwo b tail rfl).elim

private theorem run (input : Word) :
    Within tm.step (initList tm input) (haltList tm (entryFromParsed input)) (2 * input.length + 3) := by
  rw [init_eq, halt_eq]
  cases input with
  | nil =>
    exact Within.next (step := tm.step) (b := atPhase .reverse none [] [] []) (by extract_step)
      (reverse_run [] [] none) (by decide)
  | cons b tail =>
    cases b with
    | false =>
      exact Within.next (step := tm.step) (b := atPhase .discard (some false) tail [] []) (by extract_step)
        (discard_run tail [] (some false)) (by simp only [List.length_cons, List.length_nil]; omega)
    | true =>
      exact Within.next (step := tm.step) (b := atPhase .field (some true) tail [] []) (by extract_step)
        (field_run tail [] (some true)) (by simp only [List.length_cons, List.length_nil]; omega)

/-- Extract the entry frame from a parsed continuation in linear time. -/
noncomputable def routine : OracleDriver.WordRoutine id id entryFromParsed where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + 3
    outputsFun := fun x => {
      steps := Classical.choose (run x)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (run x)).2
      steps_le_m := by
        simpa using (Classical.choose_spec (run x)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end Extract

namespace Finish

private inductive Phase | skipField | status | answer | discard (result : Bool)
  deriving DecidableEq, Fintype

private def terminal (b : Bool) : Stmt Phase :=
  push .output (fun _ => b) (push .output (fun _ => false) (push .output (fun _ => true) finish))

private def program : Phase → Stmt Phase
  | .skipField => popBit .input
      (branch bit (popBit .input (jump .skipField) (jump (.discard false))) (jump .status))
      (jump (.discard false))
  | .status => popBit .input
      (branch bit (jump (.discard false)) (jump .answer)) (jump (.discard false))
  | .answer => pop .input (fun _ b => b) (goto fun st => .discard (bit st))
  | .discard b => popBit .input (jump (.discard b)) (terminal b)

private abbrev tm := machine program .skipField

local macro "finish_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program,
    popBit, jump, finish, bit, contents, terminal] <;> rfl)

private theorem discard_run (tail : Word) (store : Option Bool) (b : Bool) :
    Within tm.step (atPhase (.discard b) store tail [] [])
      (cfg none none [] [] [true, false, b]) (tail.length + 1) := by
  induction tail generalizing store with
  | nil => exact Within.one (by finish_step) (by simp)
  | cons c tail ih =>
    exact Within.next (step := tm.step) (b := atPhase (.discard b) (some c) tail [] [])
      (by finish_step) (ih (some c)) (by simp only [List.length_cons]; omega)

private theorem status_run (tail : Word) (store : Option Bool) :
    Within tm.step (atPhase .status store tail [] [])
      (cfg none none [] [] (finishFromRetained (false :: tail))) (tail.length + 2) := by
  cases tail with
  | nil =>
    exact Within.next (step := tm.step) (b := atPhase (.discard false) none [] [] [])
      (by finish_step) (discard_run [] none false) (by simp)
  | cons status tail =>
    cases status with
    | true =>
      exact Within.next (step := tm.step) (b := atPhase (.discard false) (some true) tail [] [])
        (by finish_step) (discard_run tail (some true) false) (by simp only [List.length_cons]; omega)
    | false =>
      apply Within.next (step := tm.step) (n := tail.length + 2) (b := atPhase .answer (some false) tail [] []) (by finish_step)
      · cases tail with
        | nil =>
          exact Within.next (step := tm.step) (b := atPhase (.discard false) none [] [] [])
            (by finish_step) (discard_run [] none false) (by simp)
        | cons b tail =>
          exact Within.next (step := tm.step) (b := atPhase (.discard b) (some b) tail [] [])
            (by finish_step) (discard_run tail (some b) b) (by simp only [List.length_cons]; omega)
      · simp only [List.length_cons]; omega

private theorem skip_run (input : Word) (store : Option Bool) :
    Within tm.step (atPhase .skipField store input [] [])
      (cfg none none [] [] (finishFromRetained input)) (input.length + 2) := by
  induction input using finishFromRetained.induct generalizing store with
  | case1 b tail ih =>
    exact Within.next (step := tm.step) (b := atPhase .skipField (some b) tail [] [])
      (by finish_step) (ih (some b)) (by simp only [List.length_cons]; omega)
  | case2 b tail =>
    exact Within.next (step := tm.step) (b := atPhase .status (some false) (false :: b :: tail) [] [])
      (by finish_step) (status_run _ (some false)) (by simp only [List.length_cons]; omega)
  | case3 input notTwo notAnswer =>
    cases input with
    | nil =>
      exact Within.next (step := tm.step) (b := atPhase (.discard false) none [] [] [])
        (by finish_step) (discard_run [] none false) (by simp)
    | cons b tail =>
      cases b with
      | false =>
        exact Within.next (step := tm.step) (b := atPhase .status (some false) tail [] [])
          (by finish_step) (status_run _ (some false)) (by simp only [List.length_cons]; omega)
      | true =>
        cases tail with
        | nil =>
          exact Within.next (step := tm.step) (b := atPhase (.discard false) none [] [] [])
            (by finish_step) (discard_run [] none false) (by simp)
        | cons b tail => exact (notTwo b tail rfl).elim

private theorem run (input : Word) :
    Within tm.step (initList tm input) (haltList tm (finishFromRetained input)) (input.length + 2) := by
  rw [init_eq, halt_eq]
  exact skip_run input none

/-- Drop the retained entry and format the base-case answer in linear time. -/
noncomputable def routine : OracleDriver.WordRoutine id id finishFromRetained where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun x => {
      steps := Classical.choose (run x)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (run x)).2
      steps_le_m := by
        simpa using (Classical.choose_spec (run x)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end Finish

namespace Select

/-- Return a completed stage transition or restore the saved state for the
non-base evaluator. The leading bit selects the latter when true. -/
def decided (answer : Option Bool) (saved : Word) : Word :=
  match answer with
  | none => true :: saved
  | some b => [false, true, false, b]

private def verdict (saved : Word) : Word → Word
  | true :: _ => decided none saved
  | false :: b :: _ => decided (some b) saved
  | _ => decided (some false) saved

private def skipEntry (saved : Word) : Word → Word
  | true :: _ :: tail => skipEntry saved tail
  | false :: tail => verdict saved tail
  | _ => decided (some false) saved

private def collect (saved : Word) : Word → Word
  | true :: b :: tail => collect (b :: saved) tail
  | false :: tail => skipEntry saved.reverse tail
  | _ => decided (some false) saved.reverse

def choose (input : Word) : Word := collect [] input

private theorem skipEntry_pair (saved entry result : Word) :
    skipEntry saved (TimeModelSpec.separatePair (entry, result)) = verdict saved result := by
  induction entry with
  | nil => rfl
  | cons bit entry ih =>
    simpa only [TimeModelSpec.separatePair, List.flatMap_cons, List.cons_append, List.nil_append,
      skipEntry] using ih

private theorem collect_pair (state saved tail : Word) :
    collect saved (TimeModelSpec.separatePair (state, tail)) =
      skipEntry (saved.reverse ++ state) tail := by
  induction state generalizing saved with
  | nil => simp [TimeModelSpec.separatePair, collect]
  | cons bit state ih =>
    simpa only [TimeModelSpec.separatePair, List.flatMap_cons, List.cons_append, List.nil_append,
      collect, List.reverse_cons, List.append_assoc, List.singleton_append] using ih (bit :: saved)

theorem choose_base (state entry : Word) (b : Bool) :
    choose (TimeModelSpec.separatePair (state, TimeModelSpec.separatePair (entry, [false, b]))) =
      [false, true, false, b] := by
  rw [choose, collect_pair, skipEntry_pair]
  rfl

theorem choose_nonBase (state entry : Word) :
    choose (TimeModelSpec.separatePair (state, TimeModelSpec.separatePair (entry, [true]))) =
      true :: state := by
  rw [choose, collect_pair, skipEntry_pair]
  rfl

private inductive Phase | capture | skip | verdict | answer | discard (result : Option Bool) |
  erase (answer : Bool) | restore
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.capture, .skip, .verdict, .answer, .discard none, .discard (some false), .discard (some true),
      .erase false, .erase true, .restore}, fun p => by
    cases p with
    | discard o => cases o with
      | none => simp
      | some b => cases b <;> simp
    | erase b => cases b <;> simp
    | _ => simp⟩

private def terminal (b : Bool) : Stmt Phase :=
  push .output (fun _ => b) (push .output (fun _ => false)
    (push .output (fun _ => true) (push .output (fun _ => false) finish)))

private abbrev reject : Phase := .discard (some false)

private def program : Phase → Stmt Phase
  | .capture => popBit .input
      (branch bit (popBit .input (push .buffer bit (jump .capture)) (jump reject)) (jump .skip))
      (jump reject)
  | .skip => popBit .input
      (branch bit (popBit .input (jump .skip) (jump reject)) (jump .verdict))
      (jump reject)
  | .verdict => popBit .input (branch bit (jump (.discard none)) (jump .answer)) (jump reject)
  | .answer => pop .input (fun _ b => b) (goto fun s => .discard (some (bit s)))
  | .discard answer => popBit .input (jump (.discard answer))
      (jump (match answer with | none => .restore | some b => .erase b))
  | .erase b => popBit .buffer (jump (.erase b)) (terminal b)
  | .restore => popBit .buffer (push .output bit (jump .restore))
      (push .output (fun _ => true) finish)

private abbrev tm := machine program .capture

local macro "choose_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, popBit, jump,
    finish, bit, contents, terminal] <;> rfl)

private theorem erase_run (saved : Word) (store : Option Bool) (b : Bool) :
    Within tm.step (atPhase (.erase b) store [] saved [])
      (cfg none none [] [] (decided (some b) saved.reverse)) (saved.length + 1) := by
  induction saved generalizing store with
  | nil => exact Within.one (by choose_step) (by simp)
  | cons a saved ih =>
    apply Within.next (step := tm.step) (b := atPhase (.erase b) (some a) [] saved []) (by choose_step)
    · exact ih (some a)
    · simp only [List.length_cons]; omega

private theorem restore_run (saved dest : Word) (store : Option Bool) :
    Within tm.step (atPhase .restore store [] saved dest)
      (cfg none none [] [] (true :: (saved.reverse ++ dest))) (saved.length + 1) := by
  induction saved generalizing dest store with
  | nil => exact Within.one (by choose_step) (by simp)
  | cons a saved ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Within.next (step := tm.step) (b := atPhase .restore (some a) [] saved (a :: dest))
      (by choose_step) (ih (a :: dest) (some a)) (by simp only [List.length_cons]; omega)

private theorem discard_run (answer : Option Bool) (input saved : Word) (store : Option Bool) :
    Within tm.step (atPhase (.discard answer) store input saved [])
      (cfg none none [] [] (decided answer saved.reverse)) (input.length + saved.length + 2) := by
  induction input generalizing store with
  | nil =>
    cases answer with
    | none =>
      apply Within.next (step := tm.step) (b := atPhase .restore none [] saved []) (by choose_step)
      · simpa [decided] using restore_run saved [] none
      · simp only [List.length_nil, Nat.zero_add]; omega
    | some b =>
      exact Within.next (step := tm.step) (b := atPhase (.erase b) none [] saved []) (by choose_step)
        (erase_run saved none b) (by simp only [List.length_nil, Nat.zero_add]; omega)
  | cons a input ih =>
    exact Within.next (step := tm.step) (b := atPhase (.discard answer) (some a) input saved [])
      (by choose_step) (ih (some a)) (by simp only [List.length_cons]; omega)

private theorem verdict_run (input saved : Word) (store : Option Bool) :
    Within tm.step (atPhase .verdict store input saved [])
      (cfg none none [] [] (verdict saved.reverse input)) (input.length + saved.length + 3) := by
  match input with
  | [] =>
    exact Within.next (step := tm.step) (b := atPhase reject none [] saved []) (by choose_step)
      (discard_run (some false) [] saved none) (by simp only [List.length_nil, Nat.zero_add]; omega)
  | true :: tail =>
    exact Within.next (step := tm.step) (b := atPhase (.discard none) (some true) tail saved [])
      (by choose_step) (discard_run none tail saved (some true)) (by simp only [List.length_cons]; omega)
  | false :: [] =>
    apply Within.next (step := tm.step) (n := saved.length + 3)
      (b := atPhase .answer (some false) [] saved []) (by choose_step)
    · exact Within.next (step := tm.step) (b := atPhase reject none [] saved [])
        (by choose_step) (discard_run (some false) [] saved none) (by simp only [List.length_nil, Nat.zero_add]; omega)
    · simp only [List.length_cons, List.length_nil]; omega
  | false :: b :: tail =>
    apply Within.next (step := tm.step) (n := tail.length + saved.length + 3)
      (b := atPhase .answer (some false) (b :: tail) saved []) (by choose_step)
    · exact Within.next (step := tm.step) (b := atPhase (.discard (some b)) (some b) tail saved [])
        (by choose_step) (discard_run (some b) tail saved (some b)) (by omega)
    · simp only [List.length_cons]; omega

private theorem skip_run (input saved : Word) (store : Option Bool) :
    Within tm.step (atPhase .skip store input saved [])
      (cfg none none [] [] (skipEntry saved.reverse input)) (input.length + saved.length + 4) := by
  match input with
  | [] =>
    exact Within.next (step := tm.step) (b := atPhase reject none [] saved []) (by choose_step)
      (discard_run (some false) [] saved none) (by simp; omega)
  | [true] =>
    exact Within.next (step := tm.step) (b := atPhase reject none [] saved []) (by choose_step)
      (discard_run (some false) [] saved none) (by simp; omega)
  | false :: tail =>
    exact Within.next (step := tm.step) (b := atPhase .verdict (some false) tail saved [])
      (by choose_step) (verdict_run tail saved (some false)) (by simp only [List.length_cons]; omega)
  | true :: b :: tail =>
    exact Within.next (step := tm.step) (b := atPhase .skip (some b) tail saved [])
      (by choose_step) (skip_run tail saved (some b)) (by simp only [List.length_cons]; omega)
termination_by input.length

private theorem collect_run (input saved : Word) (store : Option Bool) :
    Within tm.step (atPhase .capture store input saved [])
      (cfg none none [] [] (collect saved input)) (input.length + saved.length + 4) := by
  match input with
  | [] =>
    exact Within.next (step := tm.step) (b := atPhase reject none [] saved []) (by choose_step)
      (discard_run (some false) [] saved none) (by simp; omega)
  | [true] =>
    exact Within.next (step := tm.step) (b := atPhase reject none [] saved []) (by choose_step)
      (discard_run (some false) [] saved none) (by simp; omega)
  | false :: tail =>
    exact Within.next (step := tm.step) (b := atPhase .skip (some false) tail saved [])
      (by choose_step) (skip_run tail saved (some false)) (by simp only [List.length_cons]; omega)
  | true :: b :: tail =>
    exact Within.next (step := tm.step) (b := atPhase .capture (some b) tail (b :: saved) [])
      (by choose_step) (collect_run tail (b :: saved) (some b)) (by simp only [List.length_cons]; omega)
termination_by input.length

private theorem run (input : Word) :
    Within tm.step (initList tm input) (haltList tm (choose input)) (input.length + 4) := by
  rw [init_eq, halt_eq]
  simpa [choose] using collect_run input [] none

/-- Parse both self-delimited retained fields and either emit a terminal
answer or restore the full continuation. -/
noncomputable def routine : OracleDriver.WordRoutine id id choose where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 4
    outputsFun := fun x => {
      steps := Classical.choose (run x)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (run x)).2
      steps_le_m := by simpa using (Classical.choose_spec (run x)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end Select

end BaseCaseEncoding

section BaseFinish

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- A parsed entry in the base-case branch finishes immediately after the
stage observation, returning the exact reference answer bit. -/
theorem wordStep_finish_baseCase (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {entry : Word} {S : Frame.{u,0} w} {b : Bool}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (base : S.baseCase = some b) :
    transitionWord (wordStep data number (observeWord entry 1 [])) = [true, false, b] := by
  rw [wordStep, readState_observeWord, wordStepDecoded, parsed]
  simp [stageScript, report, Script.bind, Script.replay, base, render, transitionWord, outcomeWord]
  rfl

private noncomputable def parseStateWordRoutine :
    OracleDriver.WordRoutine id id (fun state => parsedStateWord (readState state)) :=
  let r := StateParser.routine
  {
    code := {
      tm := r.code.tm
      inputAlphabet := r.code.inputAlphabet
      outputAlphabet := r.code.outputAlphabet
      time := r.code.time
      outputsFun := r.code.outputsFun
    }
    finiteAlphabet := r.finiteAlphabet
  }

private noncomputable def baseFinishPipeline
    (internalTime : FrameEncodingSpec.InternalTime.{u})
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    OracleDriver.WordRoutine id id
      (fun state => BaseCaseEncoding.finishFromRetained
        (let entry := BaseCaseEncoding.entryFromParsed (parsedStateWord (readState state))
         TimeModelSpec.separatePair (entry, FrameEncodingSpec.baseCaseFrame number w data.arityBound entry))) := by
  let encodedBase := fun entry =>
    TimeModelSpec.separatePair (entry, FrameEncodingSpec.baseCaseFrame number w data.arityBound entry)
  let baseMachine : OracleDriver.WordRoutine id id encodedBase := Classical.choice
    (OracleDriver.WordRoutine.of_polyTime (internalTime w number data.arityBound).2.1)
  let formatted := RoutineComposition.compose baseMachine BaseCaseEncoding.Finish.routine
  let frameOnly := RoutineComposition.compose parseStateWordRoutine BaseCaseEncoding.Extract.routine
  exact RoutineComposition.compose
    (f := BaseCaseEncoding.entryFromParsed ∘ (fun state => parsedStateWord (readState state)))
    (g := BaseCaseEncoding.finishFromRetained ∘ encodedBase) frameOnly formatted

/-- Install the terminal base-case transition through the native state parser,
the upstream retaining base-case computation, and the native answer formatter. -/
noncomputable def baseFinishRoutine
    (internalTime : FrameEncodingSpec.InternalTime.{u})
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    let Valid := {entry : Word //
      ∃ S b, FrameEncodingSpec.parseFrame number w data.arityBound entry = some S ∧
        S.baseCase = some b}
    OracleDriver.WordRoutine (fun entry : Valid => observeWord entry.val 1 []) transitionWord
      (fun entry => wordStep data number (observeWord entry.val 1 [])) := by
  let r := baseFinishPipeline internalTime data number
  exact {
    code := {
      tm := r.code.tm
      inputAlphabet := r.code.inputAlphabet
      outputAlphabet := r.code.outputAlphabet
      time := r.code.time
      outputsFun := fun input => by
        have eq : transitionWord (wordStep data number (observeWord input.val 1 [])) =
            BaseCaseEncoding.finishFromRetained
              (let entry := BaseCaseEncoding.entryFromParsed
                (parsedStateWord (readState (observeWord input.val 1 [])))
               TimeModelSpec.separatePair (entry,
                 FrameEncodingSpec.baseCaseFrame number w data.arityBound entry)) := by
          obtain ⟨S, b, parsed, base⟩ := input.property
          rw [wordStep_finish_baseCase data number parsed base]
          simp only [readState_observeWord, parsedStateWord, BaseCaseEncoding.entryFromParsed_field,
            FrameEncodingSpec.baseCaseFrame, parsed, base]
          exact (BaseCaseEncoding.finishFromRetained_field input.val b).symm
        rw [eq]
        exact r.code.outputsFun (observeWord input.val 1 [])
    }
    finiteAlphabet := r.finiteAlphabet
  }

end BaseFinish

namespace RoutineRetain

open TimeModelSpec (Word separatePair)
open OracleDriver Turing Turing.TM2.Stmt
open Function (update)
open private update_joinedWords from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver

private inductive Key | main | saved | argument
  deriving DecidableEq

private inductive Phase | copy | rewind | call | separator | prefix | finish
  deriving DecidableEq

private instance : Fintype Key :=
  ⟨{.main, .saved, .argument}, fun k => by cases k <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.copy, .rewind, .call, .separator, .prefix, .finish}, fun p => by cases p <;> simp⟩

variable {f : Word → Word} (routine : WordRoutine id id f)

private def banks : Unit → Routine := fun _ => routine.bank

private def driver : Phase → Stmt (K := Key) (L := Phase) (banks routine)
  | .copy =>
    pop (wordStack (banks routine) .main) (remember (banks routine))
      (branch (fun s => s.1.isSome)
        (push (wordStack (banks routine) .saved) (fun s => s.1.getD false)
          (push (wordStack (banks routine) .argument) (fun s => s.1.getD false)
            (load (fun s => remember (banks routine) s none) (goto fun _ => .inl .copy))))
        (goto fun _ => .inl .rewind))
  | .rewind => moveStmt (banks routine) (wordStack (banks routine) .argument)
      (wordStack (banks routine) .main) id id (.inl .rewind) (.inl .call)
  | .call => enterCall (banks routine) .call () .main .main .separator
  | .separator => push (wordStack (banks routine) .main) (fun _ => false)
      (goto fun _ => .inl .prefix)
  | .prefix =>
    pop (wordStack (banks routine) .saved) (remember (banks routine))
      (branch (fun s => s.1.isSome)
        (push (wordStack (banks routine) .main) (fun s => s.1.getD false)
          (push (wordStack (banks routine) .main) (fun _ => true)
            (load (fun s => remember (banks routine) s none) (goto fun _ => .inl .prefix))))
        (goto fun _ => .inl .finish))
  | .finish => halt

private abbrev tm : FinTM2 := machine (banks routine) (driver routine) .main .main .copy

private def slots (main saved argument : Word) : Option Key → Word
  | some .main => main
  | some .saved => saved
  | some .argument => argument
  | none => []

@[simp] private theorem update_main (main saved argument next : Word) :
    update (slots main saved argument) (some .main) next = slots next saved argument := by
  funext key
  cases key with
  | none => rfl
  | some key => cases key <;> rfl

@[simp] private theorem update_saved (main saved argument next : Word) :
    update (slots main saved argument) (some .saved) next = slots main next argument := by
  funext key
  cases key with
  | none => rfl
  | some key => cases key <;> rfl

@[simp] private theorem update_argument (main saved argument next : Word) :
    update (slots main saved argument) (some .argument) next = slots main saved next := by
  funext key
  cases key with
  | none => rfl
  | some key => cases key <;> rfl

private abbrev cfg (phase : Phase) (main saved argument : Word) : (tm routine).Cfg :=
  quiet (banks routine) phase (slots main saved argument)

private theorem copy_cons (b : Bool) (input saved argument : Word) :
    (tm routine).step (cfg routine .copy (b :: input) saved argument) =
      some (cfg routine .copy input (b :: saved) (b :: argument)) := by
  simp [tm, FinTM2.step, machine, TM2.step, driver, link, TM2.stepAux, slots,
    wordStack, ← update_joinedWords, remember, cfg, quiet, initialStore]
  rfl

private theorem copy_empty (saved argument : Word) :
    (tm routine).step (cfg routine .copy [] saved argument) =
      some (cfg routine .rewind [] saved argument) := by
  simp [tm, FinTM2.step, machine, TM2.step, driver, link, TM2.stepAux, slots,
    wordStack, ← update_joinedWords, remember, cfg, quiet, initialStore]
  rfl

private theorem copy_run (input saved argument : Word) :
    ExactRun (tm routine).step (cfg routine .copy input saved argument)
      (cfg routine .rewind [] (input.reverse ++ saved) (input.reverse ++ argument))
      (input.length + 1) := by
  induction input generalizing saved argument with
  | nil => exact copy_empty routine saved argument
  | cons b input ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using
      (ExactRun.one (copy_cons routine b input saved argument)).append
        (ih (b :: saved) (b :: argument))

private theorem rewind_run (saved argument : Word) :
    ExactRun (tm routine).step (cfg routine .rewind [] saved argument)
      (cfg routine .call argument.reverse saved []) (argument.length + 1) := by
  have move := move_exact (link (banks routine) (driver routine))
    (wordStack (banks routine) .argument) (wordStack (banks routine) .main)
      (by simp [wordStack]) id id (.inl .rewind) (.inl .call) rfl (initialStore (banks routine))
      (joinedWords (banks routine) (slots [] saved argument))
  simp only [wordStack, ← update_joinedWords, joinedWords_word, slots, update_argument, update_main,
    List.map_id_fun, Function.comp_id, List.append_nil, id_eq] at move
  exact move

private theorem separator (result saved : Word) :
    (tm routine).step (cfg routine .separator result saved []) =
      some (cfg routine .prefix (false :: result) saved []) := by
  simp [tm, FinTM2.step, machine, TM2.step, driver, link, TM2.stepAux, slots,
    wordStack, ← update_joinedWords, cfg, quiet, initialStore]
  rfl

private theorem prefix_cons (b : Bool) (result saved : Word) :
    (tm routine).step (cfg routine .prefix result (b :: saved) []) =
      some (cfg routine .prefix (true :: b :: result) saved []) := by
  simp [tm, FinTM2.step, machine, TM2.step, driver, link, TM2.stepAux, slots,
    wordStack, ← update_joinedWords, remember, cfg, quiet, initialStore]
  rfl

private theorem prefix_empty (result : Word) :
    (tm routine).step (cfg routine .prefix result [] []) =
      some (cfg routine .finish result [] []) := by
  simp [tm, FinTM2.step, machine, TM2.step, driver, link, TM2.stepAux, slots,
    wordStack, ← update_joinedWords, remember, cfg, quiet, initialStore]
  rfl

private theorem prefix_run (result saved : Word) :
    ExactRun (tm routine).step (cfg routine .prefix result saved [])
      (cfg routine .finish (saved.reverse.flatMap (fun b => [true, b]) ++ result) [] [])
      (saved.length + 1) := by
  induction saved generalizing result with
  | nil => exact prefix_empty routine result
  | cons b saved ih =>
    simpa only [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using
      (ExactRun.one (prefix_cons routine b result saved)).append (ih (true :: b :: result))

private theorem init_eq (input : Word) :
    initList (tm routine) input = cfg routine .copy input [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl key =>
    cases key with
    | none => rfl
    | some key => cases key <;> rfl
  | inr key => rfl

private theorem halt_eq (result : Word) :
    haltList (tm routine) result =
      (⟨none, initialStore (banks routine), joinedWords (banks routine) (slots result [] [])⟩ :
        (tm routine).Cfg) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl key =>
    cases key with
    | none => rfl
    | some key => cases key <;> rfl
  | inr key => rfl

private theorem finish (result : Word) :
    (tm routine).step (cfg routine .finish result [] []) = some (haltList (tm routine) result) := by
  rw [halt_eq]
  rfl

private theorem exact (input : Word) :
    ExactRun (tm routine).step (initList (tm routine) input)
      (haltList (tm routine) (separatePair (input, f input)))
      (3 * input.length + OracleDriverSpec.callCost input (f input) (routine.work input) + 5) := by
  have rewind := rewind_run routine input.reverse input.reverse
  simp only [List.reverse_reverse, List.length_reverse] at rewind
  have run := (routine.code.outputsFun input).evals_in_steps
  change ExactRun ((banks routine ()).tm.step)
    (initList (banks routine ()).tm (input.map (banks routine ()).inputAlphabet.symm))
    (haltList (banks routine ()).tm ((f input).map (banks routine ()).outputAlphabet.symm))
    (routine.work input) at run
  have called := call_exact (banks routine) (driver routine) () .main .main .call .separator
    rfl (slots input input.reverse []) rfl (f input) run
  simp only [update_main, slots, List.append_nil] at called
  have first := copy_run routine input [] []
  simp only [List.append_nil] at first
  have putPrefix := prefix_run routine (false :: f input) input.reverse
  simp only [List.reverse_reverse, List.length_reverse] at putPrefix
  rw [init_eq]
  have tailRun := ExactRun.one (separator routine (f input) input.reverse)
  have last := ExactRun.one (finish routine (separatePair (input, f input)))
  convert (((((first.append rewind).append called).append tailRun).append putPrefix).append last) using 1
  simp only [OracleDriverSpec.callCost]
  omega

/-- Copy a routine's input onto the result with the standard self-delimiting
field representation. The machine charges both scans of the saved input. -/
noncomputable def withInputBound (size : Polynomial Nat)
    (sizeBound : ∀ input, (f input).length ≤ size.eval input.length) :
    WordRoutine id id (fun input => separatePair (input, f input)) where
  code := {
    tm := tm routine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 5 * Polynomial.X + routine.code.time + 2 * size + 9
    outputsFun := fun input => {
      steps := 3 * input.length + OracleDriverSpec.callCost input (f input) (routine.work input) + 5
      evals_in_steps := by
        change ExactRun (tm routine).step _ _
          (3 * input.length + OracleDriverSpec.callCost input (f input) (routine.work input) + 5)
        simpa only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some] using exact routine input
      steps_le_m := by
        have work := (routine.code.outputsFun input).steps_le_m
        have len := sizeBound input
        change routine.work input ≤ routine.code.time.eval input.length at work
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
          OracleDriverSpec.callCost, id_eq]
        omega
    }
  }
  finiteAlphabet := Classical.choice (machine_finiteAlphabet (banks routine) (driver routine) .main .main .copy)

end RoutineRetain

namespace RoutineBranch

open TimeModelSpec (Word)
open OracleDriver Turing Turing.TM2.Stmt
open Function (update)

private inductive Phase
  | choose | run (tag : Bool) | finish
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.choose, .run false, .run true, .finish}, fun p => by
    cases p with
    | run b => cases b <;> simp
    | _ => simp⟩

/-- Read a binary tag and send the remaining word to the corresponding branch.
The empty input has the empty word as its result. -/
def dispatch (f : Bool → Word → Word) : Word → Word
  | [] => []
  | tag :: payload => f tag payload

variable {f : Bool → Word → Word} (routines : ∀ tag, WordRoutine id id (f tag))

private def banks (tag : Bool) : Routine := (routines tag).bank

private def driver : Phase → Stmt (K := Unit) (L := Phase) (banks routines)
  | .choose => pop (wordStack (banks routines) ()) (remember (banks routines)) <|
      branch (fun st => st.1.isSome)
        (branch (fun st => st.1.getD false)
          (load (fun st => remember (banks routines) st none) (goto fun _ => .inl (.run true)))
          (load (fun st => remember (banks routines) st none) (goto fun _ => .inl (.run false))))
        (goto fun _ => .inl .finish)
  | .run tag => enterCall (banks routines) (.run tag) tag () () .finish
  | .finish => halt

private abbrev tm : FinTM2 :=
  machine (banks routines) (driver routines) () () .choose

private def words (input : Word) : Option Unit → Word
  | none => []
  | some _ => input

private theorem update_words (a b : Word) :
    update (update (words a) (some ()) []) (some ())
      (b ++ update (words a) (some ()) [] (some ())) = words b := by
  funext k
  cases k with
  | none => simp [words]
  | some k => cases k; simp [words]

private theorem pop_words (tag : Bool) (payload : Word) :
    update (joinedWords (banks routines) (words (tag :: payload)))
      (wordStack (banks routines) ()) payload =
    joinedWords (banks routines) (words payload) := by
  funext k
  cases k with
  | inl j =>
    cases j with
    | none => simp [joinedWords, words]
    | some a => cases a; simp [joinedWords, words]
  | inr j => simp [joinedWords]

private theorem init_eq (word : Word) :
    initList (tm routines) word = quiet (banks routines) .choose (words word) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k; rfl
  | inr k => rfl

private theorem halt_eq (word : Word) :
    haltList (tm routines) word =
      (⟨none, initialStore (banks routines), joinedWords (banks routines) (words word)⟩ :
        (tm routines).Cfg) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k; rfl
  | inr k => rfl

private theorem halt_step (word : Word) :
    (tm routines).step (quiet (banks routines) .finish (words word)) =
      some (haltList (tm routines) word) := by
  rw [halt_eq]
  rfl

private theorem choose_nil :
    (tm routines).step (quiet (banks routines) .choose (words [])) =
      some (quiet (banks routines) .finish (words [])) := by
  simp [tm, FinTM2.step, machine, TM2.step, quiet, driver, link, TM2.stepAux, joinedWords_word,
    words, remember, initialStore]
  have hu : update (joinedWords (banks routines) (words [])) (wordStack (banks routines) ()) [] =
      joinedWords (banks routines) (words []) :=
    Function.update_eq_self _ _
  rw [hu]

private theorem choose_cons (tag : Bool) (payload : Word) :
    (tm routines).step (quiet (banks routines) .choose (words (tag :: payload))) =
      some (quiet (banks routines) (.run tag) (words payload)) := by
  cases tag <;>
    simp [tm, FinTM2.step, machine, TM2.step, quiet, driver, link, TM2.stepAux, joinedWords_word,
      words, remember, pop_words, initialStore] <;> rfl

private theorem run_cons (tag : Bool) (payload : Word) :
    ExactRun (tm routines).step (initList (tm routines) (tag :: payload))
      (haltList (tm routines) (f tag payload))
      (OracleDriverSpec.callCost payload (f tag payload) ((routines tag).work payload) + 2) := by
  have hr := ((routines tag).code.outputsFun payload).evals_in_steps
  change ExactRun ((banks routines tag).tm.step)
    (initList (banks routines tag).tm (payload.map (banks routines tag).inputAlphabet.symm))
    (haltList (banks routines tag).tm ((f tag payload).map (banks routines tag).outputAlphabet.symm))
    ((routines tag).work payload) at hr
  have called := call_exact (banks routines) (driver routines) tag () () (.run tag) .finish
    rfl (words payload) rfl (f tag payload) hr
  rw [update_words] at called
  rw [init_eq]
  have h := ((ExactRun.one (choose_cons routines tag payload)).append called).append
    (ExactRun.one (halt_step routines _))
  have heq : 1 + (2 * (payload.length + 1) + (routines tag).work payload +
      2 * ((f tag payload).length + 1)) + 1 =
      OracleDriverSpec.callCost payload (f tag payload) ((routines tag).work payload) + 2 := by
    simp only [OracleDriverSpec.callCost]
    omega
  change ExactRun (tm routines).step (quiet (banks routines) .choose (words (tag :: payload)))
    (haltList (tm routines) (f tag payload))
    (1 + (2 * (payload.length + 1) + (routines tag).work payload +
      2 * ((f tag payload).length + 1)) + 1) at h
  rw [heq] at h
  exact h

private theorem run_nil :
    ExactRun (tm routines).step (initList (tm routines) []) (haltList (tm routines) []) 2 := by
  rw [init_eq]
  exact (ExactRun.one (choose_nil routines)).append (ExactRun.one (halt_step routines []))

private theorem eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro n m h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (ihp h) (ihq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

private noncomputable def time (size : Bool → Polynomial Nat) : Polynomial Nat :=
  2 * Polynomial.X + 2 * (size false + size true) +
    (routines false).code.time + (routines true).code.time + 6

/-- Branch between two installed routines, including the native cost of reading
the tag and moving the selected routine's argument and result. -/
noncomputable def routineWithBounds (size : Bool → Polynomial Nat)
    (bounded : ∀ tag payload, (f tag payload).length ≤ (size tag).eval payload.length) :
    WordRoutine id id (dispatch f) where
  code := {
    tm := tm routines
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time routines size
    outputsFun := fun
      | [] => {
        steps := 2
        evals_in_steps := run_nil routines
        steps_le_m := by
          simp only [time, id_eq, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_ofNat, Polynomial.eval_X]
          omega
      }
      | tag :: payload => {
        steps := OracleDriverSpec.callCost payload (f tag payload) ((routines tag).work payload) + 2
        evals_in_steps := by
          simp only [dispatch, Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
          exact run_cons routines tag payload
        steps_le_m := by
          have hs := (bounded tag payload).trans (eval_mono (size tag) (Nat.le_succ payload.length))
          have hw := ((routines tag).code.outputsFun payload).steps_le_m
          have ht := hw.trans (eval_mono (routines tag).code.time (Nat.le_succ payload.length))
          change (f tag payload).length ≤ (size tag).eval (payload.length + 1) at hs
          change (routines tag).work payload ≤ (routines tag).code.time.eval (payload.length + 1) at ht
          simp only [time, id_eq, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_ofNat, Polynomial.eval_X, OracleDriverSpec.callCost]
          cases tag <;> omega
      }
  }
  finiteAlphabet :=
    Classical.choice (machine_finiteAlphabet (banks routines) (driver routines) () () .choose)

end RoutineBranch


namespace KickoffSelect

open Turing Turing.TM2.Stmt

/-- Send the initial frame to the stage marker routine. Other words retain
their original contents for base-case and continuation processing. -/
def choose : Word → Word
  | false :: false :: entry => false :: entry
  | state => true :: state

private abbrev Stmt := TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool)

private def finish : Stmt := load (fun _ => none) halt

private def prepend (b : Bool) : Stmt → Stmt := push () (fun _ => b)

private def program : Unit → Stmt := fun _ =>
  pop () (fun _ b => b) <| branch Option.isSome
    (branch (fun b => b.getD false)
      (prepend true (prepend true finish))
      (pop () (fun _ b => b) <| branch Option.isSome
        (branch (fun b => b.getD false)
          (prepend true (prepend false (prepend true finish)))
          (prepend false finish))
        (prepend false (prepend true finish))))
    (prepend true finish)

private abbrev tm : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := program

private theorem step (input : Word) :
    tm.step (initList tm input) = some (haltList tm (choose input)) := by
  match input with
  | [] | [false] | true :: _ | false :: true :: _ | false :: false :: _ => rfl

noncomputable def routine : OracleDriver.WordRoutine id id choose where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun x => {
      steps := 1
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact OracleDriver.ExactRun.one (step x)
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end KickoffSelect


section NativeStagePhases

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

open OracleDriver (WordRoutine)
open TimeModelSpec (separatePair)

private def stateEntry (state : Word) : Word :=
  BaseCaseEncoding.entryFromParsed (parsedStateWord (readState state))

private theorem stateEntry_eq {state entry : Word} {cursor : Nat} {history : Word}
    (decode : readState state = some (entry, cursor, history)) : stateEntry state = entry := by
  simp only [stateEntry, decode, parsedStateWord, BaseCaseEncoding.entryFromParsed_field]

private def baseStatus (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (state : Word) : Word :=
  FrameEncodingSpec.baseCaseFrame number w data.arityBound (stateEntry state)

private def retainedBaseStatus (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (state : Word) : Word := separatePair (stateEntry state, baseStatus data number state)

private theorem baseStatus_form (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (state : Word) :
    baseStatus data number state = [true] ∨ ∃ b, baseStatus data number state = [false, b] := by
  unfold baseStatus FrameEncodingSpec.baseCaseFrame
  split
  · exact Or.inr ⟨false, rfl⟩
  · rename_i S
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

private def afterEntryStep (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (evaluate : Word → Transition) (state : Word) : Transition :=
  match baseStatus data number state with
  | true :: _ => evaluate state
  | false :: b :: _ => .finish [false, b]
  | _ => .finish [false, false]

/-- Execute the entry checkpoint and base-case branches before passing the
full continuation to the evaluator for non-base frames. -/
def stepWithEntryAndBase (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (evaluate : Word → Transition) (state : Word) : Transition :=
  match KickoffSelect.choose state with
  | false :: entry => .continue [StageEntry.observation entry] (StageEntry.continuation entry)
  | _ => afterEntryStep data number evaluate state

private theorem start_or_resume (state : Word) :
    (∃ entry, state = startWord entry) ∨
      ((∀ entry, state ≠ startWord entry) ∧ KickoffSelect.choose state = true :: state) := by
  match state with
  | false :: false :: entry => exact Or.inl ⟨entry, rfl⟩
  | [] | [false] | true :: _ | false :: true :: _ =>
    exact Or.inr ⟨by intro entry; simp [startWord], rfl⟩

private noncomputable def retainedBaseStatusRoutine
    (internalTime : FrameEncodingSpec.InternalTime.{u}) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : WordRoutine id id (retainedBaseStatus data number) := by
  let entry := RoutineComposition.compose parseStateWordRoutine BaseCaseEncoding.Extract.routine
  let check : WordRoutine id id (fun frame => separatePair
      (frame, FrameEncodingSpec.baseCaseFrame number w data.arityBound frame)) :=
    Classical.choice (WordRoutine.of_polyTime (internalTime w number data.arityBound).2.1)
  exact RoutineComposition.compose (f := stateEntry)
    (g := fun frame : Word => separatePair (frame, FrameEncodingSpec.baseCaseFrame number w data.arityBound frame))
    entry check

private noncomputable def identityRoutine : WordRoutine id id (id : Word → Word) where
  code := Turing.idComputableInPolyTime id
  finiteAlphabet _ := (inferInstance : Fintype Bool)

private noncomputable def branchRoutine {f : Bool → Word → Word} (r : ∀ tag, WordRoutine id id (f tag)) :
    WordRoutine id id (RoutineBranch.dispatch f) :=
  RoutineBranch.routineWithBounds r (fun tag => RoutineComposition.outputLengthBound (r tag))
    (fun tag => RoutineComposition.outputLength_le (r tag))

private noncomputable def afterEntryRoutine
    (internalTime : FrameEncodingSpec.InternalTime.{u}) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {evaluate : Word → Transition}
    (core : WordRoutine id transitionWord evaluate) :
    WordRoutine id id (fun state => transitionWord (afterEntryStep data number evaluate state)) := by
  let check := retainedBaseStatusRoutine internalTime data number
  let readBoth := RoutineRetain.withInputBound check (RoutineComposition.outputLengthBound check)
    (RoutineComposition.outputLength_le check)
  let prep := RoutineComposition.compose readBoth BaseCaseEncoding.Select.routine
  let dispatch : Bool → Word → Word
    | false => id
    | true => transitionWord ∘ evaluate
  let coreWord : WordRoutine id id (dispatch true) :=
    { code := {
        tm := core.code.tm
        inputAlphabet := core.code.inputAlphabet
        outputAlphabet := core.code.outputAlphabet
        time := core.code.time
        outputsFun := core.code.outputsFun
      }
      finiteAlphabet := core.finiteAlphabet }
  let casesRoutine := branchRoutine (f := dispatch) (fun tag =>
    match tag with | false => identityRoutine | true => coreWord)
  have execute := RoutineComposition.compose prep casesRoutine
  change WordRoutine id id (fun state =>
    RoutineBranch.dispatch dispatch
      (BaseCaseEncoding.Select.choose (separatePair (state, retainedBaseStatus data number state)))) at execute
  have correct : (fun state =>
      RoutineBranch.dispatch dispatch (BaseCaseEncoding.Select.choose
        (separatePair (state, retainedBaseStatus data number state)))) =
        (fun state => transitionWord (afterEntryStep data number evaluate state)) := by
    funext state
    obtain h | ⟨b, h⟩ := baseStatus_form data number state
    · simp only [afterEntryStep, h, retainedBaseStatus, BaseCaseEncoding.Select.choose_nonBase]
      rfl
    · simp only [afterEntryStep, h, retainedBaseStatus, BaseCaseEncoding.Select.choose_base]
      rfl
  rw [← correct]
  exact execute

/-- Install the full step from an installed non-base evaluator. The dispatcher
computes the entry and terminal base-case branches itself, with all copies and
inspections included in the routine's polynomial. -/
noncomputable def stepWithEntryAndBaseRoutine
    (internalTime : FrameEncodingSpec.InternalTime.{u}) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {evaluate : Word → Transition}
    (core : WordRoutine id transitionWord evaluate) :
    WordRoutine id transitionWord (stepWithEntryAndBase data number evaluate) := by
  let dispatch : Bool → Word → Word
    | false => StageEntry.output
    | true => transitionWord ∘ afterEntryStep data number evaluate
  let casesRoutine := branchRoutine (f := dispatch) (fun tag =>
    match tag with
    | false => StageEntry.routine
    | true => afterEntryRoutine internalTime data number core)
  let execute := RoutineComposition.compose KickoffSelect.routine casesRoutine
  have encodes : ∀ state, RoutineBranch.dispatch dispatch (KickoffSelect.choose state) =
      transitionWord (stepWithEntryAndBase data number evaluate state) := by
    intro state
    obtain ⟨entry, rfl⟩ | ⟨_, h⟩ := start_or_resume state
    · rfl
    · simp only [stepWithEntryAndBase, h]
      rfl
  exact {
    code := {
      tm := execute.code.tm
      inputAlphabet := execute.code.inputAlphabet
      outputAlphabet := execute.code.outputAlphabet
      time := execute.code.time
      outputsFun := fun state => by
        simpa only [Function.comp_apply, encodes state, id_eq] using execute.code.outputsFun state
    }
    finiteAlphabet := execute.finiteAlphabet
  }

private theorem replay_base_residual (data : FixedData w) {S : Frame.{u,0} w} {b : Bool}
    (base : S.baseCase = some b) {cursor : Nat} {history : Word} {residual : Script w (Outcome w)}
    (pos : 0 < cursor) (replayed : (stageScript data S).replay cursor history = some residual) :
    residual = .done (.answer b) := by
  cases cursor with
  | zero => cases pos
  | succ cursor =>
    cases cursor <;> cases history <;>
      simp [stageScript, report, Script.bind, Script.replay, base] at replayed
    exact replayed.symm

/-- Correctness is needed from the supplied evaluator only for non-base frames
after the chronological replay has crossed the entry observation. -/
def NonBaseReplayAgrees (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (evaluate : Word → Transition) : Prop :=
  ∀ {entry state cursor history} {S : Frame.{u,0} w} {residual : Script w (Outcome w)},
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    readState state = some (entry, cursor, history.reverse) →
    (stageScript data S).replay cursor history = some residual →
    0 < cursor → S.baseCase = none → evaluate state = wordStep data number state

theorem stepWithEntryAndBase_agrees
    (parseExact : FrameEncodingSpec.ParseExact (w := w)) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) {evaluate : Word → Transition}
    (core : NonBaseReplayAgrees data number evaluate) :
    ReplayStepAgrees data number (stepWithEntryAndBase data number evaluate) := by
  intro entry state cursor history S residual parsed decode replayed reachable
  obtain ⟨first, isStart⟩ | ⟨notStart, dispatch⟩ := start_or_resume state
  · subst state
    have entries : first = entry := congrArg Prod.fst (Option.some.inj ((readState_startWord first).symm.trans decode))
    subst first
    have canonical := (parseExact number data.arityBound entry S parsed).1
    unfold stepWithEntryAndBase wordStep
    rw [readState_startWord]
    simp only [startWord, KickoffSelect.choose, wordStepDecoded, parsed, List.reverse_nil, Script.replay_initial,
      stageScript, report, Script.bind, render, eventObservations, canonical]
    rfl
  · have positive : 0 < cursor := reachable.resolve_left (notStart entry)
    simp only [stepWithEntryAndBase, dispatch, afterEntryStep, baseStatus,
      stateEntry_eq decode, FrameEncodingSpec.baseCaseFrame, parsed]
    cases base : S.baseCase with
    | none => exact core parsed decode replayed positive base
    | some b =>
      rw [wordStep_replay data number decode parsed replayed, replay_base_residual data base positive replayed]
      simp [render, outcomeWord]

end NativeStagePhases

/-- The remaining installation concerns only non-base replay steps. The
frame conditions support the entry, base-case and trace assembly proofs. -/
theorem consistencyTime_of_nonBaseStep
    (capShape : FrameEncodingSpec.CapShapeStatement.{u})
    (componentShape : FrameEncodingSpec.ComponentShapeStatement.{u})
    (roundTrip : FrameEncodingSpec.FrameRoundTripStatement.{u})
    (parseExact : FrameEncodingSpec.ParseExactStatement.{u})
    (rawSize : FrameEncodingSpec.RawSizeBoundStatement.{u})
    (weakeningShape : FrameEncodingSpec.WeakeningShapeStatement.{u})
    (internalTime : FrameEncodingSpec.InternalTime.{u})
    (install : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      {w : (Fin m → A) → A} (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
        ∃ evaluate : Word → Transition, NonBaseReplayAgrees data number evaluate ∧
          Nonempty (OracleDriver.WordRoutine id transitionWord evaluate)) :
    ConsistencyStageSpec.ConsistencyTime.{u} := by
  apply consistencyTime_of_replayStep capShape componentShape roundTrip parseExact rawSize weakeningShape
  intro A finite order m w data number
  obtain ⟨evaluate, agree, ⟨core⟩⟩ := install data number
  exact ⟨stepWithEntryAndBase data number evaluate, stepWithEntryAndBase_agrees parseExact data number agree,
    ⟨stepWithEntryAndBaseRoutine internalTime data number core⟩⟩


namespace CacheEncoding

open TimeModelSpec (Word separatePair)
open OracleDriver (ExactRun)
open Turing Turing.TM2.Stmt

/-- Cache entries carry their reply bit and a self-delimiting key. -/
def entriesWord : List (Word × Bool) → Word
  | [] => []
  | (key, reply) :: rest => reply :: separatePair (key, entriesWord rest)

def inputWord (input : Word × List (Word × Bool)) : Word :=
  separatePair (input.1, entriesWord input.2)

def findReply (input : Word × List (Word × Bool)) : Option Bool :=
  (input.2.find? fun entry => entry.1 == input.1).map Prod.snd

def replyWord : Option Bool → Word
  | none => []
  | some bit => [bit]

private inductive Stack | input | key | moved | output
  deriving DecidableEq

private inductive Phase | readKey | restore | entry | compare | hit | clearMoved | clearKey
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .key, .moved, .output}, fun x => by cases x <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.readKey, .restore, .entry, .compare, .hit, .clearMoved, .clearKey},
    fun x => by cases x <;> simp⟩

private abbrev Register := Bool × Bool × Option Bool × Option Bool
private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase Register

private def ready (reply : Bool := false) (matched : Bool := false) : Register :=
  (reply, matched, none, none)

private def jump (p : Phase) : Stmt := goto fun _ => p
private def finish : Stmt := load (fun _ => ready) halt
private def setBit (s : Register) (b : Option Bool) : Register := (s.1, s.2.1, b, s.2.2.2)
private def setNext (s : Register) (b : Option Bool) : Register := (s.1, s.2.1, s.2.2.1, b)
private def bit (s : Register) : Bool := s.2.2.1.getD false
private def nextBit (s : Register) : Bool := s.2.2.2.getD false

private def popBit (k : Stack) (present empty : Stmt) : Stmt :=
  pop k setBit (branch (fun s => s.2.2.1.isSome) present empty)

private def popNext (k : Stack) (present empty : Stmt) : Stmt :=
  pop k setNext (branch (fun s => s.2.2.2.isSome) present empty)

private def matchBit : Stmt :=
  popNext .key
    (push .moved nextBit
      (load (fun s => ready s.1 (s.2.1 && (bit s == nextBit s))) (jump .compare)))
    (load (fun s => ready s.1 false) (jump .compare))

private def program : Phase → Stmt
  | .readKey =>
      popBit .input (branch bit
        (popBit .input (push .moved bit (load (fun _ => ready) (jump .readKey)))
          (jump .clearMoved))
        (load (fun _ => ready) (jump .restore))) (jump .clearMoved)
  | .restore =>
      popBit .moved (push .key bit (load (fun _ => ready) (jump .restore)))
        (load (fun _ => ready) (jump .entry))
  | .entry =>
      popBit .input (load (fun s => ready (bit s) true) (jump .compare)) (jump .clearKey)
  | .compare =>
      popBit .input (branch bit (popBit .input matchBit (jump .clearMoved))
        (branch (fun s => s.2.1)
          (peek .key setNext (branch (fun s => s.2.2.2.isSome)
            (load (fun _ => ready) (jump .restore))
            (load (fun s => ready s.1) (jump .hit))))
          (load (fun _ => ready) (jump .restore)))) (jump .clearMoved)
  | .hit =>
      popBit .input (load (fun s => ready s.1) (jump .hit))
        (push .output Prod.fst (load (fun _ => ready) (jump .clearMoved)))
  | .clearMoved =>
      popBit .moved (jump .clearMoved) (jump .clearKey)
  | .clearKey =>
      popBit .key (jump .clearKey) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .readKey
  σ := Register
  initialState := ready
  m := program

private def stackWords (input key moved output : Word) : Stack → Word
  | .input => input
  | .key => key
  | .moved => moved
  | .output => output

@[simp] private theorem update_input (i k m o x : Word) :
    Function.update (stackWords i k m o) Stack.input x = stackWords x k m o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_key (i k m o x : Word) :
    Function.update (stackWords i k m o) Stack.key x = stackWords i x m o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_moved (i k m o x : Word) :
    Function.update (stackWords i k m o) Stack.moved x = stackWords i k x o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_output (i k m o x : Word) :
    Function.update (stackWords i k m o) Stack.output x = stackWords i k m x := by
  funext p
  cases p <;> rfl

private def cfg (phase : Option Phase) (reg : Register) (input key moved output : Word) :
    machine.Cfg :=
  ⟨phase, reg, stackWords input key moved output⟩

private abbrev atPhase (phase : Phase) := cfg (some phase)
private abbrev stopped := cfg none ready [] [] []

private def Within (a b : machine.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun machine.step a b ticks

private theorem Within.one {a b : machine.Cfg} (step : machine.step a = some b) :
    Within a b 1 :=
  ⟨1, le_rfl, ExactRun.one step⟩

private theorem Within.append {a b c : machine.Cfg} {m n : Nat}
    (first : Within a b m) (rest : Within b c n) : Within a c (m + n) := by
  obtain ⟨i, hi, first⟩ := first
  obtain ⟨j, hj, rest⟩ := rest
  exact ⟨i + j, by omega, first.append rest⟩

private theorem Within.mono {a b : machine.Cfg} {m n : Nat}
    (run : Within a b m) (bound : m ≤ n) : Within a b n := by
  obtain ⟨ticks, time, run⟩ := run
  exact ⟨ticks, time.trans bound, run⟩

private theorem Within.next {a b c : machine.Cfg} {m n : Nat}
    (step : machine.step a = some b) (rest : Within b c m) (bound : 1 + m ≤ n) :
    Within a c n :=
  ((Within.one step).append rest).mono bound

local macro "cache_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, popBit, popNext,
    matchBit, setBit, setNext, bit, nextBit, finish, stackWords, ready, entriesWord] <;> rfl)

@[simp] private theorem field_cons (b : Bool) (key tail : Word) :
    separatePair (b :: key, tail) = true :: b :: separatePair (key, tail) := rfl

@[simp] private theorem field_nil (tail : Word) : separatePair ([], tail) = false :: tail := rfl

private theorem clearKey (s : Register) (key output : Word) :
    Within (atPhase .clearKey s [] key [] output) (stopped output) (key.length + 1) := by
  induction key generalizing s with
  | nil => exact Within.one (by cache_step)
  | cons b key ih =>
    exact Within.next (by cache_step) (ih (setBit s (some b))) (by simp; omega)

private theorem clearMoved (s : Register) (key moved output : Word) :
    Within (atPhase .clearMoved s [] key moved output) (stopped output)
      (moved.length + key.length + 2) := by
  induction moved generalizing s with
  | nil => exact Within.next (by cache_step) (clearKey (setBit s none) key output) (by simp; omega)
  | cons b moved ih =>
    exact Within.next (by cache_step) (ih (setBit s (some b))) (by simp; omega)

private theorem hit (reply : Bool) (tail moved : Word) :
    Within (atPhase .hit (ready reply) tail [] moved []) (stopped [reply])
      (tail.length + moved.length + 3) := by
  induction tail with
  | nil =>
    exact Within.next (by cache_step) (clearMoved ready [] moved [reply]) (by simp; omega)
  | cons b tail ih =>
    exact Within.next (by cache_step) ih (by simp; omega)

private theorem restore (tail key moved : Word) :
    Within (atPhase .restore ready tail key moved [])
      (atPhase .entry ready tail (moved.reverse ++ key) [] []) (moved.length + 1) := by
  induction moved generalizing key with
  | nil => simpa using Within.one (by cache_step :
      machine.step (atPhase .restore ready tail key [] []) =
        some (atPhase .entry ready tail key [] []))
  | cons b moved ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact Within.next (by cache_step) (ih (b :: key)) (by simp; omega)

private theorem readKey (key tail moved : Word) :
    Within (atPhase .readKey ready (separatePair (key, tail)) [] moved [])
      (atPhase .entry ready tail (moved.reverse ++ key) [] [])
      (2 * key.length + moved.length + 2) := by
  induction key generalizing moved with
  | nil =>
    simpa using Within.next (by cache_step : machine.step
      (atPhase .readKey ready (false :: tail) [] moved []) =
        some (atPhase .restore ready tail [] moved [])) (restore tail [] moved) (by omega)
  | cons b key ih =>
    rw [field_cons]
    rw [show moved.reverse ++ b :: key = (b :: moved).reverse ++ key by
      simp [List.reverse_cons, List.append_assoc]]
    exact Within.next (by cache_step) (ih (b :: moved)) (by simp; omega)

private def remaining : Word → Word → Word
  | [], key => key
  | _ :: row, _ :: key => remaining row key
  | _ :: _, [] => []

private def taken : Word → Word → Word
  | [], _ => []
  | _ :: row, b :: key => b :: taken row key
  | _ :: _, [] => []

private theorem taken_remaining (row key : Word) :
    taken row key ++ remaining row key = key := by
  induction row generalizing key with
  | nil => rfl
  | cons b row ih => cases key <;> simp [taken, remaining, ih]

private theorem taken_length (row key : Word) : (taken row key).length ≤ row.length := by
  induction row generalizing key with
  | nil => rfl
  | cons _ row ih =>
    cases key with
    | nil => simp [taken]
    | cons _ key => simpa [taken] using Nat.succ_le_succ (ih key)

@[simp] private theorem remaining_nil (row : Word) : remaining row [] = [] := by
  cases row <;> rfl

@[simp] private theorem taken_nil (row : Word) : taken row [] = [] := by
  cases row <;> rfl

private theorem compare (reply matched : Bool) (row key tail moved : Word) :
    Within (atPhase .compare (ready reply matched) (separatePair (row, tail)) key moved [])
      (if matched && (row == key)
       then atPhase .hit (ready reply) tail [] ((taken row key).reverse ++ moved) []
       else atPhase .restore ready tail (remaining row key) ((taken row key).reverse ++ moved) [])
      (row.length + 1) := by
  induction row generalizing key moved matched with
  | nil =>
    cases key <;> cases matched <;> exact Within.one (by cache_step)
  | cons b row ih =>
    rw [field_cons]
    cases key with
    | nil =>
      simp only [show ((b :: row) == ([] : Word)) = false by rfl, Bool.and_false,
        Bool.false_eq_true, ite_false, remaining, taken, List.reverse_nil, List.nil_append]
      refine Within.next (b := atPhase .compare (ready reply false) (separatePair (row, tail)) [] moved [])
        (m := row.length + 1) (by cache_step) ?_ (by simp; omega)
      simpa using ih false [] moved
    | cons c key =>
      rw [show ((b :: row) == (c :: key)) = ((b == c) && (row == key)) by rfl, ← Bool.and_assoc]
      simp only [taken, remaining, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Within.next (by cache_step) (ih (matched && (b == c)) key (c :: moved)) (by simp; omega)

private theorem init_eq (input : Word) :
    initList machine input = atPhase .readKey ready input [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (output : Word) :
    haltList machine output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private def taggedBits (key tail : Word) : Word :=
  key.flatMap (fun b => [true, b]) ++ tail

private theorem taggedBits_length (key tail : Word) :
    (taggedBits key tail).length = 2 * key.length + tail.length := by
  induction key with
  | nil => simp [taggedBits]
  | cons b key ih =>
    change (true :: b :: taggedBits key tail).length = _
    simp only [List.length_cons, ih]
    omega

/-- Read one self-delimited field, rejecting a missing delimiter or a tag
whose payload is missing. The remainder keeps its original order. -/
def readField : Word → Option (Word × Word)
  | false :: tail => some ([], tail)
  | true :: bit :: tail => (readField tail).map fun (key, rest) => (bit :: key, rest)
  | _ => none

private theorem readField_encode (key tail : Word) :
    readField (separatePair (key, tail)) = some (key, tail) := by
  induction key with
  | nil => rfl
  | cons bit key ih => simp only [field_cons, readField, ih, Option.map_some]

private theorem readField_exact {input key tail : Word} (found : readField input = some (key, tail)) :
    input = separatePair (key, tail) := by
  induction input using readField.induct generalizing key tail with
  | case1 rest => cases found; rfl
  | case2 bit remain ih =>
    simp only [readField] at found
    cases h : readField remain with
    | none => simp [h] at found
    | some p =>
      obtain ⟨key', tail'⟩ := p
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      rw [ih h, field_cons]
  | case3 input _ _ => simp_all [readField]

private theorem field_invalid {input : Word} (failed : readField input = none) :
    ∃ scanned last : Word, input = taggedBits scanned last ∧ (last = [] ∨ last = [true]) := by
  induction input using readField.induct with
  | case1 tail => simp [readField] at failed
  | case2 bit tail ih =>
    simp only [readField, Option.map_eq_none_iff] at failed
    obtain ⟨scanned, last, rfl, hlast⟩ := ih failed
    exact ⟨bit :: scanned, last, rfl, hlast⟩
  | case3 input unavailable tooShort =>
    cases input with
    | nil => exact ⟨[], [], rfl, Or.inl rfl⟩
    | cons tag rest =>
      cases tag with
      | false => exact (unavailable rest rfl).elim
      | true =>
        cases rest with
        | nil => exact ⟨[], [true], rfl, Or.inr rfl⟩
        | cons bit tail => exact (tooShort bit tail rfl).elim

private theorem remainder_shorter {input key tail : Word} (found : readField input = some (key, tail)) :
    tail.length < input.length := by
  rw [readField_exact found, TopicsUA.CSP.separatePair_length]
  omega

/-- A malformed cache is rejected if its malformed field occurs before any
matching entry. Later entries are irrelevant to first-hit lookup. -/
def findRaw (key : Word) (input : Word) : Option Bool :=
  match input with
  | [] => none
  | reply :: rest =>
    match _found : readField rest with
    | some (row, tail) => if row == key then some reply else findRaw key tail
    | none => none
termination_by input.length
decreasing_by have := remainder_shorter _found; simp; omega

theorem findRaw_entries (key : Word) (entries : List (Word × Bool)) :
    findRaw key (entriesWord entries) = findReply (key, entries) := by
  induction entries with
  | nil => rw [entriesWord, findRaw]; rfl
  | cons entry entries ih =>
    obtain ⟨row, reply⟩ := entry
    rw [entriesWord, findRaw]
    split
    next row' tail found =>
      rw [readField_encode] at found
      cases found
      by_cases equal : row == key
      · simp [equal, findReply]
      · simp [equal, findReply, ih]
    next noField => simp [readField_encode] at noField

private theorem readKey_invalid (scanned last moved : Word) (hlast : last = [] ∨ last = [true]) :
    Within (atPhase .readKey ready (taggedBits scanned last) [] moved [])
      (stopped []) (2 * scanned.length + moved.length + 3) := by
  induction scanned generalizing moved with
  | nil =>
    obtain rfl | rfl := hlast
    · exact Within.next (by cache_step) (clearMoved _ [] moved []) (by simp; omega)
    · exact Within.next (by cache_step) (clearMoved _ [] moved []) (by simp; omega)
  | cons bit scanned ih =>
    change Within (atPhase .readKey ready (true :: bit :: taggedBits scanned last) [] moved [])
      (stopped []) (2 * (bit :: scanned).length + moved.length + 3)
    exact Within.next (by cache_step) (ih (bit :: moved)) (by simp; omega)

private theorem compare_invalid (reply matched : Bool) (scanned last key moved : Word)
    (hlast : last = [] ∨ last = [true]) :
    Within (atPhase .compare (ready reply matched) (taggedBits scanned last) key moved [])
      (stopped []) (scanned.length + moved.length + key.length + 3) := by
  induction scanned generalizing matched key moved with
  | nil =>
    obtain rfl | rfl := hlast
    · exact Within.next (by cache_step) (clearMoved _ key moved []) (by simp; omega)
    · exact Within.next (by cache_step) (clearMoved _ key moved []) (by simp; omega)
  | cons bit scanned ih =>
    change Within (atPhase .compare (ready reply matched)
        (true :: bit :: taggedBits scanned last) key moved [])
      (stopped []) ((bit :: scanned).length + moved.length + key.length + 3)
    cases key with
    | nil =>
      exact Within.next (by cache_step) (ih false [] moved) (by simp; omega)
    | cons b key =>
      exact Within.next (by cache_step) (ih (matched && (bit == b)) key (b :: moved)) (by simp; omega)

private theorem lookupRaw (key input : Word) :
    Within (atPhase .entry ready input key [] []) (stopped (replyWord (findRaw key input)))
      (input.length * 2 + key.length + 2) := by
  induction input using (measure (List.length : Word → Nat)).wf.induction with
  | h input ih =>
    cases input with
    | nil =>
      rw [findRaw]
      exact Within.next (by cache_step) (clearKey (setBit ready none) key []) (by simp; omega)
    | cons reply rest =>
      rw [findRaw]
      split
      next row tail found =>
        have length := remainder_shorter found
        have eq := readField_exact found
        rw [eq]
        have size := taken_length row key
        have scan := compare reply true row key tail []
        simp only [Bool.true_and, List.append_nil] at scan
        by_cases equal : row == key
        · simp only [ite_eq_left equal, replyWord] at scan ⊢
          have run := scan.append (hit reply tail (taken row key).reverse)
          simp only [List.length_reverse] at run
          refine Within.next (by cache_step) run ?_
          rw [List.length_cons, TopicsUA.CSP.separatePair_length]
          omega
        · simp only [ite_eq_right equal] at scan ⊢
          have transfer := restore tail (remaining row key) (taken row key).reverse
          rw [List.reverse_reverse, taken_remaining, List.length_reverse] at transfer
          have run := (scan.append transfer).append (ih tail (by change tail.length < (reply :: rest).length; simp; omega))
          refine Within.next (by cache_step) run ?_
          rw [List.length_cons, TopicsUA.CSP.separatePair_length]
          omega
      next failed =>
        obtain ⟨p, last, rfl, hlast⟩ := field_invalid failed
        have bad := compare_invalid reply true p last key [] hlast
        refine Within.next (by cache_step) bad ?_
        rw [List.length_cons, taggedBits_length]
        simp
        omega

def findWord (input : Word) : Option Bool :=
  match readField input with
  | none => none
  | some (key, rest) => findRaw key rest

@[simp] theorem findWord_inputWord (input : Word × List (Word × Bool)) :
    findWord (inputWord input) = findReply input := by
  obtain ⟨key, entries⟩ := input
  simp [findWord, inputWord, readField_encode, findRaw_entries]

private theorem raw_runs (input : Word) :
    Within (initList machine input) (haltList machine (replyWord (findWord input)))
      (2 * input.length + 4) := by
  rw [init_eq, halt_eq]
  unfold findWord
  split
  next failed =>
    obtain ⟨scanned, last, rfl, hlast⟩ := field_invalid failed
    apply (readKey_invalid scanned last [] hlast).mono
    rw [taggedBits_length]
    simp
    omega
  next key rest found =>
    rw [readField_exact found]
    have first := readKey key rest []
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at first
    apply (first.append (lookupRaw key rest)).mono
    rw [TopicsUA.CSP.separatePair_length]
    omega

/-- Raw-word version of the first-hit lookup. Its native machine halts on
malformed continuations within the same linear time bound. -/
noncomputable def rawRoutine : OracleDriver.WordRoutine id replyWord findWord where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + 4
    outputsFun := fun input => {
      steps := Classical.choose (raw_runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (raw_runs input)).2
      steps_le_m := by
        simpa using (Classical.choose_spec (raw_runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

open FiniteDecisionSpec
open IrreducibilityQueriesSpec (Query)
open FrameEncodingSpec (TableRecord FrameRecord recordOf writeRecord readRecord RecordRoundTrip)
open private query_same_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure


section Query

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (S : Frame.{u,0} w) (number : A ≃ Fin (Fintype.card A))

omit [Fintype A] [LinearOrder A] in
private theorem varOrdinal_injective : Function.Injective S.vars.idxOf :=
  fun x _ => (List.idxOf_inj (show x ∈ S.vars by simp [Frame.vars])).mp

omit [LinearOrder A] in
private theorem carrierOrdinal_injective : Function.Injective (fun a : A => (number a).val) :=
  fun _ _ eq => number.injective (Fin.ext eq)

private def tableRecord {U : Finset S.Variable}
    (T : ExplicitTable (fun x : U => S.D x.val)) : TableRecord :=
  let (scope, rows) := ofLex (tableKey T)
  ⟨scope.map (fun x => S.vars.idxOf x.val), rows.map fun row => row.map (fun a => (number a).val)⟩

private theorem tableRecord_injective {U : Finset S.Variable} :
    Function.Injective (tableRecord S number (U := U)) := by
  intro P Q equal
  rw [tableRecord, tableRecord, TableRecord.mk.injEq] at equal
  apply tableKey_injective
  apply congrArg toLex
  apply Prod.ext
  · exact (List.map_injective_iff.mpr ((varOrdinal_injective S).comp Subtype.val_injective)) equal.1
  · exact (List.map_injective_iff.mpr (List.map_injective_iff.mpr
      (carrierOrdinal_injective number))) equal.2

private def capTokens (U : Finset A) (C : Finset ↥U) : List Nat :=
  C.sort.map fun a => (number a.val).val

private theorem capTokens_injective (U : Finset A) : Function.Injective (capTokens number U) := by
  intro C D h
  have sorting := (List.map_injective_iff.mpr
    ((carrierOrdinal_injective number).comp Subtype.val_injective)) h
  simpa only [Finset.sort_toFinset] using congrArg List.toFinset sorting

/-- The initial field lists retained variables by their positions in the
ambient component. Each following list is that variable's cap, in the same
order. The projected tables preserve occurrence order and use the ambient
positions, including for scopes of tables whose caps happen to coincide. -/
def queryRecord (q : Query S.D) : FrameRecord :=
  ⟨q.retained.sort.map S.vars.idxOf ::
      ((Finset.univ : Finset q.retained).sort.map fun x => capTokens number (S.domains x.val) (q.caps x)),
    q.tables.map (tableRecord S number)⟩

theorem queryRecord_injective : Function.Injective (queryRecord S number) := by
  rintro ⟨U, P, caps⟩ ⟨V, Q, cuts⟩ equal
  have hU : U = V := by
    have h := congrArg FrameRecord.domains equal
    simp only [queryRecord, List.cons.injEq] at h
    have sorted := (List.map_injective_iff.mpr (varOrdinal_injective S)) h.1
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset sorted
  subst V
  have htable := congrArg FrameRecord.tables equal
  change P.map (tableRecord S number) = Q.map (tableRecord S number) at htable
  have hP := (List.map_injective_iff.mpr (tableRecord_injective S number)) htable
  subst Q
  have hm := congrArg FrameRecord.domains equal
  simp only [queryRecord, List.cons.injEq, true_and] at hm
  have hcaps : caps = cuts := by
    funext x
    apply capTokens_injective
    apply List.map_inj_left.mp hm
    exact (Finset.mem_sort _).mpr (Finset.mem_univ _)
  subst cuts
  rfl

def queryWord (q : Query S.D) : Word := writeRecord (queryRecord S number q)

theorem queryWord_injective (roundTrip : RecordRoundTrip) :
    Function.Injective (queryWord S number) := by
  intro q r equal
  have eq := congrArg readRecord equal
  simp only [queryWord, roundTrip.1, Option.some.injEq] at eq
  exact queryRecord_injective S number eq

theorem querySame_eq (roundTrip : RecordRoundTrip) (q r : Query S.D) :
    (queryWord S number q == queryWord S number r) = FiniteDecisionSpec.Query.same S q r := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, query_same_iff]
  exact (queryWord_injective S number roundTrip).eq_iff

/-- Store the query's original retained variable identities in the cache key,
alongside its ordered projected tables and exact caps. -/
def lookupWord (q : Query S.D) (seen : PinCache S) : Word :=
  inputWord (queryWord S number q, seen.map fun e => (queryWord S number e.1, e.2))

/-- Byte-level cache lookup returns the reply of the exact reference key,
even when two different uncached keys can issue the same raw frame. -/
theorem findWord_lookupWord (roundTrip : RecordRoundTrip) (q : Query S.D) (seen : PinCache S) :
    findWord (lookupWord S number q seen) =
      (seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q)).map Prod.snd := by
  simp only [lookupWord, findWord_inputWord, findReply, List.find?_map, Option.map_map]
  have cmp : (fun e : Query S.D × Bool => queryWord S number e.1 == queryWord S number q) =
      (fun e => FiniteDecisionSpec.Query.same S e.1 q) :=
    funext fun e => querySame_eq S number roundTrip e.1 q
  change (seen.find? (fun e => queryWord S number e.1 == queryWord S number q)).map Prod.snd =
    (seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q)).map Prod.snd
  rw [cmp]


end Query



section Size

open FrameEncodingSpec (recordBound writeList writeTable)
open TimeModelSpec (unary)

open private rows_bound from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.IrreducibilityQueries

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (S : Frame.{u,0} w) (number : A ≃ Fin (Fintype.card A))

omit [Fintype A] [LinearOrder A] in
private theorem ordinal_length (x : S.Variable) :
    (unary (S.vars.idxOf x)).length ≤ Fintype.card S.Variable := by
  have hx : x ∈ S.vars := by simp [Frame.vars]
  have hi := List.idxOf_lt_length_of_mem hx
  rw [unary_length]
  simpa [Frame.vars] using hi

private theorem tokens_length_le {tokens : List Nat} {d k : Nat}
    (size : tokens.length ≤ k) (digits : ∀ n ∈ tokens, n < d) :
    (writeList unary tokens).length ≤ k + 1 + k*d := by
  apply (writeList_length_le unary tokens d (fun n mem => ?_)).trans
  · gcongr
  · rw [unary_length]
    exact digits n mem

private theorem capTokens_length (U : Finset A) (C : Finset ↥U) :
    (writeList unary (capTokens number U C)).length ≤
      Fintype.card A + 1 + Fintype.card A * Fintype.card A := by
  apply tokens_length_le
  · simp only [capTokens, List.length_map, Finset.length_sort]
    exact (Finset.card_le_univ C).trans (by simpa using Finset.card_le_univ U)
  · intro digit mem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
    exact (number a.val).isLt

private theorem tableRecord_length {U : Finset S.Variable}
    (T : ExplicitTable (fun x : U => S.D x.val)) {k : Nat}
    (scopeSize : T.scope.card ≤ k) (positive : 0 < Fintype.card A) :
    (writeTable (tableRecord S number T)).length ≤
      k + 1 + k * (Fintype.card S.Variable + 1) + (Fintype.card A ^ k + 1) +
        Fintype.card A ^ k * (k + 1 + k * Fintype.card A) := by
  let idx := fun a : A => (number a).val
  let n := Fintype.card S.Variable
  let d := Fintype.card A
  let scope := T.scope.sort.map (fun x => S.vars.idxOf x.val)
  let rowLists := ((T.rows.image rowKey).sort).map (List.map idx)
  have scopeCount : scope.length ≤ k := by
    simpa [scope] using scopeSize
  have scopes := writeList_length_le unary scope (n + 1) (by
    intro digit mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact (ordinal_length S x.val).trans (Nat.le_succ _))
  have rowCount : rowLists.length ≤ d^k := by
    simp only [rowLists, List.length_map, Finset.length_sort]
    exact Finset.card_image_le.trans (rows_bound (D := fun x : U => S.D x.val)
      (fun x => by simpa using Finset.card_le_univ (S.domains x.val)) T scopeSize positive)
  have rows := writeList_length_le (writeList unary) rowLists (k + 1 + k*d) (by
    intro row mem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp hold)
    apply tokens_length_le
    · simpa [rowKey] using scopeSize
    · intro digit mem
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
      exact (number a).isLt)
  rw [show writeTable (tableRecord S number T) =
    writeList unary scope ++ writeList (writeList unary) rowLists by rfl, List.length_append]
  apply (Nat.add_le_add scopes rows).trans
  change (scope.length + 1 + scope.length * (n + 1)) +
    (rowLists.length + 1 + rowLists.length * (k + 1 + k*d)) ≤
    k + 1 + k * (n + 1) + (d ^ k + 1) + d ^ k * (k + 1 + k * d)
  have hs := Nat.mul_le_mul_right (n + 1) scopeCount
  have hr := Nat.mul_le_mul_right (k + 1 + k*d) rowCount
  omega

/-- Extra bits beyond an ordinary record are the outer count and the unary
ambient indices of retained variables. Thus the label-insensitive cache
identity does not enlarge the key beyond a polynomial. -/
def queryWordBound (d k n t : Nat) : Nat :=
  recordBound d k n t + n*n + n + 2

theorem queryWord_length_le (q : Query S.D) {k : Nat}
    (scopeSize : ∀ T ∈ q.tables, T.scope.card ≤ k) (positive : 0 < Fintype.card A) :
    (queryWord S number q).length ≤
      queryWordBound (Fintype.card A) k (Fintype.card S.Variable) q.tables.length := by
  let n := Fintype.card S.Variable
  let d := Fintype.card A
  let retain := q.retained.sort.map S.vars.idxOf
  let caps := (Finset.univ : Finset q.retained).sort.map
    (fun x => capTokens number (S.domains x.val) (q.caps x))
  let tables := q.tables.map (tableRecord S number)
  let capBound := d + 1 + d*d
  let tableBound := k + 1 + k*(n+1) + (d^k+1) + d^k*(k + 1 + k*d)
  have hretain : retain.length ≤ n := by simpa [retain] using Finset.card_le_univ q.retained
  have hcaps : caps.length ≤ n := by simpa [caps] using Finset.card_le_univ q.retained
  have source := writeList_length_le unary retain n (by
    intro digit mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact ordinal_length S x)
  have capped := writeList_length_le (writeList unary) caps capBound (by
    intro row mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact capTokens_length number (S.domains x.val) (q.caps x))
  have tabled := writeList_length_le writeTable tables tableBound (by
    intro R mem
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp mem
    exact tableRecord_length S number T (scopeSize T hT) positive)
  rw [queryWord, show writeRecord (queryRecord S number q) =
    writeList (writeList unary) (retain :: caps) ++ writeList writeTable tables by rfl,
    List.length_append]
  have headLength : (writeList (writeList unary) (retain :: caps)).length =
      1 + (writeList unary retain).length + (writeList (writeList unary) caps).length := by
    simp only [writeList, List.length_append, List.length_cons, unary_length, List.flatMap_cons]
    omega
  rw [headLength]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left source 1) capped) tabled).trans
  simp only [tables, List.length_map]
  unfold queryWordBound recordBound
  change 1 + (retain.length + 1 + retain.length*n) + (caps.length + 1 + caps.length*capBound) +
    (q.tables.length + 1 + q.tables.length*tableBound) ≤
    n + 1 + n*capBound + (q.tables.length + 1) + q.tables.length*tableBound + n*n + n + 2
  have hs := Nat.mul_le_mul_right n hretain
  have hc := Nat.mul_le_mul_right capBound hcaps
  omega

/-- When the target and all retained cache keys fit the same bound, the
lookup input has linear overhead in the size and number of those keys. -/
theorem lookupWord_length_le (q : Query S.D) (seen : PinCache S) {limit : Nat}
    (target : (queryWord S number q).length ≤ limit)
    (stored : ∀ e ∈ seen, (queryWord S number e.1).length ≤ limit) :
    (lookupWord S number q seen).length ≤
      2 * limit + 1 + seen.length * (2 * limit + 2) := by
  have cacheSize : (entriesWord (seen.map fun e => (queryWord S number e.1, e.2))).length ≤
      seen.length * (2 * limit + 2) := by
    induction seen with
    | nil => simp [entriesWord]
    | cons e seen ih =>
      have each := stored e List.mem_cons_self
      have rest := ih (fun f hf => stored f (List.mem_cons_of_mem e hf))
      change (e.2 :: TimeModelSpec.separatePair
        (queryWord S number e.1, entriesWord (seen.map fun f => (queryWord S number f.1, f.2)))).length ≤ _
      rw [List.length_cons, TopicsUA.CSP.separatePair_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  unfold lookupWord inputWord
  rw [TopicsUA.CSP.separatePair_length]
  change 2 * (queryWord S number q).length + 1 +
    (entriesWord (seen.map fun e => (queryWord S number e.1, e.2))).length ≤ _
  omega

/-- Native cache work for keys with a common bit bound. The cost includes
comparison, restoring the saved key, and discarding the unneeded suffix. -/
theorem lookupWord_work_le (q : Query S.D) (seen : PinCache S) {limit : Nat}
    (target : (queryWord S number q).length ≤ limit)
    (stored : ∀ e ∈ seen, (queryWord S number e.1).length ≤ limit) :
    rawRoutine.work (lookupWord S number q seen) ≤
      2 * (2 * limit + 1 + seen.length * (2 * limit + 2)) + 4 := by
  have native := (rawRoutine.code.outputsFun (lookupWord S number q seen)).steps_le_m
  change rawRoutine.work _ ≤ (2 * Polynomial.X + 4 : Polynomial Nat).eval _ at native
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at native
  exact native.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (lookupWord_length_le S number q seen target stored)) _)

end Size


namespace RetainingField

private inductive Stack | input | buffer | output
  deriving DecidableEq

private inductive Phase | scan | suffix | assemble | reject
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .output}, fun x => by cases x <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.scan, .suffix, .assemble, .reject}, fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false
private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)

private def program : Phase → Stmt
  | .scan => popBit .input
    (branch bit
      (popBit .input (push .buffer (fun _ => true) (push .buffer bit (jump .scan))) (jump .reject))
      (push .buffer (fun _ => false) (jump .suffix)))
    (jump .reject)
  | .suffix =>
    popBit .input (push .buffer bit (jump .suffix)) (jump .assemble)
  | .assemble =>
    popBit .buffer (push .output bit (jump .assemble)) (push .output (fun _ => true) finish)
  | .reject => popBit .buffer (jump .reject) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .scan
  σ := Option Bool
  initialState := none
  m := program

private def stackWords (input buffer output : Word) : Stack → Word
  | .input => input
  | .buffer => buffer
  | .output => output

@[simp] private theorem update_input (i b o x : Word) :
    Function.update (stackWords i b o) Stack.input x = stackWords x b o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_buffer (i b o x : Word) :
    Function.update (stackWords i b o) Stack.buffer x = stackWords i x o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_output (i b o x : Word) :
    Function.update (stackWords i b o) Stack.output x = stackWords i b x := by
  funext j
  cases j <;> rfl

private def cfg (phase : Option Phase) (input buffer output : Word) : machine.Cfg :=
  ⟨phase, none, stackWords input buffer output⟩

private abbrev atPhase (phase : Phase) := cfg (some phase)
private abbrev stopped := cfg none [] []

private def Within (a b : machine.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun machine.step a b ticks

private theorem one {a b : machine.Cfg} (step : machine.step a = some b) :
    Within a b 1 :=
  ⟨1, le_rfl, ExactRun.one step⟩

private theorem next {a b c : machine.Cfg} {m n : Nat}
    (step : machine.step a = some b) (rest : Within b c m) (bound : 1 + m ≤ n) :
    Within a c n := by
  obtain ⟨ticks, time, run⟩ := rest
  exact ⟨1 + ticks, by omega, (ExactRun.one step).append run⟩

private theorem widen {a b : machine.Cfg} {n m : Nat}
    (run : Within a b n) (bound : n ≤ m) : Within a b m := by
  obtain ⟨ticks, time, run⟩ := run
  exact ⟨ticks, time.trans bound, run⟩

local macro "field_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, popBit,
    bit, finish, stackWords] <;> rfl)

private theorem clear (buffer : Word) :
    Within (atPhase .reject [] buffer []) (stopped []) (buffer.length + 1) := by
  induction buffer with
  | nil => exact one (by field_step)
  | cons b buffer ih => exact next (by field_step) ih (by simp; omega)

private theorem assemble (buffer output : Word) :
    Within (atPhase .assemble [] buffer output) (stopped (true :: (buffer.reverse ++ output)))
      (buffer.length + 1) := by
  induction buffer generalizing output with
  | nil => exact one (by field_step)
  | cons b buffer ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact next (by field_step) (ih (b :: output)) (by simp; omega)

private theorem keepSuffix (input buffer : Word) :
    Within (atPhase .suffix input buffer []) (stopped (true :: (buffer.reverse ++ input)))
      (2 * input.length + buffer.length + 2) := by
  induction input generalizing buffer with
  | nil =>
    simpa using next (by field_step :
      machine.step (atPhase .suffix [] buffer []) = some (atPhase .assemble [] buffer []))
        (assemble buffer []) (by omega)
  | cons b input ih =>
    rw [show buffer.reverse ++ b :: input = (b :: buffer).reverse ++ input by
        simp [List.reverse_cons, List.append_assoc]]
    exact next (by field_step) (ih (b :: buffer)) (by simp; omega)

private theorem scan (key tail buffer : Word) :
    Within (atPhase .scan (separatePair (key, tail)) buffer [])
      (stopped (true :: (buffer.reverse ++ separatePair (key, tail))))
      (3 * key.length + 2 * tail.length + buffer.length + 4) := by
  induction key generalizing buffer with
  | nil =>
    simp only [field_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
    rw [show buffer.reverse ++ false :: tail = (false :: buffer).reverse ++ tail by
      simp [List.reverse_cons, List.append_assoc]]
    exact next (by field_step) (keepSuffix tail (false :: buffer)) (by simp; omega)
  | cons b key ih =>
    rw [field_cons]
    rw [show buffer.reverse ++ true :: b :: separatePair (key, tail) =
        (b :: true :: buffer).reverse ++ separatePair (key, tail) by
      simp [List.reverse_cons, List.append_assoc]]
    exact next (by field_step) (ih (b :: true :: buffer)) (by simp; omega)

private theorem reject (scanned last buffer : Word) (hlast : last = [] ∨ last = [true]) :
    Within (atPhase .scan (taggedBits scanned last) buffer []) (stopped [])
      (3 * scanned.length + buffer.length + 2) := by
  induction scanned generalizing buffer with
  | nil =>
    obtain rfl | rfl := hlast
    · exact next (by field_step) (clear buffer) (by simp; omega)
    · exact next (by field_step) (clear buffer) (by simp; omega)
  | cons b scanned ih =>
    change Within (atPhase .scan (true :: b :: taggedBits scanned last) buffer []) _ _
    exact next (by field_step) (ih (b :: true :: buffer)) (by simp; omega)

private theorem init_eq (input : Word) :
    initList machine input = atPhase .scan input [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem halt_eq (output : Word) :
    haltList machine output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (TimeModelSpec.optionalPair (readField input)))
      (2 * input.length + 2) := by
  rw [init_eq, halt_eq]
  cases valid : readField input with
  | none =>
    obtain ⟨scanned, last, rfl, hlast⟩ := field_invalid valid
    apply widen (reject scanned last [] hlast)
    rw [taggedBits_length]
    simp
    omega
  | some pair =>
    obtain ⟨key, tail⟩ := pair
    rw [readField_exact valid]
    have run := scan key tail []
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at run
    exact widen run (by rw [TopicsUA.CSP.separatePair_length]; omega)

/-- Read a complete tagged field and preserve its unprocessed suffix in the
usual optional-pair format. Invalid tags or a missing delimiter produce no
pair. Construction of both output fields is included in the native run. -/
noncomputable def routine :
    OracleDriver.WordRoutine id TimeModelSpec.optionalPair readField where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + 2
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by
        simpa using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end RetainingField

end CacheEncoding

end TopicsUA.CSP.ConsistencyStage

namespace TopicsUA.CSP.ConsistencyStage

open ConsistencyStageSpec FiniteDecisionSpec
open OracleDriver (WordRoutine)
open TimeModelSpec (Word unary readUnary separatePair)

universe u

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem field_append (word tail : Word) :
    OracleDriverSpec.field word ++ tail = separatePair (word, tail) := by
  simp [OracleDriverSpec.field, TimeModelSpec.separatePair]

private theorem observationFields_injective_with_tail :
    ∀ (os ps : List OracleDriverSpec.Observation) (saved next : Word),
      OracleDriverSpec.observationFields os ++ saved =
        OracleDriverSpec.observationFields ps ++ next → os = ps ∧ saved = next := by
  intro os
  induction os with
  | nil =>
    intro ps saved next equal
    cases ps <;> simp [OracleDriverSpec.observationFields] at equal
    exact ⟨rfl, equal⟩
  | cons o os ih =>
    intro ps saved next equal
    cases ps with
    | nil => simp [OracleDriverSpec.observationFields] at equal
    | cons p ps =>
      simp only [OracleDriverSpec.observationFields, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at equal
      rw [field_append, field_append] at equal
      obtain ⟨words, tails⟩ := Prod.mk.inj (separatePair_injective equal)
      have counts := congrArg readUnary tails
      rw [readUnary_encode, readUnary_encode] at counts
      obtain ⟨delays, fields⟩ := Prod.mk.inj (Option.some.inj counts)
      obtain ⟨rfl, rfl⟩ := ih ps saved next fields
      cases o
      cases p
      cases words
      cases delays
      exact ⟨rfl, rfl⟩

/-- The wire format determines the complete observation or query and its continuation. -/
theorem transitionWord_injective : Function.Injective transitionWord := by
  intro x y eq
  cases x <;> cases y <;>
    simp only [transitionWord, OracleDriverSpec.transitionWord, List.cons.injEq,
      Bool.false_eq_true, Bool.true_eq_false, true_and, false_and] at eq
  · rw [Transition.continue.injEq]
    exact observationFields_injective_with_tail _ _ _ _ eq
  · rw [field_append, field_append] at eq
    rw [Transition.query.injEq]
    exact Prod.mk.inj (separatePair_injective eq)
  · exact congrArg Transition.finish eq

/-- Word-level correctness for routines assembled from serialized banks. -/
def NonBaseWordStepAgrees {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (run : Word → Word) : Prop :=
  ∀ {entry state cursor history} {S : Frame.{u,0} w} {residual : Script w (Outcome w)},
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    readState state = some (entry, cursor, history.reverse) →
    (stageScript data S).replay cursor history = some residual →
    0 < cursor → S.baseCase = none → run state = transitionWord (wordStep data number state)

/-- A native bank with canonical outputs is an evaluator for the stage's
typed transition interface. Its time polynomial is the original bank's. -/
theorem nonBaseEvaluator_of_wordRoutine
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    {run : Word → Word} (native : WordRoutine id id run)
    (canonical : ∀ input, ∃ t, transitionWord t = run input)
    (exactStep : NonBaseWordStepAgrees data number run) :
    ∃ evaluate : Word → Transition, NonBaseReplayAgrees data number evaluate ∧
      Nonempty (WordRoutine id transitionWord evaluate) := by
  choose evaluate encodes using canonical
  refine ⟨evaluate, ?_, ⟨?_⟩⟩
  · intro entry state cursor history S residual parsed decode replayed pos base
    exact transitionWord_injective ((encodes state).trans (exactStep parsed decode replayed pos base))
  · exact {
      code := {
        tm := native.code.tm
        inputAlphabet := native.code.inputAlphabet
        outputAlphabet := native.code.outputAlphabet
        time := native.code.time
        outputsFun := fun input => by
          simpa only [Function.comp_apply, encodes input, id_eq] using native.code.outputsFun input
      }
      finiteAlphabet := native.finiteAlphabet
    }

/-- The accepted frame bounds and native entry/base routines leave only the
non-base evaluator to install. -/
theorem consistencyTime_of_nativeEvaluator
    (install : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      {w : (Fin m → A) → A} (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
        ∃ evaluate : Word → Transition, NonBaseReplayAgrees data number evaluate ∧
          Nonempty (WordRoutine id transitionWord evaluate)) :
    ConsistencyStageSpec.ConsistencyTime.{u} :=
  consistencyTime_of_nonBaseStep
    FrameEncoding.capShape FrameEncoding.componentShape FrameEncoding.frameRoundTrip
    FrameEncoding.parseExact FrameEncoding.rawSizeBound FrameEncoding.weakeningShape
    FrameEncoding.internalTime install

end TopicsUA.CSP.ConsistencyStage

namespace TopicsUA.CSP.ConsistencyStage.ReplyHistory

open TimeModelSpec (Word)
open Turing Turing.TM2.Stmt
open OracleDriver (WordRoutine ExactRun)

private def program (_ : Unit) : TM2.Stmt (fun _ : Bool => Bool) Unit (Option Bool) :=
  pop false (fun _ bit => bit) <|
    branch Option.isSome
      (push true (fun bit => bit.getD false) (load (fun _ => none) (goto fun _ => ())))
      halt

private abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := program

private def words (input output : Word) : Bool → Word
  | false => input
  | true => output

private def cfg (phase : Option Unit) (input output : Word) : machine.Cfg :=
  ⟨phase, none, words input output⟩

private theorem advance (b : Bool) (input output : Word) :
    machine.step (cfg (some ()) (b :: input) output) = some (cfg (some ()) input (b :: output)) := by
  simp only [FinTM2.step, TM2.step, cfg, machine, program, TM2.stepAux, words, List.head?_cons,
    List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
  congr 1
  congr 1
  funext k
  cases k <;> rfl

private theorem stop (output : Word) :
    machine.step (cfg (some ()) [] output) = some (haltList machine output) := by
  simp only [FinTM2.step, TM2.step, cfg, machine, program, TM2.stepAux, words,
    List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  congr 1
  change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
  congr 1
  funext k
  cases k <;> rfl

private theorem run (input output : Word) :
    ExactRun machine.step (cfg (some ()) input output) (haltList machine (input.reverse ++ output))
      (input.length + 1) := by
  induction input generalizing output with
  | nil => exact ExactRun.one (stop output)
  | cons b input ih =>
    have path := (ExactRun.one (advance b input output)).append (ih (b :: output))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using path

/-- Restore the chronological order of replies stored newest first. -/
noncomputable def reverseRoutine : WordRoutine id id (List.reverse : Word → Word) where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun input => {
      steps := input.length + 1
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        have initial : initList machine input = cfg (some ()) input [] := by
          change TM2.Cfg.mk (some ()) none _ = TM2.Cfg.mk (some ()) none _
          congr 1
          funext k
          cases k <;> rfl
        change ExactRun machine.step (initList machine input) (haltList machine input.reverse) _
        rw [initial]
        exact (by simpa only [List.append_nil] using run input [])
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end TopicsUA.CSP.ConsistencyStage.ReplyHistory

namespace TopicsUA.CSP.ConsistencyStage.ReplyHistory

open TimeModelSpec (Word unary polyTime separatePair optionalPair)
open FrameEncoding.QueryDispatch (strip stripTime)
open FrameEncoding.RetainedPair (mapLeft mapRight mapOptionalTime)
open FrameWordScans (polyTime_comp)
open ConsistencyTableWords.TableExtraction (unarySplit unarySplitTime unarySplit_exact)

/-- Drop the already completed entry event from the fuel count and restore
oldest-first replies, without advancing past any query. -/
def split (input : Word) : Option (Word × Word) :=
  (unarySplit input).map fun p => (strip p.1, p.2.reverse)

theorem split_exact (fuel : Nat) (replies : Word) :
    split (unary (fuel + 1) ++ replies.reverse) = some (unary fuel, replies) := by
  rw [split, unarySplit_exact]
  simp [strip, FrameEncoding.RetainedPair.nextArgument, unary,
    List.replicate_succ]

theorem splitTime (reverseTime : polyTime (id : Word → Word) id List.reverse) :
    polyTime id optionalPair split := by
  have leftRight := polyTime_comp (mapLeft stripTime) (mapRight false reverseTime)
  have both : polyTime separatePair separatePair (fun p : Word × Word =>
      (strip p.1, p.2.reverse)) := by
    apply FrameEncoding.RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) ?_ leftRight
    intro p
    simp [FrameEncoding.RetainedPair.nextArgument]
  have mapped : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (strip p.1, p.2.reverse)) := by
    apply FrameEncoding.RetainedPair.reencode (id : Option (Word × Word) → _)
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (mapOptionalTime both)
  exact polyTime_comp unarySplitTime mapped

end TopicsUA.CSP.ConsistencyStage.ReplyHistory

namespace TopicsUA.CSP.ConsistencyStage.ContinuationWire

open ConsistencyStageSpec
open TimeModelSpec (Word polyTime unary separatePair pairWords)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode mapRight concatTime)

open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

abbrev Cursor := Word × Nat × Word

/-- When the current state emits an event, its original frame and reversed
replies are retained and the event cursor advances once. -/
def cursorArgument (p : Cursor) : Word :=
  separatePair (p.1, unary p.2.1 ++ p.2.2)

private def increment (p : Cursor) : Word :=
  pairWords p.1 (unary (p.2.1 + 1) ++ p.2.2)

private theorem incrementTime : polyTime cursorArgument id increment := by
  have step := polyTime_comp (mapRight false (FrameEncoding.TableReplyParts.prependTime [true]))
    TopicsUA.CSP.pairWords_polyTime
  apply reencode (fun p : Cursor => (p.1, unary p.2.1 ++ p.2.2)) (fun _ => rfl) ?_ step
  intro p
  simp [increment, FrameEncoding.RetainedPair.nextArgument, unary,
    List.replicate_succ]

def saved (query : Bool) (p : Cursor) : Word :=
  if query then suspendWord p.1 (p.2.1 + 1) p.2.2 else observeWord p.1 (p.2.1 + 1) p.2.2

theorem savedTime (query : Bool) : polyTime cursorArgument id (saved query) := by
  cases query
  · change polyTime cursorArgument id (fun p => [false, true, false] ++ increment p)
    exact polyTime_comp incrementTime (FrameEncoding.TableReplyParts.prependTime [false, true, false])
  · change polyTime cursorArgument id (fun p => [true, true] ++ increment p)
    exact polyTime_comp incrementTime (FrameEncoding.TableReplyParts.prependTime [true, true])

def observationArgument (p : List OracleDriverSpec.Observation × Cursor) : Word :=
  separatePair (OracleDriverSpec.observationFields p.1, cursorArgument p.2)

def observe (p : List OracleDriverSpec.Observation × Cursor) : Transition :=
  .continue p.1 (saved false p.2)

private theorem emitTime {X : Type} (payload : X → Word) (isQuery : Bool) :
    polyTime (fun p : X × Cursor => separatePair (payload p.1, cursorArgument p.2)) id
      (fun p => [false, isQuery] ++ payload p.1 ++ saved isQuery p.2) := by
  have save := FrameEncoding.RetainedPair.mapRightEncoded false cursorArgument
    (fun p => some p) (fun _ => rfl) (savedTime isQuery)
  have joined := polyTime_comp (polyTime_comp save concatTime)
    (FrameEncoding.TableReplyParts.prependTime [false, isQuery])
  apply reencode (fun p : X × Cursor => (payload p.1, p.2)) (fun _ => rfl) ?_ joined
  intro p
  simp [Function.comp_def]

/-- Deliver the serialized observation fields and the advanced continuation. -/
theorem observeTime : polyTime observationArgument transitionWord observe := by
  apply reencode (id : (List OracleDriverSpec.Observation × Cursor) → _) (fun _ => rfl) ?_
    (emitTime OracleDriverSpec.observationFields false)
  intro p
  rfl

def queryArgument (p : Word × Cursor) : Word :=
  separatePair (OracleDriverSpec.field p.1, cursorArgument p.2)

def query (p : Word × Cursor) : Transition :=
  .query p.1 (saved true p.2)

/-- Deliver the tagged raw query and advance the suspended continuation. -/
theorem queryTime : polyTime queryArgument transitionWord query := by
  apply reencode (id : (Word × Cursor) → _) (fun _ => rfl) ?_
    (emitTime OracleDriverSpec.field true)
  intro p
  rfl

end TopicsUA.CSP.ConsistencyStage.ContinuationWire

namespace TopicsUA.CSP.ConsistencyStage.PairStage

open TimeModelSpec (Word polyTime unary readUnary optionalPair separatePair decisionBit pairWords)
open FiniteDecisionSpec ConsistencyStageSpec
open scoped BigOperators
open OracleDriver (WordRoutine)
open FrameEncoding.RetainedPair (reencode fanout runOptional)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp)
open PairPropagationWords.PlanTiming (idTime constantTime appendTime)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

universe u

set_option backward.isDefEq.respectTransparency false

private theorem routineTime {X Y : Type} {ea : X → Word} {eb : Y → Word}
    {f : X → Y} (r : WordRoutine ea eb f) : polyTime ea eb f :=
  ⟨r.code, ⟨r.finiteAlphabet⟩⟩

private theorem preTime {X : Type} {e : X → Word} {f : X → Word}
    (bits : Word) (hf : polyTime e id f) : polyTime e id (fun x => bits ++ f x) :=
  appendTime (constantTime e bits) hf

private theorem ifTime {X : Type} {e : X → Word} {a : X → Word} {cond : X → Bool}
    {yes no : Word → Word} (ha : polyTime e id a) (hc : polyTime e decisionBit cond)
    (hy : polyTime id id yes) (hn : polyTime id id no) :
    polyTime e id (fun x => if cond x then yes (a x) else no (a x)) := by
  let branches : Bool → Word → Word := fun tag => if tag then yes else no
  let routines : ∀ tag, WordRoutine id id (branches tag) := fun tag => by
    cases tag
    · exact Classical.choice (WordRoutine.of_polyTime hn)
    · exact Classical.choice (WordRoutine.of_polyTime hy)
  let dispatch := RoutineBranch.routineWithBounds routines
    (fun tag => RoutineComposition.outputLengthBound (routines tag))
    (fun tag => RoutineComposition.outputLength_le (routines tag))
  have hf := polyTime_comp (fanout hc ha) FrameEncoding.RetainedPair.concatTime
  have h := polyTime_comp hf (routineTime dispatch)
  apply reencode (id : X → X) (fun _ => rfl) ?_ h
  intro x
  cases hcond : cond x <;>
    simp [Function.comp_def, TimeModelSpec.decisionBit, RoutineBranch.dispatch, branches, hcond]

private def headBit (input : Word) : Bool := input.headD false

private theorem headBitTime : polyTime id decisionBit headBit :=
  ClassPinPreparationWords.ReportBits.headTime

private theorem combineTime {X : Type} {e : X → Word} {f g : X → Bool}
    (op : Bool → Bool → Bool) (hf : polyTime e decisionBit f) (hg : polyTime e decisionBit g) :
    polyTime e decisionBit (fun x => op (f x) (g x)) := by
  let evaluate : Word → Bool
    | [a, b] => op a b
    | _ => false
  have he := FrameEncoding.RankSummary.finiteBitPolyTime 2 evaluate false (by
    intro input h
    match input with
    | [] | [_] | [_, _] => simp at h
    | _ :: _ :: _ :: _ => rfl)
  have h := polyTime_comp (polyTime_comp (fanout hf hg) FrameEncoding.RetainedPair.concatTime) he
  exact reencode (id : X → X) (fun _ => rfl) (fun _ => rfl) h

private def isCertified (input : Word) : Bool :=
  !headBit input && headBit input.tail

private def tailLookup : Word → Option Word
  | [_] => some []
  | _ => none

private theorem tailTime : polyTime id id List.tail := by
  have hl := FrameEncoding.BoundedPrefix.time 1 0 tailLookup (by
    intro seen out _ h
    match seen with
    | [_] => simp [tailLookup] at h; simp [← h]
    | [] | _ :: _ :: _ => simp [tailLookup] at h)
  have hn := polyTime_comp hl FrameEncoding.QueryDispatch.stripTime
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ hn
  intro input
  cases input <;> rfl

private theorem isCertifiedTime : polyTime id decisionBit isCertified :=
  combineTime (fun a b => !a && b) headBitTime (polyTime_comp tailTime headBitTime)

private theorem fieldTime : polyTime id id OracleDriverSpec.field := by
  have h := fanout idTime (constantTime (id : Word → Word) [])
  exact reencode (id : Word → Word) (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h

private theorem optionalProjectTime {X : Type} {E : X → Word} {f : X → Word}
    (hf : polyTime E id f) :
    polyTime (fun p : Option X => (p.map fun a => true :: E a).getD []) id
      (fun p => (p.map f).getD []) := by
  simpa only [id_eq, Function.comp_def] using runOptional hf

private theorem optionalPairProjectTime {f : Word × Word → Word}
    (hf : polyTime separatePair id f) :
    polyTime optionalPair id (fun p => (p.map f).getD []) :=
  reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun p => by cases p <;> rfl) (fun _ => rfl) (optionalProjectTime hf)

private theorem fstFieldTime :
    polyTime optionalPair id (fun p => (p.map Prod.fst).getD []) := by
  exact optionalPairProjectTime (pairFirst (id : Word → Word) (id : Word → Word))

private theorem sndFieldTime :
    polyTime optionalPair id (fun p => (p.map Prod.snd).getD []) := by
  exact optionalPairProjectTime (pairSecond (id : Word → Word) (id : Word → Word))

private theorem readField_eq (left right : Word) :
    CacheEncoding.readField (separatePair (left, right)) = some (left, right) := by
  induction left with
  | nil => rfl
  | cons b left ih =>
    change (CacheEncoding.readField (separatePair (left, right))).map
      (fun p => (b :: p.1, p.2)) = _
    rw [ih]
    rfl

private def checkpoint (input : Word) : Word :=
  ((CacheEncoding.readField input).map Prod.fst).getD []

private def rawReply (input : Word) : Word :=
  ((CacheEncoding.readField input).map Prod.snd).getD []

private theorem checkpointTime : polyTime id id checkpoint :=
  polyTime_comp (routineTime CacheEncoding.RetainingField.routine) fstFieldTime

private theorem rawReplyTime : polyTime id id rawReply :=
  polyTime_comp (routineTime CacheEncoding.RetainingField.routine) sndFieldTime

private def parseDelay (input : Word) : Option (Nat × Word) :=
  readUnary (checkpoint input).tail

private theorem parseDelayTime :
    polyTime id PairPropagationWords.UnaryField.output parseDelay :=
  polyTime_comp (polyTime_comp checkpointTime tailTime)
    (routineTime PairPropagationWords.UnaryField.routine)

private def capClosed (input : Word) : Bool := headBit (checkpoint input)

private def capMask (input : Word) : Word := ((parseDelay input).map Prod.snd).getD []

private def capDelay (input : Word) : Nat := ((parseDelay input).map Prod.fst).getD 0

private theorem capMaskTime : polyTime id id capMask :=
  polyTime_comp parseDelayTime
    (reencode (id : Option (Nat × Word) → Option (Nat × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (optionalProjectTime (pairSecond unary (id : Word → Word))))

private theorem capDelayTime : polyTime id unary capDelay := by
  have h := polyTime_comp parseDelayTime
    (reencode (id : Option (Nat × Word) → Option (Nat × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (optionalProjectTime (reencode (id : Nat × Word → Nat × Word)
        (eb := unary) (fun _ => rfl) (fun _ => rfl) (pairFirst unary (id : Word → Word)))))
  have hc := polyTime_comp h (FrameEncoding.ControlSummary.replyOr_polyTime (unary 0))
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ hc
  intro x
  cases hparse : parseDelay x with
  | none => simp [capDelay, hparse, FrameEncoding.ControlSummary.replyOr, Function.comp_def]
  | some p => simp [capDelay, hparse, FrameEncoding.ControlSummary.replyOr, unary,
      Function.comp_def]

/-- Interpret the closure payload returned by the verified cap routine. -/
def capObservations (input : Word) : List OracleDriverSpec.Observation :=
  [⟨[true, false, false] ++ capMask input, capDelay input⟩,
    ⟨[true, true, true, capClosed input], 0⟩]

theorem capObservationsTime :
    polyTime id OracleDriverSpec.observationFields capObservations := by
  let encode : Bool → Word :=
    fun closed => true :: (OracleDriverSpec.field [true, true, true, closed] ++ unary 0 ++ [false])
  have hflag : polyTime id id (fun input => encode (capClosed input)) := by
    have h := ifTime (a := id) (cond := capClosed) (yes := fun _ => encode true)
      (no := fun _ => encode false) idTime (polyTime_comp checkpointTime headBitTime)
      (constantTime id _) (constantTime id _)
    exact reencode (id : Word → Word) (fun _ => rfl)
      (fun x => by cases hi : capClosed x <;> simp [hi]) h
  have hm := preTime [true] (polyTime_comp (preTime [true, false, false] capMaskTime) fieldTime)
  have hd : polyTime id id (fun input => unary (capDelay input)) :=
    reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) capDelayTime
  exact reencode (id : Word → Word) (fun _ => rfl)
    (fun x => by simp [capObservations, OracleDriverSpec.observationFields, encode])
    (appendTime hm (appendTime hd hflag))

/-- Convert a cap routine's success-tagged raw frame to a stage restart. -/
def capRestart (input : Word) : Transition :=
  match rawReply input with
  | true :: raw => .finish ([true, false] ++ raw)
  | _ => .finish [false, false]

theorem capRestartTime : polyTime id transitionWord capRestart := by
  have h := ifTime (a := rawReply) (cond := headBit ∘ rawReply)
    (yes := fun r => [true, true, false] ++ r.tail)
    (no := fun _ => [true, false, false]) rawReplyTime
    (polyTime_comp rawReplyTime headBitTime)
    (preTime [true, true, false] tailTime) (constantTime id _)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro x
  cases hx : rawReply x with
  | nil => simp [capRestart, hx, transitionWord, headBit]
  | cons b rest => cases b <;> simp [capRestart, hx, transitionWord, headBit]

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem mask_filterMap (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) :
    FrameEncodingSpec.writeList
      (FrameEncodingSpec.writeList fun a => unary (number a).val)
      (S.vars.map fun x => (S.values x).filterMap fun a =>
        if a ∈ C x then some a.val else none) =
      ConsistencyTableWordsSpec.capsWord number S C := by
  unfold ConsistencyTableWordsSpec.capsWord ConsistencyTableWordsSpec.maskTokens
  have h (x : S.Variable) :
      ((S.values x).filterMap (fun a => if a ∈ C x then some a.val else none)).map
        (fun a => (number a).val) =
      ((S.values x).filter (· ∈ C x)).map (fun a => (number a.val).val) := by
    induction S.values x with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a ∈ C x <;> simp [List.filter, ha, ih]
  simp only [FrameEncodingSpec.writeList, List.length_map, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro x _
  simpa only [FrameEncodingSpec.writeList, List.length_map, List.flatMap_map, Function.comp_def, List.map_map] using
    congrArg (FrameEncodingSpec.writeList unary) (h x)

theorem capObservations_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    capObservations (ConsistencyTableWordsSpec.capResult number S C) =
      eventObservations (w := w) number (.closure (S.vars.map fun x => (S.values x).filterMap fun a =>
        if a ∈ C x then some a.val else none)
        (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))))
        (∑ x, (C x).card ^ m)) := by
  simp only [capObservations, capClosed, capMask, capDelay, parseDelay, checkpoint,
    ConsistencyTableWordsSpec.capResult, ConsistencyTableWordsSpec.capOutput, readField_eq,
    Option.map_some, Option.getD_some, List.tail_cons, readUnary_encode, headBit,
    List.headD_cons, eventObservations, mask_filterMap]

theorem capRestart_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    capRestart (ConsistencyTableWordsSpec.capResult number S C) =
      .finish (outcomeWord number (restartOutcome (S.cap C))) := by
  cases hc : S.cap C <;>
    simp only [capRestart, rawReply, ConsistencyTableWordsSpec.capResult,
      ConsistencyTableWordsSpec.capOutput, readField_eq, hc, Option.map_some, Option.getD_some,
      Option.map_none, FrameEncodingSpec.frameReply, restartOutcome, outcomeWord]

private def frameEntry (state : Word) : Word :=
  BaseCaseEncoding.entryFromParsed (parsedStateWord (readState state))

private theorem frameEntryTime : polyTime id id frameEntry := by
  have hp : polyTime id id (fun state => parsedStateWord (readState state)) :=
    reencode (id : Word → Word) (eb := parsedStateWord)
      (fun _ => rfl) (fun _ => rfl) (routineTime StateParser.routine)
  exact polyTime_comp hp (routineTime BaseCaseEncoding.Extract.routine)

private theorem frameEntry_exact {state entry : Word} {cursor : Nat} {history : Word}
    (h : readState state = some (entry, cursor, history)) : frameEntry state = entry := by
  simp [frameEntry, h, parsedStateWord, BaseCaseEncoding.entryFromParsed_field]

private def cursorPayload (state : Word) : Word :=
  ((readState state).map fun p => unary p.2.1 ++ p.2.2).getD []

private theorem cursorPayloadTime : polyTime id id cursorPayload := by
  have h : polyTime parsedStateWord id (fun p => (p.map fun x => unary x.2.1 ++ x.2.2).getD []) :=
    reencode
      (fun p : Option (Word × Nat × Word) => p.map fun x => (x.1, unary x.2.1 ++ x.2.2))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) sndFieldTime
  exact polyTime_comp (routineTime StateParser.routine) h

private def cursorOne (input : Word) : Bool :=
  headBit input && !headBit input.tail

private theorem cursorOneTime : polyTime id decisionBit cursorOne :=
  combineTime (fun a b => a && !b) headBitTime (polyTime_comp tailTime headBitTime)

private def isFirst (state : Word) : Bool := cursorOne (cursorPayload state)

private theorem isFirstTime : polyTime id decisionBit isFirst :=
  polyTime_comp cursorPayloadTime cursorOneTime

private def saved (entry : Word) : Word := observeWord entry 2 []

private theorem savedTime : polyTime id id saved := by
  have h := reencode (id : Word → Word) (eb := separatePair) (fun _ => rfl)
    (fun _ => rfl) (fanout idTime (constantTime id (unary 2)))
  have hpair := polyTime_comp h TopicsUA.CSP.pairWords_polyTime
  exact reencode (id : Word → Word) (fun _ => rfl)
    (fun _ => rfl) (preTime [false, true, false] hpair)

private def capObserve (p : Word × Word) : Transition :=
  .continue (capObservations p.2) (saved p.1)

private theorem capObserveTime : polyTime separatePair transitionWord capObserve := by
  have hobs : polyTime separatePair id (fun p : Word × Word =>
      OracleDriverSpec.observationFields (capObservations p.2)) :=
    reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp (pairSecond (id : Word → Word) (id : Word → Word)) capObservationsTime)
  have hsave := polyTime_comp (pairFirst (id : Word → Word) (id : Word → Word)) savedTime
  exact reencode (id : Word × Word → Word × Word) (eb := (id : Word → Word)) (fun _ => rfl)
    (fun _ => rfl) (preTime [false, false] (appendTime hobs hsave))

private def restrictedInput (p : Word × Word) : Word := p.2.tail ++ frameEntry p.1

private theorem restrictedInputTime : polyTime separatePair id restrictedInput :=
  appendTime
    (polyTime_comp (pairSecond (id : Word → Word) (id : Word → Word)) tailTime)
    (polyTime_comp (g := frameEntry) (pairFirst (id : Word → Word) (id : Word → Word)) frameEntryTime)

private def restrictedStep (cap : Word → Word) (p : Word × Word) : Transition :=
  let reply := cap (restrictedInput p)
  if isFirst p.1 then capObserve (frameEntry p.1, reply) else capRestart reply

private theorem restrictedStepTime {cap : Word → Word} (hc : polyTime id id cap) :
    polyTime separatePair transitionWord (restrictedStep cap) := by
  let gather (p : Word × Word) := (frameEntry p.1, cap (restrictedInput p))
  have hg : polyTime separatePair separatePair gather :=
    fanout (eb := id) (ec := id)
      (polyTime_comp (g := frameEntry) (pairFirst (id : Word → Word) (id : Word → Word)) frameEntryTime)
      (polyTime_comp restrictedInputTime hc)
  have first := polyTime_comp (pairFirst (id : Word → Word) (id : Word → Word)) isFirstTime
  have hobs : polyTime separatePair id (fun p : Word × Word => transitionWord (capObserve p)) :=
    reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) capObserveTime
  have hfin : polyTime separatePair id (fun p : Word × Word => transitionWord (capRestart p.2)) :=
    reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp (pairSecond (id : Word → Word) (id : Word → Word)) capRestartTime)
  have hobs' := polyTime_comp hg hobs
  have hfin' := polyTime_comp hg hfin
  -- A transducer used on a typed payload also extends to a total transducer via the word parser.
  have hread := routineTime CacheEncoding.RetainingField.routine
  have lift {f : Word × Word → Word} (hf : polyTime separatePair id f) :
      polyTime id id (fun input => ((CacheEncoding.readField input).map f).getD []) :=
    polyTime_comp hread (optionalPairProjectTime hf)
  have h := ifTime
    (a := separatePair) (cond := fun p : Word × Word => isFirst p.1)
    (yes := fun input => ((CacheEncoding.readField input).map
      (fun p => transitionWord (capObserve (gather p)))).getD [])
    (no := fun input => ((CacheEncoding.readField input).map
      (fun p => transitionWord (capRestart (gather p).2))).getD [])
    (reencode separatePair (fun _ => rfl) (fun _ => rfl) idTime) first
    (lift hobs') (lift hfin')
  exact reencode (id : Word × Word → Word × Word) (fun _ => rfl)
    (fun ⟨state, reply⟩ => by
      by_cases hfirst : isFirst state = true <;>
        simp [restrictedStep, readField_eq, gather, hfirst]) h

private def selectedStep (cap : Word → Word) (core : Word → Transition)
    (p : Word × Word) : Transition :=
  if headBit p.2 then restrictedStep cap p
  else if isCertified p.2 then core p.1 else .finish [false, false]

/-- Reject or restart after pair propagation, and pass certified frames to
the remaining non-base stages. The continuation is replayed chronologically. -/
def step (pair cap : Word → Word) (core : Word → Transition) (state : Word) : Transition :=
  selectedStep cap core (state, pair (frameEntry state))

theorem stepTime {pair cap : Word → Word} {core : Word → Transition}
    (hp : polyTime id id pair) (hc : polyTime id id cap)
    (ht : polyTime id transitionWord core) :
    polyTime id transitionWord (step pair cap core) := by
  let encode := (separatePair : Word × Word → Word)
  have hg : polyTime id encode (fun s : Word => (s, pair (frameEntry s))) :=
    fanout (eb := id) (ec := id) idTime (polyTime_comp (f := frameEntry) frameEntryTime hp)
  have hid : polyTime encode id encode :=
    reencode encode (fun _ => rfl) (fun _ => rfl) idTime
  have hr : polyTime encode id (fun p => transitionWord (restrictedStep cap p)) :=
    reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) (restrictedStepTime hc)
  have coreTime : polyTime id id (transitionWord ∘ core) :=
    reencode (id : Word → Word) (eb := transitionWord) (fun _ => rfl) (fun _ => rfl) ht
  have hn := ifTime (a := Prod.fst) (cond := fun p : Word × Word => isCertified p.2)
    (pairFirst (id : Word → Word) (id : Word → Word))
    (polyTime_comp (pairSecond (id : Word → Word) (id : Word → Word)) isCertifiedTime)
    coreTime (constantTime id [true, false, false])
  have lift {f : Word × Word → Word} (hf : polyTime encode id f) :
      polyTime id id (fun input => ((CacheEncoding.readField input).map f).getD []) :=
    polyTime_comp (routineTime CacheEncoding.RetainingField.routine) (optionalPairProjectTime hf)
  have hs := ifTime (a := encode) (cond := fun p : Word × Word => headBit p.2)
    hid (polyTime_comp (pairSecond (id : Word → Word) (id : Word → Word)) headBitTime)
    (lift hr) (lift hn)
  have hexact : polyTime encode transitionWord (selectedStep cap core) := by
    apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ hs
    rintro ⟨state, reply⟩
    by_cases hhead : headBit reply = true <;> by_cases hcert : isCertified reply = true <;>
      simp [encode, readField_eq, selectedStep, hhead, hcert, transitionWord]
  exact polyTime_comp hg hexact

/-- The residual evaluator for a non-base frame whose pair propagation has
already certified it. -/
def CertifiedReplayAgrees (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (core : Word → Transition) : Prop :=
  ∀ {entry state cursor history} {S : Frame.{u,0} w} {residual : Script w (Outcome w)},
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    readState state = some (entry, cursor, history.reverse) →
    (stageScript data S).replay cursor history = some residual →
    0 < cursor → S.baseCase = none →
    PairPropagation.Recipe.test S.tables = .certify →
    core state = wordStep data number state

private theorem reply_restrict (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (allowed : Finset (PairPropagation.Value S.D)) :
    PairPropagationWordsSpec.replyWord number S (.restrict allowed) =
      true :: ConsistencyTableWordsSpec.capsWord number S
        (fun x => Finset.univ.filter fun a => (⟨x, a⟩ : PairPropagation.Value S.D) ∈ allowed) := by
  simp [PairPropagationWordsSpec.replyWord, ConsistencyTableWordsSpec.capsWord,
    ConsistencyTableWordsSpec.maskTokens]

theorem step_agrees (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    {pair cap : Word → Word} {core : Word → Transition}
    (hpair : ∀ S : Frame.{u,0} w, arityBounded data.arityBound S →
      pair (FrameEncodingSpec.frameWord number S) =
        PairPropagationWordsSpec.replyWord number S (PairPropagation.Recipe.test S.tables))
    (hcap : ∀ (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)), arityBounded data.arityBound S →
      cap (ConsistencyTableWordsSpec.capInput number S C) =
        ConsistencyTableWordsSpec.capResult number S C)
    (agree : CertifiedReplayAgrees data number core)
    (parseExact : FrameEncodingSpec.ParseExact (w := w)) :
    NonBaseReplayAgrees data number (step pair cap core) := by
  intro entry state cursor history S residual parsed decode replayed positive base
  obtain ⟨entryEq, bound⟩ := parseExact number data.arityBound entry S parsed
  have hentry := frameEntry_exact decode
  unfold step
  rw [hentry, ← entryEq, hpair S bound]
  cases test : PairPropagation.Recipe.test S.tables with
  | certify =>
    simpa [selectedStep, PairPropagationWordsSpec.replyWord, headBit, isCertified] using
      agree parsed decode replayed positive base test
  | reject =>
    rw [wordStep_replay data number decode parsed replayed]
    cases cursor with
    | zero => omega
    | succ n =>
      cases n <;> cases history <;>
        simp [stageScript, report, Script.bind, Script.replay, base, test] at replayed
      subst residual
      rfl
  | restrict allowed =>
    let C : ∀ x, Finset (S.D x) := fun x =>
      Finset.univ.filter fun a => (⟨x, a⟩ : PairPropagation.Value S.D) ∈ allowed
    change selectedStep cap core
      (state, PairPropagationWordsSpec.replyWord number S (.restrict allowed)) = _
    rw [reply_restrict]
    simp only [selectedStep, headBit, List.headD_cons,
      ↓reduceIte, restrictedStep, restrictedInput, List.tail_cons, hentry, ← entryEq]
    rw [show cap (ConsistencyTableWordsSpec.capsWord number S C ++ FrameEncodingSpec.frameWord number S) =
      ConsistencyTableWordsSpec.capResult number S C from hcap S C bound]
    rw [wordStep_replay data number decode parsed replayed]
    cases cursor with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        cases history <;>
          simp [stageScript, reportCap, report, Script.bind, Script.replay, base, test] at replayed
        subst residual
        simp [isFirst, cursorPayload, decode, cursorOne, capObserve, capObservations_exact,
          saved, render, C, entryEq, unary, headBit]
      | succ n =>
        cases n <;> cases history <;>
          simp [stageScript, reportCap, report, Script.bind, Script.replay, base, test] at replayed
        subst residual
        simpa [isFirst, cursorPayload, decode, cursorOne, capRestart_exact, C, unary, headBit] using
          (show .finish (outcomeWord number (restartOutcome (S.cap C))) =
            render number entry 2 [] (pure (restartOutcome (S.cap C))) from rfl)

/-- The accepted bounded-arity pair and cap machines extend any installed
certified-branch evaluator to the full non-base branch. -/
theorem install (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (parseExact : FrameEncodingSpec.ParseExact (w := w))
    {core : Word → Transition} (agree : CertifiedReplayAgrees data number core)
    (routine : WordRoutine id transitionWord core) :
    ∃ evaluate : Word → Transition, NonBaseReplayAgrees data number evaluate ∧
      Nonempty (WordRoutine id transitionWord evaluate) := by
  obtain ⟨prepare, sweep, finish, bound, _, _, _, ⟨pairMachine⟩, _, hexact⟩ :=
    PairPropagationWords.pairPropagationTime w number data.arityBound
  obtain ⟨cap, capTime, capExact⟩ :=
    ConsistencyTableWords.capTime w number data.arityBound
  let pair := PairPropagationWordsSpec.result prepare sweep finish
  have hp : polyTime id id pair :=
    FrameEncoding.RetainedPair.forget (routineTime pairMachine)
  exact ⟨step pair cap core,
    step_agrees data number (fun S hs => (hexact S hs).2.2.2.2.2) capExact agree parseExact,
    WordRoutine.of_polyTime (stepTime hp capTime (routineTime routine))⟩

end TopicsUA.CSP.ConsistencyStage.PairStage

namespace TopicsUA.CSP.ConsistencyStage

namespace TableControl

open FiniteDecisionSpec
open TimeModelSpec (Word unary polyTime decisionBit separatePair)
open FrameEncodingSpec (frameReply writeList)
open ConsistencyStageSpec (Event eventObservations capAtClosureEvent)
open ConsistencyTableWordsSpec (maskTokens capsWord capInput capAtInput capResult capAtResult
  pinAtInput pinAtResult capOutput nonlinearPinResult)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open PairPropagationWords.PlanTiming (idTime appendTime constantTime keepIfTime)
open FrameWordScans (polyTime_comp)
open scoped BigOperators

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The report uses the same ordered domain masks as the native cap routine. -/
theorem capsWord_eq_observation (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    capsWord number S C =
      writeList (writeList fun a => unary (number a).val)
        (S.vars.map fun x => (S.values x).filterMap fun a : S.D x =>
          if a ∈ C x then some a.val else none) := by
  unfold capsWord
  have same (x : S.Variable) :
      writeList unary (maskTokens number S (C x)) =
        writeList (fun a => unary (number a).val)
          ((S.values x).filterMap fun a : S.D x => if a ∈ C x then some a.val else none) := by
    have h : ((S.values x).filterMap fun a : S.D x =>
          if a ∈ C x then some a.val else none) =
        ((S.values x).filter (· ∈ C x)).map Subtype.val := by
      induction S.values x with
      | nil => rfl
      | cons a rest ih => by_cases ha : a ∈ C x <;> simp [ha, ih]
    simp [maskTokens, h, writeList, List.flatMap_map]
  simp only [writeList, List.length_map, List.flatMap_map]
  congr 1
  exact List.flatMap_congr fun x _ => same x

/-- The cap result's first field decodes into the two stage observations. -/
def closureObservations (mask : Word) (closed : Bool) (tuples : Nat) :
    List OracleDriverSpec.Observation :=
  [⟨[true, false, false] ++ mask, tuples⟩, ⟨[true, true, true, closed], 0⟩]

theorem capObservations_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    closureObservations (capsWord number S C)
      (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))))
      (∑ x, (C x).card ^ m) =
    eventObservations (w := w) number
      (.closure (S.vars.map fun x => (S.values x).filterMap fun a : S.D x =>
        if a ∈ C x then some a.val else none)
        (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))))
        (∑ x, (C x).card ^ m)) := by
  rw [capsWord_eq_observation]
  rfl

theorem capAtObservations_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    closureObservations (capsWord number S (fun y => if e : x = y then e ▸ C else Finset.univ))
      (decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C))) (C.card ^ m) =
    eventObservations number (capAtClosureEvent S x C) := by
  rw [capsWord_eq_observation]
  rfl

private theorem negateTime : polyTime decisionBit decisionBit (! ·) := by
  have h : polyTime id id (fun word : Word =>
      if word.length ≤ 1 then [!word.headD false] else []) :=
    FrameEncoding.ControlSummary.boundedLookup 1 _ [] (by intro word hw; simp [hw])
      (fun _ => Or.inr rfl)
  exact reencode decisionBit (fun _ => rfl)
    (fun b => by cases b <;> rfl) h

/-- Find the first available nonlinear cap, checking non-PC choices first. -/
def pickNonlinear (first second : Word → Word) (entry : Word) : Word :=
  first entry ++ if (first entry).headD false then [] else second entry

theorem pickNonlinearTime {first second : Word → Word}
    (hfirst : polyTime id id first) (hsecond : polyTime id id second) :
    polyTime id id (pickNonlinear first second) := by
  have hbit := polyTime_comp hfirst ClassPinPreparationWords.ReportBits.headTime
  have hother := keepIfTime hsecond (polyTime_comp hbit negateTime)
  apply reencode id (fun _ => rfl) ?_ (appendTime hfirst hother)
  intro entry
  simp only [pickNonlinear, Function.comp_apply, id_eq]
  cases h : (first entry).headD false <;> rfl

/-- Compute the pointed cap report and raw restart frame. An absent reply
signifies that neither nonlinear priority found a cap. -/
def nonlinearEnd (first second cap : Word → Word) (entry : Word) : Word :=
  let selected := pickNonlinear first second entry
  if selected.headD false then cap (QueryDispatch.strip selected ++ entry) else []

theorem nonlinearEndTime {first second cap : Word → Word}
    (hfirst : polyTime id id first) (hsecond : polyTime id id second)
    (hcap : polyTime id id cap) : polyTime id id (nonlinearEnd first second cap) := by
  have hpick := pickNonlinearTime hfirst hsecond
  have hargs := appendTime (polyTime_comp hpick QueryDispatch.stripTime) idTime
  exact keepIfTime (polyTime_comp hargs hcap)
    (polyTime_comp hpick ClassPinPreparationWords.ReportBits.headTime)

omit [Fintype A] in
private theorem subtypeCap_proper (S : Frame.{u,0} w) (x : S.Variable)
    (C : Finset A) (hC : C.Nonempty ∧ C ⊂ S.domains x) :
    (Finset.univ.filter fun a : S.D x => a.val ∈ C).Nonempty ∧
      (Finset.univ.filter fun a : S.D x => a.val ∈ C) ⊂ Finset.univ := by
  obtain ⟨a, ha⟩ := hC.1
  obtain ⟨b, hb, hb'⟩ := (Finset.ssubset_iff_of_subset hC.2.le).mp hC.2
  refine ⟨⟨⟨a, hC.2.le ha⟩, by simpa using ha⟩,
    Finset.ssubset_iff_of_subset (Finset.subset_univ _ ) |>.mpr
      ⟨⟨b, hb⟩, Finset.mem_univ _, ?_⟩⟩
  simpa using hb'

private theorem lookupChoice_valid (data : FixedData w) (U : Finset A)
    (pc : Bool) {c : ExplicitCSPTablesSpec.Choice A} (lookup : data.lookupChoice U pc = some c) :
    ExplicitCSPTablesSpec.validChoice w U c := by
  unfold FixedData.lookupChoice at lookup
  obtain ⟨⟨V, choice⟩, found, rfl⟩ := Option.map_eq_some_iff.mp lookup
  have flag := List.find?_some found
  have eq : V = U := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp flag).1
  have mem := List.mem_of_find?_eq_some found
  subst V
  exact (data.nonlinearExact U choice).mp mem

theorem nonlinearPin_proper (data : FixedData w) (S : Frame.{u,0} w) (pc : Bool)
    {p : Σ x : S.Variable, Finset (S.D x)} (h : nonlinearPin data S pc = some p) :
    p.2.Nonempty ∧ p.2 ⊂ Finset.univ := by
  unfold nonlinearPin at h
  obtain ⟨_, y, _, _, hy, _⟩ := List.findSome?_eq_some_iff.mp h
  cases hc : data.lookupChoice (S.domains y) pc with
  | none => simp [hc] at hy
  | some choice =>
    have hv := lookupChoice_valid data (S.domains y) pc hc
    obtain ⟨_, hv⟩ := hv
    cases choice <;> simp only [hc, Option.map_some, Option.some.injEq] at hy <;> subst p <;>
      exact subtypeCap_proper S y _ hv.1

/-- A single finite-alphabet routine realizes both nonlinear priorities
and the proper cap they select. -/
theorem nonlinearEnd_native
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ S : Frame.{u,0} w, arityBounded data.arityBound S →
        run (FrameEncodingSpec.frameWord number S) =
          (match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
           | none => []
           | some p => capAtResult number S p.1 p.2) := by
  classical
  obtain ⟨first, firstTime, firstExact⟩ :=
    ConsistencyTableWords.nonlinearPinTime data number data.arityBound false
  obtain ⟨second, secondTime, secondExact⟩ :=
    ConsistencyTableWords.nonlinearPinTime data number data.arityBound true
  obtain ⟨cap, capTime, capExact⟩ :=
    ConsistencyTableWords.capAtTime w number data.arityBound
  refine ⟨nonlinearEnd first second cap, nonlinearEndTime firstTime secondTime capTime, ?_⟩
  intro S hS
  unfold nonlinearEnd pickNonlinear
  rw [firstExact S hS, secondExact S hS]
  cases hf : nonlinearPin data S false with
  | some p =>
    simp only [nonlinearPinResult, hf, Option.map_some, frameReply, List.headD_cons, ite_true,
      List.append_nil, Option.orElse_some, QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument,
      Option.getD_some]
    exact capExact S p.1 p.2 hS
  | none =>
    cases hs : nonlinearPin data S true with
    | none => simp [nonlinearPinResult, hf, hs, frameReply]
    | some p =>
      simp only [nonlinearPinResult, hf, hs, Option.map_none, Option.map_some, frameReply,
        List.headD_nil, List.headD_cons, Bool.false_eq_true, ite_false, ite_true,
        List.nil_append, Option.orElse_none, QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument,
        Option.getD_some]
      exact capExact S p.1 p.2 hS


/-- The retained entry and a pointed variable/value pair determine a raw
pin of the simultaneously weakened instance. -/
def weakenedPin (weaken pin : Word → Word) (p : Word × Word) : Word :=
  pin (p.2 ++ weaken p.1)

theorem weakenedPinTime {weaken pin : Word → Word}
    (hw : polyTime id id weaken) (hp : polyTime id id pin) :
    polyTime separatePair id (weakenedPin weaken pin) := by
  have h := appendTime FrameEncoding.RetainedPair.secondTime
    (polyTime_comp (ScopeMask.pairFirst id id) hw)
  exact polyTime_comp h hp

/-- Run the accepted fixed-arity weakening and pin routines in sequence,
with the original ordinals and value tokens throughout. -/
theorem weakenedPin_native (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ run : Word × Word → Word, polyTime separatePair id run ∧
      ∀ (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x), arityBounded data.arityBound S →
        run (FrameEncodingSpec.frameWord number S, unary (S.vars.idxOf x) ++ unary (number a.val).val) =
          pinAtResult number (allWeakened S) x a := by
  obtain ⟨weaken, weakenTime, weakenExact⟩ :=
    ConsistencyTableWords.allWeakenedTime w number data.arityBound
  obtain ⟨pin, pinTime, pinExact⟩ := ConsistencyTableWords.pinAtTime w number data.arityBound
  refine ⟨weakenedPin weaken pin, weakenedPinTime weakenTime pinTime, ?_⟩
  intro S x a hS
  have hd : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a.val⟩
  have hweak := (FrameEncoding.weakeningShape S data.arityBound hd hS).1
  unfold weakenedPin
  rw [weakenExact S hS]
  exact pinExact (allWeakened S) x a hweak

/-- Combine the fixed-size list of replies at one variable into its cap
mask, in the original canonical value order. -/
def replyMask (d : Nat) (input : Word) : Word :=
  if input.length ≤ d + 1 + d * (d + 1) + d then
    ((FrameEncodingSpec.readCounted TimeModelSpec.readUnary input).map fun (values, replies) =>
      writeList unary ((values.zip replies).filterMap
        (fun (a, b) => if b then some a else none))).getD []
  else []

theorem replyMaskTime (d : Nat) : polyTime id id (replyMask d) :=
  FrameEncoding.ControlSummary.boundedLookup (d + 1 + d * (d + 1) + d) _ []
    (fun input h => by simp [replyMask, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)

open private readUnary_exact readList_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readTokens (values : List Nat) (tail : Word) :
    FrameEncodingSpec.readCounted TimeModelSpec.readUnary (writeList unary values ++ tail) =
      some (values, tail) := by
  unfold FrameEncodingSpec.readCounted writeList
  rw [List.append_assoc, readUnary_exact.mpr rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  exact (readList_exact (read := TimeModelSpec.readUnary) (write := unary)
    (fun {_ _ _} => readUnary_exact) values (values.flatMap unary ++ tail) tail).mpr rfl

theorem replyMask_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    replyMask (Fintype.card A)
      (writeList unary ((S.values x).map fun a => (number a.val).val) ++
        (S.values x).map (fun a => decide (a ∈ C))) = writeList unary (maskTokens number S C) := by
  let d := Fintype.card A
  let values := S.values x
  let token (a : S.D x) := (number a.val).val
  have hlen : values.length ≤ d := by
    simpa [values, d, Frame.values, Fintype.card_coe] using Finset.card_le_univ (S.domains x)
  have hflat (vs : List (S.D x)) : (vs.flatMap (unary ∘ token)).length ≤ vs.length * (d + 1) := by
    induction vs with
    | nil => simp
    | cons a vs ih =>
      have ht : (unary (token a)).length ≤ d + 1 := by
        have h : token a < d := (number a.val).isLt
        simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
        omega
      simp only [List.flatMap_cons, Function.comp_apply, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      omega
  have hinput : (writeList unary (values.map token) ++ values.map (fun a => decide (a ∈ C))).length ≤
      d + 1 + d * (d + 1) + d := by
    have hflat' := (hflat values).trans (Nat.mul_le_mul_right _ hlen)
    have lenUnary (n : Nat) : (unary n).length = n + 1 := by simp [unary]
    simp only [writeList, List.flatMap_map, List.length_append, List.length_map, lenUnary]
    change values.length + 1 + (values.flatMap (unary ∘ token)).length + values.length ≤ _
    omega
  change replyMask d (writeList unary (values.map token) ++ values.map (fun a => decide (a ∈ C))) =
    writeList unary ((values.filter (· ∈ C)).map token)
  rw [replyMask, ite_eq_left hinput, readTokens]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  change ((values.map token).zip (values.map (fun a => decide (a ∈ C)))).filterMap
    (fun (a, b) => if b then some a else none) = (values.filter (· ∈ C)).map token
  clear hlen hinput hflat
  induction values with
  | nil => rfl
  | cons a vs ih => by_cases ha : a ∈ C <;> simp [ha, ih]


open private FrameEncoding.readValueLists_exact FrameEncoding.RecordNormalization.domainReply_written
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Read and validate a frame's ordered domain store while the table
suffix is still available to the caller's retained entry. -/
noncomputable def frameDomainStore (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (input : Word) : Word :=
  DomainHeader.dropCounts
    (((DomainHeader.paired (DomainHeader.closedTest number w) input).map Prod.fst).getD [])

theorem frameDomainStoreTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (frameDomainStore number w) := by
  have h : polyTime TimeModelSpec.optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (ScopeMask.pairFirst id id))
  exact polyTime_comp (polyTime_comp (DomainHeader.closedPairTime number w) h)
    DomainHeader.dropCountsTime

theorem frameDomainStore_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    frameDomainStore number w (FrameEncodingSpec.frameWord number S) =
      FrameWordScansSpec.writeCounted ((FrameEncodingSpec.recordOf number S).domains.map (writeList unary)) := by
  let R := FrameEncodingSpec.recordOf number S
  let tail := writeList FrameEncodingSpec.writeTable R.tables
  have hread : FrameEncodingSpec.readCounted (FrameEncodingSpec.readCounted TimeModelSpec.readUnary)
      (FrameEncodingSpec.frameWord number S) = some (R.domains, tail) :=
    (FrameEncoding.readValueLists_exact _ _ _).mpr rfl
  have htest : R.domains.all (fun dom => DomainHeader.closedTest number w (writeList unary dom)) = true := by
    apply List.all_eq_true.mpr
    intro dom hdom
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hdom
    unfold DomainHeader.closedTest
    rw [FrameEncoding.RecordNormalization.domainReply_written number S x]
    rfl
  unfold frameDomainStore DomainHeader.paired
  rw [DomainHeader.read_eq, hread]
  simp only [Option.filter, htest, ite_true, Option.map_some, Option.getD_some]
  exact DomainHeader.dropCounts_encode R.domains

/-- A tagged domain selection at an original variable ordinal. -/
noncomputable def selectDomain (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (p : Word × Word) : Word :=
  IndexedDomains.lookup (p.2, frameDomainStore number w p.1)

theorem selectDomainTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime separatePair id (selectDomain number w) := by
  have h := RetainedPair.fanout RetainedPair.secondTime
    (polyTime_comp (ScopeMask.pairFirst id id) (frameDomainStoreTime number w))
  exact polyTime_comp h IndexedDomains.lookupTime

theorem selectDomain_exact (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) :
    selectDomain number w (FrameEncodingSpec.frameWord number S, unary (S.vars.idxOf x)) =
      true :: writeList unary ((S.values x).map (fun a => (number a.val).val)) := by
  have hx : x ∈ S.vars := by simp [Frame.vars]
  rw [selectDomain, frameDomainStore_exact, IndexedDomains.lookup_exact]
  change FrameWordScansSpec.reply (((S.vars.map (fun y => (S.values y).map (fun a => (number a.val).val))).map
      (writeList unary))[S.vars.idxOf x]?) = _
  rw [List.map_map, List.getElem?_map, List.getElem?_idxOf hx]
  rfl


private theorem wordIfTime {X : Type} {input : X → Word} {test : X → Bool}
    {pass fail : X → Word} (ht : polyTime input decisionBit test)
    (hp : polyTime input id pass) (hf : polyTime input id fail) :
    polyTime input id (fun x => if test x then pass x else fail x) := by
  have h := appendTime (keepIfTime hp ht) (keepIfTime hf (polyTime_comp ht negateTime))
  apply reencode (id : X → X) (fun _ => rfl) ?_ h
  intro x
  cases hb : test x <;> simp [Function.comp_apply, hb]

/-- Render the nonlinear closure checkpoint or its terminal continuation.
The first pair field is the entry and the second is the saved replay word. -/
def renderNonlinear (run capObservations capOutcome : Word → Word) (afterClosure : Bool)
    (p : Word × Word) : Word :=
  let report := run p.1
  if report.headD false then
    if afterClosure then capOutcome (QueryDispatch.strip report)
    else [false, false] ++ capObservations (QueryDispatch.strip report) ++ p.2
  else [true, true, true] ++ p.1

theorem renderNonlinearTime {run capObservations capOutcome : Word → Word}
    (hr : polyTime id id run) (ho : polyTime id id capObservations)
    (hf : polyTime id id capOutcome) (afterClosure : Bool) :
    polyTime separatePair id (renderNonlinear run capObservations capOutcome afterClosure) := by
  have hl := ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)
  have report := polyTime_comp hl hr
  have cap := polyTime_comp report QueryDispatch.stripTime
  have no := appendTime (constantTime separatePair [true, true, true]) hl
  have test := polyTime_comp report ClassPinPreparationWords.ReportBits.headTime
  cases afterClosure
  · exact wordIfTime test
      (appendTime (appendTime (constantTime separatePair [false, false]) (polyTime_comp cap ho))
        RetainedPair.secondTime) no
  · exact wordIfTime test (polyTime_comp cap hf) no

theorem renderNonlinear_none {run capObservations capOutcome : Word → Word}
    {entry saved : Word} {afterClosure : Bool} (h : run entry = []) :
    renderNonlinear run capObservations capOutcome afterClosure (entry, saved) =
      ConsistencyStageSpec.transitionWord (.finish ([true, true] ++ entry)) := by
  simp [renderNonlinear, h, ConsistencyStageSpec.transitionWord]

theorem renderNonlinear_before {run capObservations capOutcome : Word → Word}
    {entry saved report : Word} {os : List OracleDriverSpec.Observation}
    (h : run entry = true :: report) (ho : capObservations report = OracleDriverSpec.observationFields os) :
    renderNonlinear run capObservations capOutcome false (entry, saved) =
      ConsistencyStageSpec.transitionWord (.continue os saved) := by
  simp only [renderNonlinear, h, List.headD_cons, ite_true, Bool.false_eq_true, ite_false,
    QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument, Option.getD_some, ho,
    ConsistencyStageSpec.transitionWord, OracleDriverSpec.transitionWord]
  simp only [List.append_assoc]
  rfl

theorem renderNonlinear_after {run capObservations capOutcome : Word → Word}
    {entry saved report outcome : Word}
    (h : run entry = true :: report) (hf : capOutcome report =
      ConsistencyStageSpec.transitionWord (.finish outcome)) :
    renderNonlinear run capObservations capOutcome true (entry, saved) =
      ConsistencyStageSpec.transitionWord (.finish outcome) := by
  simp only [renderNonlinear, h, List.headD_cons, ite_true,
    QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument, Option.getD_some, hf]

/-- One weakened pin emits its full closure report and then records the
reply, consuming the next ordered history bit exactly when a raw query exists. -/
theorem weakenedPin_ordinal (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x)
    (replies : Nat → Bool) (ordinal : Nat) :
    let C : ∀ y, Finset (S.D y) := fun y => if e : x = y then {e ▸ a} else Finset.univ
    let closure : Event w := .closure (S.vars.map fun y =>
      (S.values y).filterMap fun b : S.D y => if b ∈ C y then some b.val else none)
      (decide (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (C y))))
      (∑ y, (C y).card ^ m)
    (ConsistencyStageSpec.runWeakenedPin S x a).runOrdinal replies ordinal =
      match pinAt S x a with
      | none => (false, [closure, .pinReply a.val false])
      | some raw => (replies ordinal, [closure, .query raw (replies ordinal), .pinReply a.val (replies ordinal)]) := by
  cases h : pinAt S x a <;>
    simp [ConsistencyStageSpec.runWeakenedPin, ConsistencyStageSpec.reportCap,
      ConsistencyStageSpec.report, ConsistencyStageSpec.requestScript, h,
      ConsistencyStageSpec.Script.bind, ConsistencyStageSpec.Script.runOrdinal, pure, Pure.pure]

end TableControl

end TopicsUA.CSP.ConsistencyStage

namespace TopicsUA.CSP.ConsistencyStage.ClassPinWords

open ClassPinPreparationWordsSpec FiniteDecisionSpec IrreducibilityQueriesSpec
open ClassPinPreparationWords FrameEncoding
open FrameEncodingSpec (frameReply writeList)
open FrameWordScans (polyTime_comp)
open private RepinIngress.markOrdinals RepinIngress.markOrdinalsTime RepinIngress.markOrdinals_exact
  ComponentKernel.pinSubtypeSort from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords
open TimeModelSpec (Word unary pairWords unpairWords separatePair optionalPair polyTime)
open private RepinIngress.retainedSplit_exact RepinFinish.flattenMarked
  RepinFinish.flattenMarkedTime RepinFinish.flattenMarked_exact
  NativePrepare.takeSecondTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords

universe u

set_option backward.isDefEq.respectTransparency false

private abbrev Triple := Word × Word × Word
private def triple (p : Triple) : Word := separatePair (p.1, separatePair p.2)

private theorem appendTime {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => f x ++ g x) :=
  polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hf hg)
    RetainedPair.concatTime

private theorem scanLastTime : polyTime TableScan.encodeState id
    (fun o : TableScan.ScanState => (o.map (fun p => p.2.2)).getD []) := by
  have h : polyTime triple id (fun p : Triple => p.2.2) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime
  apply RetainedPair.reencode id ?_ (fun _ => rfl) (RetainedPair.runOptional h)
  intro p
  cases p with
  | none => rfl
  | some p => rcases p with ⟨a,b,c⟩; rfl

private theorem scanMiddleTime : polyTime TableScan.encodeState id
    (fun o : TableScan.ScanState => (o.map (fun p => p.2.1)).getD []) := by
  have h : polyTime triple id (fun p : Triple => p.2.1) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) (ScopeMask.pairFirst id id)
  apply RetainedPair.reencode id ?_ (fun _ => rfl) (RetainedPair.runOptional h)
  intro p
  cases p with
  | none => rfl
  | some p => rcases p with ⟨a,b,c⟩; rfl

/-- The original, unpinned projected frame in a saved class pin. -/
def projectedFrame (d : Nat) (input : Word) : Word :=
  let suffix := ((RepinHeader.read d input).map (fun p => p.2.2)).getD []
  ((TablePrefix.splitScope suffix).map Prod.snd).getD []

theorem projectedFrameTime (d : Nat) : polyTime id id (projectedFrame d) :=
  polyTime_comp (polyTime_comp (RepinHeader.readTime d) scanLastTime)
    (polyTime_comp TablePrefix.splitScopeTime NativePrepare.takeSecondTime)

theorem projectedFrame_exact {d : Nat} (saved : PreparedRecord d) (value : Nat) :
    projectedFrame d (pairWords (writePrepared saved) (unary value)) =
      writeRecord saved.projection := by
  simp [projectedFrame, RepinHeader.read_exact, RepinIngress.retainedSplit_exact]

/-- Input to the general cap routine, with caps taken from the saved
labels and the uncapped projected occurrences in their original order. -/
def capArgument (d : Nat) (input : Word) : Word :=
  RepinFinish.flattenMarked (((RepinIngress.stage d input).map (fun p => p.2.1)).getD []) ++
    projectedFrame d input

theorem capArgumentTime (d : Nat) : polyTime id id (capArgument d) := by
  have hm := polyTime_comp (RepinIngress.stageTime d) scanMiddleTime
  have hf := polyTime_comp hm RepinFinish.flattenMarkedTime
  exact appendTime hf (projectedFrameTime d)

theorem capArgument_exact {d : Nat} (saved : PreparedRecord d) (value : Nat)
    (hv : value < d) (hlen : saved.retained.length = saved.projection.domains.length)
    (hfits : ∀ domain ∈ saved.projection.domains, domain.length ≤ d ∧ ∀ a ∈ domain, a < d) :
    capArgument d (pairWords (writePrepared saved) (unary value)) =
      writeList (writeList unary) (SavedRepin.savedCaps saved value) ++
        writeRecord saved.projection := by
  rw [capArgument, RepinIngress.stage_exact saved value hv hlen hfits, projectedFrame_exact]
  exact congrArg (· ++ writeRecord saved.projection) (RepinFinish.flattenMarked_exact _ _)

section Exact

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A))

private theorem maskTokens_eq {S : Frame.{u,0} w} {x : S.Variable} (C : Finset (S.D x)) :
    ConsistencyTableWordsSpec.maskTokens number S C = RepinKernel.encodedCap number C := by
  unfold ConsistencyTableWordsSpec.maskTokens RepinKernel.encodedCap
  have perm : List.Perm ((S.values x).filter (· ∈ C)) C.sort := by
    apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).mpr
    intro a
    simp
  exact congrArg (List.map (fun a : S.D x => (number a.val).val))
    (perm.eq_of_pairwise' ((Finset.pairwise_sort _ _).filter _) (Finset.pairwise_sort _ _))

theorem capArgument_repin (S : Frame.{u,0} w) (r : FailedPin S.D (Fintype.card A))
    (a : S.D r.tested.val) :
    let q := r.repin a
    let C := S.retained (fun x : q.retained => x.val) q.tables
    capArgument (Fintype.card A)
      (pairWords (writePrepared (preparedRecord number S r)) (unary (number a.val).val)) =
        ConsistencyTableWordsSpec.capInput number C q.caps := by
  dsimp only
  let q := r.repin a
  let C := S.retained (fun x : q.retained => x.val) q.tables
  have hc := SavedRepin.savedCaps_exact number S r a
  unfold RepinKernel.token at hc
  rw [capArgument_exact _ _ (number a.val).isLt
    (SavedRepin.preparedRetained_length number S r) (SavedRepin.preparedDomains_fit number S r), hc]
  change writeList (writeList unary) (RepinKernel.encodedCaps number q) ++
    frameWord number C = ConsistencyTableWordsSpec.capInput number C q.caps
  congr 1
  change _ = FrameEncodingSpec.writeList (writeList unary)
    (C.vars.map fun x => ConsistencyTableWordsSpec.maskTokens number C (q.caps x))
  unfold RepinKernel.encodedCaps RepinKernel.retainedVars
  apply congrArg (writeList (writeList unary))
  apply List.map_congr_left
  intro x _
  exact (maskTokens_eq number (q.caps x)).symm

theorem projectionArity (S : Frame.{u,0} w) {k : Nat} (hS : arityBounded k S)
    (p : Pin S.D (Fintype.card A)) (r : FailedPin S.D (Fintype.card A))
    (prep : preparePin S.vars S.tables p = some r) :
    arityBounded k (S.retained (fun x : reached r.labels => x.val) r.tables) := by
  dsimp [preparePin] at prep
  split at prep
  · cases prep
    intro T hT
    change T ∈ S.tables.map (projectTable _) at hT
    obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
    exact (Finset.card_subtype _ _).le.trans ((Finset.card_filter_le _ _).trans (hS T' hT'))
  · cases prep

open private ConsistencyTableWords.CapAssembly.run ConsistencyTableWords.CapAssembly.runTime
  ConsistencyTableWords.CapAssembly.run_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ConsistencyTableWords

/-- Report the exact designated-operation closure data for a repin cache miss. -/
noncomputable def repinCapWord (w : (Fin m → A) → A) (k : Nat) (input : Word) : Word :=
  ConsistencyTableWords.CapAssembly.run number w k (capArgument (Fintype.card A) input)

theorem repinCapWordTime (w : (Fin m → A) → A) (k : Nat) :
    polyTime id id (repinCapWord number w k) :=
  polyTime_comp (capArgumentTime (Fintype.card A)) (ConsistencyTableWords.CapAssembly.runTime number w k)

theorem repinCapWord_exact (S : Frame.{u,0} w) {k : Nat} (hS : arityBounded k S)
    (p : Pin S.D (Fintype.card A)) (r : FailedPin S.D (Fintype.card A))
    (prep : preparePin S.vars S.tables p = some r) (a : S.D r.tested.val) :
    let q := r.repin a
    let C := S.retained (fun x : q.retained => x.val) q.tables
    repinCapWord number w k
        (pairWords (writePrepared (preparedRecord number S r)) (unary (number a.val).val)) =
      ConsistencyTableWordsSpec.capResult number C q.caps := by
  dsimp only
  rw [repinCapWord, capArgument_repin]
  exact ConsistencyTableWords.CapAssembly.run_exact number w k _ _ (projectionArity S hS p r prep)

end Exact

section Metadata

open TimeModelSpec (readUnary readList)
open FrameEncodingSpec (readCounted)
open private NativePrepare.firstUnary NativePrepare.firstUnaryTime NativePrepare.firstUnary_exact
  NativePrepare.afterUnary NativePrepare.afterUnaryTime NativePrepare.afterUnary_exact
  NativePrepare.seedParts NativePrepare.seedPartsTime NativePrepare.seedParts_exact
  NativePrepare.seedSource_exact NativePrepare.seedField NativePrepare.seedFieldTime
  NativePrepare.seedField_exact NativePrepare.testedField NativePrepare.testedFieldTime
  NativePrepare.testedField_exact readLabel_exact readPin_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Extract the carrier token of the first visit of a prepared pin. -/
def valueField (d : Nat) (pin : Word) : Word :=
  NativePrepare.afterUnary (((NativePrepare.seedParts d pin).map Prod.snd).getD [])

theorem valueFieldTime (d : Nat) : polyTime id id (valueField d) :=
  polyTime_comp (polyTime_comp (NativePrepare.seedPartsTime d) NativePrepare.takeSecondTime) NativePrepare.afterUnaryTime

@[simp] theorem valueField_exact {d : Nat} (p : PinIndex d) :
    valueField d (writePin p) = unary p.value := by
  simp [valueField, NativePrepare.seedParts_exact]

/-- The selected domain with its ordinary counted unary encoding. -/
noncomputable def testedDomain (d : Nat) (p : Word × Word) : Word :=
  QueryDispatch.strip (ConsistencyTableWords.DomainOrdinal.evaluate (NativePrepare.testedField d p.2 ++ p.1))

theorem testedDomainTime (d : Nat) : polyTime separatePair id (testedDomain d) := by
  have harg := appendTime (polyTime_comp RetainedPair.secondTime (NativePrepare.testedFieldTime d))
    (ScopeMask.pairFirst id id)
  have hdom : polyTime id id ConsistencyTableWords.DomainOrdinal.evaluate :=
    ⟨ConsistencyTableWords.DomainOrdinal.routine.code,
      ⟨ConsistencyTableWords.DomainOrdinal.routine.finiteAlphabet⟩⟩
  have htail : polyTime id id QueryDispatch.strip := QueryDispatch.stripTime
  exact polyTime_comp (polyTime_comp harg hdom) htail

theorem testedDomain_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (p : Pin S.D (Fintype.card A)) :
    testedDomain (Fintype.card A) (frameWord number S, writePin (pinIndex number p)) =
      writeList unary ((S.values p.2.1).map (fun a => (number a.val).val)) := by
  simp [testedDomain, NativePrepare.testedField_exact, pinIndex, ConsistencyTableWords.DomainOrdinal.evaluate_frame,
    QueryDispatch.strip, RetainedPair.nextArgument]

private def labelsAt (d : Nat) (label domain : Word) : Word :=
  let result : Option Word := do
    let (some slots, []) ← readLabel d label | none
    let (values, []) ← readCounted readUnary domain | none
    let atoms ← values.mapM (fun a => if h : a < d then some (slots ⟨a,h⟩).val else none)
    pure (writeList unary atoms)
  result.getD []

private def labelInputBound (d : Nat) : Nat := 2 * (d * (d + 1) + 1) + 1 + (d + 1) * (d + 1)

private def labelValues (d : Nat) (p : Word × Word) : Word :=
  if (separatePair p).length ≤ labelInputBound d then labelsAt d p.1 p.2 else []

private theorem labelValuesTime (d : Nat) : polyTime separatePair id (labelValues d) := by
  let f := fun input => (FrameWordScansSpec.readSeparatePair input).map
    (fun p => labelsAt d p.1 p.2) |>.getD []
  let g := fun input => if input.length ≤ labelInputBound d then f input else []
  have hg : polyTime id id g :=
    ControlSummary.boundedLookup (labelInputBound d) g [] (fun input h => ite_eq_right (Nat.not_le_of_lt h))
      (fun input => by by_cases h : input.length ≤ labelInputBound d <;> simp [g, h])
  apply RetainedPair.reencode separatePair (fun _ => rfl) ?_ hg
  intro p
  rcases p with ⟨label, domain⟩
  simp [g, f, labelValues, (FrameWordScans.separatePairCodec _ _ _).mpr rfl]

private theorem valueList_length {d : Nat} {values : List Nat} (hlen : values.length ≤ d)
    (hval : ∀ a ∈ values, a < d) : (writeList unary values).length ≤ (d + 1) * (d + 1) := by
  have hflat : (values.flatMap unary).length ≤ values.length * d := by
    induction values with
    | nil => simp
    | cons a tail ih =>
      have ha := hval a (by simp)
      have ht : tail.length ≤ d := by simp at hlen; omega
      have hv : ∀ n ∈ tail, n < d := fun n hn => hval n (by simp [hn])
      have ih := ih ht hv
      simp [unary, Nat.add_mul] at *
      omega
  simp only [writeList, unary, List.length_append, List.length_cons, List.length_replicate,
    List.length_nil, Nat.zero_add] at *
  have h := Nat.mul_le_mul_right d hlen
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem values_mapM_exact {d : Nat} (slots : LabelSlots d)
    (values : List (Fin d)) :
    ((values.map Fin.val).mapM (fun a => if h : a < d then some (slots ⟨a,h⟩).val else none) :
      Option (List Nat)) = some (values.map fun a => (slots a).val) := by
  induction values with
  | nil => rfl
  | cons a values ih =>
    simp [List.mapM_cons, a.isLt, ih]

private theorem labelValues_exact {d : Nat} (slots : LabelSlots d) (values : List (Fin d))
    (hlen : values.length ≤ d) :
    labelValues d (writeLabel (some slots), writeList unary (values.map Fin.val)) =
      writeList unary (values.map fun a => (slots a).val) := by
  have hd : (writeList unary (values.map Fin.val)).length ≤ (d + 1) * (d + 1) :=
    valueList_length (by simpa using hlen) (by simp)
  have hl := ClassPinPreparationWords.SavedLabelScan.fieldLength (some slots)
  have hSize : (separatePair (writeLabel (some slots), writeList unary (values.map Fin.val))).length ≤
      labelInputBound d := by
    rw [TopicsUA.CSP.separatePair_length]
    simp only [labelInputBound, ClassPinPreparationWords.SavedLabelScan.fieldWidth] at *
    omega
  have hRead : readLabel d (writeLabel (some slots)) = some (some slots, []) :=
    readLabel_exact.mpr (by simp)
  have hTokens : readCounted readUnary (writeList unary (values.map Fin.val)) =
      some (values.map Fin.val, []) := by
    simpa using readCounted_writeList (fun {_ _ _} => readUnary_exact) (values.map Fin.val) []
  simp only [labelValues, hSize, ite_true, labelsAt, hRead, hTokens, Option.bind_eq_bind,
    Option.bind_some, values_mapM_exact]
  rfl

private def rootWord (p : Triple) : Word := p.1
private def pinWord (p : Triple) : Word := p.2.2
private noncomputable def startWord (p : Triple) : Word :=
  QueryDispatch.strip (ConsistencyTableWords.DomainOrdinal.evaluate (NativePrepare.firstUnary p.2.2 ++ p.2.1))

private theorem pinWordTime : polyTime triple id pinWord :=
  polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime

private theorem startWordTime : polyTime triple id startWord := by
  have harg := appendTime (polyTime_comp pinWordTime NativePrepare.firstUnaryTime)
    (polyTime_comp (ScopeMask.pairSecond id separatePair) (ScopeMask.pairFirst id id))
  have hdom : polyTime id id ConsistencyTableWords.DomainOrdinal.evaluate :=
    ⟨ConsistencyTableWords.DomainOrdinal.routine.code,
      ⟨ConsistencyTableWords.DomainOrdinal.routine.finiteAlphabet⟩⟩
  exact polyTime_comp (polyTime_comp harg hdom) QueryDispatch.stripTime

/-- The observation word emitted after a prepared initial class pin is
answered. Dense labels are reported only at source-domain values, in
their original carrier order. The three inputs are the root ordinal,
component frame, and pin word. -/
noncomputable def replyEventWord (d : Nat) (reply : Bool) (p : Triple) : Word :=
  [true, true, false, reply] ++ rootWord p ++ NativePrepare.firstUnary (pinWord p) ++
    labelValues d (NativePrepare.seedField d (pinWord p), startWord p) ++
    NativePrepare.testedField d (pinWord p) ++ valueField d (pinWord p)

theorem replyEventWordTime (d : Nat) (reply : Bool) :
    polyTime triple id (replyEventWord d reply) := by
  have hconst : polyTime triple id (fun _ : Triple => [true, true, false, reply]) :=
    RetainedPair.reencode triple (fun _ => rfl) (fun _ => rfl)
      (ControlSummary.boundedLookup 0 (fun _ => [true, true, false, reply])
        [true, true, false, reply] (fun _ _ => rfl) (fun _ => Or.inl (by simp)))
  have hroot : polyTime triple id rootWord := ScopeMask.pairFirst id separatePair
  have hlabel := polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      (polyTime_comp pinWordTime (NativePrepare.seedFieldTime d)) startWordTime)
    (labelValuesTime d)
  have h := appendTime
    (appendTime (appendTime (appendTime (appendTime hconst hroot)
      (polyTime_comp pinWordTime NativePrepare.firstUnaryTime)) hlabel)
      (polyTime_comp pinWordTime (NativePrepare.testedFieldTime d)))
    (polyTime_comp pinWordTime (valueFieldTime d))
  exact h

section Observations

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem replyEventWord_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (root : Nat) (p : Pin S.D (Fintype.card A)) (reply : Bool) :
    ConsistencyStageSpec.eventObservations number (ConsistencyStageSpec.classPinReplyEvent S root p reply) =
      [⟨replyEventWord (Fintype.card A) reply
          (unary root, frameWord number S, writePin (pinIndex number p)), 0⟩] := by
  let values := (S.values p.1.1).map (fun a => number a.val)
  have hlen : values.length ≤ Fintype.card A := by
    simp only [values, List.length_map, Frame.values, Finset.length_sort, Finset.card_univ]
    exact Fintype.card_le_of_injective _ Subtype.val_injective
  have heq : values.map (fun a => (labelSlots number p.1.2 a).val) =
      (S.values p.1.1).map (fun a => (p.1.2 a).val) := by
    dsimp only [values]
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    simp [ClassPinPreparationWordsSpec.labelSlots, a.property]
  have hd : startWord (unary root, frameWord number S, writePin (pinIndex number p)) =
      writeList unary (values.map Fin.val) := by
    simp [startWord, NativePrepare.seedSource_exact, pinIndex, values, List.map_map, Function.comp_def,
      ConsistencyTableWords.DomainOrdinal.evaluate_frame,
    QueryDispatch.strip, RetainedPair.nextArgument]
  simp only [replyEventWord, rootWord, pinWord, NativePrepare.seedSource_exact,
    NativePrepare.seedField_exact, NativePrepare.testedField_exact, valueField_exact,
    hd, labelValues_exact _ _ hlen, ConsistencyStageSpec.classPinReplyEvent,
    ConsistencyStageSpec.eventObservations]
  simp only [pinIndex, heq]

end Observations

private def slotsPrefix (d : Nat) (input : Word) : Option (Word × Word) :=
  (SavedLabelScan.readField d (true :: input)).map fun p => (QueryDispatch.strip p.1, p.2)

private theorem slotsPrefixTime (d : Nat) : polyTime id optionalPair (slotsPrefix d) := by
  have hparts := polyTime_comp (truePrefixTime) (SavedLabelScan.readFieldTime d)
  have hmap : polyTime separatePair separatePair (fun p : Word × Word => (QueryDispatch.strip p.1, p.2)) :=
    RetainedPair.mapLeft QueryDispatch.stripTime
  have hopt : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (QueryDispatch.strip p.1, p.2))) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime hmap)
  exact polyTime_comp hparts hopt

private theorem slotsPrefix_exact {d : Nat} (slots : LabelSlots d) (tail : Word) :
    slotsPrefix d (writeSlots slots ++ tail) = some (writeSlots slots, tail) := by
  change (SavedLabelScan.readField d (writeLabel (some slots) ++ tail)).map
    (fun p => (QueryDispatch.strip p.1, p.2)) = _
  rw [SavedLabelScan.readField_writeLabel]
  rfl

private def appendField (reader : Word → Option (Word × Word)) (p : Word × Word) :
    Option (Word × Word) :=
  (reader p.2).map fun (fieldWord, tail) => (p.1 ++ fieldWord, tail)

private theorem appendFieldTime {reader : Word → Option (Word × Word)}
    (ht : polyTime id optionalPair reader) : polyTime separatePair optionalPair (appendField reader) := by
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := optionalPair)
    (ScopeMask.pairFirst id id) (polyTime_comp RetainedPair.secondTime ht)
  have hp : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, reader p.2)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h
  exact polyTime_comp hp RetainedPair.spliceTime

/-- Extract one pin from a counted pin-list suffix, retaining its exact
field word and the unread tail. -/
def splitPin (d : Nat) (input : Word) : Option (Word × Word) := do
  let p ← UnaryField.split input
  let p ← appendField (slotsPrefix d) p
  let p ← appendField UnaryField.split p
  appendField UnaryField.split p

theorem splitPinTime (d : Nat) : polyTime id optionalPair (splitPin d) := by
  have hu := appendFieldTime UnaryField.splitTime
  have hs := appendFieldTime (slotsPrefixTime d)
  have eo : ConsistencyTableWords.CapAssembly.optionEncoding separatePair = optionalPair :=
    funext ConsistencyTableWords.CapAssembly.optionEncoding_pair
  rw [← eo] at hu hs ⊢
  have hf := UnaryField.splitTime
  rw [← eo] at hf
  let hb := @ConsistencyTableWords.CapAssembly.optionBindTime
  apply RetainedPair.reencode id (fun _ => rfl) ?_
    (polyTime_comp hf (polyTime_comp (hb hs) (polyTime_comp (hb hu) (hb hu))))
  intro input
  simp only [Function.comp_def, splitPin, Option.bind_eq_bind, Option.bind_assoc, id_eq]

theorem splitPin_exact {d : Nat} (pin : PinIndex d) (tail : Word) :
    splitPin d (writePin pin ++ tail) = some (writePin pin, tail) := by
  simp [splitPin, appendField, writePin, List.append_assoc, UnaryField.split_exact,
    slotsPrefix_exact]

private theorem slotsPrefix_sound {d : Nat} {input fieldWord tail : Word}
    (h : slotsPrefix d input = some (fieldWord, tail)) : input = fieldWord ++ tail := by
  unfold slotsPrefix at h
  obtain ⟨⟨field, rest⟩, hs, heq⟩ := Option.map_eq_some_iff.mp h
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  obtain ⟨label, hField, hinput⟩ := SavedLabelScan.readField_exact hs
  cases label with
  | none => simp [hField, writeLabel] at hinput
  | some slots =>
    rw [hField] at hinput ⊢
    exact (List.cons.inj hinput).2

private theorem appendField_sound {reader : Word → Option (Word × Word)}
    (sound : ∀ {input field tail}, reader input = some (field, tail) → input = field ++ tail)
    {x y fieldWord tail : Word} (h : appendField reader (x,y) = some (fieldWord,tail)) :
    x ++ y = fieldWord ++ tail := by
  unfold appendField at h
  obtain ⟨⟨field, rest⟩, hr, heq⟩ := Option.map_eq_some_iff.mp h
  rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
  have hy := sound hr
  change y = field ++ rest at hy
  rw [hy, List.append_assoc]

theorem splitPin_sound {d : Nat} {input fieldWord tail : Word}
    (h : splitPin d input = some (fieldWord, tail)) : input = fieldWord ++ tail := by
  unfold splitPin at h
  obtain ⟨⟨source,r₀⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨seed,r₁⟩, hseed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tested,r₂⟩, ht,h⟩ := Option.bind_eq_some_iff.mp h
  exact (UnaryField.split_sound hs).trans
    ((appendField_sound slotsPrefix_sound hseed).trans
      ((appendField_sound UnaryField.split_sound ht).trans
        (appendField_sound UnaryField.split_sound h)))

/-- Encode the pending initial pin list as an opaque record stream whose
head can be split without rescanning the later pins. -/
def pinStream (d : Nat) (input : Word) : Word :=
  ((SavedLabelScan.scanPrefix (fun _ => splitPin d) (some ([],input))).map
    (fun q => q.2.1)).getD []

theorem pinStreamTime (d : Nat) : polyTime id id (pinStream d) := by
  have hconst : polyTime (id : Word → Word) id (fun _ => ([] : Word)) :=
    ControlSummary.boundedLookup 0 (fun _ => []) [] (fun _ _ => rfl) (fun _ => Or.inr rfl)
  have hpair : polyTime id separatePair (fun input : Word => (([] : Word), input)) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      hconst PinStreams.identityTime
  have htag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have hreader := polyTime_comp RetainedPair.secondTime (splitPinTime d)
  have hscan := SavedLabelScan.scanPrefixTime (fun _ => splitPin d) 1
    (fun store input field tail h => by
      rw [splitPin_sound h]
      simp only [List.length_append, Nat.one_mul]
      omega) hreader
  exact polyTime_comp (polyTime_comp (polyTime_comp hpair htag) hscan) scanMiddleTime

theorem pinStream_exact {d : Nat} (pins : List (PinIndex d)) :
    pinStream d (writeList writePin pins) = FrameWordScans.recordStream (pins.map writePin) := by
  have h (tail : Word) :
      readList (splitPin d) pins.length (pins.flatMap writePin ++ tail) =
        some (pins.map writePin, tail) := by
    induction pins with
    | nil => rfl
    | cons p ps ih =>
      simp [readList, List.append_assoc, splitPin_exact, ih]
  have hRead : readList (splitPin d) pins.length (pins.flatMap writePin) =
      some (pins.map writePin, []) := by
    simpa using h []
  simp [pinStream, SavedLabelScan.scanPrefix, writeList, readUnary_exact.mpr rfl, hRead]

/-- Both component projection and repin result use a success tag and
an actual self-delimiting pair payload. -/
def splitResult (input : Word) : Option (Word × Word) :=
  match input with
  | true :: tail => unpairWords tail
  | _ => none

theorem splitResultTime : polyTime id optionalPair splitResult := by
  have ht : polyTime id id (fun input => optionalPair (unpairWords input)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) TopicsUA.CSP.unpairWords_polyTime
  have h := polyTime_comp RetainedPair.duplicateTime
    (polyTime_comp (RetainedPair.mapRight true ht) RetainedPair.secondTime)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro input
  cases input with
  | nil => rfl
  | cons b t => cases b <;> rfl

theorem splitResult_component (r : List Nat × FrameEncodingSpec.FrameRecord) :
    splitResult (writeOptional writeComponent (some r)) =
      some (writePositionList r.1, writeRecord r.2) := by
  simp [splitResult, writeOptional, writeComponent, TopicsUA.CSP.unpairWords_pair]

theorem splitResult_repin (r : RepinResult) :
    splitResult (writeOptional writeRepin (some r)) =
      some (writeRecord r.key,
        writeOptional (fun b => [b]) r.singletonReply ++ writeOptional writeRecord r.raw) := by
  simp [splitResult, writeOptional, writeRepin, TopicsUA.CSP.unpairWords_pair]

/-- Translate a component's local variable position into the retained
original position. Both fields use the ordinary unary frame encoding. -/
def ambientOrdinal (p : Word × Word) : Word :=
  QueryDispatch.strip (IndexedDomains.lookup (p.1, RepinIngress.markOrdinals p.2))

theorem ambientOrdinalTime : polyTime separatePair id ambientOrdinal := by
  have h := polyTime_comp (RetainedPair.mapRight false RepinIngress.markOrdinalsTime) IndexedDomains.lookupTime
  unfold ambientOrdinal
  simpa [RetainedPair.nextArgument, Function.comp_def] using
    polyTime_comp h QueryDispatch.stripTime

theorem ambientOrdinal_exact (positions : List Nat) (i : Nat) {j : Nat}
    (h : positions[i]? = some j) :
    ambientOrdinal (unary i, writePositionList positions) = unary j := by
  simp [ambientOrdinal, writePositionList, RepinIngress.markOrdinals_exact, IndexedDomains.lookup_exact,
    List.getElem?_map, h, FrameWordScansSpec.reply, QueryDispatch.strip, RetainedPair.nextArgument]

section ComponentOrdinals

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The projection result records the original position exactly, even
when component projection renumbers the remaining variables. -/
theorem componentOrdinals_get (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (root : S.Variable) (x : (testComponent S root).Variable) :
    (componentRecord number S root).1[(testComponent S root).vars.idxOf x]? =
      some (S.vars.idxOf x.val) := by
  let U := Affine.LearningSpec.reachedScope S.tables root
  let vars : List U := (testComponent S root).vars
  have hu : vars.map Subtype.val = U.sort := ComponentKernel.pinSubtypeSort U
  have hx : (show U from x) ∈ vars := by simp [vars, Frame.vars]
  change (U.sort.map S.vars.idxOf)[vars.idxOf (show U from x)]? = _
  rw [← hu, List.getElem?_map, List.getElem?_map, List.getElem?_idxOf hx]
  rfl

omit [Fintype A] in
theorem preparePin_endpoint (S : Frame.{u,0} w) {d : Nat} (p : Pin S.D d)
    (r : FailedPin S.D d) (h : preparePin S.vars S.tables p = some r) : r.endpoint = p := by
  dsimp [preparePin] at h
  split at h
  · cases h
    cases p with
    | mk a p => cases p; rfl
  · cases h

end ComponentOrdinals

end Metadata
end TopicsUA.CSP.ConsistencyStage.ClassPinWords

namespace TopicsUA.CSP.ConsistencyStage

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word unary)
open OracleDriver (WordRoutine)

universe u

namespace CertifiedReplay

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

private theorem advance_iterate {X : Type*} {advance : Word → Word}
    (Rep : Word → Script w X → Word → Prop)
    (observe : ∀ {state event localEvent next pending},
      Rep state (.observe event localEvent next) pending → Rep (advance state) next pending)
    (ask : ∀ {state raw next reply pending},
      Rep state (.ask raw next) (reply :: pending) → Rep (advance state) (next reply) pending)
    {p r : Script w X} {state pending : Word} {n : Nat}
    (represented : Rep state p pending) (replayed : p.replay n pending = some r) :
    Rep (advance^[n] state) r [] := by
  induction n generalizing p state pending with
  | zero =>
    cases pending with
    | nil =>
      rw [Script.replay_initial] at replayed
      cases replayed
      exact represented
    | cons b pending => cases p <;> simp [Script.replay] at replayed
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases p with
    | done x => simp [Script.replay] at replayed
    | observe e localEvent next => exact ih (observe represented) replayed
    | ask raw next =>
      cases pending with
      | nil => simp [Script.replay] at replayed
      | cons b pending => exact ih (ask represented) replayed

variable [Fintype A] [LinearOrder A]

/-- The chronological computation after pair certification and the entry observation. -/
def script (data : FixedData w) (S : Frame.{u,0} w) : Script w (Outcome w) :=
  (scanComponents S (componentRoots S)).bind fun
    | some out => pure (restartOutcome out)
    | none =>
      (scanWeakened S S.vars).bind fun
        | some out => pure (restartOutcome out)
        | none =>
          match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
          | some ⟨x, caps⟩ =>
            (reportCapAt S x caps).bind fun _ => pure (restartOutcome (capAt S x caps))
          | none => pure (.affine S)

theorem stage_replay_succ (data : FixedData w) (S : Frame.{u,0} w)
    (base : S.baseCase = none) (pair : PairPropagation.Recipe.test S.tables = .certify)
    (fuel : Nat) (pending : Word) :
    (stageScript data S).replay (fuel + 1) pending = (script data S).replay fuel pending := by
  simp only [stageScript, report, Script.bind, base, pair, Script.replay, script]
  rfl

abbrev DecodedState := Option (Word × Nat × Word)

/-- The certified-branch evaluator replays a prefix on an encoded work state.
The simulation relation keeps the original replay arguments and the
unconsumed chronological replies. -/
structure Controller (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) where
  prepare : DecodedState → Word
  advance : Word → Word
  finish : Word → Transition
  rep : Word → Nat → Word → Word → Script w (Outcome w) → Word → Prop
  prepare_exact : ∀ {entry revReplies} {S : Frame.{u,0} w}
      (fuel : Nat),
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    S.baseCase = none → PairPropagation.Recipe.test S.tables = .certify →
    ∃ state, prepare (some (entry, fuel + 1, revReplies)) = unary fuel ++ state ∧
      rep entry (fuel + 1) revReplies state (script data S) revReplies.reverse
  advance_local : ∀ {entry cursor revReplies state event localEvent next pending},
    rep entry cursor revReplies state (.observe event localEvent next) pending →
    rep entry cursor revReplies (advance state) next pending
  advance_query : ∀ {entry cursor revReplies state raw next reply pending},
    rep entry cursor revReplies state (.ask raw next) (reply :: pending) →
    rep entry cursor revReplies (advance state) (next reply) pending
  finish_exact : ∀ {entry cursor revReplies state residual},
    rep entry cursor revReplies state residual [] →
    finish state = render number entry cursor revReplies residual

namespace Controller

open ConsistencyTableWords.WordIteration (evaluate)

variable {data : FixedData w} {number : A ≃ Fin (Fintype.card A)} (machine : Controller data number)

def step (input : Word) : Transition :=
  machine.finish (evaluate machine.advance (machine.prepare (readState input)))

theorem step_exact {entry input cursor replies} {S : Frame.{u,0} w}
    {residual : Script w (Outcome w)}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S)
    (decode : readState input = some (entry, cursor, replies.reverse))
    (replayed : (stageScript data S).replay cursor replies = some residual)
    (positive : 0 < cursor) (base : S.baseCase = none)
    (pair : PairPropagation.Recipe.test S.tables = .certify) :
    machine.step input = wordStep data number input := by
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  obtain ⟨state, prepared, rep⟩ := machine.prepare_exact (revReplies := replies.reverse)
    fuel parsed base pair
  have stageBody := (stage_replay_succ data S base pair fuel replies).symm.trans replayed
  rw [List.reverse_reverse] at rep
  have final := advance_iterate (machine.rep entry (fuel + 1) replies.reverse)
    machine.advance_local machine.advance_query rep stageBody
  rw [step, decode, prepared, ConsistencyTableWords.WordIteration.evaluate_unary,
    machine.finish_exact final, wordStep_replay data number decode parsed replayed]

/-- The per-transition cost covers the whole unary replay loop, including
every bank transfer and every recomputed prefix step. -/
noncomputable def routine
    (init : WordRoutine parsedStateWord id machine.prepare)
    (advance : WordRoutine id id machine.advance)
    (out : WordRoutine id transitionWord machine.finish)
    (size : Polynomial Nat)
    (bounded : ∀ n state i, i ≤ n →
      (machine.advance^[i] state).length ≤ size.eval (n + state.length + 1)) :
    WordRoutine id transitionWord machine.step := by
  let loop := ConsistencyTableWords.WordIteration.routine advance size bounded
  let tail := RoutineComposition.compose (f := evaluate machine.advance) (g := machine.finish) loop out
  let replay := RoutineComposition.compose (f := machine.prepare) init tail
  exact RoutineComposition.compose (f := readState) StateParser.routine replay

end Controller
end CertifiedReplay
end TopicsUA.CSP.ConsistencyStage

namespace TopicsUA.CSP.ConsistencyStage

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word)
open OracleDriver (WordRoutine)

universe u

/-- Install pair propagation, entry and base-case dispatch, and the replay
loop once the encoded certified-branch controller has been realized. -/
theorem consistencyTime_of_certifiedController
    (install : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      {w : (Fin m → A) → A} (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
      ∃ (controller : CertifiedReplay.Controller data number) (size : Polynomial Nat),
        Nonempty (WordRoutine parsedStateWord id controller.prepare) ∧
        Nonempty (WordRoutine id id controller.advance) ∧
        Nonempty (WordRoutine id transitionWord controller.finish) ∧
        (∀ n state i, i ≤ n →
          (controller.advance^[i] state).length ≤ size.eval (n + state.length + 1))) :
    ConsistencyStageSpec.ConsistencyTime.{u} := by
  apply consistencyTime_of_nativeEvaluator
  intro A finite order m w data number
  obtain ⟨controller, size, ⟨prepared⟩, ⟨advance⟩, ⟨finish⟩, bounded⟩ := install data number
  exact PairStage.install data number FrameEncoding.parseExact controller.step_exact
    (controller.routine prepared advance finish size bounded)

end TopicsUA.CSP.ConsistencyStage

namespace TopicsUA.CSP.ConsistencyStage.ReplyHistory

open TimeModelSpec (Word)
open Turing Turing.TM2.Stmt
open OracleDriver (WordRoutine ExactRun)

def pollArgument (input : Bool × Word) : Word := input.1 :: input.2
def pollResult (result : Bool × Word) : Word := result.1 :: result.2

/-- A local event leaves the pending stream unchanged. A raw query consumes
exactly its first stored reply. -/
def poll (input : Bool × Word) : Bool × Word :=
  if input.1 then (input.2.headD false, input.2.tail) else (false, input.2)

private def pollProgram (_ : Unit) : TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) :=
  pop () (fun _ b => b) <|
    branch (fun b => b.getD false)
      (pop () (fun _ b => b) (push () (fun b => b.getD false) (load (fun _ => none) halt)))
      (push () (fun _ => false) (load (fun _ => none) halt))

private abbrev pollMachine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := pollProgram

private theorem pollStep (p : Bool × Word) :
    pollMachine.step (initList pollMachine (pollArgument p)) =
      some (haltList pollMachine (pollResult (poll p))) := by
  rcases p with ⟨b, hist⟩
  cases b <;> cases hist <;> rfl

noncomputable def pollRoutine : WordRoutine pollArgument pollResult poll where
  code := {
    tm := pollMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun p => {
      steps := 1
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact ExactRun.one (pollStep p)
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

@[simp] theorem poll_local (history : Word) : poll (false, history) = (false, history) := rfl

@[simp] theorem poll_query (reply : Bool) (history : Word) :
    poll (true, reply :: history) = (reply, history) := rfl

end TopicsUA.CSP.ConsistencyStage.ReplyHistory

namespace TopicsUA.CSP.ConsistencyStage.ReplayWork

open TimeModelSpec (Word polyTime separatePair pairWords optionalPair decisionBit unpairWords)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode mapRightEncoded concatTime runOptional)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open ConsistencyTableWords.CapAssembly (pairFanoutTime optionEncoding
  optionBindTime keepOptionalRightTime)

/-- The cursor and original frame stay in the outer field. The two inner
fields carry pending chronological replies and the changing work state. -/
abbrev Work := Word × Word × Word

def workWord (s : Work) : Word := pairWords s.1 (pairWords s.2.1 s.2.2)

def workFields (s : Work) : Word := separatePair (s.1, separatePair s.2)

def readWork (input : Word) : Option Work := do
  let (saved, tail) ← unpairWords input
  let (history, work) ← unpairWords tail
  pure (saved, history, work)

@[simp] theorem readWork_written (state : Work) : readWork (workWord state) = some state := by
  obtain ⟨saved, history, work⟩ := state
  simp [readWork, workWord, unpairWords_pair]

theorem readWorkTime : polyTime id (optionEncoding workFields) readWork := by
  have parser : polyTime id (optionEncoding separatePair) unpairWords :=
    reencode (id : Word → Word) (fun _ => rfl)
      (fun input => ConsistencyTableWords.CapAssembly.optionEncoding_pair (unpairWords input))
      TopicsUA.CSP.unpairWords_polyTime
  have inner := keepOptionalRightTime parser
  have map : polyTime optionalPair (optionEncoding workFields)
      (fun p : Option (Word × Word) =>
        p.bind fun (saved, tail) => (unpairWords tail).map fun fields => (saved, fields)) := by
    apply reencode (id : Option (Word × Word) → _) (fun p => by cases p <;> rfl) ?_
      (optionBindTime inner)
    intro p
    rfl
  apply reencode (id : Word → Word) (fun _ => rfl) ?_
    (polyTime_comp TopicsUA.CSP.unpairWords_polyTime map)
  intro input
  cases h : unpairWords input with
  | none => simp [readWork, h]
  | some fields =>
    obtain ⟨saved, tail⟩ := fields
    cases pieces : unpairWords tail <;> simp [readWork, h, pieces]

private theorem packTime : polyTime workFields id workWord := by
  have packed := mapRightEncoded false separatePair some (fun _ => rfl) TopicsUA.CSP.pairWords_polyTime
  exact polyTime_comp packed TopicsUA.CSP.pairWords_polyTime

/-- The phase evaluator receives the reply to its current query. For a local
observation its input bit is false and the reply history is preserved. -/
def advance (asks : Word → Bool) (move : Bool × Word → Word) (state : Work) : Work :=
  let (reply, pending) := ReplyHistory.poll (asks state.2.2, state.2.1)
  (state.1, pending, move (reply, state.2.2))

theorem advance_local {asks : Word → Bool} (move : Bool × Word → Word)
    (saved pending work : Word) (h : asks work = false) :
    advance asks move (saved, pending, work) = (saved, pending, move (false, work)) := by
  simp [advance, h]

theorem advance_ask {asks : Word → Bool} (move : Bool × Word → Word)
    (saved pending work : Word) (b : Bool) (h : asks work = true) :
    advance asks move (saved, b :: pending, work) = (saved, pending, move (b, work)) := by
  simp [advance, h]

private theorem consEncodingTime :
    polyTime (fun p : Bool × Word => separatePair ([p.1], p.2))
      (fun p : Bool × Word => p.1 :: p.2) (id : Bool × Word → Bool × Word) :=
  reencode (fun p : Bool × Word => ([p.1], p.2)) (fun _ => rfl) (fun _ => rfl) concatTime

private theorem pollTime {asks : Word → Bool} (hasks : polyTime id decisionBit asks) :
    polyTime separatePair ReplyHistory.pollResult
      (fun p : Word × Word => ReplyHistory.poll (asks p.2, p.1)) := by
  have ask := polyTime_comp (pairSecond (id : Word → Word) id) hasks
  have left := pairFirst (id : Word → Word) (id : Word → Word)
  have input := polyTime_comp (pairFanoutTime ask left) consEncodingTime
  let r := ReplyHistory.pollRoutine
  exact polyTime_comp input (show polyTime _ _ _ from ⟨r.code, ⟨r.finiteAlphabet⟩⟩)

private theorem replyBitTime : polyTime ReplyHistory.pollResult decisionBit Prod.fst := by
  exact reencode ReplyHistory.pollResult (fun _ => rfl) (fun _ => rfl)
    ClassPinPreparationWords.ReportBits.headTime

private theorem pendingTime : polyTime ReplyHistory.pollResult id Prod.snd := by
  have step := FrameEncoding.BoundedPrefix.time 1 0
    (fun bits => if bits.length = 1 then some ([] : Word) else none) (by
      intro bits result _ h
      split at h
      · cases h
        simp
      · cases h)
  have tail := polyTime_comp step FrameEncoding.QueryDispatch.stripTime
  apply reencode ReplyHistory.pollResult (fun _ => rfl) ?_ tail
  rintro ⟨b, p⟩
  cases b <;> rfl

private theorem advancePairTime {asks : Word → Bool} {move : Bool × Word → Word}
    (hasks : polyTime id decisionBit asks)
    (hmove : polyTime (fun p : Bool × Word => separatePair ([p.1], p.2)) id move) :
    polyTime separatePair separatePair
      (fun p : Word × Word =>
        let (reply, pending) := ReplyHistory.poll (asks p.2, p.1)
        (pending, move (reply, p.2))) := by
  have answer := polyTime_comp (pollTime hasks) replyBitTime
  have pending := polyTime_comp (pollTime hasks) pendingTime
  have context := pairSecond (id : Word → Word) (id : Word → Word)
  have next := polyTime_comp (pairFanoutTime answer context) hmove
  exact pairFanoutTime pending next

private theorem advanceTime {asks : Word → Bool} {move : Bool × Word → Word}
    (hasks : polyTime id decisionBit asks)
    (hmove : polyTime (fun p : Bool × Word => separatePair ([p.1], p.2)) id move) :
    polyTime workFields workFields (advance asks move) := by
  have h := mapRightEncoded false separatePair some (fun _ => rfl) (advancePairTime hasks hmove)
  apply reencode (id : Work → Work) (fun _ => rfl) ?_ h
  intro state
  cases he : ReplyHistory.poll (asks state.2.2, state.2.1)
  simp [advance, workFields, he]

def advanceWord (asks : Word → Bool) (move : Bool × Word → Word) (input : Word) : Word :=
  ((readWork input).map fun state => workWord (advance asks move state)).getD []

theorem advanceWordTime {asks : Word → Bool} {move : Bool × Word → Word}
    (hasks : polyTime id decisionBit asks)
    (hmove : polyTime (fun p : Bool × Word => separatePair ([p.1], p.2)) id move) :
    polyTime id id (advanceWord asks move) :=
  polyTime_comp readWorkTime (runOptional (polyTime_comp (advanceTime hasks hmove) packTime))

@[simp] theorem advanceWord_written (asks : Word → Bool) (move : Bool × Word → Word) (s : Work) :
    advanceWord asks move (workWord s) = workWord (advance asks move s) := by
  simp [advanceWord]

end TopicsUA.CSP.ConsistencyStage.ReplayWork

namespace TopicsUA.CSP.ConsistencyStage.ReplayWork

open ConsistencyStageSpec
open TimeModelSpec (Word unary polyTime separatePair)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode concatTime runOptional)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open ConsistencyTableWords.CapAssembly (pairFanoutTime optionEncoding)
open PairPropagationWords.PlanTiming (idTime)

private def replayInputs (p : ContinuationWire.Cursor) : Word × Word :=
  (FrameEncoding.QueryDispatch.strip (unary p.2.1), p.2.2.reverse)

private theorem replayInputsTime :
    polyTime ContinuationWire.cursorArgument separatePair replayInputs := by
  let payload := fun p : ContinuationWire.Cursor => unary p.2.1 ++ p.2.2
  let reverse := ReplyHistory.reverseRoutine
  have reverseTime : polyTime (id : Word → Word) id List.reverse :=
    ⟨reverse.code, ⟨reverse.finiteAlphabet⟩⟩
  have split : polyTime ContinuationWire.cursorArgument
      (fun result => optionEncoding separatePair (some result)) replayInputs := by
    have right : polyTime ContinuationWire.cursorArgument id payload :=
      reencode (fun p : ContinuationWire.Cursor => (p.1, payload p))
        (fun _ => rfl) (fun _ => rfl) (pairSecond (id : Word → Word) (id : Word → Word))
    apply reencode (id : ContinuationWire.Cursor → _) (fun _ => rfl) ?_
      (polyTime_comp right (ReplyHistory.splitTime reverseTime))
    intro p
    change optionEncoding separatePair (some (replayInputs p)) =
      TimeModelSpec.optionalPair (ReplyHistory.split (unary p.2.1 ++ p.2.2))
    rw [ReplyHistory.split, ConsistencyTableWords.TableExtraction.unarySplit_exact]
    rfl
  have removeTag : polyTime (fun result => optionEncoding separatePair (some result))
      separatePair (id : Word × Word → Word × Word) :=
    reencode (fun q => optionEncoding separatePair (some q)) (fun _ => rfl) (fun _ => rfl)
      FrameEncoding.QueryDispatch.stripTime
  exact polyTime_comp split removeTag

private def prepareCursor (initial : Word → Word) (p : ContinuationWire.Cursor) : Word :=
  let (fuel, pending) := replayInputs p
  fuel ++ workWord (ContinuationWire.cursorArgument p, pending, initial p.1)

private theorem prepareCursorTime {initial : Word → Word} (time : polyTime id id initial) :
    polyTime ContinuationWire.cursorArgument id (prepareCursor initial) := by
  have initialTime : polyTime ContinuationWire.cursorArgument id (fun p => initial p.1) := by
    let payload := fun p : ContinuationWire.Cursor => (p.1, unary p.2.1 ++ p.2.2)
    exact reencode payload (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp (pairFirst (id : Word → Word) (id : Word → Word)) time)
  have keep : polyTime ContinuationWire.cursorArgument id ContinuationWire.cursorArgument :=
    reencode ContinuationWire.cursorArgument (fun _ => rfl) (fun _ => rfl) idTime
  have fuel := polyTime_comp replayInputsTime (pairFirst (id : Word → Word) (id : Word → Word))
  have pending := polyTime_comp replayInputsTime (pairSecond (id : Word → Word) (id : Word → Word))
  have banks := pairFanoutTime keep (pairFanoutTime pending initialTime)
  have prepared := polyTime_comp banks packTime
  exact polyTime_comp (pairFanoutTime fuel prepared) concatTime

/-- Begin at the first certified-branch event. Retain the input cursor for
rendering and place its oldest-first reply queue alongside the phase state. -/
def prepare (initial : Word → Word) (decoded : CertifiedReplay.DecodedState) : Word :=
  (decoded.map (prepareCursor initial)).getD []

theorem prepareTime {initial : Word → Word} (time : polyTime id id initial) :
    polyTime parsedStateWord id (prepare initial) := by
  apply reencode (id : CertifiedReplay.DecodedState → _) (fun p => by cases p <;> rfl) (fun _ => rfl)
    (runOptional (prepareCursorTime time))

@[simp] theorem prepare_exact (initial : Word → Word) (entry history : Word) (fuel : Nat) :
    prepare initial (some (entry, fuel + 1, history.reverse)) =
      unary fuel ++
        workWord (ContinuationWire.cursorArgument (entry, fuel + 1, history.reverse), history, initial entry) := by
  simp [prepare, prepareCursor, replayInputs, FrameEncoding.QueryDispatch.strip,
    FrameEncoding.RetainedPair.nextArgument, unary, List.replicate_succ]

end TopicsUA.CSP.ConsistencyStage.ReplayWork

namespace TopicsUA.CSP.ConsistencyStage.ReplayWork

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word polyTime separatePair decisionBit)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode runOptional)
open FrameEncoding.ScopeMask (pairSecond)
open PairPropagationWords.PlanTiming (appendTime constantTime keepIfTime idTime)
open OracleDriver (WordRoutine)

private def fallbackOutput (output : Word) : Word :=
  (if output.isEmpty then transitionWord (.finish [false, false]) else []) ++ output

private theorem fallbackOutputTime : polyTime id id fallbackOutput := by
  have emptyTime : polyTime (id : Word → Word) decisionBit List.isEmpty := by
    apply reencode (eb := (id : Word → Word)) (g := List.isEmpty) (ed := decisionBit) (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.RankSummary.finiteBitPolyTime 1 List.isEmpty false ?_)
    intro word h
    cases word <;> simp_all
  exact appendTime (keepIfTime (constantTime id _) emptyTime) idTime

/-- Render the next action using the untouched cursor and the current work
state. Reject a malformed work word locally. -/
def output (action : Word × Word → Transition) (input : Word) : Transition :=
  ((readWork input).map fun s => action (s.1, s.2.2)).getD (.finish [false, false])

@[simp] theorem output_written (action : Word × Word → Transition) (s : Work) :
    output action (workWord s) = action (s.1, s.2.2) := by
  simp [output]

theorem outputTime {action : Word × Word → Transition}
    (time : polyTime separatePair transitionWord action) :
    polyTime id transitionWord (output action) := by
  have fields : polyTime workFields separatePair (fun s : Work => (s.1, s.2.2)) := by
    have h := FrameEncoding.RetainedPair.mapRightEncoded false separatePair some
      (fun _ => rfl) (pairSecond (id : Word → Word) (id : Word → Word))
    exact reencode (id : Work → Work) (fun _ => rfl) (fun _ => rfl) h
  have body := polyTime_comp fields time
  have raw := polyTime_comp (polyTime_comp readWorkTime (runOptional body)) fallbackOutputTime
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ raw
  intro input
  cases h : readWork input with
  | none => simp [output, fallbackOutput, h]
  | some s =>
    cases actionResult : action (s.1, s.2.2) <;>
      simp [output, fallbackOutput, h, actionResult, transitionWord, OracleDriverSpec.transitionWord]

section Certified

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {data : FixedData w} {number : A ≃ Fin (Fintype.card A)}

/-- Lift the chronological phase functions to a controller that threads
pending replies and preserves the original frame and event cursor. -/
def controller
    (initial : Word → Word) (asks : Word → Bool) (move : Bool × Word → Word)
    (action : Word × Word → Transition) (represents : Word → Script w (Outcome w) → Prop)
    (init : ∀ {entry} {S : Frame.{u,0} w},
      FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
      S.baseCase = none → PairPropagation.Recipe.test S.tables = .certify →
      represents (initial entry) (CertifiedReplay.script data S))
    (localStep : ∀ {work event localEvent next},
      represents work (.observe event localEvent next) →
      asks work = false ∧ represents (move (false, work)) next)
    (queryStep : ∀ {work raw next}, represents work (.ask raw next) →
      asks work = true ∧ ∀ b, represents (move (b, work)) (next b))
    (out : ∀ {work residual}, represents work residual →
      ∀ entry cursor history, action (ContinuationWire.cursorArgument (entry, cursor, history), work) =
        render number entry cursor history residual) : CertifiedReplay.Controller data number where
  prepare := prepare initial
  advance := advanceWord asks move
  finish := output action
  rep entry cursor history input residual pending :=
    ∃ work, input = workWord (ContinuationWire.cursorArgument (entry, cursor, history), pending, work) ∧
      represents work residual
  prepare_exact {entry revReplies S} fuel parsed base pair := by
    refine ⟨workWord (ContinuationWire.cursorArgument (entry, fuel + 1, revReplies),
      revReplies.reverse, initial entry), ?_, initial entry, rfl, init parsed base pair⟩
    simpa only [List.reverse_reverse] using prepare_exact initial entry revReplies.reverse fuel
  advance_local := by
    rintro entry cursor revReplies _ event localEvent next pending ⟨work, rfl, h⟩
    obtain ⟨tag, step⟩ := localStep h
    exact ⟨move (false, work), by rw [advanceWord_written, advance_local _ _ _ _ tag], step⟩
  advance_query := by
    rintro entry cursor revReplies _ frame next reply pending ⟨work, rfl, h⟩
    obtain ⟨tag, step⟩ := queryStep h
    exact ⟨move (reply, work), by rw [advanceWord_written, advance_ask _ _ _ _ _ tag], step reply⟩
  finish_exact := by
    rintro entry cursor revReplies _ residual ⟨work, rfl, h⟩
    exact (output_written action _).trans (out h entry cursor revReplies)

end Certified

end TopicsUA.CSP.ConsistencyStage.ReplayWork

namespace TopicsUA.CSP.ConsistencyStage.ClassPinReplay

open ConsistencyStageSpec ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncoding
open FrameEncodingSpec (frameReply writeList)
open FrameWordScans (polyTime_comp)
open TimeModelSpec (Word unary pairWords separatePair optionalPair polyTime)
open private NativePrepare.takeFirstTime NativePrepare.takeSecondTime
  NativePrepare.testedField NativePrepare.testedFieldTime NativePrepare.testedField_exact
  NativePrepare.firstUnary NativePrepare.firstUnaryTime NativePrepare.firstUnary_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords
open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

universe u

set_option backward.isDefEq.respectTransparency false

/-- The cache uses the stored occurrence key, including the original retained
ordinals. This is the first field of a native repin packet. -/
def resultKey (result : Word) : Word := ((ClassPinWords.splitResult result).map Prod.fst).getD []

theorem resultKeyTime : polyTime id id resultKey :=
  polyTime_comp ClassPinWords.splitResultTime NativePrepare.takeFirstTime

def resultBody (result : Word) : Word := ((ClassPinWords.splitResult result).map Prod.snd).getD []

theorem resultBodyTime : polyTime id id resultBody :=
  polyTime_comp ClassPinWords.splitResultTime NativePrepare.takeSecondTime

@[simp] theorem resultKey_exact (r : RepinResult) :
    resultKey (writeOptional writeRepin (some r)) = writeRecord r.key := by
  simp [resultKey, ClassPinWords.splitResult_repin]

@[simp] theorem resultBody_exact (r : RepinResult) :
    resultBody (writeOptional writeRepin (some r)) =
      writeOptional (fun b => [b]) r.singletonReply ++ writeOptional writeRecord r.raw := by
  simp [resultBody, ClassPinWords.splitResult_repin]

/-- A false hit is represented by `some false`, so it does not reissue
the same recursive query. The cache is in most-recent-first order. -/
def cachedBit (p : Word × Word) : Option Bool :=
  CacheEncoding.findWord (separatePair (resultKey p.1, p.2))

theorem cachedBitTime : polyTime separatePair CacheEncoding.replyWord cachedBit := by
  have harg := RetainedPair.mapLeft resultKeyTime
  have hcache : polyTime id CacheEncoding.replyWord CacheEncoding.findWord :=
    ⟨CacheEncoding.rawRoutine.code, ⟨CacheEncoding.rawRoutine.finiteAlphabet⟩⟩
  have hcall : polyTime separatePair CacheEncoding.replyWord
      (fun p => CacheEncoding.findWord (separatePair p)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) hcache
  have h := polyTime_comp harg hcall
  exact h

private def routePrefix : Word → Option Word
  | [true,bit,false] => some (pairWords [false,bit] [])
  | [false,true,bit] => some (pairWords [true,false,bit] [])
  | [false,false] => some (pairWords [true,true] [])
  | _ => none

private def replyRoute (input : Word) : Word :=
  resultKey (BoundedPrefix.reply 3 routePrefix input)

private theorem replyRouteTime : polyTime id id replyRoute := by
  have ht : polyTime id id (BoundedPrefix.reply 3 routePrefix) := by
    apply BoundedPrefix.time 3 7
    intro used answer _ hr
    unfold routePrefix at hr
    split at hr <;> first
    | obtain rfl := Option.some.inj hr; simp [TopicsUA.CSP.pairWords_length]
    | simp at hr
  exact polyTime_comp ht resultKeyTime

private theorem resultKey_packet (field rest : Word) :
    resultKey ((true :: pairWords field []) ++ rest) = field := by
  have h : pairWords field [] ++ rest = pairWords field rest := by
    simp [TimeModelSpec.pairWords, List.append_assoc]
  simp [List.cons_append, h, resultKey, ClassPinWords.splitResult, TopicsUA.CSP.unpairWords_pair]

private theorem replyRoute_hit (bit : Bool) (rest : Word) :
    replyRoute (separatePair ([bit], rest)) = [false,bit] := by
  have h : BoundedPrefix.read 3 routePrefix (separatePair ([bit],rest)) =
      some (pairWords [false,bit] [], rest) := by cases bit <;> rfl
  unfold replyRoute BoundedPrefix.reply
  rw [h]
  exact resultKey_packet _ _

private theorem replyRoute_singleton (bit : Bool) (rest : Word) :
    replyRoute (separatePair ([], true :: bit :: rest)) = [true,false,bit] := by
  have h : BoundedPrefix.read 3 routePrefix (separatePair ([], true :: bit :: rest)) =
      some (pairWords [true,false,bit] [], rest) := by cases bit <;> rfl
  unfold replyRoute BoundedPrefix.reply
  rw [h]
  exact resultKey_packet _ _

private theorem replyRoute_query (rest : Word) :
    replyRoute (separatePair ([], false :: rest)) = [true,true] := by
  have h : BoundedPrefix.read 3 routePrefix (separatePair ([], false :: rest)) =
      some (pairWords [true,true] [], rest) := rfl
  unfold replyRoute BoundedPrefix.reply
  rw [h]
  exact resultKey_packet _ _

/-- Route a class pin to a cache hit, a singleton computation, or a full
closure check. The result is respectively `[false, bit]`,
`[true, false, bit]`, or `[true, true]`. The input pairs the native
repin result with the current cache. -/
def pinRoute (p : Word × Word) : Word :=
  replyRoute (separatePair (CacheEncoding.replyWord (cachedBit p), resultBody p.1))

theorem pinRouteTime : polyTime separatePair id pinRoute := by
  have hbody := polyTime_comp (ScopeMask.pairFirst id id) resultBodyTime
  have hinput := RetainedPair.fanout cachedBitTime hbody
  have hroute : polyTime separatePair id (fun p : Word × Word => replyRoute (separatePair p)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) replyRouteTime
  have h := polyTime_comp hinput hroute
  exact h

private def rawPrefix : Word → Option Word
  | [false,true] => some []
  | _ => none

/-- A nontrivial cache miss yields a tagged raw candidate if the cap was
accepted. An empty result supplies the local negative answer after
reporting the cap, without consuming a recursive reply. -/
def rawCandidate (body : Word) : Word :=
  BoundedPrefix.reply 2 rawPrefix body

theorem rawCandidateTime : polyTime id id rawCandidate := by
  apply BoundedPrefix.time 2 0
  intro used answer _ hr
  unfold rawPrefix at hr
  split at hr <;> simp_all

@[simp] theorem rawCandidate_exact (raw : Option Word) :
    rawCandidate (false :: writeOptional id raw) = frameReply raw := by
  cases raw <;>
    simp [rawCandidate, BoundedPrefix.reply, BoundedPrefix.read, BoundedPrefix.readFrom,
      rawPrefix, frameReply, writeOptional]

/-- Use this after a singleton, local false, or resumed query reply.
Cache hits carry the old cache forward as is. -/
def insertReplyWord (reply : Bool) (p : Word × Word) : Word :=
  reply :: separatePair p

theorem insertReplyWordTime (reply : Bool) : polyTime separatePair id (insertReplyWord reply) :=
  RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl)
    (TableReplyParts.prependTime [reply])

section Exact

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)

def encodeCache (seen : PinCache S) : Word :=
  CacheEncoding.entriesWord (seen.map fun e => (CacheEncoding.queryWord S number e.1, e.2))

theorem cachedBit_repin (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val)
    (seen : PinCache S) :
    cachedBit (writeOptional writeRepin (some (repinResult number S r a)), encodeCache number S seen) =
      (seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 (r.repin a))).map Prod.snd := by
  unfold cachedBit
  simp only [resultKey_exact]
  exact CacheEncoding.findWord_lookupWord S number FrameEncoding.recordRoundTrip _ seen

theorem pinRoute_repin (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val)
    (seen : PinCache S) :
    let q := r.repin a
    pinRoute (writeOptional writeRepin (some (repinResult number S r a)), encodeCache number S seen) =
      match seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q) with
      | some e => [false,e.2]
      | none => if q.singletonOnly then [true,false,q.reply (fun _ => false)] else [true,true] := by
  dsimp only
  unfold pinRoute
  rw [cachedBit_repin]
  cases h : seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 (r.repin a)) with
  | some hit =>
    simpa only [h, Option.map_some, CacheEncoding.replyWord] using replyRoute_hit hit.2 _
  | none =>
    simp only [Option.map_none, CacheEncoding.replyWord, resultBody_exact]
    by_cases singleton : (r.repin a).singletonOnly
    · simp only [repinResult, ite_eq_left singleton]
      exact replyRoute_singleton _ _
    · simp only [repinResult, ite_eq_right singleton]
      exact replyRoute_query _

theorem rawCandidate_repin (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val)
    (hn : ¬ (r.repin a).singletonOnly) :
    rawCandidate (resultBody (writeOptional writeRepin (some (repinResult number S r a)))) =
      frameReply ((FiniteDecisionSpec.queryFrame S (r.repin a)).map (frameWord number)) := by
  rw [resultBody_exact]
  simp only [repinResult, ite_eq_right hn]
  cases FiniteDecisionSpec.queryFrame S (r.repin a) with
  | none => rfl
  | some raw => exact rawCandidate_exact (some (frameWord number raw))

theorem insertReply_repin (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val)
    (seen : PinCache S) (reply : Bool) :
    insertReplyWord reply
      (resultKey (writeOptional writeRepin (some (repinResult number S r a))), encodeCache number S seen) =
        encodeCache number S ((r.repin a,reply) :: seen) := by
  rw [resultKey_exact]
  rfl

end Exact

/-- The class-family checkpoint carries the unchanged tested ordinal,
followed by the count of the original domain. -/
noncomputable def familyEventWord (d : Nat) (p : Word × Word) : Word :=
  [false,false,true] ++ NativePrepare.testedField d p.2 ++
    NativePrepare.firstUnary (ClassPinWords.testedDomain d p)

theorem familyEventWordTime (d : Nat) : polyTime separatePair id (familyEventWord d) := by
  have hTest := polyTime_comp RetainedPair.secondTime (NativePrepare.testedFieldTime d)
  have hCount := polyTime_comp (ClassPinWords.testedDomainTime d) NativePrepare.firstUnaryTime
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hTest hCount
  have hp := polyTime_comp (polyTime_comp h RetainedPair.concatTime)
    (TableReplyParts.prependTime [false,false,true])
  exact hp

theorem familyEventWord_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (r : FailedPin S.D (Fintype.card A)) :
    eventObservations (w := w) number (Event.classPins (S.vars.idxOf r.tested.val) (S.values r.tested.val).length) =
      [⟨familyEventWord (Fintype.card A) (frameWord number S, writePin (pinIndex number r.endpoint)), 0⟩] := by
  have hCount (xs : List Nat) : NativePrepare.firstUnary (writeList unary xs) = unary xs.length := by
    rw [writeList, NativePrepare.firstUnary_exact]
  simp only [familyEventWord, ClassPinWords.testedDomain_exact, NativePrepare.testedField_exact,
    eventObservations, hCount, List.length_map]
  rfl

end TopicsUA.CSP.ConsistencyStage.ClassPinReplay

namespace TopicsUA.CSP.ConsistencyStage.TableControl.PairLeft

open TimeModelSpec (Word polyTime separatePair)
open FrameWordScansSpec
open Turing Turing.TM2
open Function (update)

set_option backward.isDefEq.respectTransparency false

private inductive Port
  | source | buffer | output
  deriving DecidableEq, Fintype

private inductive Phase
  | tag | bit | addFalse | addTrue | restore | clear | reject | rejectBuffer | stop
  deriving Fintype

private def code : Phase → Instruction Port Phase
  | .tag => .pop .source (unaryNext .bit .restore .reject)
  | .bit => .pop .source (unaryNext .addTrue .addFalse .reject)
  | .addFalse => .push .buffer false .tag
  | .addTrue => .push .buffer true .tag
  | .restore => .transfer .buffer .output (by decide) .clear
  | .clear => .discard .source .stop
  | .reject => .discard .source .rejectBuffer
  | .rejectBuffer => .discard .buffer .stop
  | .stop => .stop

private def empty : Port → Word := fun _ => []

private def config (phase : Option Phase) (reg : Option Bool) (s b o : Word) :
    Config Port Phase :=
  ⟨phase, reg, fun p => match p with | .source => s | .buffer => b | .output => o⟩

/-- Read the first component of a separate pair. Invalid inputs yield
the empty word. -/
def read (input : Word) : Word := ((readSeparatePair input).map Prod.fst).getD []

@[simp] theorem read_pair (x y : Word) : read (separatePair (x, y)) = x := by
  rw [read, (FrameWordScans.separatePairCodec _ _ _).mpr rfl]
  rfl

private theorem halt_run (x : Word) :
    Runs code (config (some .stop) none [] [] x) (config none none [] [] x) 1 := by
  exact Runs.one rfl

private theorem clear_run (src x : Word) :
    Runs code (config (some .clear) none src [] x) (config none none [] [] x) (src.length + 2) := by
  have h := discard_runs code Phase.clear Phase.stop Port.source rfl
    (config (some .clear) none src [] x).stk none
  have e : update (config (some .clear) none src [] x).stk Port.source [] =
      (config (some .stop) none [] [] x).stk := by
    funext p
    cases p <;> rfl
  rw [e] at h
  exact (h.bounded le_rfl).append (halt_run x)

private theorem reject_run (q : Config Port Phase) (hphase : q.l = some .reject)
    (hout : q.stk .output = []) :
    Runs code q (config none none [] [] [])
      ((q.stk .source).length + (q.stk .buffer).length + 3) := by
  obtain ⟨phase, reg, store⟩ := q
  change phase = some .reject at hphase
  subst phase
  have h₁ := discard_runs code Phase.reject Phase.rejectBuffer Port.source rfl store reg
  have h₂ := discard_runs code Phase.rejectBuffer Phase.stop Port.buffer rfl
    (update store Port.source []) none
  have e : update (update store Port.source []) Port.buffer [] = (config (some .stop) none [] [] []).stk := by
    funext p
    cases p <;> simp_all [config]
  have he : update store Port.source ([] : Word) Port.buffer = store Port.buffer := rfl
  rw [e, he] at h₂
  convert ((h₁.bounded le_rfl).append (h₂.bounded le_rfl)).append (halt_run []) using 1
  simp only
  omega

theorem time : polyTime id id read := by
  let tm := machine code Port.source Port.output Phase.tag
  apply words_polyTime_of_runs code Port.source Port.output Phase.tag
    (Polynomial.C 24 * Polynomial.X + Polynomial.C 26)
  intro input
  have hi : initList tm input = config (some .tag) none input [] [] := by
    change Cfg.mk _ _ _ = Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  have ho : haltList tm (read input) = config none none [] [] (read input) := by
    change Cfg.mk _ _ _ = Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  have hd := FrameWordScans.separatePairDecodeTime code Port.source Port.output Port.buffer
    (by decide) (by decide) (by decide)
    Phase.tag Phase.bit Phase.addFalse Phase.addTrue Phase.restore Phase.clear Phase.reject
    rfl rfl rfl rfl rfl empty none input rfl
  have e : update empty Port.source input = (config (some .tag) none input [] []).stk := by
    funext p
    cases p <;> rfl
  change Runs code (initList tm input) (haltList tm (read input)) _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [hi, ho]
  cases h : readSeparatePair input with
  | none =>
    rw [h] at hd
    obtain ⟨q, hq, keep, run⟩ := hd
    rw [e] at run
    have hsource := run.stackLength_le Port.source
    have hbuffer := run.stackLength_le Port.buffer
    have hfinished := reject_run q hq (keep Port.output (by decide) (by decide))
    have h := run.append hfinished
    simp only [read, ‹readSeparatePair input = none›, Option.map_none, Option.getD_none]
    apply h.mono
    simp only [config, List.length_nil] at hsource hbuffer
    omega
  | some q =>
    obtain ⟨x, y⟩ := q
    rw [h] at hd
    have em : update (update empty Port.source y) Port.output (x ++ empty Port.output) =
        (config (some .clear) none y [] x).stk := by
      funext p
      cases p <;> simp [empty, config]
    change Runs code
      ⟨some .tag, none, update empty Port.source input⟩
      ⟨some .clear, none, update (update empty Port.source y) Port.output (x ++ empty Port.output)⟩ _ at hd
    rw [e, em] at hd
    have hen := (FrameWordScans.separatePairCodec _ _ _).mp h
    have hlen : y.length ≤ input.length := by
      rw [hen]
      simp only [TimeModelSpec.separatePair, List.length_append, List.length_cons]
      omega
    simp only [read, h, Option.map_some, Option.getD_some]
    exact (hd.append (clear_run y x)).mono (by omega)

end TopicsUA.CSP.ConsistencyStage.TableControl.PairLeft

namespace TopicsUA.CSP.ConsistencyStage.WeakenedFamily

open TimeModelSpec (Word unary polyTime decisionBit separatePair pairWords unpairWords)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)
open PairPropagationWords.PlanTiming (idTime appendTime constantTime)
open ConsistencyTableWords.RecordOrdering (detach detachTime detach_exact)
open ClassPinPreparationWords.ReportBits (headTime)
open TableControl
open OracleDriver (WordRoutine)

abbrev State := Word × Word × Word

/-- The next pin record is length-delimited, so the remaining records need
not be decoded or copied by the state transition that reads the reply. -/
def push (value report rest : Word) : Word :=
  pairWords (separatePair (value, report)) rest

def stateWord (s : State) : Word :=
  separatePair (s.1, separatePair (s.2.1, s.2.2))

def records (body : Word) : Word := PairLeft.read body
def pending (body : Word) : Word := PairLeft.read (detach body)
def visited (body : Word) : Word := detach (detach body)

def firstPin (body : Word) : Word := ((unpairWords (records body)).map Prod.fst).getD []
def remaining (body : Word) : Word := ((unpairWords (records body)).map Prod.snd).getD []

def selectedValue (body : Word) : Word := PairLeft.read (firstPin body)
def capReport (body : Word) : Word := detach (firstPin body)
def rawReply (body : Word) : Word := detach (capReport body)

private theorem projectTime (first : Bool) :
    polyTime TimeModelSpec.optionalPair id
      (fun x : Option (Word × Word) =>
        (x.map (fun p => if first then p.1 else p.2)).getD []) := by
  cases first
  · exact reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun x => by cases x <;> rfl) (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
  · exact reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun x => by cases x <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (ScopeMask.pairFirst id id))

theorem recordsTime : polyTime id id records := PairLeft.time

theorem pendingTime : polyTime id id pending :=
  polyTime_comp detachTime PairLeft.time

theorem visitedTime : polyTime id id visited := polyTime_comp detachTime detachTime

theorem firstPinTime : polyTime id id firstPin :=
  polyTime_comp (polyTime_comp recordsTime TopicsUA.CSP.unpairWords_polyTime) (projectTime true)

theorem remainingTime : polyTime id id remaining :=
  polyTime_comp (polyTime_comp recordsTime TopicsUA.CSP.unpairWords_polyTime) (projectTime false)

theorem selectedValueTime : polyTime id id selectedValue :=
  polyTime_comp firstPinTime PairLeft.time

theorem capReportTime : polyTime id id capReport := polyTime_comp firstPinTime detachTime

theorem rawReplyTime : polyTime id id rawReply := polyTime_comp capReportTime detachTime

@[simp] theorem records_exact (a b c : Word) : records (stateWord (a, b, c)) = a :=
  PairLeft.read_pair _ _

@[simp] theorem pending_exact (a b c : Word) : pending (stateWord (a, b, c)) = b := by
  simp only [pending, stateWord, detach_exact, PairLeft.read_pair]

@[simp] theorem visited_exact (a b c : Word) : visited (stateWord (a, b, c)) = c := by
  simp only [visited, stateWord, detach_exact]

@[simp] theorem firstPin_exact (a r t b c : Word) :
    firstPin (stateWord (push a r t, b, c)) = separatePair (a, r) := by
  simp [firstPin, push, TopicsUA.CSP.unpairWords_pair]

@[simp] theorem remaining_exact (a r t b c : Word) :
    remaining (stateWord (push a r t, b, c)) = t := by
  simp [remaining, push, TopicsUA.CSP.unpairWords_pair]

@[simp] theorem selectedValue_exact (a r t b c : Word) :
    selectedValue (stateWord (push a r t, b, c)) = a := by
  simp only [selectedValue, firstPin_exact, PairLeft.read_pair]

@[simp] theorem capReport_exact (a r t b c : Word) :
    capReport (stateWord (push a r t, b, c)) = r := by
  simp only [capReport, firstPin_exact, detach_exact]

@[simp] theorem rawReply_exact (a mask t b c : Word) (closed : Bool) (tuples : Nat) (r : Option Word) :
    rawReply (stateWord (push a (ConsistencyTableWordsSpec.capOutput mask closed tuples r) t, b, c)) =
      FrameEncodingSpec.frameReply r := by
  simp only [rawReply, capReport_exact, ConsistencyTableWordsSpec.capOutput, detach_exact]

/-- The closure is observed first. A failed raw cap advances directly to
a local false reply, leaving the ordered reply history untouched. -/
def advanceClosure (body : Word) : Word :=
  (if (rawReply body).headD false then [false, true] else [true, false]) ++ body

private def boolWord (a b : Bool) : Word := [a, b]

private theorem prefixPairTime (first : Bool) :
    polyTime decisionBit id (boolWord first) := by
  let f (input : Word) := if input.length ≤ 1 then [first, input.headD false] else []
  have hf := FrameEncoding.ControlSummary.boundedLookup 1 f []
    (fun input h => by simp [f, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)
  exact reencode decisionBit (fun _ => rfl) (fun b => by cases b <;> rfl) hf

private theorem closureTagTime :
    polyTime decisionBit id (fun b => if b then ([false, true] : Word) else [true, false]) := by
  let f (input : Word) := if input.length ≤ 1 then
    (if input.headD false then [false, true] else [true, false]) else []
  have hf := FrameEncoding.ControlSummary.boundedLookup 1 f []
    (fun input h => by simp [f, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)
  exact reencode decisionBit (fun _ => rfl) (fun b => by cases b <;> rfl) hf

theorem advanceClosureTime : polyTime id id advanceClosure :=
  appendTime (polyTime_comp (polyTime_comp rawReplyTime headTime) closureTagTime) idTime

private theorem tailTime : polyTime id id (List.tail : Word → Word) := by
  let answer (input : Word) : Option Word := if input.length = 1 then some [] else none
  have h := FrameEncoding.BoundedPrefix.time 1 0 answer (by
    intro input output _ h
    unfold answer at h
    split at h
    · cases h; rfl
    · contradiction)
  have hf := polyTime_comp h FrameEncoding.QueryDispatch.stripTime
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ hf
  intro input
  cases input <;> rfl

private theorem pairTime {f g : Word → Word}
    (hf : polyTime id id f) (hg : polyTime id id g) :
    polyTime id id (fun input => separatePair (f input, g input)) :=
  reencode (id : Word → Word) (eb := separatePair)
    (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

def advanceQuery (body : Word) : Word :=
  boolWord true ((pending body).headD false) ++
    stateWord (records body, (pending body).tail, visited body)

theorem advanceQueryTime : polyTime id id advanceQuery := by
  have ht : polyTime id id (List.tail ∘ pending) := polyTime_comp pendingTime tailTime
  have tag : polyTime id id (fun body => boolWord true ((pending body).headD false)) :=
    polyTime_comp (g := boolWord true) (polyTime_comp pendingTime headTime) (prefixPairTime true)
  exact appendTime tag (pairTime recordsTime (pairTime ht visitedTime))

/-- After reporting the reply, retain it in value order for the final mask
and move to the next value of this same fixed variable. -/
def advanceReply (b : Bool) (body : Word) : Word :=
  [false, false] ++ stateWord (remaining body, pending body, visited body ++ [b])

theorem advanceReplyTime (b : Bool) : polyTime id id (advanceReply b) :=
  appendTime (constantTime id [false, false])
    (pairTime remainingTime (pairTime pendingTime (appendTime visitedTime (constantTime id [b]))))

private noncomputable def branch {f : Bool → Word → Word}
    (r : ∀ b, WordRoutine id id (f b)) : WordRoutine id id (RoutineBranch.dispatch f) :=
  RoutineBranch.routineWithBounds r (fun b => RoutineComposition.outputLengthBound (r b))
    (fun b => RoutineComposition.outputLength_le (r b))

private noncomputable def asRoutine {f : Word → Word} (h : polyTime id id f) :
    WordRoutine id id f := Classical.choice (WordRoutine.of_polyTime h)

private def firstBranch : Bool → Word → Word
  | false => advanceClosure
  | true => advanceQuery

def advance : Word → Word :=
  RoutineBranch.dispatch fun
    | false => RoutineBranch.dispatch firstBranch
    | true => RoutineBranch.dispatch advanceReply

noncomputable def advanceRoutine : WordRoutine id id advance :=
  branch fun
    | false => branch fun
      | false => asRoutine advanceClosureTime
      | true => asRoutine advanceQueryTime
    | true => branch fun b => asRoutine (advanceReplyTime b)

theorem advance_closure (a mask t pending visited : Word)
    (closed : Bool) (cost : Nat) (raw : Option Word) :
    let body := stateWord (push a (ConsistencyTableWordsSpec.capOutput mask closed cost raw) t, pending, visited)
    advance ([false, false] ++ body) =
      (if raw.isSome then [false, true] else [true, false]) ++ body := by
  dsimp only [advance, RoutineBranch.dispatch, firstBranch, List.cons_append, List.nil_append, advanceClosure]
  rw [rawReply_exact]
  cases raw <;> rfl

theorem advance_query (records visited rest : Word) (b : Bool) :
    advance ([false, true] ++ stateWord (records, b :: rest, visited)) =
      [true, b] ++ stateWord (records, rest, visited) := by
  change advanceQuery (stateWord (records, b :: rest, visited)) = _
  simp only [advanceQuery, records_exact, pending_exact, visited_exact, List.headD_cons, List.tail_cons, boolWord]

theorem advance_reply (a r t pending visited : Word) (b : Bool) :
    advance ([true, b] ++ stateWord (push a r t, pending, visited)) =
      [false, false] ++ stateWord (t, pending, visited ++ [b]) := by
  change advanceReply b (stateWord (push a r t, pending, visited)) = _
  simp only [advanceReply, remaining_exact, pending_exact, visited_exact]


private theorem stateWord_length (a b c : Word) :
    (stateWord (a, b, c)).length = 2 * a.length + 2 * b.length + c.length + 2 := by
  simp only [stateWord, TopicsUA.CSP.separatePair_length]
  omega

private theorem reconstructedSize (body : Word) :
    2 * (records body).length + 2 * (pending body).length + (visited body).length ≤ body.length := by
  cases ho : FrameWordScansSpec.readSeparatePair body with
  | none =>
    simp [records, pending, visited, PairLeft.read, detach,
      ConsistencyTableWords.RecordOrdering.PayloadProjection.output, ho, FrameWordScansSpec.readSeparatePair]
  | some p =>
    obtain ⟨r, inner⟩ := p
    have he := (FrameWordScans.separatePairCodec body r inner).mp ho
    rw [he, records, PairLeft.read_pair, pending, visited, detach_exact,
      TopicsUA.CSP.separatePair_length]
    cases hi : FrameWordScansSpec.readSeparatePair inner with
    | none =>
      simp [PairLeft.read, detach,
        ConsistencyTableWords.RecordOrdering.PayloadProjection.output, hi]
      omega
    | some p =>
      obtain ⟨todo, done⟩ := p
      rw [(FrameWordScans.separatePairCodec inner todo done).mp hi, PairLeft.read_pair, detach_exact,
        TopicsUA.CSP.separatePair_length]
      omega

private theorem remaining_length (body : Word) :
    (remaining body).length ≤ (records body).length := by
  cases h : unpairWords (records body) with
  | none => simp [remaining, h]
  | some p =>
    obtain ⟨field, rest⟩ := p
    have he := (TopicsUA.CSP.unpairWords_exact _ _ _).mp h
    simp only [remaining, h, Option.map_some, Option.getD_some]
    rw [← he, TopicsUA.CSP.pairWords_length]
    omega

theorem advance_length (input : Word) : (advance input).length ≤ input.length + 3 := by
  cases input with
  | nil => simp [advance, RoutineBranch.dispatch]
  | cons first tail =>
    cases tail with
    | nil => cases first <;> simp [advance, RoutineBranch.dispatch]
    | cons second body =>
      have hsize := reconstructedSize body
      cases first
      · cases second
        · change (advanceClosure body).length ≤ body.length + 2 + 3
          unfold advanceClosure
          split <;> simp
        · have htail : (pending body).tail.length ≤ (pending body).length := by
            cases pending body <;> simp
          change (advanceQuery body).length ≤ (false :: true :: body).length + 3
          simp only [advanceQuery, boolWord, List.cons_append, List.nil_append, List.length_cons,
            stateWord_length]
          omega
      · have hrest := remaining_length body
        change (advanceReply second body).length ≤ (true :: second :: body).length + 3
        simp only [advanceReply, List.cons_append, List.nil_append, List.length_cons, stateWord_length,
          List.length_append, List.length_nil]
        omega

theorem iterate_length (input : Word) (steps : Nat) :
    (advance^[steps] input).length ≤ input.length + 3 * steps := by
  induction steps generalizing input with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    have h := (ih (advance input)).trans (Nat.add_le_add_right (advance_length input) _)
    omega



/-- The outer replay driver consumes a history bit only in the raw-query
phase. The independent family runner uses the same phase encoding. -/
def asks (input : Word) : Bool :=
  !(input.headD false) && input.tail.headD false

private theorem boundedFlagTime (f : Bool → Bool → Bool) :
    polyTime (fun p : Bool × Bool => separatePair ([p.1], [p.2])) decisionBit
      (fun p => f p.1 p.2) := by
  let result (word : Word) :=
    if word.length ≤ 4 then
      match FrameWordScansSpec.readSeparatePair word with
      | none => []
      | some (left, right) => [f (left.headD false) (right.headD false)]
    else []
  have ht := FrameEncoding.ControlSummary.boundedLookup 4 result []
    (fun input h => by simp [result, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)
  exact reencode (fun p : Bool × Bool => separatePair ([p.1], [p.2])) (fun _ => rfl)
    (fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl) ht

theorem asksTime : polyTime id decisionBit asks := by
  have h := RetainedPair.fanout headTime (polyTime_comp tailTime headTime)
  have paired : polyTime id (fun p : Bool × Bool => separatePair ([p.1], [p.2]))
      (fun input : Word => (input.headD false, input.tail.headD false)) :=
    reencode (eb := separatePair) id (fun _ => rfl) (fun _ => rfl) h
  exact polyTime_comp paired (boundedFlagTime (fun a b => !a && b))

def moveInput (p : Bool × Word) : Word := separatePair ([p.1], p.2)

private def body (input : Word) : Word := input.tail.tail

private theorem bodyTime : polyTime id id body :=
  polyTime_comp tailTime tailTime

/-- Use the raw reply given by the invocation's outer history driver.
Local events use the identical family advance on the empty inner history. -/
def move (p : Bool × Word) : Word :=
  if asks p.2 then
    [true, p.1] ++ stateWord (records (body p.2), [], visited (body p.2))
  else advance p.2

theorem moveTime : polyTime moveInput id move := by
  have hr := ScopeMask.pairSecond decisionBit (id : Word → Word)
  have hl := ScopeMask.pairFirst decisionBit (id : Word → Word)
  have ha := polyTime_comp hr asksTime
  have hnot : polyTime decisionBit decisionBit (! ·) := by
    let f (input : Word) := if input.length ≤ 1 then [!input.headD false] else []
    have hf := FrameEncoding.ControlSummary.boundedLookup 1 f []
      (fun input h => by simp [f, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)
    exact reencode decisionBit (fun _ => rfl) (fun b => by cases b <;> rfl) hf
  have hno := polyTime_comp hr (show polyTime id id advance from
    ⟨advanceRoutine.code, ⟨advanceRoutine.finiteAlphabet⟩⟩)
  have hw := polyTime_comp hr bodyTime
  have hstate := RetainedPair.fanout (polyTime_comp hw recordsTime)
    (RetainedPair.fanout (constantTime moveInput []) (polyTime_comp hw visitedTime))
  have hwire : polyTime moveInput id (fun p : Bool × Word =>
      stateWord (records (body p.2), [], visited (body p.2))) :=
    reencode (eb := separatePair) id (fun _ => rfl) (fun _ => rfl) hstate
  have hyes := appendTime (polyTime_comp hl (prefixPairTime true)) hwire
  have h := appendTime (PairPropagationWords.PlanTiming.keepIfTime hyes ha)
    (PairPropagationWords.PlanTiming.keepIfTime hno (polyTime_comp ha hnot))
  refine reencode (id : Bool × Word → Bool × Word) (fun _ => rfl) ?_ h
  rintro ⟨b, input⟩
  cases hcase : asks input <;> simp [move, Function.comp_apply, hcase, boolWord]

@[simp] theorem asks_closure (body : Word) : asks (false :: false :: body) = false := rfl

@[simp] theorem asks_query (body : Word) : asks (false :: true :: body) = true := rfl

@[simp] theorem asks_reply (b : Bool) (body : Word) : asks (true :: b :: body) = false := rfl

theorem move_query (records visited : Word) (b : Bool) :
    move (b, [false, true] ++ stateWord (records, [], visited)) =
      [true, b] ++ stateWord (records, [], visited) := by
  simp only [move, List.cons_append, List.nil_append, asks_query, ite_true, body,
    List.tail_cons, records_exact, visited_exact]

theorem move_local (input : Word) (b : Bool) (localEvent : asks input = false) :
    move (b, input) = advance input := by simp [move, localEvent]

/-- Run a prepared family prefix with actual finite-alphabet work, with a
linear bound on every continuation size during the loop. -/
noncomputable def replayRoutine : WordRoutine id id
    (ConsistencyTableWords.WordIteration.evaluate advance) := by
  apply ConsistencyTableWords.WordIteration.routine advanceRoutine (3 * Polynomial.X)
  intro fuel state step hstep
  have h := iterate_length state step
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

section Preparation

open PairPropagationWords.PlanTiming (keepIfTime)
open FrameEncodingSpec (writeList frameReply)
open FiniteDecisionSpec
open scoped BigOperators

/-- Select one carrier token in a fixed-size domain word. -/
def valueAt (d i : Nat) (input : Word) : Word :=
  if input.length ≤ d + 1 + d * (d + 1) then
    frameReply (((FrameEncodingSpec.readCounted TimeModelSpec.readUnary input).bind
      fun p => p.1[i]?).map unary)
  else []

theorem valueAtTime (d i : Nat) : polyTime id id (valueAt d i) :=
  FrameEncoding.ControlSummary.boundedLookup (d + 1 + d * (d + 1)) _ []
    (fun input h => by simp [valueAt, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)

open private readUnary_exact readList_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem domainLength (d : Nat) (xs : List Nat) (size : xs.length ≤ d)
    (tokens : ∀ a ∈ xs, a < d) :
    (writeList unary xs).length ≤ d + 1 + d * (d + 1) := by
  have flat : ∀ vs : List Nat, (∀ a ∈ vs, a < d) →
      (vs.flatMap unary).length ≤ vs.length * (d + 1) := by
    intro vs h
    induction vs with
    | nil => simp
    | cons a vs ih =>
      have ha : (unary a).length ≤ d + 1 := by
        have ht := h a (by simp)
        simp [unary]
        omega
      have hv := ih (fun b hb => h b (by simp [hb]))
      simp only [List.flatMap_cons, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul]
      omega
  have hflat := (flat xs tokens).trans (Nat.mul_le_mul_right _ size)
  have hsize : (unary xs.length).length ≤ d + 1 := by
    simp [unary]
    omega
  simpa only [writeList, List.length_append] using Nat.add_le_add hsize hflat

theorem valueAt_exact {d i : Nat} (xs : List Nat) (size : xs.length ≤ d)
    (tokens : ∀ a ∈ xs, a < d) :
    valueAt d i (writeList unary xs) = frameReply (xs[i]?.map unary) := by
  have hread : FrameEncodingSpec.readCounted TimeModelSpec.readUnary (writeList unary xs) = some (xs, []) := by
    unfold FrameEncodingSpec.readCounted writeList
    rw [readUnary_exact.mpr rfl]
    exact (readList_exact (read := TimeModelSpec.readUnary) (write := unary)
      (fun {_ _ _} => readUnary_exact) xs (xs.flatMap unary) []).mpr (by simp)
  simp [valueAt, domainLength d xs size tokens, hread]

/-- Prepare the whole cap result for one value, including the empty
raw-frame branch and its closure checkpoint. -/
def prepareOne (pin : Word × Word → Word) (d i : Nat) (p : State) : Word :=
  let pick := valueAt d i p.2.2
  let token := QueryDispatch.strip pick
  if pick.headD false then push token (pin (p.1, p.2.1 ++ token)) [] else []

theorem prepareOneTime {pin : Word × Word → Word} (hp : polyTime separatePair id pin)
    (d i : Nat) : polyTime stateWord id (prepareOne pin d i) := by
  have l := ScopeMask.pairFirst (id : Word → Word) separatePair
  have r := ScopeMask.pairSecond (id : Word → Word) separatePair
  have m := polyTime_comp r (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have dfield := polyTime_comp r RetainedPair.secondTime
  have h := polyTime_comp dfield (valueAtTime d i)
  have tok := polyTime_comp h QueryDispatch.stripTime
  have arg := RetainedPair.fanout l (appendTime m tok)
  have report := polyTime_comp arg hp
  have fields := RetainedPair.fanout tok report
  have pushTime : polyTime stateWord id (fun p : State =>
      push (QueryDispatch.strip (valueAt d i p.2.2))
        (pin (p.1, p.2.1 ++ QueryDispatch.strip (valueAt d i p.2.2))) []) := by
    exact polyTime_comp (RetainedPair.fanout fields (constantTime stateWord []))
      TopicsUA.CSP.pairWords_polyTime
  exact keepIfTime pushTime (polyTime_comp h headTime)

theorem prepareOne_exact {pin : Word × Word → Word} {d i : Nat} (p q : Word)
    (xs : List Nat) (size : xs.length ≤ d) (tokens : ∀ a ∈ xs, a < d) :
    prepareOne pin d i (p, q, writeList unary xs) =
      (xs[i]?.map fun a => push (unary a) (pin (p, q ++ unary a)) []).getD [] := by
  unfold prepareOne
  rw [valueAt_exact xs size tokens]
  cases h : xs[i]? <;> rfl

/-- It takes at most one local cap preparation per member of the fixed
carrier. Every result is retained in canonical value order. -/
def prepare (pin : Word × Word → Word) (d : Nat) (p : State) : Nat → Nat → Word
  | _, 0 => []
  | i, n + 1 => prepareOne pin d i p ++ prepare pin d p (i + 1) n

theorem prepareTime {pin : Word × Word → Word} (hp : polyTime separatePair id pin) (d : Nat) :
    ∀ i n, polyTime stateWord id (fun p => prepare pin d p i n)
  | _, 0 => constantTime stateWord []
  | i, n + 1 => appendTime (prepareOneTime hp d i) (prepareTime hp d (i + 1) n)

private theorem prepare_exact {pin : Word × Word → Word} {d : Nat} (p q : Word)
    (xs : List Nat) (size : xs.length ≤ d) (tokens : ∀ a ∈ xs, a < d)
    (i n : Nat) (h : xs.length ≤ i + n) :
    prepare pin d (p, q, writeList unary xs) i n =
      (xs.drop i).foldr (fun a rest => push (unary a) (pin (p, q ++ unary a)) rest) [] := by
  induction n generalizing i with
  | zero =>
    have hi : xs.length ≤ i := by omega
    simp [prepare, List.drop_eq_nil_of_le hi]
  | succ n ih =>
    rw [prepare, prepareOne_exact _ _ xs size tokens, ih (i + 1) (by omega)]
    by_cases hi : i < xs.length
    · rw [List.getElem?_eq_getElem hi]
      conv_rhs => rw [List.drop_eq_getElem_cons hi, List.foldr_cons]
      simp [push, TimeModelSpec.pairWords, List.append_assoc]
    · have hle : xs.length ≤ i := by omega
      simp [List.getElem?_eq_none_iff.mpr hle, List.drop_eq_nil_of_le hle,
        List.drop_eq_nil_of_le (show xs.length ≤ i + 1 by omega)]

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- On the original variable ordinal, prepare all simultaneous-weakening
pins and keep their original value order. -/
theorem prepareFrame_native (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ run : Word × Word → Word, polyTime separatePair id run ∧
      ∀ (S : Frame.{u,0} w) (x : S.Variable), arityBounded data.arityBound S →
        run (FrameEncodingSpec.frameWord number S, unary (S.vars.idxOf x)) =
          (S.values x).foldr (fun a rest =>
            push (unary (number a.val).val)
              (ConsistencyTableWordsSpec.pinAtResult number (allWeakened S) x a) rest) [] := by
  obtain ⟨pin, hp, pinExact⟩ := TableControl.weakenedPin_native data number
  let d := Fintype.card A
  let input (p : Word × Word) : State :=
    (p.1, p.2, QueryDispatch.strip (TableControl.selectDomain number w p))
  let run := fun p => prepare pin d (input p) 0 d
  have hinput : polyTime separatePair stateWord input := by
    have hdomain := polyTime_comp (TableControl.selectDomainTime number w) QueryDispatch.stripTime
    exact reencode (id : Word × Word → Word × Word) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (ScopeMask.pairFirst id id)
        (RetainedPair.fanout RetainedPair.secondTime hdomain))
  refine ⟨run, polyTime_comp hinput (prepareTime hp d 0 d), ?_⟩
  intro S x hS
  let a := S.values x
  let token (val : S.D x) := (number val.val).val
  have hlen : a.length ≤ d := by
    simpa [a, d, Frame.values, Fintype.card_coe] using Finset.card_le_univ (S.domains x)
  have hxs : (a.map token).length ≤ d := by simpa using hlen
  have htokens : ∀ b ∈ a.map token, b < d := by
    intro b hb
    obtain ⟨val, _, rfl⟩ := List.mem_map.mp hb
    exact (number val.val).isLt
  unfold run input
  rw [TableControl.selectDomain_exact]
  change prepare pin d (FrameEncodingSpec.frameWord number S, unary (S.vars.idxOf x), writeList unary (a.map token))
      0 d = _
  rw [prepare_exact _ _ _ hxs htokens 0 d (by simpa using hxs), List.drop_zero, List.foldr_map]
  simp only [token, pinExact S x _ hS, a]
  rfl


/-- Form the cap mask after the whole family has reported, retaining the
domain order used by the original variable. -/
def finishMask (d : Nat) (p : Word × Word) : Word :=
  replyMask d (p.1 ++ visited p.2)

theorem finishMaskTime (d : Nat) : polyTime separatePair id (finishMask d) :=
  polyTime_comp (appendTime (ScopeMask.pairFirst id id)
    (polyTime_comp (g := visited) RetainedPair.secondTime visitedTime)) (replyMaskTime d)

theorem finishMask_exact (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) (remaining pending : Word) :
    finishMask (Fintype.card A)
      (writeList unary ((S.values x).map fun a => (number a.val).val),
        stateWord (remaining, pending, (S.values x).map fun a => decide (a ∈ C))) =
      writeList unary (ConsistencyTableWordsSpec.maskTokens number S C) := by
  unfold finishMask
  rw [visited_exact]
  exact replyMask_exact number S x C



section Rendering

open ConsistencyStageSpec (Transition transitionWord eventObservations rawQueryWord)
open OracleDriverSpec (Observation observationFields field)

private theorem fieldTime : polyTime id id field := by
  exact reencode (id : Word → Word) (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout idTime (constantTime id []))

private theorem encoded {X Y : Type} {src : X → Word} {dst : Y → Word} {f : X → Y}
    (h : polyTime src dst f) : polyTime src id (dst ∘ f) :=
  reencode (eb := dst) (f := f) (id : X → X) (fun _ => rfl) (fun _ => rfl) h

private theorem observationTime {X : Type} {src : X → Word} {f : X → Word}
    (h : polyTime src id f) :
    polyTime src observationFields (fun x => ([⟨f x, 0⟩] : List Observation)) := by
  have hfield := polyTime_comp h fieldTime
  have hencode := appendTime (constantTime src [true]) (appendTime hfield (constantTime src [false, false]))
  exact reencode (id : X → X) (eb := id) (fun _ => rfl)
    (fun x => by simp [observationFields, Function.comp_apply, unary, List.append_assoc]) hencode

/-- The report before any pin of the next original variable. -/
def groupObservation (p : Word × Word) : List Observation :=
  [⟨[false, true, false] ++ p.1 ++ DomainHeader.unaryPrefix p.2, 0⟩]

theorem groupObservationTime : polyTime separatePair observationFields groupObservation :=
  observationTime (appendTime (appendTime (constantTime separatePair [false, true, false])
    (ScopeMask.pairFirst id id)) (polyTime_comp RetainedPair.secondTime DomainHeader.unaryPrefixTime))

theorem groupObservation_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) :
    groupObservation (unary (S.vars.idxOf x),
      writeList unary ((S.values x).map fun a => (number a.val).val)) =
      eventObservations (w := w) number (.weakenedPins (S.vars.idxOf x) (S.values x).length) := by
  unfold groupObservation DomainHeader.unaryPrefix writeList
  rw [readUnary_exact.mpr rfl]
  simp [eventObservations]

/-- The first component is the pin family body and the second is
the continuation assembled by the outer replay controller. -/
def renderClosure (p : Word × Word) : Transition :=
  .continue (PairStage.capObservations (capReport p.1)) p.2

theorem renderClosureTime : polyTime separatePair transitionWord renderClosure := by
  have h := polyTime_comp (polyTime_comp (ScopeMask.pairFirst id id) capReportTime)
    PairStage.capObservationsTime
  have ho := appendTime (constantTime separatePair [false, false]) (appendTime (encoded h) RetainedPair.secondTime)
  exact reencode (id : Word × Word → Word × Word) (eb := id) (fun _ => rfl) (fun _ => rfl) ho

def renderQuery (p : Word × Word) : Transition :=
  .query ([false, false, false] ++ QueryDispatch.strip (rawReply p.1)) p.2

theorem renderQueryTime : polyTime separatePair transitionWord renderQuery := by
  have hraw := polyTime_comp (polyTime_comp (ScopeMask.pairFirst id id) rawReplyTime)
    QueryDispatch.stripTime
  have hfield := polyTime_comp (appendTime (constantTime separatePair [false, false, false]) hraw) fieldTime
  have h := appendTime (constantTime separatePair [false, true]) (appendTime hfield RetainedPair.secondTime)
  exact reencode (id : Word × Word → Word × Word) (eb := id) (fun _ => rfl) (fun _ => rfl) h

theorem renderQuery_exact (number : A ≃ Fin (Fintype.card A)) (raw : Frame.{u,0} w)
    (a mask t b c saved : Word) (closed : Bool) (tuples : Nat) :
    renderQuery (stateWord
      (push a (ConsistencyTableWordsSpec.capOutput mask closed tuples
        (some (FrameEncodingSpec.frameWord number raw))) t, b, c), saved) =
      .query (rawQueryWord number raw) saved := by
  simp only [renderQuery, rawReply_exact, FrameEncodingSpec.frameReply, QueryDispatch.strip,
    FrameEncoding.RetainedPair.nextArgument, ite_true, Option.getD_some, rawQueryWord]

def renderReply (b : Bool) (p : Word × Word) : Transition :=
  .continue [⟨[false, true, true, b] ++ selectedValue p.1, 0⟩] p.2

theorem renderReplyTime (b : Bool) : polyTime separatePair transitionWord (renderReply b) := by
  have hvalue := polyTime_comp (ScopeMask.pairFirst id id) selectedValueTime
  have ho := observationTime (appendTime (constantTime separatePair [false, true, true, b]) hvalue)
  have h := appendTime (constantTime separatePair [false, false]) (appendTime (encoded ho) RetainedPair.secondTime)
  exact reencode (id : Word × Word → Word × Word) (eb := id) (fun _ => rfl) (fun _ => rfl) h

theorem renderReply_exact (number : A ≃ Fin (Fintype.card A)) (a : A)
    (r t pending visited saved : Word) (b : Bool) :
    renderReply b (stateWord (push (unary (number a).val) r t, pending, visited), saved) =
      .continue (eventObservations (w := w) number (.pinReply a b)) saved := by
  simp only [renderReply, selectedValue_exact, eventObservations]

end Rendering



section OrderedFamily

/-- The semantic encoding of the caps for the unvisited values in the
current family. Both recursive and locally decided replies use this stream. -/
def pinRecords (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (xs : List (S.D x)) : Word :=
  xs.foldr (fun a rest => push (unary (number a.val).val)
    (ConsistencyTableWordsSpec.pinAtResult number S x a) rest) []

/-- A raw child consumes one more event cursor position. The closure and
pin reply events occur in both branches. -/
def eventCount (S : Frame.{u,0} w) (x : S.Variable) : List (S.D x) → Nat
  | [] => 0
  | a :: xs => (if (pinAt S x a).isSome then 3 else 2) + eventCount S x xs

/-- The remaining history and the replies in original value order. -/
def familyReplies (S : Frame.{u,0} w) (x : S.Variable) :
    List (S.D x) → Word → Word × Word
  | [], bits => (bits, [])
  | a :: xs, bits =>
    let raw := (pinAt S x a).isSome
    let result := familyReplies S x xs (if raw then bits.tail else bits)
    (result.1, (if raw then bits.headD false else false) :: result.2)

theorem familyReplies_length (S : Frame.{u,0} w) (x : S.Variable)
    (xs : List (S.D x)) (bits : Word) :
    (familyReplies S x xs bits).2.length = xs.length := by
  induction xs generalizing bits with
  | nil => rfl
  | cons a xs ih => simp only [familyReplies, List.length_cons, ih]

private theorem advance_one_pin (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (a : S.D x) (tail bits earlier : Word) :
    let hasRaw := (pinAt S x a).isSome
    let reply := if hasRaw then bits.headD false else false
    (advance^[if hasRaw then 3 else 2])
      ([false, false] ++ stateWord
        (push (unary (number a.val).val) (ConsistencyTableWordsSpec.pinAtResult number S x a) tail,
          bits, earlier)) =
      [false, false] ++ stateWord (tail, if hasRaw then bits.tail else bits, earlier ++ [reply]) := by
  dsimp only
  let q := pinAt S x a
  let caps : ∀ y, Finset (S.D y) := fun y => if e : x = y then {e ▸ a} else Finset.univ
  let mask := ConsistencyTableWordsSpec.capsWord number S caps
  let closed := decide (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (caps y)))
  let tuples := ∑ y, (caps y).card ^ m
  have hs : ConsistencyTableWordsSpec.pinAtResult number S x a =
      ConsistencyTableWordsSpec.capOutput mask closed tuples (q.map (FrameEncodingSpec.frameWord number)) := rfl
  rw [← show q = pinAt S x a from rfl, hs]
  cases hq : q with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.map_none]
    rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply, advance_closure]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Function.iterate_one, advance_reply]
  | some raw =>
    simp only [Option.isSome_some, ite_true, Option.map_some]
    rw [show 3 = 2 + 1 from rfl, Function.iterate_succ_apply, advance_closure]
    simp only [Option.isSome_some, ite_true]
    rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply]
    cases bits with
    | nil =>
      have hq' (records visited : Word) :
          advance ([false, true] ++ stateWord (records, [], visited)) =
            [true, false] ++ stateWord (records, [], visited) := by
        change advanceQuery (stateWord (records, [], visited)) = _
        simp only [advanceQuery, records_exact, pending_exact, visited_exact, List.headD_nil, List.tail_nil,
          boolWord]
      rw [hq', Function.iterate_one, advance_reply]
      rfl
    | cons b rest =>
      rw [advance_query, Function.iterate_one, advance_reply]
      rfl

/-- Advancing over a full prepared family consumes exactly the raw replies
in their original chronological order and retains all local and recursive
answers for the final mask. -/
theorem advance_family (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (xs : List (S.D x)) (bits earlier : Word) :
    (advance^[eventCount S x xs])
      ([false, false] ++ stateWord (pinRecords number S x xs, bits, earlier)) =
      [false, false] ++ stateWord
        ([], (familyReplies S x xs bits).1, earlier ++ (familyReplies S x xs bits).2) := by
  induction xs generalizing bits earlier with
  | nil => simp [eventCount, pinRecords, familyReplies]
  | cons a xs ih =>
    rw [eventCount, Nat.add_comm, Function.iterate_add_apply]
    change (advance^[eventCount S x xs]) ((advance^[if (pinAt S x a).isSome then 3 else 2])
      ([false, false] ++ stateWord
        (push (unary (number a.val).val) (ConsistencyTableWordsSpec.pinAtResult number S x a)
          (pinRecords number S x xs), bits, earlier))) = _
    rw [advance_one_pin, ih]
    simp only [familyReplies, List.append_assoc, List.singleton_append]

end OrderedFamily


end Preparation

end TopicsUA.CSP.ConsistencyStage.WeakenedFamily

namespace TopicsUA.CSP.ConsistencyStage.ClassPinQueue

open ClassPinPreparationWords ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncoding
open FrameEncodingSpec (writeList)
open FrameWordScans (polyTime_comp recordStream)
open TimeModelSpec (Word unary pairWords separatePair polyTime)
open PairPropagationWords.PlanTiming (keepIfTime idTime)
open private NativePins.scanApplyTime NativePins.pairTime NativePins.encodeCtx
  NativePins.withContext NativePins.withContextTime NativePins.withContext_exact
  NativePins.ctxFirstTime NativePins.ctxMiddleTime NativePins.ctxLastTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords

universe u

set_option backward.isDefEq.respectTransparency false

/-- Each queue entry includes its original pin and the projection saved
after label propagation. Subsequent visits can repin this saved record. -/
def entryWord (pin saved : Word) : Word := separatePair (pin,saved)

private def packet (prepare : Word → Word) (p : Word × Word) : Word :=
  let answer := prepare (pairWords p.1 p.2)
  if answer.headD false then pairWords (entryWord p.2 (QueryDispatch.strip answer)) [] else []

private theorem appendPacketTime {X : Type} {e : X → Word} {f : X → Word}
    (hf : polyTime e id f) : polyTime e id (fun x => pairWords (f x) []) := by
  exact NativePins.pairTime hf (PairPropagationWords.PlanTiming.constantTime e [])

private theorem entryTime {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => entryWord (f x) (g x)) :=
  RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hf hg)

private theorem packetTime {prepare : Word → Word} (ht : polyTime id id prepare) :
    polyTime separatePair id (packet prepare) := by
  have h := polyTime_comp TopicsUA.CSP.pairWords_polyTime ht
  have hk := appendPacketTime (entryTime RetainedPair.secondTime
    (polyTime_comp h QueryDispatch.stripTime))
  exact keepIfTime hk (polyTime_comp h ReportBits.headTime)

/-- Eagerly construct only local preparations; no query is issued while
forming the queue. A failed preparation contributes no packet, so a later
controller step can read exactly the next observable pin. -/
def queue (d : Nat) (prepare : Word → Word) (p : Word × Word) : Word :=
  NativePins.scan (ClassPinWords.splitPin d) (packet prepare) p

theorem queueTime (d : Nat) {prepare : Word → Word} (ht : polyTime id id prepare) :
    polyTime separatePair id (queue d prepare) :=
  NativePins.scanTime (ClassPinWords.splitPinTime d)
    (fun _ _ _ h => by rw [ClassPinWords.splitPin_sound h]; simp) (packetTime ht)

section Exact

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)

def entries (pins : List (Pin S.D (Fintype.card A))) : List Word :=
  pins.filterMap fun p => (preparePin S.vars S.tables p).map fun r =>
    entryWord (writePin (pinIndex number p)) (writePrepared (preparedRecord number S r))

theorem queue_exact {prepare : Word → Word}
    (pins : List (Pin S.D (Fintype.card A)))
    (h : ∀ p ∈ pins,
      prepare (pairWords (frameWord number S) (writePin (pinIndex number p))) =
        writeOptional writePrepared ((preparePin S.vars S.tables p).map (preparedRecord number S))) :
    queue (Fintype.card A) prepare (frameWord number S, writeList writePin
      (pins.map (pinIndex number))) = recordStream (entries number S pins) := by
  unfold queue
  rw [NativePins.scan_exact (ClassPinWords.splitPin _) (packet prepare) writePin writePin
    (fun p => ClassPinWords.splitPin_exact p) _ _]
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.flatMap_cons] at hs ⊢
    rw [hs]
    unfold packet
    rw [hp]
    cases hprep : preparePin S.vars S.tables p <;> simp [entries, hprep, writeOptional,
      QueryDispatch.strip, RetainedPair.nextArgument, recordStream, List.flatMap_cons]

end Exact

/-- The component queue packet retains the input root, original variable
ordinals, projected frame and ordered prepared pin queue. -/
def componentEntry (root positions frame pending : Word) : Word :=
  separatePair (root, separatePair (positions, separatePair (frame,pending)))

private def componentBody (d : Nat) (pins prepare : Word → Word)
    (p : Word × Word × Word) : Word :=
  let pending := queue d prepare (p.2.2, pins p.2.2)
  if pending.headD false then pairWords (componentEntry p.1 p.2.1 p.2.2 pending) [] else []

private theorem componentBodyTime (d : Nat) {pins prepare : Word → Word}
    (hPins : polyTime id id pins) (hPrep : polyTime id id prepare) :
    polyTime NativePins.encodeCtx id (componentBody d pins prepare) := by
  have hQueue := NativePins.scanApplyTime NativePins.ctxLastTime
    (polyTime_comp NativePins.ctxLastTime hPins) (queueTime d hPrep)
  have hInner := entryTime NativePins.ctxLastTime hQueue
  have hFields := entryTime NativePins.ctxMiddleTime hInner
  have hPacket := appendPacketTime (entryTime NativePins.ctxFirstTime hFields)
  exact keepIfTime hPacket (polyTime_comp hQueue ReportBits.headTime)

private def componentPacket (d : Nat) (component pins prepare : Word → Word)
    (p : Word × Word) : Word :=
  NativePins.withContext
    (fun p => QueryDispatch.strip (component (pairWords p.1 p.2))) Prod.snd
    (componentBody d pins prepare) p

private theorem componentPacketTime (d : Nat) {component pins prepare : Word → Word}
    (hComp : polyTime id id component) (hPins : polyTime id id pins)
    (hPrep : polyTime id id prepare) :
    polyTime separatePair id (componentPacket d component pins prepare) := by
  have hResult := polyTime_comp (polyTime_comp TopicsUA.CSP.pairWords_polyTime hComp)
    QueryDispatch.stripTime
  exact NativePins.withContextTime hResult RetainedPair.secondTime (componentBodyTime d hPins hPrep)

/-- Form the initial queue of nonempty prepared class-pin components
in the exact reference root order. -/
def components (d : Nat) (ops : Operations) (input : Word) : Word :=
  NativePins.scan UnaryField.split (componentPacket d ops.component ops.pins ops.prepare)
    (input, ops.roots input)

theorem componentsTime (d : Nat) (ops : Operations)
    (hRoots : polyTime id id ops.roots) (hComp : polyTime id id ops.component)
    (hPins : polyTime id id ops.pins) (hPrep : polyTime id id ops.prepare) :
    polyTime id id (components d ops) := by
  have hScan := NativePins.scanTime UnaryField.splitTime
    (fun _ _ _ h => by rw [UnaryField.split_sound h]; simp)
    (componentPacketTime d hComp hPins hPrep)
  exact NativePins.scanApplyTime idTime hRoots hScan

private theorem entryWord_nonempty (p s : Word) : (entryWord p s).length ≠ 0 := by
  rw [entryWord, TopicsUA.CSP.separatePair_length]
  omega

private theorem head_stream_entries {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (pins : List (Pin S.D (Fintype.card A))) :
    (recordStream (entries number S pins)).headD false =
      !(entries number S pins).isEmpty := by
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    cases hprep : preparePin S.vars S.tables p with
    | none => simpa only [entries, List.filterMap_cons_none, hprep, Option.map_none] using ih
    | some r =>
      let e := entryWord (writePin (pinIndex number p)) (writePrepared (preparedRecord number S r))
      have h : e.length ≠ 0 := entryWord_nonempty _ _
      have hEntries : entries number S (p :: ps) = e :: entries number S ps := by
        simp only [entries, List.filterMap_cons, hprep, Option.map_some]
        rfl
      rw [hEntries]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp [recordStream, TimeModelSpec.pairWords, hn, List.replicate_succ]

section ComponentsExact

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)

def componentEntries : List Word :=
  (componentRoots S).filterMap fun root =>
    let C := testComponent S root
    let ready := entries number C (orderedPins C (Fintype.card A))
    if ready.isEmpty then none else
      some (componentEntry (unary (S.vars.idxOf root))
        (writePositionList (componentRecord number S root).1)
        (frameWord number C) (recordStream ready))

theorem components_exact (ops : Operations) {k : Nat} (exactOps : ops.Exact (w := w) number k)
    (hS : arityBounded k S) :
    components (Fintype.card A) ops (frameWord number S) =
      recordStream (componentEntries number S) := by
  obtain ⟨hRoots,hComp,_,_,_⟩ := exactOps S hS
  unfold components
  rw [hRoots]
  unfold writePositionList rootOrdinals
  rw [NativePins.scan_exact UnaryField.split _ unary unary UnaryField.split_exact]
  rw [List.flatMap_map]
  unfold componentEntries
  generalize componentRoots S = roots
  induction roots with
  | nil => rfl
  | cons root roots ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    rw [ih]
    let C := testComponent S root
    have hC : arityBounded k C := (FrameEncoding.componentShape S root k hS).1
    obtain ⟨_,_,hPins,hPrep,_⟩ := exactOps C hC
    unfold componentPacket
    have hCtx :
        QueryDispatch.strip (ops.component
          (pairWords (frameWord number S) (unary (S.vars.idxOf root)))) =
          pairWords (writePositionList (componentRecord number S root).1) (frameWord number C) := by
      rw [hComp root]
      rfl
    have h := NativePins.withContext_exact
      (fun p : Word × Word => QueryDispatch.strip (ops.component (pairWords p.1 p.2)))
      Prod.snd (componentBody (Fintype.card A) ops.pins ops.prepare)
      (frameWord number S, unary (S.vars.idxOf root))
      (writePositionList (componentRecord number S root).1) (frameWord number C) hCtx
    rw [h]
    unfold componentBody
    rw [hPins]
    unfold pinIndices
    rw [queue_exact _ _ _ hPrep]
    dsimp only
    rw [head_stream_entries]
    cases he : (entries number C (orderedPins C (Fintype.card A))).isEmpty <;>
      simp [C, recordStream]

end ComponentsExact

section Native

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

/-- Use the accepted implementations of all bank calls. -/
noncomputable def nativeOperations (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) : Operations :=
  ⟨ClassPinScopeReachWords.componentRootsWord, nativeComponent number w k,
    NativePins.call number w, NativePrepare.call number w k, nativeRepin number w k⟩

set_option maxHeartbeats 800000 in
theorem nativeOperations_exact (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    (nativeOperations number w k).Exact (w := w) number k := by
  intro S hS
  dsimp only [nativeOperations]
  refine ⟨ClassPinScopeReachWords.componentRootsWord_exact number S,
    nativeComponent_exact number w k S hS, NativePins.exact_frame number S, ?_, ?_⟩
  · intro p _
    exact NativePrepare.exact_frame number w k S hS p
  · intro p _
    exact nativeRepin_exact number w k S hS p

theorem nativeComponentsTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    polyTime id id (components (Fintype.card A) (nativeOperations number w k)) :=
  componentsTime _ _ ClassPinScopeReachWords.componentRootsWord_time
    (nativeComponent_time number w k) (NativePins.time number w) (NativePrepare.time number w k)

end Native

section SilentPrep

open ConsistencyStageSpec

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem scanClassPins_filter_prepared (S : Frame.{u,0} w) (d root : Nat)
    (pins : List (Pin S.D d)) (seen : PinCache S) :
    scanClassPins S d root pins seen =
      scanClassPins S d root (pins.filter fun p => (preparePin S.vars S.tables p).isSome) seen := by
  induction pins generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    cases hp : preparePin S.vars S.tables p with
    | none => simpa [List.filter_cons, hp, scanClassPins] using ih seen
    | some rec =>
      simp only [List.filter_cons, hp, Option.isSome_some, ite_true, scanClassPins]
      congr 1
      funext pair
      obtain ⟨ok, next⟩ := pair
      congr 1
      funext _
      cases ok
      · rfl
      · exact ih next

private theorem entries_empty_iff (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (pins : List (Pin S.D (Fintype.card A))) :
    entries number S pins = [] ↔ pins.filter (fun p => (preparePin S.vars S.tables p).isSome) = [] := by
  induction pins with
  | nil => simp [entries]
  | cons p ps ih =>
    cases hp : preparePin S.vars S.tables p with
    | none => simp [entries, hp]
    | some p => simp [entries, hp]

theorem scanComponents_filter_prepared (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (roots : List S.Variable) :
    scanComponents S roots =
      scanComponents S (roots.filter fun root =>
        !(entries number (testComponent S root)
          (orderedPins (testComponent S root) (Fintype.card A))).isEmpty) := by
  induction roots with
  | nil => rfl
  | cons root roots ih =>
    let C := testComponent S root
    let d := Fintype.card A
    cases h : (entries number C (orderedPins C d)).isEmpty with
    | false =>
      simp only [List.filter_cons, show (entries number (testComponent S root)
        (orderedPins (testComponent S root) (Fintype.card A))).isEmpty = false from h,
        Bool.not_false, ite_true, scanComponents]
      congr 1
      funext q
      cases q
      · exact ih
      · rfl
    | true =>
      have hempty : (orderedPins C d).filter (fun p => (preparePin C.vars C.tables p).isSome) = [] :=
        (entries_empty_iff number C _).mp (List.isEmpty_iff.mp h)
      have hscan : scanClassPins C d (S.vars.idxOf root) (orderedPins C d) [] = pure none := by
        rw [scanClassPins_filter_prepared, hempty]
        rfl
      simp only [List.filter_cons, show (entries number (testComponent S root)
        (orderedPins (testComponent S root) (Fintype.card A))).isEmpty = true from h,
        Bool.not_true, Bool.false_eq_true, ite_false, scanComponents]
      change (scanClassPins C d (S.vars.idxOf root) (orderedPins C d) []).bind _ = _
      rw [hscan]
      exact ih

end SilentPrep

end TopicsUA.CSP.ConsistencyStage.ClassPinQueue

namespace TopicsUA.CSP.ConsistencyStage.ClassPinWork

open ClassPinPreparationWords ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncoding
open FrameEncodingSpec (frameReply)
open TimeModelSpec (Word unary pairWords separatePair polyTime decisionBit)
open FrameWordScans (polyTime_comp)
open PairPropagationWords.PlanTiming (keepIfTime)

universe u

set_option backward.isDefEq.respectTransparency false

private def queryPrefix : Word → Option Word
  | [true,true] => some []
  | _ => none

private def needsClosure (route : Word) : Bool :=
  (BoundedPrefix.reply 2 queryPrefix route).headD false

private theorem needsClosureTime : polyTime id decisionBit needsClosure := by
  have h : polyTime id id (BoundedPrefix.reply 2 queryPrefix) := by
    apply BoundedPrefix.time 2 0
    intro used answer _ hr
    unfold queryPrefix at hr
    split at hr <;> simp_all
  exact polyTime_comp h ReportBits.headTime

private theorem needsClosure_hit (b : Bool) : needsClosure [false,b] = false := by
  cases b <;> rfl

private theorem needsClosure_singleton (b : Bool) : needsClosure [true,false,b] = false := by
  cases b <;> rfl

private theorem needsClosure_query : needsClosure [true,true] = true := rfl

/-- Package the cache key and routing bit together with the closure packet
and a success-tagged raw query. The last two fields are present only on
nontrivial cache misses. -/
def workWord (key route closure raw : Word) : Word :=
  separatePair (key, separatePair (route, separatePair (closure,raw)))

/-- Prepare the next visible event of a class pin. The first input field is
the prepared pin paired with its chosen token, and the second is the cache.
Closure work happens only on the nontrivial miss branch. -/
def work (repin cap : Word → Word) (p : Word × Word) : Word :=
  let packed := repin p.1
  let route := ClassPinReplay.pinRoute (packed,p.2)
  let closure := if needsClosure route then cap p.1 else []
  let raw := if needsClosure route then ClassPinReplay.rawCandidate (ClassPinReplay.resultBody packed) else []
  workWord (ClassPinReplay.resultKey packed) route closure raw

private theorem opaquePairTime {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => separatePair (f x,g x)) :=
  RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hf hg)

theorem workTime {repin cap : Word → Word} (hr : polyTime id id repin)
    (hc : polyTime id id cap) : polyTime separatePair id (work repin cap) := by
  have hArg := ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)
  have hPack := polyTime_comp hArg hr
  have hRoute := polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      hPack RetainedPair.secondTime) ClassPinReplay.pinRouteTime
  have hClosure := keepIfTime (polyTime_comp hArg hc) (polyTime_comp hRoute needsClosureTime)
  have hRaw := keepIfTime
    (polyTime_comp (polyTime_comp hPack ClassPinReplay.resultBodyTime) ClassPinReplay.rawCandidateTime)
    (polyTime_comp hRoute needsClosureTime)
  have h := opaquePairTime (polyTime_comp hPack ClassPinReplay.resultKeyTime)
    (opaquePairTime hRoute (opaquePairTime hClosure hRaw))
  exact h

section Native

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

noncomputable def native (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    Word × Word → Word :=
  work (nativeRepin number w k) (ClassPinWords.repinCapWord number w k)

theorem nativeTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime separatePair id (native number w k) :=
  workTime (nativeRepin_time number w k) (ClassPinWords.repinCapWordTime number w k)

theorem native_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) {k : Nat}
    (hS : arityBounded k S) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (prep : preparePin S.vars S.tables p = some r)
    (a : S.D r.tested.val) (seen : PinCache S) :
    let q := r.repin a
    let C := S.retained (fun x : q.retained => x.val) q.tables
    let key := CacheEncoding.queryWord S number q
    native number w k
        (pairWords (writePrepared (preparedRecord number S r)) (unary (number a.val).val),
          ClassPinReplay.encodeCache number S seen) =
      match seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q) with
      | some hit => workWord key [false,hit.2] [] []
      | none =>
        if q.singletonOnly then workWord key [true,false,q.reply (fun _ => false)] [] [] else
          workWord key [true,true] (ConsistencyTableWordsSpec.capResult number C q.caps)
            (frameReply ((FiniteDecisionSpec.queryFrame S q).map (frameWord number))) := by
  dsimp only
  unfold native work
  rw [nativeRepin_exact number w k S hS p r prep a]
  dsimp only
  rw [ClassPinReplay.pinRoute_repin, ClassPinReplay.resultKey_exact]
  change workWord (CacheEncoding.queryWord S number (r.repin a)) _ _ _ = _
  cases h : seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 (r.repin a)) with
  | some hit =>
    simp only [needsClosure_hit, Bool.false_eq_true, ite_false]
  | none =>
    by_cases hs : (r.repin a).singletonOnly
    · simp only [hs, ite_true, needsClosure_singleton, Bool.false_eq_true, ite_false]
    · simp only [hs, ite_false, needsClosure_query, ite_true]
      rw [ClassPinWords.repinCapWord_exact number S hS p r prep a,
        ClassPinReplay.rawCandidate_repin number S r a hs]

open scoped BigOperators

theorem native_closure_observations (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {k : Nat} (hS : arityBounded k S) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (prep : preparePin S.vars S.tables p = some r)
    (a : S.D r.tested.val) :
    let q := r.repin a
    let C := S.retained (fun x : q.retained => x.val) q.tables
    PairStage.capObservations (ClassPinWords.repinCapWord number w k
        (pairWords (writePrepared (preparedRecord number S r)) (unary (number a.val).val))) =
      ConsistencyStageSpec.eventObservations (w := w) number
        (.closure (C.vars.map fun x => (C.values x).filterMap fun b =>
          if b ∈ q.caps x then some b.val else none)
          (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (q.caps x))))
          (∑ x, (q.caps x).card ^ m)) := by
  dsimp only
  rw [ClassPinWords.repinCapWord_exact number S hS p r prep a, PairStage.capObservations_exact]
  rfl

end Native
end TopicsUA.CSP.ConsistencyStage.ClassPinWork

namespace TopicsUA.CSP.ConsistencyStage

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word)

universe u

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

/-- The raw frame at each oracle occurrence, in order. Occurrences with the
same frame remain distinct. -/
def queryFrames : Log w → List (Frame.{u,0} w)
  | [] => []
  | .query raw _ :: tail => raw :: queryFrames tail
  | _ :: tail => queryFrames tail

private theorem script_queryReplies {X : Type*} (script : Script w X)
    (call : Frame.{u,0} w → Bool) :
    queryReplies (script.run call).2 = (queryFrames (script.run call).2).map call := by
  induction script with
  | done x => rfl
  | observe event localEvent next ih =>
    cases event with
    | query raw b => exact (localEvent raw b rfl).elim
    | _ => exact ih
  | ask raw next ih =>
    change call raw :: queryReplies ((next (call raw)).run call).2 =
      call raw :: (queryFrames ((next (call raw)).run call).2).map call
    rw [ih]

variable [Fintype A] [LinearOrder A]

theorem referenceLog_queryReplies (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) :
    queryReplies (referenceLog data S call) = (queryFrames (referenceLog data S call)).map call := by
  have h := script_queryReplies (stageScript data S) call
  simpa only [stageScript_run] using h

/-- The callback is applied to each emitted raw frame. This gives the exact
ordered run used in a recursive invocation, for any callback. -/
theorem referenceRun_of_rawQueryFrames
    (data : FixedData w) (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    (replies : Nat → Bool)
    (agrees : ∀ i raw, (queryFrames (referenceLog data S call))[i]? = some raw →
      replies i = call raw) :
    referenceRun data S replies = (referenceOutcome data S call, referenceLog data S call) := by
  apply referenceRun_of_replyPrefix
  intro i b h
  rw [referenceLog_queryReplies, List.getElem?_map] at h
  cases queried : (queryFrames (referenceLog data S call))[i]? with
  | none => simp [queried] at h
  | some raw =>
    simp only [queried, Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact agrees i raw queried

end TopicsUA.CSP.ConsistencyStage

namespace TopicsUA.CSP.ConsistencyStage.WeakenedQueue

open FiniteDecisionSpec
open FrameEncodingSpec (writeList writeRecord frameWord recordOf)
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp recordStream)
open TimeModelSpec (Word unary readUnary pairWords separatePair polyTime)
open PairPropagationWords.PlanTiming (idTime constantTime)
open FrameEncoding.RetainedPair (fanout secondTime)
open private ClassPinPreparationWords.NativePrepare.countAloneTime
  ClassPinPreparationWords.NativePins.scanApplyTime ClassPinPreparationWords.NativePins.pairTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

universe u

private def frameCount (word : Word) : Nat := ((readUnary word).map Prod.fst).getD 0

private theorem ordinalListTime : polyTime id (writeList unary)
    (fun input : Word => List.range (frameCount input)) :=
  polyTime_comp ClassPinPreparationWords.NativePrepare.countAloneTime
    PairPropagationWords.OrderedScan.rangeUnaryListTime

/-- A weakened pin group has the original variable ordinal, original value
order, and already prepared cap packets for that variable. -/
def group (ordinal values pins : Word) : Word :=
  separatePair (ordinal, separatePair (values, pins))

private def groupPacket (readDomain prepare : Word × Word → Word) (p : Word × Word) : Word :=
  pairWords (group p.2 (FrameEncoding.QueryDispatch.strip (readDomain p)) (prepare p)) []

private theorem groupPacketTime {readDomain prepare : Word × Word → Word}
    (hDomain : polyTime separatePair id readDomain) (hPrepare : polyTime separatePair id prepare) :
    polyTime separatePair id (groupPacket readDomain prepare) := by
  have hValues := polyTime_comp hDomain FrameEncoding.QueryDispatch.stripTime
  have hFields := fanout hValues hPrepare
  have hBody : polyTime separatePair id (fun p : Word × Word =>
      separatePair (FrameEncoding.QueryDispatch.strip (readDomain p), prepare p)) :=
    reencode id (fun _ => rfl) (fun _ => rfl) hFields
  have hGroup : polyTime separatePair id (fun p => group p.2
      (FrameEncoding.QueryDispatch.strip (readDomain p)) (prepare p)) :=
    reencode id (fun _ => rfl) (fun _ => rfl) (fanout secondTime hBody)
  exact ClassPinPreparationWords.NativePins.pairTime hGroup (constantTime separatePair [])

def groups (readDomain prepare : Word × Word → Word) (entry : Word) : Word :=
  ClassPinPreparationWords.NativePins.scan ClassPinPreparationWords.UnaryField.split (groupPacket readDomain prepare)
    (entry, writeList unary (List.range (frameCount entry)))

theorem groupsTime {readDomain prepare : Word × Word → Word}
    (hDomain : polyTime separatePair id readDomain) (hPrepare : polyTime separatePair id prepare) :
    polyTime id id (groups readDomain prepare) := by
  have hList : polyTime id id (fun entry => writeList unary (List.range (frameCount entry))) :=
    reencode id (fun _ => rfl) (fun _ => rfl) ordinalListTime
  have h := ClassPinPreparationWords.NativePins.scanTime ClassPinPreparationWords.UnaryField.splitTime
    (fun _ _ _ h => by rw [ClassPinPreparationWords.UnaryField.split_sound h]; simp) (groupPacketTime hDomain hPrepare)
  exact ClassPinPreparationWords.NativePins.scanApplyTime idTime hList h

theorem groups_raw (readDomain prepare : Word × Word → Word) (entry : Word) :
    groups readDomain prepare entry =
      recordStream ((List.range (frameCount entry)).map fun i =>
        group (unary i) (FrameEncoding.QueryDispatch.strip (readDomain (entry, unary i)))
          (prepare (entry, unary i))) := by
  unfold groups
  rw [ClassPinPreparationWords.NativePins.scan_exact ClassPinPreparationWords.UnaryField.split (groupPacket readDomain prepare)
    unary unary (fun i => ClassPinPreparationWords.UnaryField.split_exact i) entry]
  simp [recordStream, groupPacket, List.flatMap_map]

section Exact

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)

private theorem frameCount_exact : frameCount (frameWord number S) = S.vars.length := by
  change frameCount (writeRecord (recordOf number S)) = _
  rw [frameCount, writeRecord, writeList, List.append_assoc, readUnary_encode]
  simp [recordOf]

omit [Fintype A] [LinearOrder A] in
private theorem variableOrder : S.vars.map S.vars.idxOf = List.range S.vars.length := by
  have nodup : S.vars.Nodup := Finset.sort_nodup _ _
  apply List.ext_getElem
  · simp
  · intro i l r
    have h : i < S.vars.length := by simpa using l
    simp only [List.getElem_map, List.getElem_range]
    exact nodup.idxOf_getElem i h

theorem groups_exact (readDomain prepare : Word × Word → Word) :
    groups readDomain prepare (frameWord number S) =
      recordStream (S.vars.map fun x =>
        let p := (frameWord number S, unary (S.vars.idxOf x))
        group p.2 (FrameEncoding.QueryDispatch.strip (readDomain p)) (prepare p)) := by
  rw [groups_raw, frameCount_exact, ← variableOrder]
  simp only [List.map_map, Function.comp_def]

end Exact
end TopicsUA.CSP.ConsistencyStage.WeakenedQueue

namespace TopicsUA.CSP.ConsistencyStage.CertifiedReplay

open FiniteDecisionSpec ConsistencyTableWordsSpec
open TimeModelSpec (Word unary polyTime separatePair)
open FrameEncodingSpec (frameWord writeList)
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (recordStream)
open ConsistencyTableWords.CapAssembly (pairFanoutTime)
open PairPropagationWords.PlanTiming (idTime)

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def initialFields (classes weakened entry nonlinear : Word) : Word :=
  separatePair (classes, separatePair (weakened, separatePair (entry, nonlinear)))

def weakenedEntries (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) : List Word :=
  S.vars.map fun x =>
    WeakenedQueue.group (unary (S.vars.idxOf x))
      (writeList unary ((S.values x).map fun a => (number a.val).val))
      (WeakenedFamily.pinRecords number (allWeakened S) x (S.values x))

def nonlinearResult (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) : Word :=
  match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
  | none => []
  | some p => capAtResult number S p.1 p.2

/-- Prepare the exact initial queues and terminal nonlinear candidate before
the chronological scan. This does not issue any recursive query. -/
theorem initialFields_native (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ run : Word → Word, polyTime id id run ∧
      ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
        run (frameWord number S) =
          initialFields (recordStream (ClassPinQueue.componentEntries number S))
            (recordStream (weakenedEntries number S))
            (frameWord number S) (nonlinearResult data number S) := by
  obtain ⟨prepare, prepareTime, prepareExact⟩ := WeakenedFamily.prepareFrame_native data number
  obtain ⟨nonlinear, nonlinearTime, nonlinearExact⟩ := TableControl.nonlinearEnd_native data number
  let d := Fintype.card A
  let k := data.arityBound
  let classes := ClassPinQueue.components d (ClassPinQueue.nativeOperations number w k)
  let domains := TableControl.selectDomain number w
  let weakened := WeakenedQueue.groups domains prepare
  let run := fun entry => initialFields (classes entry) (weakened entry) entry (nonlinear entry)
  have classesTime := ClassPinQueue.nativeComponentsTime number w k
  have weakenedTime := WeakenedQueue.groupsTime (TableControl.selectDomainTime number w) prepareTime
  have joined := pairFanoutTime classesTime
    (pairFanoutTime weakenedTime (pairFanoutTime idTime nonlinearTime))
  have time : polyTime id id run :=
    reencode (g := run) (eb := fun p : Word × Word × Word × Word =>
      initialFields p.1 p.2.1 p.2.2.1 p.2.2.2) id (fun _ => rfl) (fun _ => rfl) joined
  refine ⟨run, time, fun S shape => ?_⟩
  have hClasses : classes (frameWord number S) =
      recordStream (ClassPinQueue.componentEntries number S) :=
    ClassPinQueue.components_exact number S _ (ClassPinQueue.nativeOperations_exact number w k) shape
  have hWeakened : weakened (frameWord number S) = recordStream (weakenedEntries number S) := by
    dsimp only [weakened]
    rw [WeakenedQueue.groups_exact number S]
    unfold weakenedEntries
    apply congrArg recordStream
    apply List.map_congr_left
    intro x _
    simp only [domains, TableControl.selectDomain_exact, FrameEncoding.QueryDispatch.strip,
      FrameEncoding.RetainedPair.nextArgument, ite_true, Option.getD_some, prepareExact S x shape,
      WeakenedFamily.pinRecords]
  have hNonlinear : nonlinear (frameWord number S) = nonlinearResult data number S := by
    unfold nonlinearResult
    exact nonlinearExact S shape
  change initialFields (classes (frameWord number S)) (weakened (frameWord number S))
    (frameWord number S) (nonlinear (frameWord number S)) = _
  rw [hClasses, hWeakened, hNonlinear]

end TopicsUA.CSP.ConsistencyStage.CertifiedReplay

namespace TopicsUA.CSP.ConsistencyStage.ClassPinCompletion

open ClassPinPreparationWords ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncoding
open TimeModelSpec (Word unary separatePair polyTime)
open FrameWordScans (polyTime_comp)
open PairPropagationWords.PlanTiming (appendTime)
open private NativePrepare.testedField NativePrepare.testedFieldTime NativePrepare.testedField_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords

universe u

set_option backward.isDefEq.respectTransparency false

/-- Entry frame, component ordinal list, component frame, original failed
pin, and its complete chronological local reply list. -/
abbrev Input := Word × Word × Word × Word × Word

private def encode3 (p : Word × Word × Word) : Word := separatePair (p.1, separatePair p.2)
private def encode4 (p : Word × Word × Word × Word) : Word := separatePair (p.1, encode3 p.2)
def encode (p : Input) : Word := separatePair (p.1, encode4 p.2)

private theorem firstTime : polyTime encode id (fun p : Input => p.1) :=
  ScopeMask.pairFirst id encode4

private theorem secondTime : polyTime encode id (fun p : Input => p.2.1) :=
  polyTime_comp (ScopeMask.pairSecond id encode4) (ScopeMask.pairFirst id encode3)

private theorem thirdTime : polyTime encode id (fun p : Input => p.2.2.1) := by
  have ht := polyTime_comp (ScopeMask.pairSecond id encode4) (ScopeMask.pairSecond id encode3)
  have h := polyTime_comp ht (ScopeMask.pairFirst id separatePair)
  exact h

private theorem fourthTime : polyTime encode id (fun p : Input => p.2.2.2.1) := by
  have ht := polyTime_comp (ScopeMask.pairSecond id encode4) (ScopeMask.pairSecond id encode3)
  have hm := polyTime_comp ht (ScopeMask.pairSecond id separatePair)
  have h := polyTime_comp hm (ScopeMask.pairFirst id id)
  exact h

private theorem fifthTime : polyTime encode id (fun p : Input => p.2.2.2.2) := by
  have ht := polyTime_comp (ScopeMask.pairSecond id encode4) (ScopeMask.pairSecond id encode3)
  have hm := polyTime_comp ht (ScopeMask.pairSecond id separatePair)
  have h := polyTime_comp hm RetainedPair.secondTime
  exact h

/-- Construct a pointed cap on the original entry frame after the class
family replies. Tested values were read on the component frame, while
the actual domain change is made at the same variable's ambient index. -/
noncomputable def argument (d : Nat) (p : Input) : Word :=
  ClassPinWords.ambientOrdinal (NativePrepare.testedField d p.2.2.2.1, p.2.1) ++
    TableControl.replyMask d
      (ClassPinWords.testedDomain d (p.2.2.1,p.2.2.2.1) ++ p.2.2.2.2) ++ p.1

theorem argumentTime (d : Nat) : polyTime encode id (argument d) := by
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    (polyTime_comp fourthTime (NativePrepare.testedFieldTime d)) secondTime
  have hAmbient := polyTime_comp h ClassPinWords.ambientOrdinalTime
  have hDom := polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      thirdTime fourthTime) (ClassPinWords.testedDomainTime d)
  have hMask := polyTime_comp (appendTime hDom fifthTime) (TableControl.replyMaskTime d)
  exact appendTime (appendTime hAmbient hMask) firstTime

section Exact

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem argument_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (root : S.Variable) :
    let C := testComponent S root
    ∀ (r : FailedPin C.D (Fintype.card A)) (allowed : Finset (C.D r.tested.val)),
      argument (Fintype.card A) (frameWord number S,
        writePositionList (componentRecord number S root).1, frameWord number C,
        writePin (pinIndex number r.endpoint), (C.values r.tested.val).map fun a => decide (a ∈ allowed)) =
      ConsistencyTableWordsSpec.capAtInput number S r.tested.val.val allowed := by
  dsimp only
  intro r allowed
  let C := testComponent S root
  have ho := ClassPinWords.ambientOrdinal_exact (componentRecord number S root).1
    (C.vars.idxOf r.tested.val) (ClassPinWords.componentOrdinals_get number S root r.tested.val)
  simp only [argument, NativePrepare.testedField_exact, ClassPinWords.testedDomain_exact]
  change ClassPinWords.ambientOrdinal
      (unary (C.vars.idxOf r.tested.val), writePositionList (componentRecord number S root).1) ++
    TableControl.replyMask (Fintype.card A)
      (FrameEncodingSpec.writeList unary ((C.values r.tested.val).map (fun a => (number a.val).val)) ++
        (C.values r.tested.val).map (fun a => decide (a ∈ allowed))) ++ frameWord number S = _
  rw [ho, TableControl.replyMask_exact]
  rfl

theorem completion_native (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    ∃ run : Input → Word, polyTime encode id run ∧
      ∀ (S : Frame.{u,0} w) (root : S.Variable), arityBounded k S →
        let C := testComponent S root
        ∀ (r : FailedPin C.D (Fintype.card A)) (allowed : Finset (C.D r.tested.val)),
          run (frameWord number S, writePositionList (componentRecord number S root).1, frameWord number C,
            writePin (pinIndex number r.endpoint), (C.values r.tested.val).map fun a => decide (a ∈ allowed)) =
            ConsistencyTableWordsSpec.capAtResult number S r.tested.val.val allowed := by
  obtain ⟨cap, time, exactCap⟩ := ConsistencyTableWords.capAtTime w number k
  refine ⟨cap ∘ argument (Fintype.card A), polyTime_comp (argumentTime _) time, ?_⟩
  intro S root hs
  dsimp only
  intro r allowed
  change cap (argument (Fintype.card A) _) = _
  rw [argument_exact]
  exact exactCap S _ _ hs

end Exact
end TopicsUA.CSP.ConsistencyStage.ClassPinCompletion

namespace TopicsUA.CSP.ConsistencyStage.PhaseWire

open ConsistencyStageSpec
open TimeModelSpec (Word polyTime separatePair pairWords decisionBit)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open ConsistencyTableWords.CapAssembly (pairFanoutTime)
open PairPropagationWords.PlanTiming (appendTime constantTime keepIfTime idTime)
open TableControl.PairLeft (read time read_pair)
open ConsistencyTableWords.RecordOrdering (detach detachTime detach_exact)

set_option backward.isDefEq.respectTransparency false

/-- The phase emits a transition without its outer saved continuation. -/
def Standalone : Transition → Prop
  | .continue _ saved | .query _ saved => saved = []
  | .finish _ => True

def Canonical (run : Word → Word) : Prop :=
  ∀ input, ∃ result, run input = transitionWord result ∧ Standalone result

private theorem headTrueTime : polyTime id decisionBit (fun input : Word => input.headD true) := by
  have emptyTime : polyTime (id : Word → Word) decisionBit List.isEmpty := by
    apply reencode (eb := (id : Word → Word)) (g := List.isEmpty) (ed := decisionBit)
      (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.RankSummary.finiteBitPolyTime 1 List.isEmpty false ?_)
    intro input h
    cases input <;> simp_all
  have h := PairStage.combineTime (· || ·) emptyTime ClassPinPreparationWords.ReportBits.headTime
  apply reencode (eb := decisionBit) (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases input <;> rfl

def asks (input : Word) : Bool :=
  !input.headD true && input.tail.headD false

theorem asksTime : polyTime id decisionBit asks :=
  PairStage.combineTime (fun a b => !a && b) headTrueTime
    (polyTime_comp PairStage.tailTime ClassPinPreparationWords.ReportBits.headTime)

def observes (input : Word) : Bool :=
  !input.headD true && !input.tail.headD true

theorem observesTime : polyTime id decisionBit observes :=
  PairStage.combineTime (fun a b => !a && !b) headTrueTime
    (polyTime_comp PairStage.tailTime headTrueTime)

def useReply : Transition → Bool
  | .query .. => true
  | _ => false

@[simp] theorem asks_word (t : Transition) : asks (transitionWord t) = useReply t := by
  cases t <;> rfl

private def nextState (rawCursor : Word) : Word :=
  pairWords (read rawCursor) (true :: detach rawCursor)

private theorem nextStateTime : polyTime id id nextState := by
  have tail := appendTime (constantTime id [true]) detachTime
  exact polyTime_comp (pairFanoutTime time tail) TopicsUA.CSP.pairWords_polyTime

def saved (isQuery : Bool) (rawCursor : Word) : Word :=
  (if isQuery then [true, true] else [false, true, false]) ++ nextState rawCursor

theorem savedTime (isQuery : Bool) : polyTime id id (saved isQuery) :=
  appendTime (constantTime id _) nextStateTime

theorem saved_exact (isQuery : Bool) (cursor : ContinuationWire.Cursor) :
    saved isQuery (ContinuationWire.cursorArgument cursor) = ContinuationWire.saved isQuery cursor := by
  obtain ⟨entry, i, history⟩ := cursor
  unfold saved nextState ContinuationWire.cursorArgument ContinuationWire.saved
  rw [read_pair, detach_exact]
  cases isQuery <;>
    simp [observeWord, suspendWord, saveCursor, TimeModelSpec.unary, List.replicate_succ]

def attach (p : Word × Word) : Word :=
  p.2 ++ ((if observes p.2 then saved false p.1 else []) ++
    (if asks p.2 then saved true p.1 else []))

theorem attachTime : polyTime separatePair id attach := by
  have left := pairFirst (id : Word → Word) (id : Word → Word)
  have right := pairSecond (id : Word → Word) (id : Word → Word)
  exact appendTime right (appendTime
    (keepIfTime (polyTime_comp (g := saved false) left (savedTime false)) (polyTime_comp right observesTime))
    (keepIfTime (polyTime_comp (g := saved true) left (savedTime true)) (polyTime_comp right asksTime)))

def withSaved (rawCursor : Word) : Transition → Transition
  | .continue os _ => .continue os (saved false rawCursor)
  | .query raw _ => .query raw (saved true rawCursor)
  | .finish out => .finish out

theorem attach_exact (rawCursor : Word) {action : Transition} (h : Standalone action) :
    attach (rawCursor, transitionWord action) = transitionWord (withSaved rawCursor action) := by
  cases action with
  | «continue» os continuation =>
    change continuation = [] at h
    subst continuation
    simp [attach, observes, asks, transitionWord, OracleDriverSpec.transitionWord, withSaved]
  | query raw continuation =>
    change continuation = [] at h
    subst continuation
    simp [attach, observes, asks, transitionWord, OracleDriverSpec.transitionWord, withSaved]
  | finish result => simp [attach, observes, asks, transitionWord, withSaved]

noncomputable def decoded {emit : Word → Word} (shape : Canonical emit) (input : Word) :
    Transition := Classical.choose (shape input)

theorem decoded_word {emit : Word → Word} (shape : Canonical emit) (input : Word) :
    emit input = transitionWord (decoded shape input) := (Classical.choose_spec (shape input)).1

theorem decoded_standalone {emit : Word → Word} (shape : Canonical emit) (input : Word) :
    Standalone (decoded shape input) := (Classical.choose_spec (shape input)).2

noncomputable def action {emit : Word → Word} (shape : Canonical emit) (p : Word × Word) :
    Transition := withSaved p.1 (decoded shape p.2)

/-- The typed transition is the exact output of the native writer. The
controller's observation or query becomes resumable using the retained cursor. -/
theorem actionTime {emit : Word → Word} (shape : Canonical emit)
    (time : polyTime id id emit) : polyTime separatePair transitionWord (action shape) := by
  have prep : polyTime separatePair separatePair (fun p : Word × Word => (p.1, emit p.2)) :=
    pairFanoutTime (pairFirst id id) (polyTime_comp (pairSecond id id) time)
  have h := polyTime_comp prep attachTime
  apply reencode (eb := (id : Word → Word)) (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  change transitionWord (action shape p) = attach (p.1, emit p.2)
  rw [decoded_word shape p.2, attach_exact p.1 (decoded_standalone shape p.2)]
  rfl

universe u

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A} [Fintype A] [LinearOrder A]

def nextAction (number : A ≃ Fin (Fintype.card A)) : Script w (Outcome w) → Transition
  | .done out => .finish (outcomeWord number out)
  | .ask raw _ => .query (rawQueryWord number raw) []
  | .observe event _ _ => .continue (eventObservations number event) []

@[simp] theorem nextAction_standalone (number : A ≃ Fin (Fintype.card A))
    (script : Script w (Outcome w)) : Standalone (nextAction number script) := by
  cases script <;> trivial

theorem action_exact {emit : Word → Word} (shape : Canonical emit) {state : Word}
    (number : A ≃ Fin (Fintype.card A)) {script : Script w (Outcome w)}
    (correct : emit state = transitionWord (nextAction number script))
    (entry : Word) (cursor : Nat) (history : Word) :
    action shape (ContinuationWire.cursorArgument (entry, cursor, history), state) =
      render number entry cursor history script := by
  have h : decoded shape state = nextAction number script :=
    transitionWord_injective ((decoded_word shape state).symm.trans correct)
  unfold action
  rw [h]
  cases script <;> simp [nextAction, withSaved, saved_exact, render, ContinuationWire.saved]

end TopicsUA.CSP.ConsistencyStage.PhaseWire

namespace TopicsUA.CSP.ConsistencyStage.PhaseWire

open ConsistencyStageSpec
open TimeModelSpec (Word polyTime separatePair decisionBit)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open ConsistencyTableWords.CapAssembly (pairFanoutTime)
open PairPropagationWords.PlanTiming (appendTime constantTime idTime)
open TableControl.PairLeft (read time read_pair)
open ConsistencyTableWords.RecordOrdering (detach detachTime detach_exact)

set_option backward.isDefEq.respectTransparency false

def classState (body : Word) : Word := false :: body
def familyState (body : Word) : Word := true :: false :: body
def weakenedState (body : Word) : Word := true :: true :: body

private def isClass (state : Word) : Bool := !state.headD true

private def isFamily (state : Word) : Bool := state.headD false && !(state.tail.headD true)

private def isWeakened (state : Word) : Bool := state.headD false && state.tail.headD false

private theorem isClassTime : polyTime id decisionBit isClass :=
  PairStage.combineTime (fun a _ => !a) headTrueTime headTrueTime

private theorem isFamilyTime : polyTime id decisionBit isFamily :=
  PairStage.combineTime (fun a b => a && !b) ClassPinPreparationWords.ReportBits.headTime
    (polyTime_comp PairStage.tailTime headTrueTime)

private theorem isWeakenedTime : polyTime id decisionBit isWeakened :=
  PairStage.combineTime (· && ·) ClassPinPreparationWords.ReportBits.headTime
    (polyTime_comp PairStage.tailTime ClassPinPreparationWords.ReportBits.headTime)

private def choosePhase {X : Type} (body : X → Word)
    (classes family weakened : X → Word) (fallback : Word) (input : X) : Word :=
  if isClass (body input) then classes input
  else if isFamily (body input) then family input
  else if isWeakened (body input) then weakened input else fallback

private theorem choosePhaseTime {X : Type} {encoding : X → Word} {body : X → Word}
    {classes family weakened : X → Word} {fallback : Word}
    (view : polyTime encoding id body) (a : polyTime encoding id classes)
    (b : polyTime encoding id family) (c : polyTime encoding id weakened) :
    polyTime encoding id (choosePhase body classes family weakened fallback) :=
  TableControl.wordIfTime (polyTime_comp (g := isClass) view isClassTime) a
    (TableControl.wordIfTime (polyTime_comp (g := isFamily) view isFamilyTime) b
      (TableControl.wordIfTime (polyTime_comp (g := isWeakened) view isWeakenedTime) c (constantTime encoding fallback)))

/-- Route to the current phase's next observation, request, or terminal result. -/
def emit (classes family weakened : Word → Word) : Word → Word :=
  choosePhase id (classes ∘ List.tail) (family ∘ List.tail ∘ List.tail)
    (weakened ∘ List.tail ∘ List.tail) (transitionWord (.finish [false, false]))

@[simp] theorem emit_class (classes family weakened : Word → Word) (body : Word) :
    emit classes family weakened (classState body) = classes body := rfl

@[simp] theorem emit_family (classes family weakened : Word → Word) (body : Word) :
    emit classes family weakened (familyState body) = family body := rfl

@[simp] theorem emit_weakened (classes family weakened : Word → Word) (body : Word) :
    emit classes family weakened (weakenedState body) = weakened body := rfl

theorem emitTime {classes family weakened : Word → Word}
    (a : polyTime id id classes) (b : polyTime id id family) (c : polyTime id id weakened) :
    polyTime id id (emit classes family weakened) :=
  choosePhaseTime idTime (polyTime_comp PairStage.tailTime a)
    (polyTime_comp (polyTime_comp PairStage.tailTime PairStage.tailTime) b)
    (polyTime_comp (polyTime_comp PairStage.tailTime PairStage.tailTime) c)

theorem emit_canonical {classes family weakened : Word → Word}
    (a : Canonical classes) (b : Canonical family) (c : Canonical weakened) :
    Canonical (emit classes family weakened) := by
  intro input
  match input with
  | [] | [true] => exact ⟨.finish [false, false], rfl, trivial⟩
  | false :: body => exact a body
  | true :: false :: body => exact b body
  | true :: true :: body => exact c body

def moveInput (p : Bool × Word) : Word := separatePair ([p.1], p.2)

def move (classes family weakened : Bool × Word → Word) : Bool × Word → Word :=
  choosePhase Prod.snd (fun p => classes (p.1, p.2.tail))
    (fun p => familyState (family (p.1, p.2.tail.tail)))
    (fun p => weakenedState (weakened (p.1, p.2.tail.tail))) []

@[simp] theorem move_class (classes family weakened : Bool × Word → Word) (reply : Bool) (body : Word) :
    move classes family weakened (reply, classState body) = classes (reply, body) := rfl

@[simp] theorem move_family (classes family weakened : Bool × Word → Word) (reply : Bool) (body : Word) :
    move classes family weakened (reply, familyState body) = familyState (family (reply, body)) := rfl

@[simp] theorem move_weakened (classes family weakened : Bool × Word → Word) (reply : Bool) (body : Word) :
    move classes family weakened (reply, weakenedState body) = weakenedState (weakened (reply, body)) := rfl

private theorem dropTagTime {drop : Word → Word} (h : polyTime id id drop) :
    polyTime moveInput moveInput (fun p : Bool × Word => (p.1, drop p.2)) := by
  have bit : polyTime moveInput decisionBit (Prod.fst : Bool × Word → Bool) :=
    pairFirst decisionBit id
  have payload := polyTime_comp (pairSecond decisionBit id) h
  exact pairFanoutTime bit payload

theorem moveTime {classes family weakened : Bool × Word → Word}
    (a : polyTime moveInput id classes) (b : polyTime moveInput id family)
    (c : polyTime moveInput id weakened) : polyTime moveInput id (move classes family weakened) := by
  have view : polyTime moveInput id (Prod.snd : Bool × Word → Word) := pairSecond decisionBit id
  have first := polyTime_comp (dropTagTime PairStage.tailTime) a
  have twice := dropTagTime (polyTime_comp PairStage.tailTime PairStage.tailTime)
  have second := appendTime (constantTime moveInput [true, false]) (polyTime_comp twice b)
  have third := appendTime (constantTime moveInput [true, true]) (polyTime_comp twice c)
  exact choosePhaseTime view first second third

/-- Feed the prepared queues and fallback frame to their chronological banks. -/
def start (classes weakened : Word × Word × Word → Word) (input : Word) : Word :=
  let rest := detach input
  let args := detach rest
  let entry := read args
  let nonlinear := detach args
  classes (entry, read input, weakenedState (weakened (read rest, entry, nonlinear)))

theorem startTime {classes weakened : Word × Word × Word → Word}
    (a : polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2)) id classes)
    (b : polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2)) id weakened) :
    polyTime id id (start classes weakened) := by
  have rest := detachTime
  have args := polyTime_comp rest detachTime
  have entry := polyTime_comp args time
  have nonlinear := polyTime_comp args detachTime
  have weakTime := polyTime_comp (pairFanoutTime (polyTime_comp rest time)
    (pairFanoutTime entry nonlinear)) b
  have fallback := appendTime (constantTime id [true, true]) weakTime
  exact polyTime_comp (pairFanoutTime entry (pairFanoutTime time fallback)) a

theorem start_exact (classes weakened : Word × Word × Word → Word) (cl wk entry nonlinear : Word) :
    start classes weakened (CertifiedReplay.initialFields cl wk entry nonlinear) =
      classes (entry, cl, weakenedState (weakened (wk, entry, nonlinear))) := by
  simp [start, CertifiedReplay.initialFields, detach_exact, read_pair]

end TopicsUA.CSP.ConsistencyStage.PhaseWire

namespace TopicsUA.CSP.ConsistencyStage.WorkCapacity

open TimeModelSpec (Word unary polyTime separatePair pairWords unpairWords optionalPair decisionBit)
open Turing Turing.TM2.Stmt
open OracleDriver (ExactRun WordRoutine)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode runOptional)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open ConsistencyTableWords.CapAssembly (pairFanoutTime)
open PairPropagationWords.PlanTiming (idTime appendTime keepIfTime)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def countProgram : Bool → TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
  | false => push true (fun _ => false) (goto fun _ => true)
  | true =>
    pop false (fun _ bit => bit) <|
      branch Option.isSome
        (push true (fun _ => true) (load (fun _ => none) (goto fun _ => true)))
        halt

private abbrev countMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := countProgram

private def stock (input output : Word) : Bool → Word
  | false => input
  | true => output

private def config (phase : Option Bool) (input output : Word) : countMachine.Cfg :=
  ⟨phase, none, stock input output⟩

private theorem count_one (b : Bool) (input output : Word) :
    countMachine.step (config (some true) (b :: input) output) =
      some (config (some true) input (true :: output)) := by
  simp only [FinTM2.step, TM2.step, config, countMachine, countProgram, TM2.stepAux,
    stock, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
  congr 1
  congr 1
  funext k
  cases k <;> rfl

private theorem count_stop (output : Word) :
    countMachine.step (config (some true) [] output) = some (haltList countMachine output) := by
  simp only [FinTM2.step, TM2.step, config, countMachine, countProgram, TM2.stepAux,
    stock, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  congr 1
  change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
  congr 1
  funext k
  cases k <;> rfl

private theorem count_run (input output : Word) :
    ExactRun countMachine.step (config (some true) input output)
      (haltList countMachine (List.replicate input.length true ++ output))
      (input.length + 1) := by
  induction input generalizing output with
  | nil => exact ExactRun.one (count_stop output)
  | cons b input ih =>
    have path := (ExactRun.one (count_one b input output)).append (ih (true :: output))
    simpa [List.replicate_succ', List.append_assoc, Nat.add_comm, Nat.add_left_comm] using path

private theorem count_init (input : Word) :
    countMachine.step (initList countMachine input) =
      some (config (some true) input [false]) := by
  change some (TM2.Cfg.mk (some true) none _) = some _
  congr 1
  change TM2.Cfg.mk (some true) none _ = TM2.Cfg.mk (some true) none _
  congr 1
  funext k
  cases k <;> rfl

/-- Write the unary length by reading each input bit once. -/
noncomputable def lengthRoutine : WordRoutine id unary (List.length : Word → Nat) where
  code := {
    tm := countMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun input => {
      steps := input.length + 2
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        change ExactRun countMachine.step (initList countMachine input)
          (haltList countMachine (unary input.length)) _
        have path := (ExactRun.one (count_init input)).append (count_run input [false])
        simpa only [unary, Nat.add_comm 1 (input.length + 1), Nat.add_assoc] using path
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem lengthTime : polyTime (id : Word → Word) unary List.length :=
  ⟨lengthRoutine.code, ⟨lengthRoutine.finiteAlphabet⟩⟩

def exceeds (p : Word × Word) : Bool := decide (p.1.length < p.2.length)

theorem exceedsTime : polyTime separatePair decisionBit exceeds := by
  have capLength := polyTime_comp (pairFirst (id : Word → Word) id) lengthTime
  have bodyLength := polyTime_comp (pairSecond (id : Word → Word) id) lengthTime
  have unaryWire {a : Word × Word → Nat} (h : polyTime separatePair unary a) :
      polyTime separatePair id (unary ∘ a) :=
    reencode (eb := unary) (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h
  have lenFields := appendTime (unaryWire bodyLength) (unaryWire capLength)
  have compareTime := FrameEncoding.RetainedPair.forget FrameWordScans.compareIdentifiersTime
  have processed := polyTime_comp (polyTime_comp lenFields compareTime)
    (polyTime_comp FrameEncoding.QueryDispatch.stripTime ClassPinPreparationWords.ReportBits.headTime)
  apply reencode (eb := decisionBit) (id : Word × Word → Word × Word) (fun _ => rfl) ?_ processed
  rintro ⟨budget, body⟩
  change decisionBit (exceeds (budget, body)) =
    decisionBit ((FrameEncoding.QueryDispatch.strip
      (FrameWordScansSpec.compareIdentifiers (unary body.length ++ unary budget.length))).headD false)
  have countBudget : TimeModelSpec.readUnary (unary budget.length) = some (budget.length, []) := by
    simpa only [List.append_nil] using readUnary_encode budget.length []
  rw [FrameWordScansSpec.compareIdentifiers]
  change _ = decisionBit ((FrameEncoding.QueryDispatch.strip (FrameWordScansSpec.reply
    ((TimeModelSpec.readUnary (unary body.length ++ unary budget.length)).bind fun (i, tail) =>
      (TimeModelSpec.readUnary tail).bind fun p =>
        match p with
        | (j, []) => some (FrameWordScansSpec.orderCode (compare i j))
        | _ => none))).headD false)
  rw [readUnary_encode]
  simp only [Option.bind_some, countBudget]
  cases h : compare body.length budget.length with
  | eq =>
    have safe : ¬ budget.length < body.length := fun bad =>
      Ordering.noConfusion (h.symm.trans (Nat.compare_eq_gt.mpr bad))
    simp [exceeds, FrameWordScansSpec.reply, FrameWordScansSpec.orderCode, safe, FrameEncoding.QueryDispatch.strip,
      FrameEncoding.RetainedPair.nextArgument]
  | lt =>
    have safe : ¬ budget.length < body.length := fun bad =>
      Ordering.noConfusion (h.symm.trans (Nat.compare_eq_gt.mpr bad))
    simp [exceeds, FrameWordScansSpec.reply, FrameWordScansSpec.orderCode, safe, FrameEncoding.QueryDispatch.strip,
      FrameEncoding.RetainedPair.nextArgument]
  | gt =>
    have bad := Nat.compare_eq_gt.mp h
    simp [exceeds, FrameWordScansSpec.reply, FrameWordScansSpec.orderCode, bad, FrameEncoding.QueryDispatch.strip,
      FrameEncoding.RetainedPair.nextArgument]

def clamp (p : Word × Word) : Word := if exceeds p then [] else p.2

theorem clampTime : polyTime separatePair id clamp := by
  have notTime := PairStage.combineTime (fun a _ => !a) exceedsTime exceedsTime
  have h := keepIfTime (pairSecond (id : Word → Word) id) notTime
  apply reencode (eb := (id : Word → Word)) (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases h : exceeds p <;> simp [clamp, h]

def envelope (capacity work : Word) : Word := pairWords capacity work

def guarded (move : Word → Word) (input : Word) : Word :=
  ((unpairWords input).map fun p => envelope p.1 (clamp (p.1, move p.2))).getD []

theorem guardedTime {move : Word → Word} (time : polyTime id id move) :
    polyTime id id (guarded move) := by
  have left := pairFirst (id : Word → Word) id
  have right := polyTime_comp (pairSecond (id : Word → Word) id) time
  have clipped := polyTime_comp (pairFanoutTime left right) clampTime
  have pack := polyTime_comp (pairFanoutTime left clipped) TopicsUA.CSP.pairWords_polyTime
  have call := PairStage.optionalPairProjectTime pack
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime call

theorem guarded_envelope (move : Word → Word) (capacity work : Word) :
    guarded move (envelope capacity work) = envelope capacity (clamp (capacity, move work)) := by
  simp [guarded, envelope]

theorem guarded_exact (move : Word → Word) (capacity work : Word)
    (fits : (move work).length ≤ capacity.length) :
    guarded move (envelope capacity work) = envelope capacity (move work) := by
  rw [guarded_envelope]
  simp [clamp, exceeds, Nat.not_lt.mpr fits]

theorem guardIterate_exact (move : Word → Word) (capacity work : Word) (fuel : Nat)
    (fits : ∀ i, 0 < i → i ≤ fuel → (move^[i] work).length ≤ capacity.length) :
    ((guarded move)^[fuel]) (envelope capacity work) = envelope capacity (move^[fuel] work) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    · apply guarded_exact
      simpa only [Function.iterate_succ_apply'] using fits (fuel + 1) (Nat.zero_lt_succ _) le_rfl
    · exact fun i pos le => fits i pos (Nat.le_succ_of_le le)

private theorem clamp_length (capacity work : Word) : (clamp (capacity, work)).length ≤ capacity.length := by
  unfold clamp exceeds
  split
  · simp
  · rename_i negative
    simpa using negative

private theorem guardIterate_bound (move : Word → Word) (capacity work : Word) (i : Nat)
    (positive : 0 < i) :
    ∃ tail, ((guarded move)^[i]) (envelope capacity work) = envelope capacity tail ∧
      tail.length ≤ capacity.length := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  clear positive
  induction i with
  | zero =>
    exact ⟨_, by rw [Function.iterate_one, guarded_envelope], clamp_length capacity (move work)⟩
  | succ i ih =>
    obtain ⟨tail, eq, _⟩ := ih
    rw [Function.iterate_succ_apply', eq, guarded_envelope]
    exact ⟨_, rfl, clamp_length ..⟩

/-- A guarded evaluator has uniformly bounded work storage even when fed an
arbitrary malformed work word. Retained work copies count in the bound. -/
theorem guarded_iterate_size (move : Word → Word) (n : Nat) (input : Word) (i : Nat)
    (_hi : i ≤ n) :
    (((guarded move)^[i]) input).length ≤
      ((3 * Polynomial.X + 1 : Polynomial Nat).eval (n + input.length + 1)) := by
  cases i with
  | zero => simp; omega
  | succ i =>
    cases h : unpairWords input with
    | none =>
      have nilFixed : guarded move [] = [] := rfl
      rw [Function.iterate_succ_apply, show guarded move input = [] by simp [guarded, h],
        Function.iterate_fixed nilFixed]
      simp
    | some p =>
      obtain ⟨capacity, work⟩ := p
      have written : input = envelope capacity work := ((unpairWords_exact _ _ _).mp h).symm
      obtain ⟨tail, eq, hb⟩ := guardIterate_bound move capacity work (i + 1) (by omega)
      rw [written, eq]
      simp only [envelope, TopicsUA.CSP.pairWords_length, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega

end TopicsUA.CSP.ConsistencyStage.WorkCapacity

namespace TopicsUA.CSP.ConsistencyStage.WorkCapacity

open TimeModelSpec (Word unary polyTime separatePair)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode concatTime)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameEncoding.CountedWordLoop (encodeWith iterateEncodedTime)
open ConsistencyTableWords.CapAssembly (pairFanoutTime)
open PairPropagationWords.PlanTiming (appendTime constantTime)

private def unaryPair (p : Nat × Nat) : Word := separatePair (unary p.1, unary p.2)

private theorem unaryIdentityTime : polyTime unary unary (id : Nat → Nat) :=
  reencode unary (fun _ => rfl) (fun _ => rfl) PairPropagationWords.PlanTiming.idTime

private theorem unaryConstantTime (k : Nat) : polyTime unary unary (fun _ : Nat => k) :=
  reencode (eb := (id : Word → Word)) (g := fun _ : Nat => k) id (fun _ => rfl) (fun _ => rfl)
    (constantTime unary (unary k))

private theorem unaryFirstTime : polyTime unaryPair unary (Prod.fst : Nat × Nat → Nat) :=
  pairFirst unary unary

private theorem unarySecondTime : polyTime unaryPair unary (Prod.snd : Nat × Nat → Nat) :=
  pairSecond unary unary

private theorem unaryAsWord {X : Type} {input : X → Word} {f : X → Nat}
    (time : polyTime input unary f) :
    polyTime input id (unary ∘ f) :=
  reencode (eb := unary) (id : X → X) (fun _ => rfl) (fun _ => rfl) time

theorem addTime : polyTime unaryPair unary (fun p => p.1 + p.2) := by
  let routine := ReplyHistory.reverseRoutine
  have reverse : polyTime id id (List.reverse : Word → Word) :=
    ⟨routine.code, ⟨routine.finiteAlphabet⟩⟩
  have front := polyTime_comp (polyTime_comp (unaryAsWord unaryFirstTime) reverse) PairStage.tailTime
  have work := appendTime front (unaryAsWord unarySecondTime)
  apply reencode (eb := (id : Word → Word)) (g := fun p : Nat × Nat => p.1 + p.2)
    (id : Nat × Nat → Nat × Nat) (fun _ => rfl) ?_ work
  rintro ⟨a, b⟩
  simp [Function.comp_def, unary]
  rw [List.replicate_add, List.append_assoc]

private def addRepeated (p : Nat × Nat) : Nat × Nat := (p.1, p.2 + p.1)

private theorem addRepeatedTime : polyTime unaryPair unaryPair addRepeated := by
  have add := polyTime_comp
    (pairFanoutTime unarySecondTime unaryFirstTime) addTime
  have paired := pairFanoutTime unaryFirstTime add
  exact reencode (g := addRepeated) (id : Nat × Nat → Nat × Nat) (fun _ => rfl) (fun _ => rfl) paired

private theorem addRepeated_iterate (n : Nat) (p : Nat × Nat) :
    addRepeated^[n] p = (p.1, p.2 + n * p.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [addRepeated, Nat.succ_mul, Nat.add_assoc]

private theorem repeatedSize (n : Nat) (p : Nat × Nat) (i : Nat) (hi : i ≤ n) :
    (unaryPair (addRepeated^[i] p)).length ≤
      ((Polynomial.X + 1) ^ 2 : Polynomial Nat).eval (encodeWith unaryPair (n, p)).length := by
  let size := (encodeWith unaryPair (n,p)).length
  have hsize : size = n + 1 + (2 * (p.1 + 1) + (p.2 + 1) + 1) := by
    simp [size, encodeWith, unaryPair, TopicsUA.CSP.separatePair_length, unary]
    omega
  have hmul : i * p.1 ≤ size * size :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [addRepeated_iterate]
  have hsq : (size + 1)^2 = size * size + 2 * size + 1 := by ring
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ (size + 1)^2
  rw [hsq]
  simp [unaryPair, TopicsUA.CSP.separatePair_length, unary]
  omega

theorem mulTime : polyTime unaryPair unary (fun p => p.1 * p.2) := by
  have zero : polyTime unaryPair unary (fun _ : Nat × Nat => 0) := by
    apply reencode (eb := (id : Word → Word)) (g := fun _ : Nat × Nat => 0)
      (id : Nat × Nat → Nat × Nat) (fun _ => rfl) (fun _ => rfl) (constantTime unaryPair (unary 0))
  have start := pairFanoutTime unarySecondTime zero
  have setup : polyTime unaryPair (encodeWith unaryPair) (fun p => (p.1, p.2, 0)) := by
    have joined := appendTime (unaryAsWord unaryFirstTime)
      (reencode (eb := unaryPair) (id : Nat × Nat → Nat × Nat) (fun _ => rfl) (fun _ => rfl) start)
    exact reencode (ea := unaryPair) (ed := encodeWith unaryPair) (g := fun p => (p.1, p.2, 0))
      (id : Nat × Nat → Nat × Nat) (fun _ => rfl) (fun _ => rfl) joined
  have loop := iterateEncodedTime addRepeatedTime ((Polynomial.X + 1)^2) repeatedSize
  have output := polyTime_comp (polyTime_comp setup loop) unarySecondTime
  apply reencode (eb := unary) (g := fun p : Nat × Nat => p.1 * p.2)
    (id : Nat × Nat → Nat × Nat) (fun _ => rfl) ?_ output
  intro p
  simp [Function.comp_def, addRepeated_iterate]

private theorem powTime (k : Nat) : polyTime unary unary (fun n => n^k) := by
  induction k with
  | zero => simpa using unaryConstantTime 1
  | succ k ih =>
    have pair := pairFanoutTime ih unaryIdentityTime
    have step := polyTime_comp pair mulTime
    apply reencode (eb := unary) (g := fun n : Nat => n ^ (k + 1)) (id : Nat → Nat)
      (fun _ => rfl) ?_ step
    intro n
    simp [Nat.pow_succ]

/-- A fixed polynomial in a unary input can be written in unary by a
finite-alphabet routine, with an actual polynomial bit bound. -/
theorem evalTime (poly : Polynomial Nat) : polyTime unary unary poly.eval := by
  induction poly using Polynomial.induction_on' with
  | add p q hp hq =>
    have step := polyTime_comp (pairFanoutTime hp hq) addTime
    apply reencode (eb := unary) (g := (p + q).eval) (id : Nat → Nat)
      (fun _ => rfl) ?_ step
    intro n
    simp
  | monomial k a =>
    have step := polyTime_comp (pairFanoutTime (unaryConstantTime a) (powTime k)) mulTime
    apply reencode (eb := unary) (g := (Polynomial.monomial k a).eval) (id : Nat → Nat)
      (fun _ => rfl) ?_ step
    intro n
    simp

def capacity (size : Polynomial Nat) (input : Word) : Word := unary (size.eval input.length)

theorem capacityTime (size : Polynomial Nat) : polyTime id id (capacity size) :=
  unaryAsWord (polyTime_comp lengthTime (evalTime size))

end TopicsUA.CSP.ConsistencyStage.WorkCapacity

namespace TopicsUA.CSP.ConsistencyStage.WorkCapacity

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word unary polyTime separatePair pairWords unpairWords optionalPair)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode concatTime)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open ConsistencyTableWords.CapAssembly (pairFanoutTime)
open ConsistencyTableWords.TableExtraction (unarySplit unarySplitTime unarySplit_exact)
open ConsistencyTableWords.WordIteration (evaluate)
open OracleDriver (WordRoutine)

universe u

private def prepareFields (size : Polynomial Nat) (p : Word × Word) : Word :=
  p.1 ++ envelope (capacity size p.2) p.2

private theorem prepareFieldsTime (size : Polynomial Nat) :
    polyTime separatePair id (prepareFields size) := by
  have left := pairFirst (id : Word → Word) id
  have right := pairSecond (id : Word → Word) id
  have guard := polyTime_comp (pairFanoutTime (polyTime_comp right (capacityTime size)) right)
    TopicsUA.CSP.pairWords_polyTime
  exact polyTime_comp (pairFanoutTime left guard) concatTime

def prepareBounded (size : Polynomial Nat) (input : Word) : Word :=
  ((unarySplit input).map (prepareFields size)).getD []

theorem prepareBoundedTime (size : Polynomial Nat) : polyTime id id (prepareBounded size) :=
  polyTime_comp unarySplitTime (PairStage.optionalPairProjectTime (prepareFieldsTime size))

@[simp] theorem prepareBounded_exact (size : Polynomial Nat) (fuel : Nat) (work : Word) :
    prepareBounded size (unary fuel ++ work) = unary fuel ++ envelope (capacity size work) work := by
  simp [prepareBounded, unarySplit_exact, prepareFields]

def body (input : Word) : Word := ((unpairWords input).map Prod.snd).getD []

theorem bodyTime : polyTime id id body :=
  polyTime_comp TopicsUA.CSP.unpairWords_polyTime
    (PairStage.optionalPairProjectTime FrameEncoding.RetainedPair.secondTime)

@[simp] theorem body_envelope (cap work : Word) : body (envelope cap work) = work := by
  simp [body, envelope]

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable {data : FixedData w} {number : A ≃ Fin (Fintype.card A)}

def step (c : CertifiedReplay.Controller data number) (size : Polynomial Nat)
    (input : Word) : Transition :=
  c.finish (body (evaluate (guarded c.advance) (prepareBounded size (c.prepare (readState input)))))

/-- Only replay prefixes of valid certified frames must fit the allocated
budget. The guarded loop has a checked time bound on every word. -/
def PrefixBound (c : CertifiedReplay.Controller data number) (size : Polynomial Nat) : Prop :=
  ∀ {entry fuel history work} {S : Frame.{u,0} w} {residual : Script w (Outcome w)},
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    S.baseCase = none → PairPropagation.Recipe.test S.tables = .certify →
    (CertifiedReplay.script data S).replay fuel history = some residual →
    c.prepare (some (entry, fuel + 1, history.reverse)) = unary fuel ++ work →
    ∀ i, 0 < i → i ≤ fuel → (c.advance^[i] work).length ≤ size.eval work.length

theorem step_exact (c : CertifiedReplay.Controller data number) {size : Polynomial Nat}
    (fits : PrefixBound c size) :
    PairStage.CertifiedReplayAgrees data number (step c size) := by
  intro entry input cursor history S residual parsed decode replayed positive base pair
  obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  obtain ⟨init, prepared, _⟩ := c.prepare_exact (revReplies := history.reverse) fuel parsed base pair
  have stageBody := (CertifiedReplay.stage_replay_succ data S base pair fuel history).symm.trans replayed
  have hfit : ∀ i, 0 < i → i ≤ fuel → (c.advance^[i] init).length ≤ (capacity size init).length := by
    intro i positive hi
    have h := fits parsed base pair stageBody prepared i positive hi
    unfold capacity unary
    simpa using Nat.le_succ_of_le h
  have hstep : step c size input = c.step input := by
    rw [step, CertifiedReplay.Controller.step, decode, prepared, prepareBounded_exact,
      ConsistencyTableWords.WordIteration.evaluate_unary,
      ConsistencyTableWords.WordIteration.evaluate_unary, guardIterate_exact _ _ _ _ hfit,
      body_envelope]
  exact hstep.trans (c.step_exact parsed decode replayed positive base pair)

noncomputable def routine (c : CertifiedReplay.Controller data number) (size : Polynomial Nat)
    (prepare : WordRoutine parsedStateWord id c.prepare)
    (advance : WordRoutine id id c.advance)
    (finish : WordRoutine id transitionWord c.finish) :
    WordRoutine id transitionWord (step c size) := by
  let clip := Classical.choice (WordRoutine.of_polyTime
    (guardedTime (show polyTime id id c.advance from ⟨advance.code, ⟨advance.finiteAlphabet⟩⟩)))
  let loop := ConsistencyTableWords.WordIteration.routine clip (3 * Polynomial.X + 1)
    (guarded_iterate_size c.advance)
  let prep := Classical.choice (WordRoutine.of_polyTime (prepareBoundedTime size))
  let unpack := Classical.choice (WordRoutine.of_polyTime bodyTime)
  let after := RoutineComposition.compose (f := body) (g := c.finish) unpack finish
  let right := RoutineComposition.compose (f := evaluate (guarded c.advance)) loop after
  let bounded := RoutineComposition.compose (f := prepareBounded size) prep right
  let made := RoutineComposition.compose (f := c.prepare) prepare bounded
  exact RoutineComposition.compose (f := readState) StateParser.routine made

end TopicsUA.CSP.ConsistencyStage.WorkCapacity

namespace TopicsUA.CSP.ConsistencyStage.PhaseWire

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word polyTime separatePair decisionBit)
open FrameWordScans (polyTime_comp)
open OracleDriver (WordRoutine)

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- All finite ordered reply prefixes of this residual script see the same
next raw frame, local observation, or terminal result on the work machine. -/
def Follows (number : A ≃ Fin (Fintype.card A)) (emit : Word → Word) (move : Bool × Word → Word) :
    Script w (Outcome w) → Word → Prop
  | .done out, state => emit state = transitionWord (.finish (outcomeWord number out))
  | .observe event _ next, state =>
    emit state = transitionWord (.continue (eventObservations number event) []) ∧
      Follows number emit move next (move (false, state))
  | .ask raw next, state =>
    emit state = transitionWord (.query (rawQueryWord number raw) []) ∧
      ∀ reply, Follows number emit move (next reply) (move (reply, state))

theorem Follows.emits (number : A ≃ Fin (Fintype.card A)) {emit : Word → Word}
    {move : Bool × Word → Word} {script : Script w (Outcome w)} {state : Word}
    (follows : Follows number emit move script state) :
    emit state = transitionWord (nextAction number script) := by
  cases script with
  | done a => exact follows
  | observe event localEvent next => exact follows.1
  | ask raw next => exact follows.1

theorem Follows.of_steps (number : A ≃ Fin (Fintype.card A)) {emit : Word → Word}
    {move : Bool × Word → Word} (rel : Word → Script w (Outcome w) → Prop)
    (emits : ∀ {state script}, rel state script → emit state = transitionWord (nextAction number script))
    (localStep : ∀ {state event localEvent next}, rel state (.observe event localEvent next) →
      rel (move (false, state)) next)
    (queryStep : ∀ {state raw next}, rel state (.ask raw next) →
      ∀ b, rel (move (b, state)) (next b)) :
    ∀ {script state}, rel state script → Follows number emit move script state := by
  intro script
  induction script with
  | done out =>
    intro state h
    exact emits h
  | observe event localEvent next ih =>
    intro state h
    exact ⟨emits h, ih (localStep h)⟩
  | ask raw next ih =>
    intro state h
    exact ⟨emits h, fun b => ih b (queryStep h b)⟩

variable {data : FixedData w} {number : A ≃ Fin (Fintype.card A)}

def InitialAgreement (initial emit : Word → Word) (move : Bool × Word → Word) : Prop :=
  ∀ {entry} {S : Frame.{u,0} w},
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    S.baseCase = none → PairPropagation.Recipe.test S.tables = .certify →
    Follows number emit move (CertifiedReplay.script data S) (initial entry)

noncomputable def controller {initial emit : Word → Word} {move : Bool × Word → Word}
    (canonical : Canonical emit) (correct : InitialAgreement (data := data) (number := number) initial emit move) :
    CertifiedReplay.Controller data number :=
  ReplayWork.controller initial (asks ∘ emit) move (action canonical)
    (fun state script => Follows number emit move script state)
    correct
    (by
      intro state event localEvent next follows
      exact ⟨by simp [Function.comp_apply, follows.1, asks_word, useReply], follows.2⟩)
    (by
      intro state raw next follows
      exact ⟨by simp [Function.comp_apply, follows.1, asks_word, useReply], follows.2⟩)
    (fun follows => action_exact canonical number (follows.emits number))

/-- Install the phase transducers, attach their continuation words, and
charge the whole guarded prefix recomputation on each callback step. -/
theorem install {initial emit : Word → Word} {move : Bool × Word → Word}
    (canonical : Canonical emit) (correct : InitialAgreement (data := data) (number := number) initial emit move)
    (prepare : polyTime id id initial) (emitTime : polyTime id id emit)
    (moveTime : polyTime moveInput id move)
    {size : Polynomial Nat} (space : WorkCapacity.PrefixBound (controller canonical correct) size) :
    ∃ step : Word → Transition, PairStage.CertifiedReplayAgrees data number step ∧
      Nonempty (WordRoutine id transitionWord step) := by
  let c := controller canonical correct
  obtain ⟨first⟩ := WordRoutine.of_polyTime (ReplayWork.prepareTime prepare)
  obtain ⟨advance⟩ := WordRoutine.of_polyTime (ReplayWork.advanceWordTime
    (polyTime_comp (g := asks) emitTime asksTime) moveTime)
  obtain ⟨finish⟩ := WordRoutine.of_polyTime (ReplayWork.outputTime (actionTime canonical emitTime))
  exact ⟨WorkCapacity.step c size, WorkCapacity.step_exact c space,
    ⟨WorkCapacity.routine c size first advance finish⟩⟩

end TopicsUA.CSP.ConsistencyStage.PhaseWire

namespace TopicsUA.CSP.ConsistencyStage.PhaseWire

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word unary separatePair)

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- A reachable phase path may choose either bit at a raw query. It crosses
one event at each move and cannot run beyond a terminal script. -/
inductive Steps (move : Bool × Word → Word) :
    Script w (Outcome w) × Word → Nat → Script w (Outcome w) × Word → Prop
  | nil {start} : Steps move start 0 start
  | observe {event localEvent next state n last} :
      Steps move (next, move (false, state)) n last →
      Steps move (.observe event localEvent next, state) (n + 1) last
  | query {raw next state reply n last} :
      Steps move (next reply, move (reply, state)) n last →
      Steps move (.ask raw next, state) (n + 1) last

private theorem prefixWork (number : A ≃ Fin (Fintype.card A))
    {emit : Word → Word} {move : Bool × Word → Word}
    {phase cursorWord pending : Word} {script residual : Script w (Outcome w)} {fuel i : Nat}
    (follows : Follows number emit move script phase) (replayed : script.replay fuel pending = some residual)
    (hi : i ≤ fuel) :
    ∃ (pending' phase' : Word) (script' : Script w (Outcome w)),
      (ReplayWork.advanceWord (asks ∘ emit) move)^[i] (ReplayWork.workWord (cursorWord, pending, phase)) =
        ReplayWork.workWord (cursorWord, pending', phase') ∧
      pending'.length ≤ pending.length ∧ Steps move (script, phase) i (script', phase') := by
  induction i generalizing script phase pending fuel with
  | zero => exact ⟨pending, phase, script, rfl, le_rfl, .nil⟩
  | succ i ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Function.iterate_succ_apply, ReplayWork.advanceWord_written]
      cases script with
      | done out => simp [Script.replay] at replayed
      | observe event localEvent next =>
        have tag : asks (emit phase) = false := by
          rw [follows.1, asks_word]
          rfl
        rw [ReplayWork.advance_local (asks := asks ∘ emit) move cursorWord pending phase tag]
        obtain ⟨left, work, last, wire, smaller, steps⟩ :=
          ih follows.2 replayed (by omega)
        exact ⟨left, work, last, wire, smaller, .observe steps⟩
      | ask raw next =>
        have tag : asks (emit phase) = true := by
          rw [follows.1, asks_word]
          rfl
        cases pending with
        | nil => simp [Script.replay] at replayed
        | cons b tail =>
          rw [ReplayWork.advance_ask (asks := asks ∘ emit) move cursorWord tail phase b tag]
          obtain ⟨left, work, last, wire, smaller, steps⟩ :=
            ih (follows.2 b) replayed (by omega)
          exact ⟨left, work, last, wire, smaller.trans (by simp), .query steps⟩

variable {data : FixedData w} {number : A ≃ Fin (Fintype.card A)}

def PhaseSizes (initial : Word → Word) (move : Bool × Word → Word) (size : Polynomial Nat) : Prop :=
  ∀ {entry phase i} {S : Frame.{u,0} w} {residual : Script w (Outcome w)},
    FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
    S.baseCase = none → PairPropagation.Recipe.test S.tables = .certify →
    Steps move (CertifiedReplay.script data S, initial entry) i (residual, phase) →
    phase.length ≤ size.eval (entry.length + (initial entry).length + i + 1)

theorem prefixBound_of_phaseSizes {initial emit : Word → Word} {move : Bool × Word → Word}
    (canonical : Canonical emit) (correct : InitialAgreement (data := data) (number := number) initial emit move)
    {size : Polynomial Nat} (phaseSizes : PhaseSizes (data := data) (number := number) initial move size) :
    WorkCapacity.PrefixBound (controller canonical correct) (Polynomial.X + size) := by
  intro entry fuel history work S residual parsed base pair replayed prep i _ hi
  let cursor := ContinuationWire.cursorArgument (entry, fuel + 1, history.reverse)
  let seed := ReplayWork.workWord (cursor, history, initial entry)
  change ReplayWork.prepare initial (some (entry, fuel + 1, history.reverse)) = unary fuel ++ work at prep
  rw [ReplayWork.prepare_exact] at prep
  have eq : seed = work := List.append_cancel_left prep
  subst work
  have follows := correct parsed base pair
  obtain ⟨left, next, last, eq, smaller, path⟩ :=
    prefixWork number (cursorWord := cursor) follows replayed hi
  have hnext := phaseSizes parsed base pair path
  have hseed : entry.length + (initial entry).length + i + 1 ≤ seed.length := by
    simp only [seed, ReplayWork.workWord, TopicsUA.CSP.pairWords_length, cursor,
      ContinuationWire.cursorArgument, TopicsUA.CSP.separatePair_length, unary, List.length_append,
      List.length_replicate, List.length_singleton, List.length_reverse]
    omega
  have bound := hnext.trans (RoutineComposition.eval_mono size hseed)
  change ((ReplayWork.advanceWord (asks ∘ emit) move)^[i] seed).length ≤ _
  rw [eq]
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  simp only [seed, ReplayWork.workWord, TopicsUA.CSP.pairWords_length] at bound ⊢
  omega

end TopicsUA.CSP.ConsistencyStage.PhaseWire

namespace TopicsUA.CSP.ConsistencyStage.ClassInitial

open TimeModelSpec (Word polyTime unary separatePair pairWords unpairWords decisionBit optionalPair)
open ConsistencyStageSpec FiniteDecisionSpec
open FrameEncoding
open ClassPinPreparationWordsSpec
open FrameWordScans (polyTime_comp recordStream)
open PairPropagationWords.PlanTiming (idTime appendTime constantTime)
open OracleDriverSpec (Observation observationFields field)
open ConsistencyTableWords.RecordOrdering (detach detachTime detach_exact)
open FrameEncoding.RetainedPair (reencode fanout)

set_option backward.isDefEq.respectTransparency false

/-- A class phase may hand off to either completion or weakening. -/
abbrev Failure := Word × Word × Word × Word × Word × Word
abbrev Initial := Word × Word × Word

def failureWord (p : Failure) : Word :=
  separatePair (p.1, separatePair (p.2.1, separatePair (p.2.2.1,
    separatePair (p.2.2.2.1, separatePair p.2.2.2.2))))

def initialWord (p : Initial) : Word := separatePair (p.1, separatePair p.2)

private def left := TableControl.PairLeft.read
private def right := detach

private theorem leftTime : polyTime id id left := TableControl.PairLeft.time
private theorem rightTime : polyTime id id right := detachTime

@[simp] private theorem left_pair (a b : Word) : left (separatePair (a,b)) = a :=
  TableControl.PairLeft.read_pair _ _

@[simp] private theorem right_pair (a b : Word) : right (separatePair (a,b)) = b :=
  detach_exact _ _

private theorem chooseTime {X : Type} {e : X → Word} {f g : X → Word} {c : X → Bool}
    (hc : polyTime e decisionBit c) (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => if c x then f x else g x) := by
  have together : polyTime e id (fun x => separatePair (f x, g x)) :=
    reencode (eb := separatePair) id (fun _ => rfl) (fun _ => rfl) (fanout hf hg)
  apply reencode (g := fun x => if c x then f x else g x) (id : X → X) (fun _ => rfl) ?_
    (PairStage.ifTime together hc leftTime rightTime)
  intro x
  cases h : c x <;> simp [h]

private theorem prefixTime {X : Type} {e : X → Word} {f : X → Word}
    (bits : Word) (h : polyTime e id f) : polyTime e id (fun x => bits ++ f x) :=
  appendTime (constantTime e bits) h

private theorem wordPairTime {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => separatePair (f x, g x)) :=
  reencode (eb := separatePair) id (fun _ => rfl) (fun _ => rfl) (fanout hf hg)

private theorem lengthPairTime {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => pairWords (f x) (g x)) :=
  polyTime_comp (fanout hf hg) TopicsUA.CSP.pairWords_polyTime

private def headPacket (queue : Word) : Word := ((unpairWords queue).map Prod.fst).getD []
private def tailPackets (queue : Word) : Word := ((unpairWords queue).map Prod.snd).getD []

private theorem readPacketTime {f : Word × Word → Word} (hf : polyTime separatePair id f) :
    polyTime id id (fun input => ((unpairWords input).map f).getD []) := by
  have opt : polyTime optionalPair id (fun p => (p.map f).getD []) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional hf)
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime opt

private theorem headPacketTime : polyTime id id headPacket :=
  readPacketTime (ScopeMask.pairFirst id id)

private theorem tailPacketsTime : polyTime id id tailPackets :=
  readPacketTime RetainedPair.secondTime

@[simp] private theorem headPacket_cons (word words : Word) : headPacket (pairWords word words) = word := by
  simp [headPacket, TopicsUA.CSP.unpairWords_pair]

@[simp] private theorem tailPackets_cons (word words : Word) : tailPackets (pairWords word words) = words := by
  simp [tailPackets, TopicsUA.CSP.unpairWords_pair]

private def present (word : Word) : Bool := !word.isEmpty

private theorem finiteBitTime (n : Nat) (f : Word → Bool) (otherwise : Bool)
    (h : ∀ x : Word, n < x.length → f x = otherwise) :
    polyTime id decisionBit f :=
  reencode (eb := (id : Word → Word)) (g := f) (ed := decisionBit)
    (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.RankSummary.finiteBitPolyTime n f otherwise h)

private theorem presentTime : polyTime id decisionBit present := by
  apply finiteBitTime 1 present true
  intro word h
  cases word <;> simp_all [present]

private def bit (word : Word) : Bool := word.headD false

private theorem bitTime : polyTime id decisionBit bit := ClassPinPreparationWords.ReportBits.headTime

private theorem unaryFieldTime {X : Type} {e : X → Word} {f : X → Word}
    (h : polyTime e id f) : polyTime e id (field ∘ f) :=
  polyTime_comp h PairStage.fieldTime

private theorem singletonObservationTime {X : Type} {e : X → Word} {f : X → Word}
    (h : polyTime e id f) :
    polyTime e id (fun x => observationFields [⟨f x, 0⟩]) := by
  exact reencode (id : X → X) (fun _ => rfl)
    (fun _ => by simp [observationFields, unary, List.append_assoc])
    (appendTime (prefixTime [true] (unaryFieldTime h)) (constantTime e [false,false]))

/-- Carry the input frame, continuation after the component scan, and
the untouched component suffix. -/
def environment (entry fallback later : Word) : Word :=
  separatePair (entry, separatePair (fallback, later))

private def entry (env : Word) : Word := left env
private def fallback (env : Word) : Word := left (right env)
private def later (env : Word) : Word := right (right env)

/-- Project from the current prepared component, keeping its root ordinal
and captured local-to-ambient position mapping. -/
def component (root positions frame : Word) : Word :=
  separatePair (root, separatePair (positions,frame))

private def root (comp : Word) : Word := left comp
private def positions (comp : Word) : Word := left (right comp)
private def frame (comp : Word) : Word := right (right comp)

/-- The selected pin packet contains both the original pin and its prepared
projection. The suffix is the remaining pins in this component. -/
def context (env comp remaining pinPacket cache : Word) : Word :=
  separatePair (env, separatePair (comp, separatePair (remaining, separatePair (pinPacket,cache))))

private def env (ctx : Word) : Word := left ctx
private def comp (ctx : Word) : Word := left (right ctx)
private def remaining (ctx : Word) : Word := left (right (right ctx))
private def packet (ctx : Word) : Word := left (right (right (right ctx)))
private def cache (ctx : Word) : Word := right (right (right (right ctx)))
private def pin (ctx : Word) : Word := left (packet ctx)
private def saved (ctx : Word) : Word := right (packet ctx)

private theorem envTime : polyTime id id env := leftTime
private theorem compTime : polyTime id id comp := polyTime_comp rightTime leftTime
private theorem remainingTime : polyTime id id remaining := polyTime_comp (polyTime_comp rightTime rightTime) leftTime
private theorem packetTime : polyTime id id packet :=
  polyTime_comp (polyTime_comp (polyTime_comp rightTime rightTime) rightTime) leftTime
private theorem cacheTime : polyTime id id cache :=
  polyTime_comp (polyTime_comp (polyTime_comp rightTime rightTime) rightTime) rightTime
private theorem pinTime : polyTime id id pin := polyTime_comp packetTime leftTime
private theorem savedTime : polyTime id id saved := polyTime_comp packetTime rightTime

private theorem contextTime {X : Type} {e : X → Word} {u c r p s : X → Word}
    (hu : polyTime e id u) (hc : polyTime e id c) (hr : polyTime e id r)
    (hp : polyTime e id p) (hs : polyTime e id s) :
    polyTime e id (fun x => context (u x) (c x) (r x) (p x) (s x)) :=
  wordPairTime hu (wordPairTime hc (wordPairTime hr (wordPairTime hp hs)))

private def key (work : Word) : Word := left work
private def route (work : Word) : Word := left (right work)
private def closure (work : Word) : Word := left (right (right work))
private def raw (work : Word) : Word := right (right (right work))

private theorem keyTime : polyTime id id key := leftTime
private theorem routeTime : polyTime id id route := polyTime_comp rightTime leftTime
private theorem closureTime : polyTime id id closure := polyTime_comp (polyTime_comp rightTime rightTime) leftTime
private theorem rawTime : polyTime id id raw := polyTime_comp (polyTime_comp rightTime rightTime) rightTime

private def routedBit (route : Word) : Bool := route.tail.headD false
private def routeReply (route : Word) : Bool :=
  if bit route then route.tail.tail.headD false else routedBit route

private theorem routedBitTime : polyTime id decisionBit routedBit :=
  polyTime_comp PairStage.tailTime bitTime

private theorem routeReplyTime : polyTime id decisionBit routeReply := by
  let yes (a : Word) := decisionBit (a.tail.tail.headD false)
  let no (a : Word) := decisionBit (routedBit a)
  have toWord {f : Word → Bool} (h : polyTime (id : Word → Word) decisionBit f) :
      polyTime id id (decisionBit ∘ f) :=
    reencode (eb := decisionBit) id (fun _ => rfl) (fun _ => rfl) h
  have hy : polyTime id id yes := toWord (polyTime_comp PairStage.tailTime routedBitTime)
  have hn : polyTime id id no := toWord routedBitTime
  have h := PairStage.ifTime (a := id) idTime bitTime hy hn
  apply reencode (eb := id) (g := routeReply) id (fun _ => rfl) ?_ h
  intro input
  cases hb : bit input <;> simp [routeReply, hb, yes, no, routedBit]

private theorem andTime {X : Type} {e : X → Word} {f g : X → Bool}
    (hf : polyTime e decisionBit f) (hg : polyTime e decisionBit g) :
    polyTime e decisionBit (fun p => f p && g p) := by
  let eval : Word → Bool
    | [a,b] => a && b
    | _ => false
  have he := finiteBitTime 2 eval false (by
    intro x h
    match x with
    | [] | [_] | [_,_] => simp at h
    | _ :: _ :: _ :: _ => rfl)
  exact reencode (eb := decisionBit) id (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp (polyTime_comp (fanout hf hg) RetainedPair.concatTime) he)

private def needsCap (work : Word) : Bool := bit (route work) && routedBit (route work)
private theorem needsCapTime : polyTime id decisionBit needsCap :=
  andTime (polyTime_comp routeTime bitTime) (polyTime_comp routeTime routedBitTime)

/-- A pin has three visible positions. The phase tag after the global
class tag is 00 for closure, 01 for raw query and 1b for its reply. -/
def closureState (ctx work : Word) : Word := [false,false] ++ separatePair (ctx,work)
def queryState (ctx work : Word) : Word := [false,true] ++ separatePair (ctx,work)
def replyState (b : Bool) (ctx work : Word) : Word := [true,b] ++ separatePair (ctx,work)

variable (d : Nat) (work : Word × Word → Word)

def currentWork (ctx : Word) : Word :=
  work (pairWords (saved ctx) (ClassPinWords.valueField d (pin ctx)), cache ctx)

private theorem currentWorkTime (hw : polyTime separatePair id work) :
    polyTime id id (currentWork d work) :=
  polyTime_comp (fanout (eb := id) (ec := id) (lengthPairTime savedTime
    (polyTime_comp (g := ClassPinWords.valueField d) pinTime (ClassPinWords.valueFieldTime d))) cacheTime) hw

def startOn (ctx packet : Word) : Word :=
  if needsCap packet then false :: closureState ctx packet
  else false :: replyState (routeReply (route packet)) ctx packet

private theorem startOnTime : polyTime separatePair id (fun p : Word × Word => startOn p.1 p.2) := by
  have pass : polyTime separatePair id (separatePair : Word × Word → Word) :=
    reencode separatePair (fun _ => rfl) (fun _ => rfl) idTime
  have yes := prefixTime [false,false,false] pass
  have no := chooseTime
    (polyTime_comp (polyTime_comp RetainedPair.secondTime routeTime) routeReplyTime)
    (prefixTime [false,true,true] pass) (prefixTime [false,true,false] pass)
  apply reencode (g := fun p : Word × Word => startOn p.1 p.2) id (fun _ => rfl) ?_
    (chooseTime (polyTime_comp RetainedPair.secondTime needsCapTime) yes no)
  rintro ⟨ctx,p⟩
  cases hc : needsCap p <;> cases hr : routeReply (route p) <;>
    simp [startOn, closureState, replyState, Function.comp_def, hc, hr]

/-- Compute the current repin's native cache-and-cap packet, then expose
just its first event. -/
def startPin (ctx : Word) : Word := startOn ctx (currentWork d work ctx)

theorem startPinTime (hw : polyTime separatePair id work) : polyTime id id (startPin d work) :=
  polyTime_comp (fanout idTime (currentWorkTime d work hw)) startOnTime

private def selectedComponent (packet : Word) : Word :=
  component (left packet) (left (right packet)) (left (right (right packet)))

private def selectedPins (packet : Word) : Word := right (right (right packet))

private theorem selectedComponentTime : polyTime id id selectedComponent :=
  wordPairTime leftTime (wordPairTime (polyTime_comp rightTime leftTime)
    (polyTime_comp (polyTime_comp rightTime rightTime) leftTime))

private theorem selectedPinsTime : polyTime id id selectedPins :=
  polyTime_comp (polyTime_comp rightTime rightTime) rightTime

private def enterContext (p : Initial) : Word :=
  let selected := headPacket p.2.1
  let ps := selectedPins selected
  context (environment p.1 p.2.2 (tailPackets p.2.1)) (selectedComponent selected)
    (tailPackets ps) (headPacket ps) []

private theorem enterContextTime : polyTime initialWord id enterContext := by
  have fields := ScopeMask.pairSecond (id : Word → Word) separatePair
  have hf := ScopeMask.pairFirst (id : Word → Word) separatePair
  have queues := polyTime_comp fields (ScopeMask.pairFirst id id)
  have fall := polyTime_comp fields RetainedPair.secondTime
  have select := polyTime_comp queues headPacketTime
  have ps := polyTime_comp select selectedPinsTime
  exact contextTime (wordPairTime hf (wordPairTime fall (polyTime_comp queues tailPacketsTime)))
    (polyTime_comp (g := selectedComponent) select selectedComponentTime)
    (polyTime_comp ps tailPacketsTime) (polyTime_comp ps headPacketTime) (constantTime initialWord [])

/-- Enter the first nonempty prepared component, or pass directly to the
weakened scan when there are no prepared pins. -/
def initial (p : Initial) : Word :=
  if present p.2.1 then startPin d work (enterContext p) else p.2.2

theorem initialTime (hw : polyTime separatePair id work) :
    polyTime initialWord id (initial d work) := by
  have fields := ScopeMask.pairSecond (id : Word → Word) separatePair
  have queue := polyTime_comp fields (ScopeMask.pairFirst id id)
  have hNo := polyTime_comp fields RetainedPair.secondTime
  exact chooseTime (c := fun p : Initial => present p.2.1) (polyTime_comp (g := present) queue presentTime)
    (polyTime_comp enterContextTime (startPinTime d work hw)) hNo

private def payload (state : Word) : Word := state.tail.tail
private def stateContext (state : Word) : Word := left (payload state)
private def stateWork (state : Word) : Word := right (payload state)

private theorem payloadTime : polyTime id id payload := polyTime_comp PairStage.tailTime PairStage.tailTime
private theorem stateContextTime : polyTime id id stateContext := polyTime_comp payloadTime leftTime
private theorem stateWorkTime : polyTime id id stateWork := polyTime_comp payloadTime rightTime

private def repinArgument (ctx : Word) : Word × Word × Word :=
  (root (comp ctx), frame (comp ctx), pin ctx)

private theorem repinArgumentTime : polyTime id ClassPinWords.triple repinArgument := by
  have hr := polyTime_comp compTime leftTime
  have hf := polyTime_comp compTime (polyTime_comp rightTime rightTime)
  exact reencode (eb := separatePair) (g := repinArgument) id (fun _ => rfl) (fun _ => rfl)
    (fanout hr (wordPairTime hf pinTime))

private noncomputable def replyAction (b : Bool) (ctx : Word) : Transition :=
  .continue [⟨ClassPinWords.replyEventWord d b (repinArgument ctx),0⟩] []

private def closureAction (work : Word) : Transition :=
  .continue (PairStage.capObservations (closure work)) []

private def queryAction (work : Word) : Transition :=
  .query ([false,false,false] ++ QueryDispatch.strip (raw work)) []

/-- Decode the first event of the current prepared pin. All observations
and queries have empty continuation fields at this layer. -/
noncomputable def action (state : Word) : Transition :=
  if bit state then replyAction d (routedBit state) (stateContext state)
  else if routedBit state then queryAction (stateWork state)
  else closureAction (stateWork state)

noncomputable def emit (state : Word) : Word := transitionWord (action d state)

theorem emit_canonical (state : Word) :
    ∃ a : Transition, emit d state = transitionWord a ∧
      (match a with | .continue _ s | .query _ s => s = [] | .finish _ => True) := by
  refine ⟨action d state, rfl, ?_⟩
  cases hb : bit state <;> cases hs : routedBit state <;>
    simp [action, hb, hs, replyAction, closureAction, queryAction]

private theorem replyActionTime (b : Bool) :
    polyTime id id (fun ctx => transitionWord (replyAction d b ctx)) := by
  have h := polyTime_comp repinArgumentTime (ClassPinWords.replyEventWordTime d b)
  exact reencode (g := fun ctx => transitionWord (replyAction d b ctx)) id
    (fun _ => rfl) (fun x => by simp [replyAction, transitionWord, OracleDriverSpec.transitionWord])
    (prefixTime [false,false] (singletonObservationTime h))

private theorem closureActionTime : polyTime id id (fun p => transitionWord (closureAction p)) := by
  have h := polyTime_comp closureTime PairStage.capObservationsTime
  have render : polyTime id id (fun p => observationFields (PairStage.capObservations (closure p))) :=
    reencode (eb := observationFields) id (fun _ => rfl) (fun _ => rfl) h
  exact reencode (g := fun p => transitionWord (closureAction p)) id (fun _ => rfl)
    (fun p => by simp [closureAction, transitionWord, OracleDriverSpec.transitionWord])
    (prefixTime [false,false] render)

private theorem queryActionTime : polyTime id id (fun p => transitionWord (queryAction p)) := by
  have h := prefixTime [false,false,false] (polyTime_comp rawTime QueryDispatch.stripTime)
  exact reencode (g := fun p => transitionWord (queryAction p)) id (fun _ => rfl)
    (fun p => by simp [queryAction, transitionWord, OracleDriverSpec.transitionWord])
    (prefixTime [false,true] (unaryFieldTime h))

theorem emitTime : polyTime id id (emit d) := by
  have replies := chooseTime routedBitTime
    (polyTime_comp stateContextTime (replyActionTime d true))
    (polyTime_comp stateContextTime (replyActionTime d false))
  have before := chooseTime routedBitTime
    (polyTime_comp stateWorkTime queryActionTime)
    (polyTime_comp stateWorkTime closureActionTime)
  apply reencode (g := emit d) id (fun _ => rfl) ?_ (chooseTime bitTime replies before)
  intro state
  cases hh : bit state <;> cases hb : routedBit state <;> simp [emit, action, hh, hb]

def freshCache (b : Bool) (p : Word × Word) : Word :=
  if bit (route p.2) then ClassPinReplay.insertReplyWord b (key p.2, cache p.1) else cache p.1

private theorem freshCacheTime (b : Bool) : polyTime separatePair id (freshCache b) := by
  have hc := polyTime_comp (ScopeMask.pairFirst id id) cacheTime
  have hk := polyTime_comp RetainedPair.secondTime keyTime
  have isFresh := polyTime_comp (polyTime_comp RetainedPair.secondTime routeTime) bitTime
  exact chooseTime isFresh (polyTime_comp (fanout (eb := id) (ec := id) hk hc) (g := ClassPinReplay.insertReplyWord b) (ClassPinReplay.insertReplyWordTime b)) hc

private def nextPin (ctx newCache : Word) : Word :=
  let ps := remaining ctx
  context (env ctx) (comp ctx) (tailPackets ps) (headPacket ps) newCache

private theorem nextPinTime : polyTime separatePair id (fun p : Word × Word => nextPin p.1 p.2) := by
  have first := ScopeMask.pairFirst id id
  have ps := polyTime_comp first remainingTime
  exact contextTime (polyTime_comp first envTime) (polyTime_comp (g := comp) first compTime)
    (polyTime_comp ps tailPacketsTime) (polyTime_comp ps headPacketTime) RetainedPair.secondTime

private def nextComponent (ctx : Word) : Initial :=
  let p := env ctx
  (entry p, later p, fallback p)

private theorem nextComponentTime : polyTime id initialWord nextComponent := by
  have f := polyTime_comp envTime leftTime
  have tail := polyTime_comp envTime rightTime
  have d := wordPairTime (polyTime_comp tail rightTime) (polyTime_comp tail leftTime)
  exact reencode (eb := separatePair) (g := nextComponent) id (fun _ => rfl) (fun _ => rfl) (fanout f d)

private def failInput (p : Word × Word) : Failure :=
  let ctx := p.1
  (entry (env ctx), positions (comp ctx), frame (comp ctx), pin ctx, saved ctx, p.2)

private theorem failInputTime : polyTime separatePair failureWord failInput := by
  have first := ScopeMask.pairFirst id id
  have o := polyTime_comp (polyTime_comp first envTime) leftTime
  have c := polyTime_comp first compTime
  have t := polyTime_comp c rightTime
  have saved := polyTime_comp first savedTime
  have pin := polyTime_comp first pinTime
  have fields := wordPairTime (polyTime_comp t leftTime) (wordPairTime (polyTime_comp t rightTime)
    (wordPairTime pin (wordPairTime saved RetainedPair.secondTime)))
  exact reencode (eb := separatePair) (g := failInput) id (fun _ => rfl) (fun _ => rfl) (fanout o fields)

variable (fail : Failure → Word)

private def afterRetainCache (b : Bool) (p : Word × Word) : Word :=
  if b then
    if present (remaining p.1) then startPin d work (nextPin p.1 p.2)
    else initial d work (nextComponent p.1)
  else fail (failInput p)

private theorem afterRetainCacheTime (b : Bool) (hw : polyTime separatePair id work)
    (hf : polyTime failureWord id fail) :
    polyTime separatePair id (afterRetainCache d work fail b) := by
  cases b with
  | false => exact polyTime_comp failInputTime hf
  | true =>
    have next := polyTime_comp nextPinTime (startPinTime d work hw)
    have ctx := ScopeMask.pairFirst id id
    have rest := polyTime_comp (polyTime_comp ctx nextComponentTime) (initialTime d work hw)
    exact chooseTime (c := fun p : Word × Word => present (remaining p.1))
      (polyTime_comp (g := present) (polyTime_comp (g := remaining) ctx remainingTime) presentTime) next rest

private def afterReply (b : Bool) (p : Word × Word) : Word :=
  afterRetainCache d work fail b (p.1, freshCache b p)

private theorem afterReplyTime (b : Bool) (hw : polyTime separatePair id work)
    (hf : polyTime failureWord id fail) :
    polyTime separatePair id (afterReply d work fail b) := by
  exact polyTime_comp (fanout (eb := id) (ec := id) (ScopeMask.pairFirst id id) (freshCacheTime b))
    (afterRetainCacheTime d work fail b hw hf)

private def afterClosure (p : Word × Word) : Word :=
  if bit (raw p.2) then false :: queryState p.1 p.2
  else false :: replyState false p.1 p.2

private theorem afterClosureTime : polyTime separatePair id afterClosure := by
  have same : polyTime separatePair id (separatePair : Word × Word → Word) :=
    reencode separatePair (fun _ => rfl) (fun _ => rfl) idTime
  exact chooseTime (polyTime_comp (polyTime_comp RetainedPair.secondTime rawTime) bitTime)
    (prefixTime [false,false,true] same) (prefixTime [false,true,false] same)

private def afterQuery (b : Bool) (p : Word × Word) : Word :=
  false :: replyState b p.1 p.2

private theorem afterQueryTime (b : Bool) : polyTime separatePair id (afterQuery b) :=
  prefixTime [false,true,b] (reencode separatePair (fun _ => rfl) (fun _ => rfl) idTime)

private def body (state : Word) : Word × Word :=
  (stateContext state, stateWork state)

private def ownMove (b : Bool) (state : Word) : Word :=
  if bit state then afterReply d work fail (routedBit state) (body state)
  else if routedBit state then afterQuery b (body state) else afterClosure (body state)

def move (p : Bool × Word) : Word := ownMove d work fail p.1 p.2

def moveWord (p : Bool × Word) : Word := separatePair ([p.1],p.2)

private theorem ownMoveTime (b : Bool) (hw : polyTime separatePair id work)
    (hf : polyTime failureWord id fail) :
    polyTime id id (ownMove d work fail b) := by
  have hbody : polyTime id separatePair body := fanout (eb := id) (ec := id) stateContextTime stateWorkTime
  have replies := chooseTime routedBitTime
    (polyTime_comp hbody (afterReplyTime d work fail true hw hf))
    (polyTime_comp hbody (afterReplyTime d work fail false hw hf))
  have before := chooseTime routedBitTime
    (polyTime_comp hbody (afterQueryTime b))
    (polyTime_comp hbody afterClosureTime)
  apply reencode (g := ownMove d work fail b) id (fun _ => rfl) ?_ (chooseTime bitTime replies before)
  intro state
  cases hh : bit state <;> cases hb : routedBit state <;> simp [ownMove, hh, hb]

theorem moveTime (hw : polyTime separatePair id work)
    (hf : polyTime failureWord id fail) : polyTime moveWord id (move d work fail) := by
  have tag : polyTime moveWord decisionBit Prod.fst :=
    ScopeMask.pairFirst decisionBit id
  have body : polyTime moveWord id Prod.snd := ScopeMask.pairSecond decisionBit id
  apply reencode (g := move d work fail) id (fun _ => rfl) ?_
    (PairStage.ifTime body tag (ownMoveTime d work fail true hw hf) (ownMoveTime d work fail false hw hf))
  rintro ⟨b,state⟩
  cases b <;> rfl

-- Exact event and cursor transitions on canonically written payloads.

@[simp] theorem emit_closure (ctx packet : Word) :
    emit d (closureState ctx packet) =
      transitionWord (.continue (PairStage.capObservations (closure packet)) []) := by
  simp [emit, action, bit, routedBit, closureState, stateWork, payload, closureAction]

@[simp] theorem emit_query (ctx packet : Word) :
    emit d (queryState ctx packet) =
      transitionWord (.query ([false,false,false] ++ QueryDispatch.strip (raw packet)) []) := by
  simp [emit, action, bit, routedBit, queryState, stateWork, payload, queryAction]

@[simp] theorem emit_reply (b : Bool) (ctx packet : Word) :
    emit d (replyState b ctx packet) =
      transitionWord (.continue [⟨ClassPinWords.replyEventWord d b (repinArgument ctx),0⟩] []) := by
  simp [emit, action, bit, routedBit, replyState, stateContext, payload, replyAction]

@[simp] theorem move_closure (b : Bool) (ctx packet : Word) :
    move d work fail (b, closureState ctx packet) =
      if bit (raw packet) then false :: queryState ctx packet
      else false :: replyState false ctx packet := by
  simp [move, ownMove, bit, routedBit, closureState, body, stateContext, stateWork, payload, afterClosure]

@[simp] theorem move_query (b : Bool) (ctx packet : Word) :
    move d work fail (b, queryState ctx packet) = false :: replyState b ctx packet := by
  simp [move, ownMove, bit, routedBit, queryState, body, stateContext, stateWork, payload, afterQuery]

@[simp] theorem move_reply (oracle b : Bool) (ctx packet : Word) :
    move d work fail (oracle, replyState b ctx packet) = afterReply d work fail b (ctx,packet) := by
  simp [move, ownMove, bit, routedBit, replyState, body, stateContext, stateWork, payload]

@[simp] private theorem headPacket_stream (p : Word) (ps : List Word) :
    headPacket (recordStream (p :: ps)) = p := by
  simpa [recordStream, TimeModelSpec.pairWords, List.append_assoc] using
    headPacket_cons p (recordStream ps)

@[simp] private theorem tailPackets_stream (p : Word) (ps : List Word) :
    tailPackets (recordStream (p :: ps)) = recordStream ps := by
  simpa [recordStream, TimeModelSpec.pairWords, List.append_assoc] using
    tailPackets_cons p (recordStream ps)

@[simp] private theorem present_stream (p : Word) (ps : List Word) :
    present (recordStream (p :: ps)) = true := by
  rw [recordStream, List.flatMap_cons]
  cases p <;> simp [present, TimeModelSpec.pairWords, List.replicate_succ]

@[simp] theorem initial_empty (entry fallback : Word) :
    initial d work (entry, [], fallback) = fallback := rfl

@[simp] theorem initial_written (entry fallback root positions frame pin : Word)
    (components nextPins : List Word) :
    initial d work (entry, recordStream
      (ClassPinQueue.componentEntry root positions frame (recordStream (pin :: nextPins)) :: components),
      fallback) =
      startPin d work
        (context (environment entry fallback (recordStream components))
          (component root positions frame) (recordStream nextPins) pin []) := by
  simp [initial, enterContext, selectedComponent, selectedPins, ClassPinQueue.componentEntry]

@[simp] theorem startOn_hit (ctx key : Word) (b : Bool) :
    startOn ctx (ClassPinWork.workWord key [false,b] [] []) =
      false :: replyState b ctx (ClassPinWork.workWord key [false,b] [] []) := by
  cases b <;> simp only [startOn, needsCap, route, ClassPinWork.workWord, left_pair, right_pair]
  all_goals rfl

@[simp] theorem startOn_singleton (ctx key : Word) (b : Bool) :
    startOn ctx (ClassPinWork.workWord key [true,false,b] [] []) =
      false :: replyState b ctx (ClassPinWork.workWord key [true,false,b] [] []) := by
  cases b <;> simp only [startOn, needsCap, route, ClassPinWork.workWord, left_pair, right_pair]
  all_goals rfl

@[simp] theorem startOn_uncached (ctx key closure raw : Word) :
    startOn ctx (ClassPinWork.workWord key [true,true] closure raw) =
      false :: closureState ctx (ClassPinWork.workWord key [true,true] closure raw) := by
  simp only [startOn, needsCap, route, ClassPinWork.workWord, left_pair, right_pair]
  rfl

@[simp] theorem emit_closure_written (ctx key cap raw : Word) :
    emit d (closureState ctx (ClassPinWork.workWord key [true,true] cap raw)) =
      transitionWord (.continue (PairStage.capObservations cap) []) := by
  rw [emit_closure]
  simp only [closure, ClassPinWork.workWord, left_pair, right_pair]

@[simp] theorem emit_query_written (ctx key cap raw : Word) :
    emit d (queryState ctx (ClassPinWork.workWord key [true,true] cap (true :: raw))) =
      transitionWord (.query ([false,false,false] ++ raw) []) := by
  rw [emit_query]
  simp only [ClassPinWork.workWord, ClassInitial.raw, right_pair]
  rfl

@[simp] theorem move_closure_raw (b : Bool) (ctx key cap raw : Word) :
    move d work fail (b, closureState ctx (ClassPinWork.workWord key [true,true] cap (true :: raw))) =
      false :: queryState ctx (ClassPinWork.workWord key [true,true] cap (true :: raw)) := by
  rw [move_closure]
  simp only [ClassPinWork.workWord, ClassInitial.raw, right_pair]
  rfl

@[simp] theorem move_closure_local (b : Bool) (ctx key cap : Word) :
    move d work fail (b, closureState ctx (ClassPinWork.workWord key [true,true] cap [])) =
      false :: replyState false ctx (ClassPinWork.workWord key [true,true] cap []) := by
  rw [move_closure]
  simp only [ClassPinWork.workWord, ClassInitial.raw, right_pair]
  rfl

@[simp] theorem move_false_with_cache (oracle : Bool)
    (entry fallback later root positions frame remaining pin saved cache packet : Word) :
    let ctx := context (environment entry fallback later) (component root positions frame)
      remaining (ClassPinQueue.entryWord pin saved) cache
    move d work fail (oracle, replyState false ctx packet) =
      fail (entry, positions, frame, pin, saved, freshCache false (ctx,packet)) := by
  simp [afterReply, afterRetainCache, failInput, context, environment, component, env, comp,
    ClassInitial.entry, ClassInitial.positions, ClassInitial.frame, ClassInitial.pin, ClassInitial.saved,
    ClassInitial.packet, ClassPinQueue.entryWord]

@[simp] theorem move_true_more_pins (oracle : Bool) (env comp pin next cache packet : Word)
    (ps : List Word) :
    let ctx := context env comp (recordStream (next :: ps)) pin cache
    move d work fail (oracle, replyState true ctx packet) =
      startPin d work (context env comp (recordStream ps) next (freshCache true (ctx,packet))) := by
  simp [afterReply, afterRetainCache, nextPin, context, ClassInitial.remaining,
    ClassInitial.env, ClassInitial.comp]

@[simp] theorem move_true_next_component (oracle : Bool)
    (entry fallback later comp pin cache packet : Word) :
    let ctx := context (environment entry fallback later) comp [] pin cache
    move d work fail (oracle, replyState true ctx packet) = initial d work (entry,later,fallback) := by
  dsimp only
  rw [move_reply]
  simp only [afterReply, afterRetainCache, nextComponent, context, ClassInitial.remaining,
    environment, env, ClassInitial.entry, ClassInitial.later, ClassInitial.fallback,
    left_pair, right_pair, ite_true]
  rfl

@[simp] theorem retain_hit_cache (b : Bool) (env comp rest pin cache key : Word) :
    freshCache b (context env comp rest pin cache, ClassPinWork.workWord key [false,b] [] []) =
      cache := by
  simp only [freshCache, route, ClassPinWork.workWord, ClassInitial.cache, context, left_pair, right_pair]
  rfl

@[simp] theorem retain_fresh_cache (b : Bool) (env comp rest pin cache key : Word)
    (r cap raw : Word) :
    freshCache b (context env comp rest pin cache, ClassPinWork.workWord key (true :: r) cap raw) =
      ClassPinReplay.insertReplyWord b (key,cache) := by
  simp only [freshCache, route, ClassPinWork.workWord, ClassInitial.cache, context, ClassInitial.key, left_pair, right_pair]
  rfl

/-- A hit preserves the cache and a fresh reply adds one encoded key. Its
other fields cannot accumulate in the cache. -/
theorem freshCache_length (b : Bool) (env comp rest pin cache key route cap raw : Word) :
    (freshCache b (context env comp rest pin cache,
      ClassPinWork.workWord key route cap raw)).length ≤ cache.length + 2 * key.length + 2 := by
  simp only [freshCache, ClassInitial.route, ClassInitial.key, ClassInitial.cache,
    ClassPinWork.workWord, context, left_pair, right_pair]
  split
  · simp only [ClassPinReplay.insertReplyWord, List.length_cons, TopicsUA.CSP.separatePair_length]
    omega
  · omega


section Semantic

open IrreducibilityQueriesSpec (Pin FailedPin preparePin)
open FrameEncodingSpec (frameReply)
open scoped BigOperators

universe u
variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def pinPacket (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (p : Pin S.D (Fintype.card A)) (r : FailedPin S.D (Fintype.card A)) : Word :=
  ClassPinQueue.entryWord (writePin (pinIndex number p)) (writePrepared (preparedRecord number S r))

noncomputable def referenceContext (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (componentRoot : Nat) (entry fallback suffix positions : Word)
    (pins : List (Pin S.D (Fintype.card A))) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (seen : PinCache S) : Word :=
  context (environment entry fallback suffix) (component (unary componentRoot) positions
    (FrameEncodingSpec.frameWord number S))
    (recordStream (ClassPinQueue.entries number S pins))
    (pinPacket number S p r) (ClassPinReplay.encodeCache number S seen)

theorem currentWork_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {k : Nat} (shape : arityBounded k S) (componentRoot : Nat) (entry fallback suffix positions : Word)
    (pins : List (Pin S.D (Fintype.card A))) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (prep : preparePin S.vars S.tables p = some r)
    (seen : PinCache S) :
    let q := r.repin r.value
    let C := S.retained (fun x : q.retained => x.val) q.tables
    let key := CacheEncoding.queryWord S number q
    currentWork (Fintype.card A) (ClassPinWork.native number w k)
        (referenceContext number S componentRoot entry fallback suffix positions pins p r seen) =
      match seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q) with
      | some hit => ClassPinWork.workWord key [false,hit.2] [] []
      | none =>
        if q.singletonOnly then ClassPinWork.workWord key [true,false,q.reply (fun _ => false)] [] [] else
          ClassPinWork.workWord key [true,true] (ConsistencyTableWordsSpec.capResult number C q.caps)
            (frameReply ((FiniteDecisionSpec.queryFrame S q).map (FrameEncodingSpec.frameWord number))) := by
  have hpin := ClassPinWords.preparePin_endpoint S p r prep
  have hv : (number p.2.2.val).val = (number r.value.val).val := by rw [← hpin]; rfl
  simp only [currentWork, referenceContext, pinPacket, pin, saved, packet, cache, context,
    ClassPinQueue.entryWord, left_pair, right_pair, ClassPinWords.valueField_exact, pinIndex, hv]
  exact ClassPinWork.native_exact number S shape p r prep r.value seen

theorem emit_reply_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (componentRoot : Nat) (entry fallback suffix positions : Word)
    (pins : List (Pin S.D (Fintype.card A))) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (seen : PinCache S) (packet : Word) (reply : Bool) :
    emit (Fintype.card A) (replyState reply
        (referenceContext number S componentRoot entry fallback suffix positions pins p r seen) packet) =
      transitionWord (.continue
        (eventObservations number (classPinReplyEvent S componentRoot p reply)) []) := by
  rw [emit_reply, ClassPinWords.replyEventWord_exact]
  simp [repinArgument, referenceContext, context, component, comp, root, frame, pinPacket, pin,
    ClassPinQueue.entryWord, ClassInitial.packet]

/-- Any leading unsuccessful prepares in this component are silent. A
nonempty queue therefore has a first exact successful preparation and
the remaining abstract scan may start directly there. -/
theorem exposePins (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (componentRoot : Nat) (pins : List (Pin S.D (Fintype.card A))) (seen : PinCache S) :
    match ClassPinQueue.entries number S pins with
    | [] => scanClassPins S (Fintype.card A) componentRoot pins seen = pure none
    | first :: rest => ∃ p r ps,
        preparePin S.vars S.tables p = some r ∧
        first = pinPacket number S p r ∧ rest = ClassPinQueue.entries number S ps ∧
        scanClassPins S (Fintype.card A) componentRoot pins seen =
          scanClassPins S (Fintype.card A) componentRoot (p :: ps) seen := by
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    cases h : preparePin S.vars S.tables p with
    | none =>
      simp only [ClassPinQueue.entries, List.filterMap_cons, h, Option.map_none] at ih ⊢
      simpa only [scanClassPins, h] using ih
    | some r =>
      simp only [ClassPinQueue.entries, List.filterMap_cons, h, Option.map_some]
      exact ⟨p, r, ps, h, rfl, rfl, rfl⟩

abbrev PinResult (S : Frame.{u,0} w) := Option (Σ x : S.Variable, Finset (S.D x))

omit [Fintype A] [LinearOrder A] in
private theorem script_bind_assoc {X Y Z : Type*} (p : Script w X)
    (f : X → Script w Y) (g : Y → Script w Z) :
    (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | done => rfl
  | observe e h p ih => simp only [Script.bind, ih]
  | ask raw next ih => simp only [Script.bind, ih]

/-- The continuation following the observed initial reply sends a false
result to the saved family and a true result to the rest of the pins. -/
def afterReplyScript (S : Frame.{u,0} w) (root : Nat)
    (rec : FailedPin S.D (Fintype.card A))
    (pins : List (Pin S.D (Fintype.card A))) (b : Bool) (seen : PinCache S)
    (next : PinResult S → Script w (Outcome w)) : Script w (Outcome w) :=
  if b then (scanClassPins S (Fintype.card A) root pins seen).bind next
  else (completeClassPins S rec seen).bind fun allowed =>
    next (some ⟨rec.tested.val, allowed⟩)

def replyScript (S : Frame.{u,0} w) (root : Nat)
    (p : Pin S.D (Fintype.card A)) (rec : FailedPin S.D (Fintype.card A))
    (pins : List (Pin S.D (Fintype.card A))) (b : Bool) (seen : PinCache S)
    (next : PinResult S → Script w (Outcome w)) : Script w (Outcome w) :=
  (report (classPinReplyEvent S root p b) (by
    intro raw reply h
    cases h)).bind fun _ => afterReplyScript S root rec pins b seen next

/-- Expose closure, raw ask, and reply in the exact order used by the
reference scan. Cached and singleton paths begin at the reply. -/
theorem scan_visit (S : Frame.{u,0} w) (root : Nat) (p : Pin S.D (Fintype.card A))
    (rec : FailedPin S.D (Fintype.card A)) (prep : preparePin S.vars S.tables p = some rec)
    (pins : List (Pin S.D (Fintype.card A))) (seen : PinCache S)
    (next : PinResult S → Script w (Outcome w)) :
    let q := rec.repin rec.value
    let C := S.retained (fun x : q.retained => x.val) q.tables
    (scanClassPins S (Fintype.card A) root (p :: pins) seen).bind next =
      match seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q) with
      | some hit => replyScript S root p rec pins hit.2 seen next
      | none =>
        if q.singletonOnly then
          let b := q.reply (fun _ => false)
          replyScript S root p rec pins b ((q,b) :: seen) next
        else
          (reportCap C q.caps).bind fun _ =>
            (requestScript (FiniteDecisionSpec.queryFrame S q)).bind fun b =>
              replyScript S root p rec pins b ((q,b) :: seen) next := by
  dsimp only
  rw [scanClassPins, prep, script_bind_assoc]
  unfold runCachedPin
  cases h : seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 (rec.repin rec.value)) with
  | some hit =>
    change (Script.done _).bind _ = _
    rw [Script.bind]
    simp only [replyScript, afterReplyScript, script_bind_assoc]
    congr 1
    funext _
    split
    · rfl
    · rw [script_bind_assoc]
      rfl
  | none =>
    by_cases singleton : (rec.repin rec.value).singletonOnly
    · simp only [singleton, ite_true]
      change (Script.done _).bind _ = _
      rw [Script.bind]
      simp only [replyScript, afterReplyScript, script_bind_assoc]
      congr 1
      funext _
      split
      · rfl
      · rw [script_bind_assoc]
        rfl
    · simp only [singleton, ite_false, replyScript, afterReplyScript, script_bind_assoc]
      congr 1
      funext _
      congr 1
      funext b
      change (Script.done _).bind _ = _
      rw [Script.bind]
      congr 1
      funext _
      split
      · rfl
      · rw [script_bind_assoc]
        rfl

/-- Use the saved pin packet as the oracle-free starting point for one
visible visit. This simultaneously aligns the wire and the abstract
phase for every cache outcome. -/
theorem startPin_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {k : Nat} (shape : arityBounded k S) (root : Nat) (entry fallback suffix positions : Word)
    (pins : List (Pin S.D (Fintype.card A))) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (prep : preparePin S.vars S.tables p = some r)
    (seen : PinCache S) :
    let q := r.repin r.value
    let C := S.retained (fun x : q.retained => x.val) q.tables
    let key := CacheEncoding.queryWord S number q
    let ctx := referenceContext number S root entry fallback suffix positions pins p r seen
    startPin (Fintype.card A) (ClassPinWork.native number w k) ctx =
      match seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q) with
      | some hit => false :: replyState hit.2 ctx (ClassPinWork.workWord key [false,hit.2] [] [])
      | none =>
        if q.singletonOnly then
          let b := q.reply (fun _ => false)
          false :: replyState b ctx (ClassPinWork.workWord key [true,false,b] [] [])
        else
          false :: closureState ctx
            (ClassPinWork.workWord key [true,true] (ConsistencyTableWordsSpec.capResult number C q.caps)
              (frameReply ((FiniteDecisionSpec.queryFrame S q).map (FrameEncodingSpec.frameWord number)))) := by
  dsimp only
  unfold startPin
  rw [currentWork_exact number S shape root entry fallback suffix positions pins p r prep seen]
  split
  · apply startOn_hit
  · split
    · apply startOn_singleton
    · apply startOn_uncached

/-- The word-level phase relation can include other dispatchers. These
two constructors attach a class observation or a class query to a
continuation already represented in the whole controller. -/
structure ObservationAndQuery (number : A ≃ Fin (Fintype.card A))
    (work : Word × Word → Word) (fail : Failure → Word)
    (rep : Word → Script w (Outcome w) → Prop) : Prop where
  observe : ∀ {state event localEvent next},
    emit (Fintype.card A) state = transitionWord (.continue (eventObservations number event) []) →
    rep (move (Fintype.card A) work fail (false,state)) next →
    rep (false :: state) (.observe event localEvent next)
  ask : ∀ {state raw next},
    emit (Fintype.card A) state = transitionWord (.query (rawQueryWord number raw) []) →
    (∀ b, rep (move (Fintype.card A) work fail (b,state)) (next b)) →
    rep (false :: state) (.ask raw next)

/-- The exact one-pin simulation includes all cache routes and consumes a
reply only at the raw query. The assumption delegates the continuation
after the completed visit to the next class pin, component, or family. -/
theorem visitRep (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {k : Nat} (shape : arityBounded k S) (root : Nat) (entry fallback suffix positions : Word)
    (pins : List (Pin S.D (Fintype.card A))) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (prep : preparePin S.vars S.tables p = some r)
    (seen : PinCache S) (next : PinResult S → Script w (Outcome w))
    (fail : Failure → Word) (rep : Word → Script w (Outcome w) → Prop)
    (construct : ObservationAndQuery number (ClassPinWork.native number w k) fail rep)
    (tail : ∀ b newSeen packet,
      freshCache b (referenceContext number S root entry fallback suffix positions pins p r seen,packet) =
        ClassPinReplay.encodeCache number S newSeen →
      rep (move (Fintype.card A) (ClassPinWork.native number w k) fail
          (false,replyState b
            (referenceContext number S root entry fallback suffix positions pins p r seen) packet))
        (afterReplyScript S root r pins b newSeen next)) :
    rep (startPin (Fintype.card A) (ClassPinWork.native number w k)
          (referenceContext number S root entry fallback suffix positions pins p r seen))
      ((scanClassPins S (Fintype.card A) root (p :: pins) seen).bind next) := by
  rw [startPin_exact number S shape root entry fallback suffix positions pins p r prep seen,
    scan_visit S root p r prep pins seen next]
  let ctx := referenceContext number S root entry fallback suffix positions pins p r seen
  let q := r.repin r.value
  let C := S.retained (fun x : q.retained => x.val) q.tables
  let key := CacheEncoding.queryWord S number q
  have hLocal (b : Bool) (newSeen : PinCache S) (packet : Word)
      (hc : freshCache b (ctx,packet) = ClassPinReplay.encodeCache number S newSeen) :
      rep (false :: replyState b ctx packet) (replyScript S root p r pins b newSeen next) := by
    unfold replyScript report Script.bind
    exact construct.observe
      (emit_reply_exact number S root entry fallback suffix positions pins p r seen packet b)
      (tail b newSeen packet hc)
  have updated (b : Bool) (route cap raw : Word) :
      freshCache b (ctx,ClassPinWork.workWord key (true :: route) cap raw) =
        ClassPinReplay.encodeCache number S ((q,b) :: seen) := by
    dsimp only [ctx, referenceContext]
    rw [retain_fresh_cache]
    rfl
  cases h : seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q) with
  | some hit =>
    simp only [q] at h
    exact hLocal _ seen _ (by dsimp only [ctx, referenceContext]; rw [retain_hit_cache])
  | none =>
    simp only [q] at h
    by_cases singleton : q.singletonOnly
    · simp only [q] at singleton
      simp only [singleton, ite_true]
      exact hLocal _ _ _ (updated _ _ _ _)
    · simp only [q] at singleton
      simp only [singleton, ite_false]
      apply construct.observe
      · rw [emit_closure_written, PairStage.capObservations_exact]
      · cases raw : FiniteDecisionSpec.queryFrame S q with
        | none =>
          simp only [q] at raw
          simp only [Option.map_none, frameReply, move_closure_local, requestScript, Script.bind]
          exact hLocal false _ _ (updated _ _ _ _)
        | some frame =>
          simp only [q] at raw
          simp only [Option.map_some, frameReply, move_closure_raw, requestScript, Script.bind]
          apply construct.ask
          · rw [emit_query_written]
            rfl
          · intro b
            rw [move_query]
            exact hLocal b _ _ (updated _ _ _ _)

private noncomputable def componentFront (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (k root : Nat) (entry fallback suffix positions : Word)
    (pins : List (Pin S.D (Fintype.card A))) (seen : PinCache S) : Word :=
  let work := ClassPinWork.native number w k
  match ClassPinQueue.entries number S pins with
  | [] => initial (Fintype.card A) work (entry,suffix,fallback)
  | p :: ps => startPin (Fintype.card A) work
      (context (environment entry fallback suffix)
        (component (unary root) positions (FrameEncodingSpec.frameWord number S))
        (recordStream ps) p (ClassPinReplay.encodeCache number S seen))

theorem componentRep (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {k : Nat} (shape : arityBounded k S) (root : Nat) (entry fallback suffix positions : Word)
    (pins : List (Pin S.D (Fintype.card A))) (seen : PinCache S)
    (next : PinResult S → Script w (Outcome w))
    (fail : Failure → Word) (rep : Word → Script w (Outcome w) → Prop)
    (construct : ObservationAndQuery number (ClassPinWork.native number w k) fail rep)
    (rest : rep (initial (Fintype.card A) (ClassPinWork.native number w k) (entry,suffix,fallback))
      (next none))
    (family : ∀ p r, preparePin S.vars S.tables p = some r → ∀ updated : PinCache S,
      rep (fail (entry, positions, FrameEncodingSpec.frameWord number S, writePin (pinIndex number p),
        writePrepared (preparedRecord number S r), ClassPinReplay.encodeCache number S updated))
        ((completeClassPins S r updated).bind fun allowed =>
          next (some ⟨r.tested.val, allowed⟩))) :
    rep (componentFront number S k root entry fallback suffix positions pins seen)
      ((scanClassPins S (Fintype.card A) root pins seen).bind next) := by
  induction pins generalizing seen with
  | nil => exact rest
  | cons p ps ih =>
    cases prepared : preparePin S.vars S.tables p with
    | none =>
      simpa only [componentFront, ClassPinQueue.entries, List.filterMap_cons, prepared,
        Option.map_none, scanClassPins] using ih seen
    | some r =>
      have hs : componentFront number S k root entry fallback suffix positions (p :: ps) seen =
          startPin (Fintype.card A) (ClassPinWork.native number w k)
            (referenceContext number S root entry fallback suffix positions ps p r seen) := by
        simp [componentFront, ClassPinQueue.entries, prepared, referenceContext, pinPacket]
      rw [hs]
      apply visitRep number S shape root entry fallback suffix positions ps p r prepared seen next fail rep construct
      intro b updated packet hcache
      rw [move_reply, afterReply, hcache]
      cases b with
      | false =>
        simpa [afterReplyScript, afterRetainCache, failInput, ClassInitial.entry, env, ClassInitial.positions,
          comp, context, environment, component, frame, pin, saved, pinPacket,
          ClassPinQueue.entryWord, ClassInitial.packet, referenceContext] using
          family p r prepared updated
      | true =>
        have hw : afterRetainCache (Fintype.card A) (ClassPinWork.native number w k) fail true
            (referenceContext number S root entry fallback suffix positions ps p r seen,
              ClassPinReplay.encodeCache number S updated) =
            componentFront number S k root entry fallback suffix positions ps updated := by
          simp only [afterRetainCache, ite_true, componentFront, referenceContext,
            nextPin, nextComponent, remaining, context, env, environment,
            ClassInitial.entry, ClassInitial.fallback, later, comp, left_pair, right_pair]
          cases h : ClassPinQueue.entries number S ps with
          | nil => rfl
          | cons a tail => simp [present_stream]
        rw [hw]
        exact ih updated

def componentPackets (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (roots : List S.Variable) : List Word :=
  roots.filterMap fun root =>
    let C := testComponent S root
    let ready := ClassPinQueue.entries number C (orderedPins C (Fintype.card A))
    if ready.isEmpty then none else
      some (ClassPinQueue.componentEntry (unary (S.vars.idxOf root))
        (writePositionList (componentRecord number S root).1)
        (FrameEncodingSpec.frameWord number C) (recordStream ready))

theorem componentPackets_all (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    componentPackets number S (componentRoots S) = ClassPinQueue.componentEntries number S := rfl

private def componentNext (S : Frame.{u,0} w) (root : S.Variable) (roots : List S.Variable)
    (next : Option (Option (Frame.{u,0} w)) → Script w (Outcome w)) :
    PinResult (testComponent S root) → Script w (Outcome w)
  | none => (scanComponents S roots).bind next
  | some ⟨x, allowed⟩ =>
    (reportCapAt S x.val allowed).bind fun _ => next (some (capAt S x.val allowed))

/-- Correctness of the full class scan can be paired with any correct
completion and weakened phase. The native queue keeps only prepared pins
and resets the cache on each newly entered component. -/
theorem componentsRep (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {k : Nat} (shape : arityBounded k S) (entry fallback : Word) (roots : List S.Variable)
    (next : Option (Option (Frame.{u,0} w)) → Script w (Outcome w))
    (fail : Failure → Word) (rep : Word → Script w (Outcome w) → Prop)
    (construct : ObservationAndQuery number (ClassPinWork.native number w k) fail rep)
    (rest : rep fallback (next none))
    (family : ∀ root : S.Variable,
      let C := testComponent S root
      ∀ (p : Pin C.D (Fintype.card A)) (r : FailedPin C.D (Fintype.card A)),
        preparePin C.vars C.tables p = some r → ∀ updated : PinCache C,
        rep (fail (entry, writePositionList (componentRecord number S root).1,
          FrameEncodingSpec.frameWord number C, writePin (pinIndex number p),
          writePrepared (preparedRecord number C r), ClassPinReplay.encodeCache number C updated))
          ((completeClassPins C r updated).bind fun allowed =>
            (reportCapAt S r.tested.val.val allowed).bind fun _ =>
              next (some (capAt S r.tested.val.val allowed)))) :
    rep (initial (Fintype.card A) (ClassPinWork.native number w k)
        (entry, recordStream (componentPackets number S roots), fallback))
      ((scanComponents S roots).bind next) := by
  induction roots with
  | nil => exact rest
  | cons root roots ih =>
    let C := testComponent S root
    let pins := orderedPins C (Fintype.card A)
    let tail := recordStream (componentPackets number S roots)
    let positions := writePositionList (componentRecord number S root).1
    let pos := S.vars.idxOf root
    let work := ClassPinWork.native number w k
    have hShape : arityBounded k C := (FrameEncoding.componentShape S root k shape).1
    have hs : (scanComponents S (root :: roots)).bind next =
        (scanClassPins C (Fintype.card A) pos pins []).bind (componentNext S root roots next) := by
      rw [scanComponents, script_bind_assoc]
      congr 1
      funext out
      rcases out with _ | ⟨x, allowed⟩
      · rfl
      · rw [script_bind_assoc]
        rfl
    rw [hs]
    have front : initial (Fintype.card A) work
          (entry, recordStream (componentPackets number S (root :: roots)), fallback) =
        componentFront number C k pos entry fallback tail positions pins [] := by
      have hp : componentPackets number S (root :: roots) =
          if (ClassPinQueue.entries number C pins).isEmpty then componentPackets number S roots else
          ClassPinQueue.componentEntry (unary pos) positions (FrameEncodingSpec.frameWord number C)
            (recordStream (ClassPinQueue.entries number C pins)) :: componentPackets number S roots := by
        have split : ∀ (x : Bool) {α : Type} (a : α) (as : List α),
            (match (if x then none else some a) with | none => as | some b => b :: as) =
              if x then as else a :: as := by
          intro x α a as
          cases x <;> rfl
        simp only [componentPackets, List.filterMap_cons, C, pins, positions, pos]
        exact split _ _ _
      rw [hp]
      cases hpins : ClassPinQueue.entries number C pins with
      | nil => simp [componentFront, hpins, tail, work]
      | cons a more =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, initial_written, componentFront, hpins, tail, work,
          ClassPinReplay.encodeCache, List.map_nil, CacheEncoding.entriesWord]
    rw [front]
    exact componentRep number C hShape pos entry fallback tail positions pins [] _
      fail rep construct ih (family root)

end Semantic

end TopicsUA.CSP.ConsistencyStage.ClassInitial

namespace TopicsUA.CSP.ConsistencyStage.ClassFamily

open TimeModelSpec (Word unary polyTime decisionBit separatePair pairWords)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)
open PairPropagationWords.PlanTiming (appendTime constantTime idTime)
open ConsistencyTableWords.RecordOrdering (detach detachTime detach_exact)
open ConsistencyStageSpec
open ClassPinPreparationWords.ReportBits (headTime)
open private NativePrepare.firstUnary NativePrepare.firstUnaryTime NativePrepare.firstUnary_exact
  NativePrepare.afterUnary NativePrepare.afterUnaryTime NativePrepare.afterUnary_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinPreparationWords

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev Input := Word × Word × Word × Word × Word × Word

def encodeInput (p : Input) : Word :=
  separatePair (p.1, separatePair (p.2.1, separatePair (p.2.2.1,
    separatePair (p.2.2.2.1, separatePair (p.2.2.2.2.1, p.2.2.2.2.2)))))

private def tagged (tag body : Word) : Word := separatePair (tag, body)

private def groupTag : Word := [false, false, false]
private def nextTag : Word := [false, false, true]
private def queryTag : Word := [false, true, false]
private def falseTag : Word := [false, true, true]
private def trueTag : Word := [true, false, false]
private def finishTag : Word := [true, false, true]

private def left := TableControl.PairLeft.read
private theorem leftTime : polyTime id id left := TableControl.PairLeft.time

private def pack (tag context values replies cache : Word) : Word :=
  tagged tag (separatePair (context, separatePair (values, separatePair (replies, cache))))

private def contextOf (entry positions component pin saved : Word) : Word :=
  ClassPinCompletion.encode (entry, positions, component, pin, saved)

private def branchTag := left
private def context (state : Word) : Word := left (detach state)
private def values (state : Word) : Word := left (detach (detach state))
private def replies (state : Word) : Word := left (detach (detach (detach state)))
private def cache (state : Word) : Word := detach (detach (detach (detach state)))
private def entry (state : Word) : Word := left (context state)
private def positions (state : Word) : Word := left (detach (context state))
private def component (state : Word) : Word := left (detach (detach (context state)))
private def originalPin (state : Word) : Word := left (detach (detach (detach (context state))))
private def savedPin (state : Word) : Word := detach (detach (detach (detach (context state))))

private theorem wordComp {f g : Word → Word} (hf : polyTime id id f) (hg : polyTime id id g) :
    polyTime id id (fun x => g (f x)) := polyTime_comp (f := f) (g := g) hf hg

private theorem branchTagTime : polyTime id id branchTag := leftTime
private theorem contextTime : polyTime id id context := polyTime_comp detachTime leftTime
private theorem valuesTime : polyTime id id values := wordComp (f := detach) (g := context) detachTime contextTime
private theorem repliesTime : polyTime id id replies := wordComp (f := detach) (g := values) detachTime valuesTime
private theorem cacheTime : polyTime id id cache :=
  wordComp (f := fun w => detach (detach w)) (g := fun w => detach (detach w))
    (wordComp (f := detach) (g := detach) detachTime detachTime)
    (wordComp (f := detach) (g := detach) detachTime detachTime)
private theorem entryTime : polyTime id id entry := wordComp (f := context) (g := left) contextTime leftTime
private theorem positionsTime : polyTime id id positions := wordComp (f := context) (g := context) contextTime contextTime
private theorem componentTime : polyTime id id component := wordComp (f := context) (g := values) contextTime valuesTime
private theorem originalPinTime : polyTime id id originalPin := wordComp (f := context) (g := replies) contextTime repliesTime
private theorem savedPinTime : polyTime id id savedPin := wordComp (f := context) (g := cache) contextTime cacheTime

private theorem pairTime {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => separatePair (f x, g x)) :=
  reencode id (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hf hg)

private theorem packTime {X : Type} {e : X → Word} {tag ctx vals bits cache : X → Word}
    (ht : polyTime e id tag) (hc : polyTime e id ctx) (hv : polyTime e id vals)
    (hr : polyTime e id bits) (hk : polyTime e id cache) :
    polyTime e id (fun x => pack (tag x) (ctx x) (vals x) (bits x) (cache x)) :=
  pairTime ht (pairTime hc (pairTime hv (pairTime hr hk)))

private theorem relabelTime (tag : Word) : polyTime id id
    (fun state => pack tag (context state) (values state) (replies state) (cache state)) :=
  packTime (constantTime id tag) contextTime valuesTime repliesTime cacheTime

private theorem fanTime {X Y Z : Type} {e : X → Word} {ey : Y → Word} {ez : Z → Word}
    {f : X → Y} {g : X → Z} (hf : polyTime e ey f) (hg : polyTime e ez g) :
    polyTime e (fun q : Y × Z => separatePair (ey q.1, ez q.2)) (fun x => (f x, g x)) :=
  reencode (id : X → X) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

private theorem prefixTime {X : Type} {e : X → Word} {f : X → Word} (tag : Word)
    (hf : polyTime e id f) : polyTime e id (fun p => tag ++ f p) :=
  appendTime (constantTime e tag) hf

private theorem encoded {X Y : Type} {e : X → Word} {out : Y → Word} {f : X → Y}
    (hf : polyTime e out f) : polyTime e id (out ∘ f) :=
  reencode (eb := out) (f := f) (id : X → X) (fun _ => rfl) (fun _ => rfl) hf

private def inputContext (p : Input) : Word :=
  contextOf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1

private noncomputable def inputValues (d : Nat) (p : Input) : Word :=
  NativePrepare.afterUnary (ClassPinWords.testedDomain d (p.2.2.1, p.2.2.2.1))

/-- Begin the failed pin's family, retaining the original entry and warmed cache. -/
noncomputable def start (d : Nat) (p : Input) : Word :=
  pack groupTag (inputContext p) (inputValues d p) [] p.2.2.2.2.2

private theorem rootFieldTime : polyTime encodeInput id (fun p => p.1) := by
  apply reencode (g := fun p => p.1) (f := left) encodeInput (fun _ => rfl) ?_ leftTime
  intro p
  exact (TableControl.PairLeft.read_pair _ _).symm

private theorem positionFieldTime : polyTime encodeInput id (fun p => p.2.1) := by
  apply reencode (g := fun p => p.2.1) (f := fun w => left (detach w)) encodeInput
    (fun _ => rfl) ?_ contextTime
  intro p
  simp [encodeInput, left, detach_exact]

private theorem componentFieldTime : polyTime encodeInput id (fun p => p.2.2.1) := by
  apply reencode (g := fun p => p.2.2.1) (f := fun w => left (detach (detach w))) encodeInput
    (fun _ => rfl) ?_ valuesTime
  intro p
  simp [encodeInput, left, detach_exact]

private theorem originalFieldTime : polyTime encodeInput id (fun p => p.2.2.2.1) := by
  apply reencode (g := fun p => p.2.2.2.1) (f := fun w => left (detach (detach (detach w)))) encodeInput
    (fun _ => rfl) ?_ repliesTime
  intro p
  simp [encodeInput, left, detach_exact]

private theorem savedFieldTime : polyTime encodeInput id (fun p => p.2.2.2.2.1) := by
  apply reencode (g := fun p => p.2.2.2.2.1) (f := fun w => left (cache w)) encodeInput
    (fun _ => rfl) ?_ (wordComp cacheTime leftTime)
  rintro ⟨a,b,c,o,s,k⟩
  simp [encodeInput, cache, left, detach_exact]

private theorem cacheFieldTime : polyTime encodeInput id (fun p => p.2.2.2.2.2) := by
  apply reencode (g := fun p => p.2.2.2.2.2) (f := fun w => detach (cache w)) encodeInput
    (fun _ => rfl) ?_ (wordComp cacheTime detachTime)
  rintro ⟨a,b,c,o,s,k⟩
  simp [encodeInput, cache, detach_exact]

theorem startTime (d : Nat) : polyTime encodeInput id (start d) := by
  have hc : polyTime encodeInput id inputContext :=
    pairTime rootFieldTime (pairTime positionFieldTime
      (pairTime componentFieldTime (pairTime originalFieldTime savedFieldTime)))
  have hv := polyTime_comp (polyTime_comp (fanTime componentFieldTime originalFieldTime)
    (ClassPinWords.testedDomainTime d)) (NativePrepare.afterUnaryTime)
  exact packTime (constantTime encodeInput groupTag) hc hv (constantTime encodeInput []) cacheFieldTime

private def currentValue (state : Word) : Word := NativePrepare.firstUnary (values state)
private def remainingValues (state : Word) : Word := NativePrepare.afterUnary (values state)

private theorem currentValueTime : polyTime id id currentValue :=
  polyTime_comp valuesTime NativePrepare.firstUnaryTime

private theorem remainingValuesTime : polyTime id id remainingValues :=
  polyTime_comp valuesTime NativePrepare.afterUnaryTime

private def nonempty (w : Word) : Bool := !w.isEmpty

private theorem nonemptyTime : polyTime id decisionBit nonempty := by
  have h := FrameEncoding.RankSummary.finiteBitPolyTime 1 nonempty true (by
    intro w hw
    cases w <;> simp_all [nonempty])
  exact reencode (eb := (id : Word → Word)) (id : Word → Word) (fun _ => rfl) (fun _ => rfl) h

private def hasValues (state : Word) : Bool := nonempty (values state)

private theorem hasValuesTime : polyTime id decisionBit hasValues :=
  polyTime_comp valuesTime nonemptyTime

private def atTag (tag state : Word) : Bool := branchTag state == tag

private theorem atTagTime (tag : Word) (ht : tag.length < 4) :
    polyTime id decisionBit (atTag tag) := by
  let matchTag : Word → Bool := fun input => input == tag
  have hx := FrameEncoding.RankSummary.finiteBitPolyTime 4 matchTag false (by
    intro w hw
    simp only [matchTag, beq_eq_false_iff_ne]
    intro eq
    rw [eq] at hw
    omega)
  have hb := reencode (eb := (id : Word → Word)) (ed := decisionBit)
    (g := matchTag) id (fun _ => rfl) (fun _ => rfl) hx
  exact polyTime_comp branchTagTime hb

private def pinPacket (work : Word × Word → Word) (state : Word) : Word :=
  work (pairWords (savedPin state) (currentValue state), cache state)

private theorem pinPacketTime {work : Word × Word → Word} (h : polyTime separatePair id work) :
    polyTime id id (pinPacket work) := by
  have ha := polyTime_comp (fanTime savedPinTime currentValueTime) TopicsUA.CSP.pairWords_polyTime
  exact polyTime_comp (fanTime ha cacheTime) h

private def key (packet : Word) : Word := left packet
private def route (packet : Word) : Word := left (detach packet)
private def closure (packet : Word) : Word := left (detach (detach packet))
private def raw (packet : Word) : Word := detach (detach (detach packet))

private theorem keyTime : polyTime id id key := leftTime
private theorem routeTime : polyTime id id route := contextTime
private theorem closureTime : polyTime id id closure := valuesTime
private theorem rawTime : polyTime id id raw :=
  wordComp (f := fun w => detach (detach w)) (g := detach)
    (wordComp (f := detach) (g := detach) detachTime detachTime) detachTime

private def needsClosure (packet : Word) : Bool := route packet == [true, true]

private def smallReply (w : Word) : Bool :=
  if w.length ≤ 3 then w.getLast?.getD false else false

private theorem needsClosureTime : polyTime id decisionBit needsClosure := by
  have h := FrameEncoding.RankSummary.finiteBitPolyTime 2 (fun w => w == [true,true]) false (by
    intro w hw
    simp only [beq_eq_false_iff_ne]
    intro eq
    simp [eq] at hw)
  exact polyTime_comp routeTime
    (reencode (eb := (id : Word → Word)) (ed := decisionBit) (g := fun w => w == [true, true])
      id (fun _ => rfl) (fun _ => rfl) h)

private theorem smallReplyTime : polyTime id decisionBit smallReply := by
  have h := FrameEncoding.RankSummary.finiteBitPolyTime 3 smallReply false (by
    intro w hw
    simp [smallReply, Nat.not_le.mpr hw])
  exact reencode (eb := (id : Word → Word)) (ed := decisionBit) (g := smallReply)
    id (fun _ => rfl) (fun _ => rfl) h

private def completePacket (complete : ClassPinCompletion.Input → Word) (state : Word) : Word :=
  complete (entry state, positions state, component state, originalPin state, replies state)

private theorem completePacketTime {complete : ClassPinCompletion.Input → Word}
    (h : polyTime ClassPinCompletion.encode id complete) : polyTime id id (completePacket complete) :=
  polyTime_comp (fanTime entryTime (fanTime positionsTime (fanTime componentTime
    (fanTime originalPinTime repliesTime)))) h

private def observationWire (observations : List OracleDriverSpec.Observation) : Word :=
  [false, false] ++ OracleDriverSpec.observationFields observations

private def queryWire (raw : Word) : Word := [false, true] ++ OracleDriverSpec.field raw

private def failed : Word := [true, false, false]

private def oneObs (word : Word) : Word := observationWire [⟨word, 0⟩]

private theorem oneObsTime : polyTime id id oneObs :=
  prefixTime (f := fun w => OracleDriverSpec.observationFields [⟨w, 0⟩]) [false, false]
    (encoded (out := OracleDriverSpec.observationFields) (WeakenedFamily.observationTime idTime))

private def closureWire (packet : Word) : Word := observationWire (PairStage.capObservations packet)

private theorem closureWireTime : polyTime id id closureWire :=
  prefixTime (f := OracleDriverSpec.observationFields ∘ PairStage.capObservations) [false, false]
    (encoded PairStage.capObservationsTime)

private def restartWire (packet : Word) : Word := transitionWord (PairStage.capRestart packet)

private theorem restartWireTime : polyTime id id restartWire := encoded PairStage.capRestartTime

private def queryPacketWire (packet : Word) : Word :=
  queryWire ([false, false, false] ++ QueryDispatch.strip (raw packet))

private theorem queryPacketWireTime : polyTime id id queryPacketWire :=
  prefixTime [false, true]
    (wordComp (prefixTime [false, false, false] (wordComp rawTime QueryDispatch.stripTime)) PairStage.fieldTime)

private def replyWire (b : Bool) (state : Word) : Word :=
  oneObs ([false, true, true, b] ++ currentValue state)

private theorem replyWireTime (b : Bool) : polyTime id id (replyWire b) :=
  polyTime_comp (prefixTime [false, true, true, b] currentValueTime) oneObsTime

private noncomputable def firstWire (d : Nat) (state : Word) : Word :=
  oneObs (ClassPinReplay.familyEventWord d (component state, originalPin state))

private theorem firstWireTime (d : Nat) : polyTime id id (firstWire d) :=
  by
  have h := polyTime_comp (fanTime componentTime originalPinTime) (ClassPinReplay.familyEventWordTime d)
  exact wordComp (g := oneObs) h oneObsTime

private def emitNext (work : Word × Word → Word) (complete : ClassPinCompletion.Input → Word) (state : Word) : Word :=
  if hasValues state then
    let packet := pinPacket work state
    if needsClosure packet then closureWire (closure packet)
    else replyWire (smallReply (route packet)) state
  else
    let packet := completePacket complete state
    if packet.headD false then closureWire (QueryDispatch.strip packet) else failed

private theorem emitNextTime {work : Word × Word → Word}
    {complete : ClassPinCompletion.Input → Word} (hw : polyTime separatePair id work)
    (hc : polyTime ClassPinCompletion.encode id complete) :
    polyTime id id (emitNext work complete) := by
  have pp := pinPacketTime hw
  have cp := completePacketTime hc
  have locals := TableControl.wordIfTime (polyTime_comp (polyTime_comp pp routeTime) smallReplyTime)
    (replyWireTime true) (replyWireTime false)
  have pin := TableControl.wordIfTime (polyTime_comp pp needsClosureTime)
    (polyTime_comp (polyTime_comp pp closureTime) closureWireTime) locals
  have done := TableControl.wordIfTime (polyTime_comp cp headTime)
    (polyTime_comp (polyTime_comp cp QueryDispatch.stripTime) closureWireTime) (constantTime id failed)
  apply reencode (g := emitNext work complete) id (fun _ => rfl) ?_
    (TableControl.wordIfTime hasValuesTime pin done)
  intro w
  unfold emitNext
  by_cases h : hasValues w <;> simp [h]
  cases smallReply (route (pinPacket work w)) <;> simp

/-- Emit one event of the failed family. The original entry and the cache
remain internal to the family state. -/
noncomputable def emit (d : Nat) (work : Word × Word → Word)
    (complete : ClassPinCompletion.Input → Word) (state : Word) : Word :=
  if atTag groupTag state then firstWire d state
  else if atTag nextTag state then emitNext work complete state
  else if atTag queryTag state then queryPacketWire (pinPacket work state)
  else if atTag falseTag state then replyWire false state
  else if atTag trueTag state then replyWire true state
  else if atTag finishTag state then restartWire (QueryDispatch.strip (completePacket complete state))
  else failed

theorem emitTime (d : Nat) {work : Word × Word → Word} {complete : ClassPinCompletion.Input → Word}
    (hw : polyTime separatePair id work) (hc : polyTime ClassPinCompletion.encode id complete) :
    polyTime id id (emit d work complete) :=
  TableControl.wordIfTime (atTagTime groupTag (by decide)) (firstWireTime d)
    (TableControl.wordIfTime (atTagTime nextTag (by decide)) (emitNextTime hw hc)
       (TableControl.wordIfTime (atTagTime queryTag (by decide)) (wordComp (g := queryPacketWire) (pinPacketTime hw) queryPacketWireTime)
          (TableControl.wordIfTime (atTagTime falseTag (by decide)) (replyWireTime false)
            (TableControl.wordIfTime (atTagTime trueTag (by decide)) (replyWireTime true)
              (TableControl.wordIfTime (atTagTime finishTag (by decide))
                (wordComp (g := restartWire) (polyTime_comp (completePacketTime hc) QueryDispatch.stripTime)
                  restartWireTime)
                (constantTime id failed))))))

private def saveReply (work : Word × Word → Word) (b : Bool) (state : Word) : Word :=
  let packet := pinPacket work state
  pack nextTag (context state) (remainingValues state) (replies state ++ [b])
    (if (route packet).headD false then ClassPinReplay.insertReplyWord b (key packet, cache state)
      else cache state)

private theorem saveReplyTime {work : Word × Word → Word} (hw : polyTime separatePair id work) (b : Bool) :
    polyTime id id (saveReply work b) := by
  have pp := pinPacketTime hw
  have fresh := polyTime_comp (polyTime_comp pp routeTime) headTime
  have insert := polyTime_comp (fanTime (polyTime_comp pp keyTime) cacheTime) (ClassPinReplay.insertReplyWordTime b)
  exact packTime (constantTime id nextTag) contextTime remainingValuesTime
    (appendTime repliesTime (constantTime id [b])) (TableControl.wordIfTime fresh insert cacheTime)

private def relabel (tag state : Word) : Word :=
  pack tag (context state) (values state) (replies state) (cache state)

private def moveNext (work : Word × Word → Word) (state : Word) : Word :=
  if hasValues state then
    let packet := pinPacket work state
    if needsClosure packet then
      if (raw packet).headD false then relabel queryTag state else relabel falseTag state
    else saveReply work (smallReply (route packet)) state
  else relabel finishTag state

private theorem moveNextTime {work : Word × Word → Word} (hw : polyTime separatePair id work) :
    polyTime id id (moveNext work) := by
  have pp := pinPacketTime hw
  have localResult := TableControl.wordIfTime (polyTime_comp (polyTime_comp pp routeTime) smallReplyTime)
    (saveReplyTime hw true) (saveReplyTime hw false)
  have rawResult := TableControl.wordIfTime (polyTime_comp (polyTime_comp pp rawTime) headTime)
    (relabelTime queryTag) (relabelTime falseTag)
  apply reencode (g := moveNext work) id (fun _ => rfl) ?_
    (TableControl.wordIfTime hasValuesTime
      (TableControl.wordIfTime (polyTime_comp pp needsClosureTime) rawResult localResult) (relabelTime finishTag))
  intro w
  unfold moveNext
  by_cases h : hasValues w <;> simp [h, relabel]
  cases smallReply (route (pinPacket work w)) <;> simp

private def step (work : Word × Word → Word) (b : Bool) (state : Word) : Word :=
  if atTag groupTag state then relabel nextTag state
  else if atTag nextTag state then moveNext work state
  else if atTag queryTag state then relabel (if b then trueTag else falseTag) state
  else if atTag falseTag state then saveReply work false state
  else if atTag trueTag state then saveReply work true state
  else state

private theorem stepTime {work : Word × Word → Word} (hw : polyTime separatePair id work) (b : Bool) :
    polyTime id id (step work b) :=
  TableControl.wordIfTime (atTagTime groupTag (by decide)) (relabelTime nextTag)
    (TableControl.wordIfTime (atTagTime nextTag (by decide)) (moveNextTime hw)
      (TableControl.wordIfTime (atTagTime queryTag (by decide)) (relabelTime (if b then trueTag else falseTag))
        (TableControl.wordIfTime (atTagTime falseTag (by decide)) (saveReplyTime hw false)
          (TableControl.wordIfTime (atTagTime trueTag (by decide)) (saveReplyTime hw true) idTime))))

/-- Only the query phase reads the supplied reply bit. -/
def move (work : Word × Word → Word) (p : Bool × Word) : Word := step work p.1 p.2

theorem moveTime {work : Word × Word → Word} (hw : polyTime separatePair id work) :
    polyTime (fun p : Bool × Word => separatePair ([p.1], p.2)) id (move work) := by
  have bit : polyTime (fun p : Bool × Word => separatePair ([p.1], p.2)) decisionBit Prod.fst :=
    ScopeMask.pairFirst decisionBit id
  have input : polyTime (fun p : Bool × Word => separatePair ([p.1], p.2)) id Prod.snd :=
    ScopeMask.pairSecond decisionBit id
  apply reencode (id : Bool × Word → Bool × Word) (fun _ => rfl) ?_
    (TableControl.wordIfTime bit (polyTime_comp input (stepTime hw true)) (polyTime_comp input (stepTime hw false)))
  rintro ⟨b, w⟩
  cases b <;> rfl

/-- A phase emits a well-formed observation, raw request, or terminal
word, with the outer continuation intentionally left empty. -/
theorem emit_canonical (d : Nat) (work : Word × Word → Word)
    (complete : ClassPinCompletion.Input → Word) (state : Word) :
    ∃ action : Transition, emit d work complete state = transitionWord action ∧
      (match action with | .continue _ saved | .query _ saved => saved = [] | .finish _ => True) := by
  have observation (os : List OracleDriverSpec.Observation) :
      ∃ action : Transition, observationWire os = transitionWord action ∧
        (match action with | .continue _ saved | .query _ saved => saved = [] | .finish _ => True) :=
    ⟨.continue os [], by simp [observationWire, transitionWord, OracleDriverSpec.transitionWord], rfl⟩
  have rejected : ∃ action : Transition, failed = transitionWord action ∧
      (match action with | .continue _ saved | .query _ saved => saved = [] | .finish _ => True) :=
    ⟨.finish [false, false], rfl, trivial⟩
  unfold emit
  split
  · exact observation _
  split
  · unfold emitNext
    split <;> dsimp only
    · split
      · exact observation _
      · exact observation _
    · split
      · exact observation _
      · exact rejected
  split
  · exact ⟨.query ([false, false, false] ++ QueryDispatch.strip (raw (pinPacket work state))) [], by simp [queryPacketWire, queryWire, transitionWord,
      OracleDriverSpec.transitionWord], rfl⟩
  split
  · exact observation _
  split
  · exact observation _
  split
  · unfold restartWire PairStage.capRestart
    split <;> exact ⟨.finish _, rfl, trivial⟩
  · exact rejected

private theorem left_pair (x y : Word) : left (separatePair (x, y)) = x :=
  TableControl.PairLeft.read_pair _ _

private theorem right_pair (x y : Word) : detach (separatePair (x, y)) = y :=
  detach_exact _ _

@[simp] private theorem branchTag_pack (tag ctx vals bits seen : Word) :
    branchTag (pack tag ctx vals bits seen) = tag := by
  simp [branchTag, pack, tagged, left_pair]

@[simp] private theorem context_pack (tag ctx vals bits seen : Word) :
    context (pack tag ctx vals bits seen) = ctx := by
  simp [context, pack, tagged, left_pair, right_pair]

@[simp] private theorem values_pack (tag ctx vals bits seen : Word) :
    values (pack tag ctx vals bits seen) = vals := by
  simp [values, pack, tagged, left_pair, right_pair]

@[simp] private theorem replies_pack (tag ctx vals bits seen : Word) :
    replies (pack tag ctx vals bits seen) = bits := by
  simp [replies, pack, tagged, left_pair, right_pair]

@[simp] private theorem cache_pack (tag ctx vals bits seen : Word) :
    cache (pack tag ctx vals bits seen) = seen := by
  simp [cache, pack, tagged, right_pair]

@[simp] private theorem entry_pack (tag e p c o s vals bits seen : Word) :
    entry (pack tag (contextOf e p c o s) vals bits seen) = e := by
  simp [entry, contextOf, ClassPinCompletion.encode, left_pair]

@[simp] private theorem positions_pack (tag e p c o s vals bits seen : Word) :
    positions (pack tag (contextOf e p c o s) vals bits seen) = p := by
  simp [positions, contextOf, ClassPinCompletion.encode, ClassPinCompletion.encode4,
    left_pair, right_pair]

@[simp] private theorem component_pack (tag e p c o s vals bits seen : Word) :
    component (pack tag (contextOf e p c o s) vals bits seen) = c := by
  simp [component, contextOf, ClassPinCompletion.encode, ClassPinCompletion.encode4,
    ClassPinCompletion.encode3, left_pair, right_pair]

@[simp] private theorem originalPin_pack (tag e p c o s vals bits seen : Word) :
    originalPin (pack tag (contextOf e p c o s) vals bits seen) = o := by
  simp [originalPin, contextOf, ClassPinCompletion.encode, ClassPinCompletion.encode4,
    ClassPinCompletion.encode3, left_pair, right_pair]

@[simp] private theorem savedPin_pack (tag e p c o s vals bits seen : Word) :
    savedPin (pack tag (contextOf e p c o s) vals bits seen) = s := by
  simp [savedPin, contextOf, ClassPinCompletion.encode, ClassPinCompletion.encode4,
    ClassPinCompletion.encode3, right_pair]

@[simp] private theorem key_workWord (k rt c r : Word) :
    key (ClassPinWork.workWord k rt c r) = k :=
  left_pair _ _

@[simp] private theorem route_workWord (k rt c r : Word) :
    route (ClassPinWork.workWord k rt c r) = rt := by
  simp [route, ClassPinWork.workWord, left_pair, right_pair]

@[simp] private theorem closure_workWord (k rt c r : Word) :
    closure (ClassPinWork.workWord k rt c r) = c := by
  simp [closure, ClassPinWork.workWord, left_pair, right_pair]

@[simp] private theorem raw_workWord (k rt c r : Word) :
    raw (ClassPinWork.workWord k rt c r) = r := by
  simp [raw, ClassPinWork.workWord, right_pair]

@[simp] private theorem relabel_pack (tag new ctx vals bits seen : Word) :
    relabel new (pack tag ctx vals bits seen) = pack new ctx vals bits seen := by
  simp [relabel]

@[simp] private theorem hasValues_nil (tag ctx bits seen : Word) :
    hasValues (pack tag ctx [] bits seen) = false := by
  simp [hasValues, nonempty]

@[simp] private theorem hasValues_cons (tag ctx bits seen : Word) (a : Nat) (tail : Word) :
    hasValues (pack tag ctx (unary a ++ tail) bits seen) = true := by
  simp [hasValues, nonempty, unary]

@[simp] private theorem currentValue_pack (tag ctx bits seen : Word) (a : Nat) (tail : Word) :
    currentValue (pack tag ctx (unary a ++ tail) bits seen) = unary a := by
  simp [currentValue, NativePrepare.firstUnary_exact]

@[simp] private theorem remainingValues_pack (tag ctx bits seen : Word) (a : Nat) (tail : Word) :
    remainingValues (pack tag ctx (unary a ++ tail) bits seen) = tail := by
  simp [remainingValues, NativePrepare.afterUnary_exact]

@[simp] private theorem pinPacket_pack (work : Word × Word → Word)
    (tag e p c o s bits seen : Word) (a : Nat) (tail : Word) :
    pinPacket work (pack tag (contextOf e p c o s) (unary a ++ tail) bits seen) =
      work (pairWords s (unary a), seen) := by
  simp [pinPacket]

@[simp] private theorem completePacket_pack (complete : ClassPinCompletion.Input → Word)
    (tag e p c o s vals bits seen : Word) :
    completePacket complete (pack tag (contextOf e p c o s) vals bits seen) =
      complete (e,p,c,o,bits) := by
  simp [completePacket]


section Exact

open FiniteDecisionSpec IrreducibilityQueriesSpec ClassPinPreparationWordsSpec
open ConsistencyTableWordsSpec
open FrameEncodingSpec (frameReply writeList)
open scoped BigOperators
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w} (root : S.Variable)

private abbrev D := Fintype.card A
private abbrev C := testComponent S root

variable (r : FailedPin (C root).D (D (A := A)))

/-- The family phase preserves the initial component, failed pin record, and
the current cache. In the family state the position list points into the
original entry frame, not into the class-query projection. -/
def pinContext : Word :=
  contextOf (FrameEncodingSpec.frameWord number S)
    (writePositionList (componentRecord number S root).1)
    (FrameEncodingSpec.frameWord number (C root))
    (writePin (pinIndex number r.endpoint))
    (writePrepared (preparedRecord number (C root) r))

def visitState (tag : Word) (todo : List ((C root).D r.tested.val)) (bits : Word)
    (seen : PinCache (C root)) : Word :=
  pack tag (pinContext number root r)
    (todo.flatMap fun a => unary (number a.val).val) bits
    (ClassPinReplay.encodeCache number (C root) seen)

def familyInput (seen : PinCache (C root)) : Input :=
  (FrameEncodingSpec.frameWord number S,
    writePositionList (componentRecord number S root).1,
    FrameEncodingSpec.frameWord number (C root),
    writePin (pinIndex number r.endpoint),
    writePrepared (preparedRecord number (C root) r),
    ClassPinReplay.encodeCache number (C root) seen)

theorem start_exact (seen : PinCache (C root)) :
    start (D (A := A)) (familyInput number root r seen) =
      visitState number root r groupTag ((C root).values r.tested.val) [] seen := by
  simp only [start, inputValues, inputContext, pinContext, familyInput, visitState]
  rw [ClassPinWords.testedDomain_exact]
  rw [writeList, NativePrepare.afterUnary_exact]
  simp [List.flatMap_map, FailedPin.endpoint]

private theorem packet_exact {k : Nat} (hs : arityBounded k (C root))
    (p : Pin (C root).D (D (A := A)))
    (prepared : preparePin (C root).vars (C root).tables p = some r)
    (tag : Word) (a : (C root).D r.tested.val) (todo : List ((C root).D r.tested.val))
    (bits : Word) (seen : PinCache (C root)) :
    let q := r.repin a
    let P := (C root).retained (fun x : q.retained => x.val) q.tables
    let key := CacheEncoding.queryWord (C root) number q
    pinPacket (ClassPinWork.native number w k)
        (visitState number root r tag (a :: todo) bits seen) =
      match seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 q) with
      | some hit => ClassPinWork.workWord key [false,hit.2] [] []
      | none =>
        if q.singletonOnly then ClassPinWork.workWord key [true,false,q.reply (fun _ => false)] [] [] else
          ClassPinWork.workWord key [true,true] (capResult number P q.caps)
            (frameReply ((FiniteDecisionSpec.queryFrame (C root) q).map (FrameEncoding.frameWord number))) := by
  dsimp only
  unfold visitState pinContext
  simp only [List.flatMap_cons, pinPacket_pack]
  convert ClassPinWork.native_exact number (C root) hs p r prepared a seen using 1
  cases lookup : seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a)) with
  | some e => rfl
  | none =>
    by_cases h : (r.repin a).singletonOnly
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]

private def capScript (allowed : Finset ((C root).D r.tested.val)) : Script w (Outcome w) :=
  (reportCapAt S r.tested.val.val allowed).bind fun _ =>
    pure (restartOutcome (capAt S r.tested.val.val allowed))

private def updated (a : (C root).D r.tested.val)
    (allowed : Finset ((C root).D r.tested.val)) (b : Bool) :=
  if b then insert a allowed else allowed

private def tailScript (todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) : Script w (Outcome w) :=
  (todo.foldlM (fun state a => (runCachedPin (C root) (r.repin a) state.2).bind fun (b, next) =>
      (report (.pinReply a.val b)).bind fun _ => pure (updated root r a state.1 b, next))
    (allowed, seen)).bind fun final =>
  capScript root r final.1

private def afterPin (a : (C root).D r.tested.val)
    (todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (b : Bool) (seen : PinCache (C root)) :
    Script w (Outcome w) :=
  (report (.pinReply a.val b)).bind fun _ =>
    tailScript root r todo (updated root r a allowed b) seen

omit [Fintype A] [LinearOrder A] in
private theorem script_bind_assoc {X Y Z : Type*} (s : Script w X)
    (p : X → Script w Y) (q : Y → Script w Z) :
    (s.bind p).bind q = s.bind fun x => (p x).bind q := by
  induction s with
  | done x => rfl
  | observe e h next ih => simp only [Script.bind, ih]
  | ask raw continuation ih =>
    simp only [Script.bind]
    congr
    funext b
    exact ih b

private theorem tailScript_cons (a : (C root).D r.tested.val)
    (todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    tailScript root r (a :: todo) allowed seen =
      (runCachedPin (C root) (r.repin a) seen).bind fun (b, next) =>
        afterPin root r a todo allowed b next := by
  rw [tailScript, List.foldlM_cons]
  change (((runCachedPin (C root) (r.repin a) seen).bind _).bind _).bind _ = _
  simp only [script_bind_assoc]
  congr

private theorem complete_bind_cap (seen : PinCache (C root)) :
    ((completeClassPins (C root) r seen).bind (capScript root r)) =
      (report (.classPins ((C root).vars.idxOf r.tested.val)
          ((C root).values r.tested.val).length)).bind fun _ =>
        tailScript root r ((C root).values r.tested.val) ∅ seen := by
  simp only [completeClassPins, script_bind_assoc, tailScript, updated]
  rfl

private def maskBits (old : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) : Word :=
  old.map fun a => decide (a ∈ allowed)

private structure Mask (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) : Prop where
  order : old ++ todo = (C root).values r.tested.val
  allowed_old : ∀ a ∈ allowed, a ∈ old

private theorem maskNodup (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (h : Mask root r old todo allowed) :
    (old ++ todo).Nodup := by
  rw [h.order, Frame.values]
  exact Finset.sort_nodup _ _

private theorem fresh_value {old todo : List ((C root).D r.tested.val)}
    {allowed : Finset ((C root).D r.tested.val)} {a : (C root).D r.tested.val}
    (h : Mask root r old (a :: todo) allowed) : a ∉ old := by
  have nd := maskNodup root r _ _ _ h
  have dis := List.nodup_append.mp nd
  exact fun ha => (dis.2.2 a ha a (by simp)) rfl

private theorem maskExtend {old todo : List ((C root).D r.tested.val)}
    {allowed : Finset ((C root).D r.tested.val)} {a : (C root).D r.tested.val}
    (h : Mask root r old (a :: todo) allowed) (b : Bool) :
    Mask root r (old ++ [a]) todo (updated root r a allowed b) := by
  constructor
  · simpa [List.append_assoc] using h.order
  · intro x hx
    cases b with
    | false => exact List.mem_append_left _ (h.allowed_old x hx)
    | true =>
      change x ∈ insert a allowed at hx
      rcases Finset.mem_insert.mp hx with h' | h'
      · subst x
        simp
      · exact List.mem_append_left _ (h.allowed_old x h')

private theorem maskBitsExtend {old todo : List ((C root).D r.tested.val)}
    {allowed : Finset ((C root).D r.tested.val)} {a : (C root).D r.tested.val}
    (h : Mask root r old (a :: todo) allowed) (b : Bool) :
    maskBits root r old allowed ++ [b] =
      maskBits root r (old ++ [a]) (updated root r a allowed b) := by
  have ha := fresh_value root r h
  have hnot : a ∉ allowed := fun hx => ha (h.allowed_old a hx)
  cases b with
  | false => simp [maskBits, updated, hnot]
  | true =>
    simp only [maskBits, updated, ite_true, List.map_append, List.map_cons, List.map_nil,
      Finset.mem_insert, true_or, decide_true]
    apply congrArg (fun l => l ++ [true])
    apply List.map_congr_left
    intro x hx
    have neq : x ≠ a := fun eq => ha (eq ▸ hx)
    simp [neq]

private def semanticState (tag : Word) (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) : Word :=
  visitState number root r tag todo (maskBits root r old allowed) seen

private theorem cachePrepend (q : Query (C root).D) (seen : PinCache (C root)) (b : Bool) :
    ClassPinReplay.insertReplyWord b (CacheEncoding.queryWord (C root) number q,
       ClassPinReplay.encodeCache number (C root) seen) =
      ClassPinReplay.encodeCache number (C root) ((q,b) :: seen) := rfl

private def observedAction (os : List OracleDriverSpec.Observation) : Word :=
  transitionWord (.continue os [])

def scriptHead (p : Script w (Outcome w)) : Word :=
  match p with
  | .done a => transitionWord (.finish (outcomeWord number a))
  | .observe e _ _ => observedAction (eventObservations number e)
  | .ask raw _ => transitionWord (.query (rawQueryWord number raw) [])

def scriptMove (p : Script w (Outcome w)) (b : Bool) : Script w (Outcome w) :=
  match p with
  | .done a => .done a
  | .observe _ _ next => next
  | .ask _ next => next b

private theorem observedAction_wire (os : List OracleDriverSpec.Observation) :
    observedAction os = observationWire os := by
  simp [observedAction, observationWire, transitionWord, OracleDriverSpec.transitionWord]

private theorem queryWire_action (raw : Word) :
    queryWire raw = transitionWord (.query raw []) := by
  simp [queryWire, transitionWord, OracleDriverSpec.transitionWord]

private theorem capOutput_rawReply (mask : Word) (closed : Bool) (tuples : Nat) (raw : Option Word) :
    PairStage.rawReply (capOutput mask closed tuples raw) = frameReply raw := by
  simp only [PairStage.rawReply, capOutput, PairStage.readField_eq, Option.map_some, Option.getD_some]

private theorem capOutput_observations (mask : Word) (closed : Bool) (tuples : Nat) (raw : Option Word) :
    PairStage.capObservations (capOutput mask closed tuples raw) =
      TableControl.closureObservations mask closed tuples := by
  simp only [PairStage.capObservations, PairStage.capMask, PairStage.capDelay, PairStage.parseDelay,
    PairStage.capClosed, PairStage.headBit, PairStage.checkpoint, PairStage.readField_eq,
    capOutput, TableControl.closureObservations, List.tail_cons, List.headD_cons, readUnary_encode,
    Option.map_some, Option.getD_some]

private theorem finishCap_exact (allowed : Finset ((C root).D r.tested.val))
    (h : allowed.Nonempty ∧ allowed ⊂ Finset.univ) :
    restartWire (QueryDispatch.strip (capAtResult number S r.tested.val.val allowed)) =
      transitionWord (.finish (outcomeWord number (restartOutcome
        (capAt S r.tested.val.val allowed)))) := by
  simp only [restartWire, PairStage.capRestart, capAtResult, ite_eq_left h, QueryDispatch.strip,
    RetainedPair.nextArgument, ite_true, Option.getD_some, capOutput_rawReply]
  cases hcap : capAt S r.tested.val.val allowed <;>
    simp only [frameReply, Option.map_none, Option.map_some, restartOutcome, outcomeWord]

private theorem observationCap_exact (allowed : Finset ((C root).D r.tested.val))
    (h : allowed.Nonempty ∧ allowed ⊂ Finset.univ) :
    closureWire (QueryDispatch.strip (capAtResult number S r.tested.val.val allowed)) =
      observedAction (eventObservations number (capAtClosureEvent S r.tested.val.val allowed)) := by
  simp only [closureWire, observedAction_wire, capAtResult, ite_eq_left h, QueryDispatch.strip,
    RetainedPair.nextArgument, ite_true, Option.getD_some, capOutput_observations,
    TableControl.capAtObservations_exact]


private theorem afterClosure_script (a : (C root).D r.tested.val)
    (todo : List ((C root).D r.tested.val)) (allowed : Finset ((C root).D r.tested.val))
    (seen : PinCache (C root))
    (miss : seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a)) = none)
    (notSingleton : ¬ (r.repin a).singletonOnly) :
    let q := r.repin a
    let P := (C root).retained (fun x : q.retained => x.val) q.tables
    tailScript root r (a :: todo) allowed seen =
      (reportCap P q.caps).bind fun _ =>
        (requestScript (FiniteDecisionSpec.queryFrame (C root) q)).bind fun b =>
          afterPin root r a todo allowed b ((q,b) :: seen) := by
  dsimp only
  rw [tailScript_cons, runCachedPin, miss, ite_eq_right notSingleton]
  simp only [script_bind_assoc]
  rfl

private theorem closedState_exact {complete : ClassPinCompletion.Input → Word} {k : Nat}
    (hc : ∀ (S : Frame.{u,0} w) (root : S.Variable), arityBounded k S →
      let C := testComponent S root
      ∀ (r : FailedPin C.D (D (A := A))) (allowed : Finset (C.D r.tested.val)),
        complete (FrameEncodingSpec.frameWord number S, writePositionList (componentRecord number S root).1,
          FrameEncodingSpec.frameWord number C, writePin (pinIndex number r.endpoint),
          (C.values r.tested.val).map fun a => decide (a ∈ allowed)) =
          capAtResult number S r.tested.val.val allowed)
    (hs : arityBounded k S)
    (tag : Word) (old : List ((C root).D r.tested.val)) (allowed : Finset ((C root).D r.tested.val))
    (seen : PinCache (C root)) (visited : Mask root r old [] allowed) :
    completePacket complete (semanticState number root r tag old [] allowed seen) =
      capAtResult number S r.tested.val.val allowed := by
  have ho : old = (C root).values r.tested.val := by simpa using visited.order
  simp only [semanticState, visitState, pinContext, List.flatMap_nil, completePacket_pack, maskBits, ho]
  exact hc S root hs r allowed

private theorem observe_pinReply (b : Bool) (tag : Word)
    (old : List ((C root).D r.tested.val)) (a : (C root).D r.tested.val)
    (todo : List ((C root).D r.tested.val)) (allowed : Finset ((C root).D r.tested.val))
    (seen : PinCache (C root)) :
    replyWire b (semanticState number root r tag old (a :: todo) allowed seen) =
      observedAction (eventObservations (w := w) number (.pinReply a.val b)) := by
  simp [replyWire, semanticState, visitState, observedAction_wire, oneObs, eventObservations]

private theorem pack_part (tag : Word) (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    branchTag (semanticState number root r tag old todo allowed seen) = tag := by
  simp [semanticState, visitState]

private theorem group_observed (seen : PinCache (C root)) :
    firstWire (D (A := A))
      (visitState number root r groupTag ((C root).values r.tested.val) [] seen) =
      observedAction (eventObservations (w := w) number
        (.classPins ((C root).vars.idxOf r.tested.val)
          ((C root).values r.tested.val).length)) := by
  rw [ClassPinReplay.familyEventWord_exact]
  simp [firstWire, visitState, pinContext, observedAction_wire, oneObs]

private theorem codeSave {k : Nat} (hs : arityBounded k (C root))
    (p : Pin (C root).D (D (A := A))) (hp : preparePin (C root).vars (C root).tables p = some r)
    (tag : Word) (old : List ((C root).D r.tested.val)) (a : (C root).D r.tested.val)
    (todo : List ((C root).D r.tested.val)) (allowed : Finset ((C root).D r.tested.val))
    (seen : PinCache (C root)) (h : Mask root r old (a :: todo) allowed) (b : Bool) :
    saveReply (ClassPinWork.native number w k) b
        (semanticState number root r tag old (a :: todo) allowed seen) =
      semanticState number root r nextTag (old ++ [a]) todo (updated root r a allowed b)
        (if (seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a))).isSome
          then seen else (r.repin a,b) :: seen) := by
  unfold saveReply
  simp only [semanticState]
  rw [packet_exact number root r hs p hp]
  simp only [visitState, List.flatMap_cons, context_pack, remainingValues_pack, replies_pack, cache_pack,
    maskBitsExtend root r h]
  cases hit : seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a)) with
  | some hit => simp
  | none => by_cases hs : (r.repin a).singletonOnly <;> simp [hs, cachePrepend]

/-- State relation for the saved failed family. All values are visited in
component value order. The mask tracks exactly the visited true replies,
and the cache is kept across every visit. -/
inductive Represents : Word → Script w (Outcome w) → Prop where
  | grouping (seen : PinCache (C root)) :
      Represents (visitState number root r groupTag ((C root).values r.tested.val) [] seen)
        ((completeClassPins (C root) r seen).bind (capScript root r))
  | scanning {old todo allowed seen} (h : Mask root r old todo allowed) :
      Represents (semanticState number root r nextTag old todo allowed seen)
        (tailScript root r todo allowed seen)
  | waiting {old a todo allowed seen} (h : Mask root r old (a :: todo) allowed)
      (q : Frame.{u,0} w)
      (found : FiniteDecisionSpec.queryFrame (C root) (r.repin a) = some q)
      (miss : seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a)) = none)
      (notSingleton : ¬ (r.repin a).singletonOnly) :
      Represents (semanticState number root r queryTag old (a :: todo) allowed seen)
        (.ask q fun b => afterPin root r a todo allowed b ((r.repin a,b) :: seen))
  | replying {old a todo allowed seen} (h : Mask root r old (a :: todo) allowed)
      (miss : seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a)) = none)
      (b : Bool) :
      Represents (semanticState number root r (if b then trueTag else falseTag) old (a :: todo) allowed seen)
        (afterPin root r a todo allowed b ((r.repin a,b) :: seen))
  | finished {old allowed seen} (h : Mask root r old [] allowed) :
      Represents (semanticState number root r finishTag old [] allowed seen)
        (.done (restartOutcome (capAt S r.tested.val.val allowed)))

theorem start_represents (seen : PinCache (C root)) :
    Represents number root r (start (D (A := A)) (familyInput number root r seen))
      ((completeClassPins (C root) r seen).bind fun allowed =>
        (reportCapAt S r.tested.val.val allowed).bind fun _ =>
          pure (restartOutcome (capAt S r.tested.val.val allowed))) := by
  rw [start_exact]
  exact .grouping seen


/-- One grouping checkpoint, at most three events per value, and the
pointed-cap closure bound the total number of family events. -/
theorem family_height (seen : PinCache (C root)) :
    ((completeClassPins (C root) r seen).bind (capScript root r)).height ≤ 3 * D (A := A) + 2 := by
  have h (allowed : Finset ((C root).D r.tested.val)) : (capScript root r allowed).height ≤ 1 := by
    unfold capScript
    apply (bind_height_bound (height_capAt S _ allowed) (rest := 0) ?_).trans (by omega)
    intro _
    exact Nat.zero_le 0
  have b := bind_height_bound (height_completeClassPins (C root) r seen) h
  change _ ≤ 3 * Fintype.card A + 2
  exact b.trans (by omega)

private theorem hasValues_sem_nil (tag : Word) {old allowed seen} :
    hasValues (semanticState number root r tag old [] allowed seen) = false := by
  simp [semanticState, visitState]

private theorem hasValues_sem_cons (tag : Word) {old a todo allowed seen} :
    hasValues (semanticState number root r tag old (a :: todo) allowed seen) = true := by
  simp [semanticState, visitState]

private theorem relabel_sem (tag new : Word) {old todo allowed seen} :
    relabel new (semanticState number root r tag old todo allowed seen) =
      semanticState number root r new old todo allowed seen := by
  simp [semanticState, visitState]

private theorem finishCap_all (allowed : Finset ((C root).D r.tested.val)) :
    restartWire (QueryDispatch.strip (capAtResult number S r.tested.val.val allowed)) =
      transitionWord (.finish (outcomeWord number (restartOutcome
        (capAt S r.tested.val.val allowed)))) := by
  by_cases h : allowed.Nonempty ∧ allowed ⊂ Finset.univ
  · exact finishCap_exact number root r allowed h
  · have hr : capAt S r.tested.val.val allowed = none := by rw [capAt, ite_eq_right h]
    rw [hr, capAtResult, ite_eq_right h]
    rfl

private theorem terminal_no_cap (allowed : Finset ((C root).D r.tested.val))
    (h : ¬ (allowed.Nonempty ∧ allowed ⊂ Finset.univ)) :
    capScript root r allowed = .done (restartOutcome (capAt S r.tested.val.val allowed)) := by
  rw [capScript, reportCapAt, ite_eq_right h]
  rfl

private theorem capScript_some (allowed : Finset ((C root).D r.tested.val))
    (h : allowed.Nonempty ∧ allowed ⊂ Finset.univ) :
    scriptHead number (capScript root r allowed) =
      observedAction (eventObservations number (capAtClosureEvent S r.tested.val.val allowed)) := by
  rw [capScript, reportCapAt, ite_eq_left h]
  rfl

private theorem emit_scan_head {k : Nat} (hs : arityBounded k (C root))
    (p : Pin (C root).D (D (A := A))) (hp : preparePin (C root).vars (C root).tables p = some r)
    (complete : ClassPinCompletion.Input → Word)
    (old : List ((C root).D r.tested.val)) (a : (C root).D r.tested.val)
    (todo : List ((C root).D r.tested.val)) (allowed : Finset ((C root).D r.tested.val))
    (seen : PinCache (C root)) :
    emitNext (ClassPinWork.native number w k) complete
      (semanticState number root r nextTag old (a :: todo) allowed seen) =
      scriptHead number (tailScript root r (a :: todo) allowed seen) := by
  unfold emitNext
  rw [hasValues_sem_cons, ite_eq_left rfl, semanticState, packet_exact number root r hs p hp]
  cases lookup : seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a)) with
  | some hit =>
    have hscrip : tailScript root r (a :: todo) allowed seen =
        afterPin root r a todo allowed hit.2 seen := by
      rw [tailScript_cons, runCachedPin, lookup]
      rfl
    rw [hscrip]
    have hroute (b : Bool) : smallReply [false,b] = b := by cases b <;> rfl
    have hcl (b : Bool) : (([false,b] : Word) == [true,true]) = false := by cases b <;> rfl
    simp only [needsClosure, route_workWord, hcl, Bool.false_eq_true, ite_false, hroute]
    exact observe_pinReply number root r hit.2 nextTag old a todo allowed seen
  | none =>
    by_cases singleton : (r.repin a).singletonOnly
    · simp only [ite_eq_left singleton]
      have hscrip : tailScript root r (a :: todo) allowed seen =
          afterPin root r a todo allowed ((r.repin a).reply (fun _ => false))
            ((r.repin a, (r.repin a).reply (fun _ => false)) :: seen) := by
        rw [tailScript_cons, runCachedPin, lookup, ite_eq_left singleton]
        rfl
      rw [hscrip]
      have hroute (b : Bool) : smallReply [true,false,b] = b := by cases b <;> rfl
      have hcl (b : Bool) : (([true,false,b] : Word) == [true,true]) = false := by cases b <;> rfl
      simp only [needsClosure, route_workWord, hcl, Bool.false_eq_true, ite_false, hroute]
      exact observe_pinReply number root r ((r.repin a).reply (fun _ => false)) nextTag old a todo allowed seen
    · simp only [ite_eq_right singleton]
      rw [afterClosure_script root r a todo allowed seen lookup singleton]
      simp only [needsClosure, route_workWord, beq_self_eq_true, ite_true, closure_workWord]
      rw [closureWire, PairStage.capObservations_exact]
      simp [scriptHead, reportCap, report, Script.bind, observedAction_wire]

private theorem emit_nextPhase (work : Word × Word → Word) (complete : ClassPinCompletion.Input → Word)
    (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    emit (D (A := A)) work complete (semanticState number root r nextTag old todo allowed seen) =
      emitNext work complete (semanticState number root r nextTag old todo allowed seen) := by
  simp only [emit, atTag, pack_part]
  rfl

private theorem emit_waitPhase (work : Word × Word → Word) (complete : ClassPinCompletion.Input → Word)
    (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    emit (D (A := A)) work complete (semanticState number root r queryTag old todo allowed seen) =
      queryPacketWire (pinPacket work (semanticState number root r queryTag old todo allowed seen)) := by
  simp only [emit, atTag, pack_part]
  rfl

private theorem emit_endPhase (work : Word × Word → Word) (complete : ClassPinCompletion.Input → Word)
    (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    emit (D (A := A)) work complete (semanticState number root r finishTag old todo allowed seen) =
      restartWire (QueryDispatch.strip (completePacket complete (semanticState number root r finishTag old todo allowed seen))) := by
  simp only [emit, atTag, pack_part]
  rfl

/-- The next encoded event agrees with the head of the represented residual
script for every Boolean reply prefix. -/
theorem emit_exact {complete : ClassPinCompletion.Input → Word} {k : Nat}
    (hc : ∀ (S : Frame.{u,0} w) (root : S.Variable), arityBounded k S →
      let C := testComponent S root
      ∀ (r : FailedPin C.D (D (A := A))) (allowed : Finset (C.D r.tested.val)),
        complete (FrameEncodingSpec.frameWord number S, writePositionList (componentRecord number S root).1,
          FrameEncodingSpec.frameWord number C, writePin (pinIndex number r.endpoint),
          (C.values r.tested.val).map fun a => decide (a ∈ allowed)) =
          capAtResult number S r.tested.val.val allowed)
    (hs : arityBounded k S)
    (p : Pin (C root).D (D (A := A))) (hp : preparePin (C root).vars (C root).tables p = some r)
    {state : Word} {residual : Script w (Outcome w)}
    (h : Represents number root r state residual) :
    emit (D (A := A)) (ClassPinWork.native number w k) complete state = scriptHead number residual := by
  have hC := (FrameEncoding.componentShape S root k hs).1
  cases h with
  | grouping seen =>
    rw [complete_bind_cap]
    simpa [emit, atTag, visitState, scriptHead, report, Script.bind] using group_observed number root r seen
  | scanning h =>
    rename_i old todo allowed seen
    rw [emit_nextPhase]
    cases todo with
    | cons a todo =>
      exact emit_scan_head number root r hC p hp complete old a todo allowed seen
    | nil =>
      have hpack := closedState_exact number root r hc hs nextTag old allowed seen h
      unfold emitNext
      rw [hasValues_sem_nil]
      simp only [Bool.false_eq_true, ite_false, hpack]
      change (if (capAtResult number S r.tested.val.val allowed).headD false then _ else failed) =
        scriptHead number (capScript root r allowed)
      by_cases proper : allowed.Nonempty ∧ allowed ⊂ Finset.univ
      · rw [capScript_some number root r allowed proper]
        have tag : (capAtResult number S r.tested.val.val allowed).headD false = true := by
          rw [capAtResult, ite_eq_left proper]
          rfl
        rw [ite_eq_left tag]
        exact observationCap_exact number root r allowed proper
      · rw [terminal_no_cap root r allowed proper, capAtResult, ite_eq_right proper]
        have hr : capAt S r.tested.val.val allowed = none := by rw [capAt, ite_eq_right proper]
        simp only [List.headD_nil, Bool.false_eq_true, ite_false, failed, scriptHead, hr,
          restartOutcome, outcomeWord, transitionWord]
  | waiting h q found miss hn =>
    rename_i old a todo allowed seen
    rw [emit_waitPhase]
    unfold semanticState
    rw [packet_exact number root r hC p hp, miss]
    simp only [ite_eq_right hn, queryPacketWire, raw_workWord, found, Option.map_some, frameReply,
      QueryDispatch.strip, RetainedPair.nextArgument, ite_true, Option.getD_some, rawQueryWord,
      queryWire_action, scriptHead]
  | replying h miss b =>
    rename_i old a todo allowed seen
    cases b <;>
      simpa [emit, atTag, pack_part, groupTag, nextTag, queryTag, falseTag, trueTag, afterPin,
        report, Script.bind, scriptHead] using
          (observe_pinReply number root r _ _ old a todo allowed seen)
  | finished h =>
    rename_i old allowed seen
    have hpack := closedState_exact number root r hc hs finishTag old allowed seen h
    rw [emit_endPhase, hpack]
    exact finishCap_all number root r allowed


private theorem move_nextPhase (work : Word × Word → Word) (reply : Bool)
    (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    move work (reply, semanticState number root r nextTag old todo allowed seen) =
      moveNext work (semanticState number root r nextTag old todo allowed seen) := by
  simp only [move, step, atTag, pack_part]
  rfl

private theorem move_waitPhase (work : Word × Word → Word) (reply : Bool)
    (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    move work (reply, semanticState number root r queryTag old todo allowed seen) =
      semanticState number root r (if reply then trueTag else falseTag) old todo allowed seen := by
  have h : move work (reply, semanticState number root r queryTag old todo allowed seen) =
      relabel (if reply then trueTag else falseTag) (semanticState number root r queryTag old todo allowed seen) := by
    simp only [move, step, atTag, pack_part]
    rfl
  rw [h, relabel_sem]

private theorem move_replyPhase (work : Word × Word → Word) (reply b : Bool)
    (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    move work (reply, semanticState number root r (if b then trueTag else falseTag) old todo allowed seen) =
      saveReply work b (semanticState number root r (if b then trueTag else falseTag) old todo allowed seen) := by
  cases b <;> simp only [move, step, atTag, pack_part, Bool.false_eq_true, ite_false, ite_true] <;> rfl

private theorem move_finishPhase (work : Word × Word → Word) (reply : Bool)
    (old todo : List ((C root).D r.tested.val))
    (allowed : Finset ((C root).D r.tested.val)) (seen : PinCache (C root)) :
    move work (reply, semanticState number root r finishTag old todo allowed seen) =
      semanticState number root r finishTag old todo allowed seen := by
  simp only [move, step, atTag, pack_part]
  rfl

private theorem capScript_move (allowed : Finset ((C root).D r.tested.val)) (b : Bool) :
    scriptMove (capScript root r allowed) b =
        .done (restartOutcome (capAt S r.tested.val.val allowed)) := by
  unfold capScript reportCapAt
  split <;> rfl

/-- A query step consumes exactly its supplied bit. Other steps ignore
that bit and perform only the corresponding local observation. -/
theorem move_exact {k : Nat} (hs : arityBounded k S)
    (p : Pin (C root).D (D (A := A))) (hp : preparePin (C root).vars (C root).tables p = some r)
    {state : Word} {residual : Script w (Outcome w)}
    (h : Represents number root r state residual) (reply : Bool) :
    Represents number root r (move (ClassPinWork.native number w k) (reply, state))
      (scriptMove residual reply) := by
  have hC := (FrameEncoding.componentShape S root k hs).1
  cases h with
  | grouping seen =>
    rw [complete_bind_cap]
    have h : Mask root r [] ((C root).values r.tested.val) ∅ :=
      ⟨by simp, fun a ha => (Finset.notMem_empty a ha).elim⟩
    simpa [move, step, atTag, visitState, scriptMove, report, Script.bind, semanticState, maskBits]
      using (Represents.scanning (number := number) h (seen := seen))
  | scanning h =>
    rename_i old todo allowed seen
    rw [move_nextPhase]
    cases todo with
    | nil =>
      rw [show tailScript root r [] allowed seen = capScript root r allowed from rfl, capScript_move]
      unfold moveNext
      rw [hasValues_sem_nil]
      simp only [Bool.false_eq_true, ite_false, relabel_sem]
      exact .finished h
    | cons a todo =>
      unfold moveNext
      rw [hasValues_sem_cons, ite_eq_left rfl]
      dsimp only
      have packet := packet_exact number root r hC p hp nextTag a todo (maskBits root r old allowed) seen
      change pinPacket (ClassPinWork.native number w k) (semanticState number root r nextTag old (a :: todo) allowed seen) = _ at packet
      rw [packet]
      cases lookup : seen.find? (fun e => FiniteDecisionSpec.Query.same (C root) e.1 (r.repin a)) with
      | some hit =>
        have hscrip : tailScript root r (a :: todo) allowed seen =
            afterPin root r a todo allowed hit.2 seen := by
          rw [tailScript_cons, runCachedPin, lookup]
          rfl
        rw [hscrip]
        have qsave := codeSave number root r hC p hp nextTag old a todo allowed seen h hit.2
        rw [lookup] at qsave
        have hroute (k : Word) (b : Bool) :
            needsClosure (ClassPinWork.workWord k [false,b] [] []) = false ∧
            smallReply (route (ClassPinWork.workWord k [false,b] [] [])) = b := by
          rw [needsClosure, route_workWord]
          cases b <;> exact ⟨rfl,rfl⟩
        rcases hroute (CacheEncoding.queryWord (C root) number (r.repin a)) hit.2 with ⟨hcl, hbit⟩
        simp only [hcl, Bool.false_eq_true, ite_false, hbit, qsave, Option.isSome_some, ite_true]
        exact .scanning (maskExtend root r h hit.2)
      | none =>
        by_cases singleton : (r.repin a).singletonOnly
        · let b := (r.repin a).reply (fun _ => false)
          have hscrip : tailScript root r (a :: todo) allowed seen =
              afterPin root r a todo allowed b ((r.repin a,b) :: seen) := by
            rw [tailScript_cons, runCachedPin, lookup, ite_eq_left singleton]
            rfl
          rw [hscrip]
          have qsave := codeSave number root r hC p hp nextTag old a todo allowed seen h b
          rw [lookup] at qsave
          have hroute (k : Word) (b : Bool) :
              needsClosure (ClassPinWork.workWord k [true,false,b] [] []) = false ∧
              smallReply (route (ClassPinWork.workWord k [true,false,b] [] [])) = b := by
            rw [needsClosure, route_workWord]
            cases b <;> exact ⟨rfl,rfl⟩
          rcases hroute (CacheEncoding.queryWord (C root) number (r.repin a)) b with ⟨hcl, hbit⟩
          have hbit' : b = (r.repin a).reply (fun _ => false) := rfl
          rw [hbit'] at hcl hbit qsave
          simp only [ite_eq_left singleton, hcl, Bool.false_eq_true, ite_false, hbit, qsave,
            Option.isSome_none]
          exact .scanning (maskExtend root r h b)
        · rw [afterClosure_script root r a todo allowed seen lookup singleton]
          have hcl (k c r : Word) : needsClosure (ClassPinWork.workWord k [true,true] c r) = true := by
            rw [needsClosure, route_workWord]
            rfl
          simp only [ite_eq_right singleton, hcl, ite_true, raw_workWord]
          cases raw : FiniteDecisionSpec.queryFrame (C root) (r.repin a) with
          | none =>
            -- The absent raw tag supplies a local negative answer without reading a bit.
            simp only [Option.map_none, frameReply, List.headD_nil, Bool.false_eq_true, ite_false,
              relabel_sem]
            exact .replying h lookup false
          | some q =>
            simp only [Option.map_some, frameReply, List.headD_cons, ite_true, relabel_sem]
            exact .waiting h q raw lookup singleton
  | waiting h q found miss hn =>
    rw [move_waitPhase]
    exact .replying h miss reply
  | replying h miss b =>
    rename_i old a todo allowed seen
    rw [move_replyPhase, codeSave number root r hC p hp _ old a todo allowed seen h b]
    simp only [miss, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact .scanning (maskExtend root r h b)
  | finished h =>
    rw [move_finishPhase]
    exact .finished h

end Exact


/-- Replaying a list of supplied replies counts one local controller move
per list element. Callers include an arbitrary placeholder bit for observations. -/
def replayMoves (work : Word × Word → Word) : List Bool → Word → Word
  | [], state => state
  | bit :: rest, state => replayMoves work rest (move work (bit,state))

/-- A fixed number of family events admits a polynomial intermediate-state
bound even when fed malformed initial data. The two reply values share the same
native routine bound. -/
theorem replayMoves_size {work : Word × Word → Word} (hw : polyTime separatePair id work)
    (visits : Nat) : ∃ bound : Polynomial Nat, ∀ (bits : Word) (state : Word),
      bits.length ≤ visits → (replayMoves work bits state).length ≤ bound.eval state.length := by
  obtain ⟨routine⟩ := OracleDriver.WordRoutine.of_polyTime (moveTime hw)
  let step : Polynomial Nat := (RoutineComposition.outputLengthBound routine).comp
    (Polynomial.X + Polynomial.C 3)
  have boundStep (bit : Bool) (state : Word) :
      (move work (bit,state)).length ≤ step.eval state.length := by
    have h := RoutineComposition.outputLength_le routine (bit,state)
    simpa only [step, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, id_eq, TopicsUA.CSP.separatePair_length, List.length_singleton,
      Nat.reduceMul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  induction visits with
  | zero =>
    refine ⟨Polynomial.X, ?_⟩
    intro bits state h
    cases bits with
    | nil => simp [replayMoves]
    | cons b bs => simp at h
  | succ n ih =>
    obtain ⟨bound, hb⟩ := ih
    refine ⟨Polynomial.X + bound.comp step, ?_⟩
    intro bits state h
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
    cases bits with
    | nil => simp [replayMoves]
    | cons b bs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      have hh := (hb bs (move work (b,state)) h).trans
        (RoutineComposition.eval_mono bound (boundStep b state))
      exact hh.trans (Nat.le_add_left _ _)

end TopicsUA.CSP.ConsistencyStage.ClassFamily

namespace TopicsUA.CSP.ConsistencyStage.WeakenedFamily

open TimeModelSpec (Word unary polyTime decisionBit separatePair)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)
open PairPropagationWords.PlanTiming (appendTime keepIfTime)
open FrameEncodingSpec (writeList)
open FiniteDecisionSpec

universe u
variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

section Settling

/-- The outer driver retains the original frame and variable ordinal
alongside the domain mask and the exhausted family body. -/
abbrev Completed := Word × Word × Word × Word

def completedWord (p : Completed) : Word :=
  separatePair (p.1, separatePair (p.2.1, separatePair p.2.2))

private def failed (d : Nat) (bits : Word) : Bool :=
  if bits.length ≤ d then !(bits.all id) else true

private theorem failedTime (d : Nat) : polyTime id decisionBit (failed d) := by
  have h := FrameEncoding.ControlSummary.boundedLookup d (decisionBit ∘ failed d) [true]
    (fun input h => by simp [failed, TimeModelSpec.decisionBit, Nat.not_le.mpr h])
    (fun _ => Or.inl (List.cons_ne_nil _ _))
  exact reencode (eb := id) (id : Word → Word) (fun _ => rfl) (fun _ => rfl) h

private theorem firstTime : polyTime completedWord id (Prod.fst : Completed → Word) :=
  ScopeMask.pairFirst id (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))

private theorem restTime : polyTime completedWord stateWord (Prod.snd : Completed → State) :=
  ScopeMask.pairSecond id stateWord

private theorem ordinalTime : polyTime completedWord id (fun p : Completed => p.2.1) :=
  polyTime_comp restTime (ScopeMask.pairFirst id separatePair)

private theorem domainAndBodyTime : polyTime completedWord separatePair (fun p : Completed => p.2.2) :=
  polyTime_comp restTime (ScopeMask.pairSecond id separatePair)

private theorem bodyFieldTime : polyTime completedWord id (fun p : Completed => p.2.2.2) :=
  polyTime_comp domainAndBodyTime RetainedPair.secondTime

/-- A success tag records that a family failed, including the case where
its proposed cap is empty and the cap routine has no closure report. -/
def settled (cap : Word → Word) (d : Nat) (p : Completed) : Word :=
  if failed d (visited p.2.2.2) then
    true :: cap (p.2.1 ++ finishMask d p.2.2 ++ p.1)
  else []

theorem settledTime {cap : Word → Word} (hc : polyTime id id cap) (d : Nat) :
    polyTime completedWord id (settled cap d) := by
  have hm := polyTime_comp domainAndBodyTime (finishMaskTime d)
  have hb := polyTime_comp bodyFieldTime visitedTime
  have ht := polyTime_comp hb (failedTime d)
  have hargs := appendTime (appendTime ordinalTime hm) firstTime
  exact keepIfTime (PairPropagationWords.PlanTiming.prefixTrueTime (polyTime_comp hargs hc)) ht

private theorem failed_exact (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    failed (Fintype.card A) ((S.values x).map fun a => decide (a ∈ C)) =
      decide (C ≠ Finset.univ) := by
  have hlen : ((S.values x).map fun a => decide (a ∈ C)).length ≤ Fintype.card A := by
    simpa [Frame.values, Fintype.card_coe] using Finset.card_le_univ (S.domains x)
  have hall : ((S.values x).map (fun a => decide (a ∈ C))).all id = true ↔ C = Finset.univ := by
    rw [List.all_map, List.all_eq_true]
    constructor
    · intro h
      ext a
      simp only [Finset.mem_univ, iff_true]
      have ha : a ∈ S.values x := by simp [Frame.values]
      simpa [Function.comp_apply] using h a ha
    · rintro rfl a ha
      simp
  unfold failed
  rw [ite_eq_left hlen]
  cases hb : ((S.values x).map (fun a => decide (a ∈ C))).all id
  · have hne : C ≠ Finset.univ := fun h => by simpa [hb] using hall.mpr h
    exact (decide_eq_true hne).symm
  · have he := hall.mp hb
    subst C
    simp

/-- Classify whether the simultaneous weakening family has a lost value.
On a failure use the original frame for the proper cap. -/
theorem settled_native (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ run : Completed → Word, polyTime completedWord id run ∧
      ∀ (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) (rest pending : Word),
        arityBounded data.arityBound S →
        run (FrameEncodingSpec.frameWord number S, unary (S.vars.idxOf x),
            writeList unary ((S.values x).map fun a => (number a.val).val),
            stateWord (rest, pending, (S.values x).map fun a => decide (a ∈ C))) =
          if C = Finset.univ then [] else true :: ConsistencyTableWordsSpec.capAtResult number S x C := by
  obtain ⟨cap, hcap, exactCap⟩ := ConsistencyTableWords.capAtTime w number data.arityBound
  refine ⟨settled cap (Fintype.card A), settledTime hcap _, ?_⟩
  intro S x C rest pending h
  simp only [settled, visited_exact, failed_exact, finishMask_exact, decide_eq_true_eq]
  by_cases he : C = Finset.univ
  · rw [ite_eq_right (not_not_intro he), ite_eq_left he]
  · rw [ite_eq_left he, ite_eq_right he]
    congr 1
    exact exactCap S x C h

end Settling

end TopicsUA.CSP.ConsistencyStage.WeakenedFamily

namespace TopicsUA.CSP.ConsistencyStage.PairStage


open TimeModelSpec (Word unary)
open ConsistencyStageSpec
open FiniteDecisionSpec
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

theorem capOutputObservations (mask : Word) (closed : Bool) (tuples : Nat) (raw : Option Word) :
    capObservations (ConsistencyTableWordsSpec.capOutput mask closed tuples raw) =
      [⟨[true, false, false] ++ mask, tuples⟩, ⟨[true, true, true, closed], 0⟩] := by
  simp only [capObservations, capClosed, capMask, capDelay, parseDelay, checkpoint,
    ConsistencyTableWordsSpec.capOutput, readField_eq, Option.map_some, Option.getD_some,
    List.tail_cons, readUnary_encode, headBit, List.headD_cons]

theorem capOutputRestart {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A))
    (mask : Word) (closed : Bool) (tuples : Nat) (raw : Option (Frame.{u,0} w)) :
    capRestart (ConsistencyTableWordsSpec.capOutput mask closed tuples
      (raw.map (FrameEncodingSpec.frameWord number))) =
      .finish (outcomeWord number (restartOutcome raw)) := by
  cases raw <;>
    simp only [capRestart, rawReply, ConsistencyTableWordsSpec.capOutput, readField_eq,
      Option.map_some, Option.getD_some, Option.map_none, FrameEncodingSpec.frameReply,
      restartOutcome, outcomeWord]

end TopicsUA.CSP.ConsistencyStage.PairStage

namespace TopicsUA.CSP.ConsistencyStage.WeakPhase

open TimeModelSpec (Word unary polyTime decisionBit separatePair unpairWords optionalPair)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode runOptional)
open FrameWordScans (recordStream polyTime_comp)
open FrameEncodingSpec (frameWord writeList)
open PairPropagationWords.PlanTiming (idTime appendTime constantTime keepIfTime)
open ConsistencyTableWords.RecordOrdering (detach detachTime detach_exact)
open TableControl.PairLeft (read_pair)
open OracleDriverSpec (Observation observationFields)
open ConsistencyStageSpec FiniteDecisionSpec

universe u

set_option backward.isDefEq.respectTransparency false

private def left : Word → Word := TableControl.PairLeft.read
private def right : Word → Word := detach
private theorem leftTime : polyTime id id left := TableControl.PairLeft.time
private theorem rightTime : polyTime id id right := detachTime

@[simp] private theorem left_pair (a b : Word) : left (separatePair (a,b)) = a := read_pair a b
@[simp] private theorem right_pair (a b : Word) : right (separatePair (a,b)) = b := detach_exact a b

private def head (x : Word) : Bool := x.headD false
private theorem headTime : polyTime id decisionBit head := ClassPinPreparationWords.ReportBits.headTime

private def tail : Word → Word := List.tail

private def useTail : Word → Option Word
  | [_] => some []
  | _ => none

private theorem tailTime : polyTime id id tail := by
  have one := FrameEncoding.BoundedPrefix.time 1 0 useTail (by
    intro seen out _ h
    cases seen with
    | nil => simp [useTail] at h
    | cons b seen => cases seen <;> simp_all [useTail])
  have ht := polyTime_comp one QueryDispatch.stripTime
  apply reencode (g := tail) (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases w <;> rfl

private def body (x : Word) : Word := x.tail.tail

private theorem bodyTime : polyTime id id body := polyTime_comp tailTime tailTime

private theorem enc {X Y : Type} {src : X → Word} {dst : Y → Word} {f : X → Y}
    (h : polyTime src dst f) : polyTime src id (dst ∘ f) :=
  reencode (eb := dst) (f := f) (id : X → X) (fun _ => rfl) (fun _ => rfl) h

private theorem prependTime {X : Type} {e : X → Word} {f : X → Word} (tag : Word)
    (h : polyTime e id f) : polyTime e id (fun x => tag ++ f x) :=
  appendTime (constantTime e tag) h

private theorem pairTime {X : Type} {e : X → Word} {f g : X → Word} (hf : polyTime e id f)
    (hg : polyTime e id g) : polyTime e id (fun x => separatePair (f x, g x)) :=
  reencode (eb := separatePair) (id : X → X) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

private theorem notTime : polyTime decisionBit decisionBit (! ·) := by
  let f (input : Word) := if input.length ≤ 1 then [!input.headD false] else []
  have hf := FrameEncoding.ControlSummary.boundedLookup 1 f []
    (fun input h => by simp [f, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)
  exact reencode (eb := id) decisionBit (fun _ => rfl) (fun b => by cases b <;> rfl) hf

private theorem ifTime {X : Type} {e : X → Word} {test : X → Bool} {f g : X → Word}
    (ht : polyTime e decisionBit test) (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => if test x then f x else g x) := by
  have h := appendTime (keepIfTime hf ht) (keepIfTime hg (polyTime_comp ht notTime))
  exact reencode (g := fun x => if test x then f x else g x) (id : X → X) (fun _ => rfl)
    (fun x => by cases he : test x <;> simp [Function.comp_apply, he]) h

private theorem hasDataTime : polyTime id decisionBit (fun x : Word => !x.isEmpty) := by
  have hf := FrameEncoding.RankSummary.finiteBitPolyTime 1 (fun x : Word => !x.isEmpty) true (by
    intro input h; cases input <;> simp_all)
  exact reencode (eb := id) (id : Word → Word) (fun _ => rfl) (fun _ => rfl) hf

private def front (q : Word) : Word := ((unpairWords q).map Prod.fst).getD []
private def rest (q : Word) : Word := ((unpairWords q).map Prod.snd).getD []

private theorem frontTime : polyTime id id front := by
  have hf : polyTime optionalPair id (fun x : Option (Word × Word) => (x.map Prod.fst).getD []) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun x => by cases x <;> rfl) (fun _ => rfl) (runOptional (ScopeMask.pairFirst id id))
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime hf

private theorem restTime : polyTime id id rest := by
  have hf : polyTime optionalPair id (fun x : Option (Word × Word) => (x.map Prod.snd).getD []) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun x => by cases x <;> rfl) (fun _ => rfl) (runOptional RetainedPair.secondTime)
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime hf

private theorem stream_cons (a : Word) (q : List Word) :
    recordStream (a :: q) = TimeModelSpec.pairWords a (recordStream q) := by
  simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]

@[simp] private theorem front_record (a : Word) (q : List Word) :
    front (recordStream (a :: q)) = a := by
  simp [front, stream_cons, TopicsUA.CSP.unpairWords_pair]

@[simp] private theorem rest_record (a : Word) (q : List Word) :
    rest (recordStream (a :: q)) = recordStream q := by
  simp [rest, stream_cons, TopicsUA.CSP.unpairWords_pair]

abbrev Initial := Word × Word × Word

def initialWord (p : Initial) : Word := separatePair (p.1, separatePair p.2)

def groupState (queue entry nonlinear : Word) : Word :=
  [false, false] ++ initialWord (queue, entry, nonlinear)

def activeState (family point queue entry nonlinear : Word) : Word :=
  [false, true] ++ separatePair (family, separatePair (point, initialWord (queue, entry, nonlinear)))

def capState (cap : Word) : Word := [true, false] ++ cap

def doneState (answer : Word) : Word := [true, true] ++ answer

def pointed (cap : Word) : Word :=
  if head cap then capState (tail cap) else doneState [false, false]

private theorem pointedTime : polyTime id id pointed :=
  ifTime headTime (prependTime [true, false] tailTime) (constantTime id [true, true, false, false])

/-- If all weakened families succeeded, retain the original entry at affine handoff,
or execute the precomputed terminal nonlinear cap. -/
def initial (p : Initial) : Word :=
  if !p.1.isEmpty then groupState p.1 p.2.1 p.2.2
  else if head p.2.2 then capState (tail p.2.2)
  else doneState ([true, true] ++ p.2.1)

theorem initialTime : polyTime initialWord id initial := by
  have hq := ScopeMask.pairFirst (id : Word → Word) separatePair
  have hr := ScopeMask.pairSecond (id : Word → Word) separatePair
  have he := polyTime_comp hr (ScopeMask.pairFirst id id)
  have hn := polyTime_comp hr RetainedPair.secondTime
  have hin : polyTime initialWord id initialWord :=
    reencode (g := initialWord) initialWord (fun _ => rfl) (fun _ => rfl) idTime
  exact ifTime (polyTime_comp (g := fun x : Word => !x.isEmpty) hq hasDataTime) (prependTime [false,false] hin)
    (ifTime (polyTime_comp hn headTime)
      (prependTime [true,false] (polyTime_comp hn tailTime)) (prependTime [true,true,true,true] he))

private def groupPoint (payload : Word) : Word :=
  separatePair (left (front (left payload)), left (right (front (left payload))))

private theorem groupPointTime : polyTime id id groupPoint := by
  have h := polyTime_comp leftTime frontTime
  exact pairTime (polyTime_comp h leftTime) (polyTime_comp (polyTime_comp h rightTime) leftTime)

private def groupPins (payload : Word) : Word := right (right (front (left payload)))

private theorem groupPinsTime : polyTime id id groupPins := by
  have gather := polyTime_comp leftTime frontTime
  have doub := polyTime_comp (g := right) rightTime rightTime
  exact polyTime_comp (g := right ∘ right) gather doub

private def groupQueue (payload : Word) : Word := rest (left payload)
private theorem groupQueueTime : polyTime id id groupQueue := polyTime_comp leftTime restTime

private def activeRest (payload : Word) : Word := right (right payload)
private theorem activeRestTime : polyTime id id activeRest := polyTime_comp (g := right) rightTime rightTime

private def activePoint (payload : Word) : Word := left (right payload)
private theorem activePointTime : polyTime id id activePoint := polyTime_comp rightTime leftTime

private def capOutputWord : Word → Word := transitionWord ∘ PairStage.capRestart
private theorem capOutputTime : polyTime id id capOutputWord := enc PairStage.capRestartTime

private def emitGroup (payload : Word) : Word :=
  [false, false] ++ observationFields (WeakenedFamily.groupObservation
    (left (groupPoint payload), right (groupPoint payload)))

private theorem emitGroupTime : polyTime id id emitGroup := by
  have hl := polyTime_comp groupPointTime leftTime
  have hr := polyTime_comp groupPointTime rightTime
  have ha := ConsistencyTableWords.CapAssembly.pairFanoutTime hl hr
  have ho := polyTime_comp ha (enc WeakenedFamily.groupObservationTime)
  exact prependTime [false,false] ho

private def emitFamily (family : Word) : Word :=
  let payload := body family
  if head family then
    if head (tail family) then transitionWord (WeakenedFamily.renderReply true (payload, []))
    else transitionWord (WeakenedFamily.renderReply false (payload, []))
  else if head (tail family) then transitionWord (WeakenedFamily.renderQuery (payload, []))
  else transitionWord (WeakenedFamily.renderClosure (payload, []))

private theorem emitFamilyTime : polyTime id id emitFamily := by
  have hp := ConsistencyTableWords.CapAssembly.pairFanoutTime bodyTime (constantTime id [])
  have lift {f : Word × Word → Transition} (hf : polyTime separatePair transitionWord f) :
      polyTime id id (fun w => transitionWord (f (body w, []))) := by
    exact polyTime_comp hp (enc hf)
  have hh := polyTime_comp tailTime headTime
  exact ifTime headTime
    (ifTime hh (lift (WeakenedFamily.renderReplyTime true)) (lift (WeakenedFamily.renderReplyTime false)))
    (ifTime hh (lift WeakenedFamily.renderQueryTime) (lift WeakenedFamily.renderClosureTime))

private def emitCap (payload : Word) : Word :=
  [false,false] ++ observationFields (PairStage.capObservations payload)

private theorem emitCapTime : polyTime id id emitCap := by
  have h := enc PairStage.capObservationsTime
  exact prependTime [false,false] h

private def emitCore (input : Word) : Word :=
  if head input then
    if head (tail input) then true :: body input else emitCap (body input)
  else
    if head (tail input) then emitFamily (left (body input)) else emitGroup (body input)

private theorem emitCoreTime : polyTime id id emitCore := by
  have hh := polyTime_comp tailTime headTime
  exact ifTime headTime
    (ifTime hh (prependTime [true] bodyTime) (polyTime_comp (g := emitCap) bodyTime emitCapTime))
    (ifTime hh (polyTime_comp (polyTime_comp bodyTime leftTime) emitFamilyTime)
      (polyTime_comp (g := emitGroup) bodyTime emitGroupTime))

/-- Render without any saved continuation. An incomplete control tag
is rejected before reading a payload. -/
def emit (input : Word) : Word :=
  if !input.tail.isEmpty then emitCore input else [true,false,false]

theorem emitTime : polyTime id id emit :=
  ifTime (polyTime_comp (g := fun x : Word => !x.isEmpty) tailTime hasDataTime) emitCoreTime (constantTime id [true,false,false])

private def familyStart (pins : Word) : Word :=
  [false,false] ++ WeakenedFamily.stateWord (pins, [], [])

private theorem familyStartTime : polyTime id id familyStart := by
  have h := pairTime idTime (constantTime id (separatePair ([],[])))
  exact prependTime [false,false] h

private def groupAdvance (payload : Word) : Word :=
  let pins := groupPins payload
  let queue := groupQueue payload
  let context := right payload
  if !pins.isEmpty then
    [false,true] ++ separatePair (familyStart pins, separatePair (groupPoint payload,
      separatePair (queue, context)))
  else initial (queue, left context, right context)

private theorem initialFrom {X : Type} {e : X → Word} {q c : X → Word}
    (hq : polyTime e id q) (hc : polyTime e id c) :
    polyTime e id (fun p => initial (q p, left (c p), right (c p))) := by
  have h := ConsistencyTableWords.CapAssembly.pairFanoutTime hq
    (ConsistencyTableWords.CapAssembly.pairFanoutTime (polyTime_comp hc leftTime) (polyTime_comp hc rightTime))
  exact polyTime_comp h initialTime

private theorem groupAdvanceTime : polyTime id id groupAdvance :=
  ifTime (polyTime_comp (g := fun x : Word => !x.isEmpty) groupPinsTime hasDataTime)
    (prependTime [false,true] (pairTime (polyTime_comp (g := familyStart) groupPinsTime familyStartTime)
      (pairTime groupPointTime (pairTime groupQueueTime rightTime))))
    (initialFrom groupQueueTime rightTime)

def advanceInput (p : Bool × Word) : Word := separatePair ([p.1],p.2)

private def nextFamily (p : Bool × Word) : Word := WeakenedFamily.move (p.1, left p.2)

private theorem nextFamilyTime : polyTime advanceInput id nextFamily :=
  polyTime_comp
    (ConsistencyTableWords.CapAssembly.pairFanoutTime (ScopeMask.pairFirst decisionBit id)
      (polyTime_comp (ScopeMask.pairSecond decisionBit id) leftTime))
    WeakenedFamily.moveTime

/-- Poll replies at the outer invocation. A completed family either continues
with the next queued group or computes a pointed cap on the original frame. -/
private def advanceFamily (settle : WeakenedFamily.Completed → Word) (p : Bool × Word) : Word :=
  let family := nextFamily p
  let fields := activeRest p.2
  let context := right fields
  if !(WeakenedFamily.records (body family)).isEmpty then
    [false,true] ++ separatePair (family, right p.2)
  else
    let point := activePoint p.2
    let result := settle (left context, left point, right point, body family)
    if head result then pointed (tail result)
    else initial (left fields, left context, right context)

private theorem advanceFamilyTime {settle : WeakenedFamily.Completed → Word}
    (hs : polyTime WeakenedFamily.completedWord id settle) :
    polyTime advanceInput id (advanceFamily settle) := by
  have harg := ScopeMask.pairSecond decisionBit (id : Word → Word)
  have hfields := polyTime_comp harg activeRestTime
  have hcontext := polyTime_comp hfields rightTime
  have hpoint := polyTime_comp harg activePointTime
  have hbody := polyTime_comp nextFamilyTime bodyTime
  have htest := polyTime_comp (polyTime_comp hbody WeakenedFamily.recordsTime) hasDataTime
  have hpacked := ConsistencyTableWords.CapAssembly.pairFanoutTime (polyTime_comp hcontext leftTime)
    (ConsistencyTableWords.CapAssembly.pairFanoutTime (polyTime_comp hpoint leftTime)
      (ConsistencyTableWords.CapAssembly.pairFanoutTime (polyTime_comp hpoint rightTime) hbody))
  have hresult := polyTime_comp hpacked hs
  exact ifTime htest
    (prependTime [false,true] (pairTime nextFamilyTime (polyTime_comp harg rightTime)))
    (ifTime (polyTime_comp hresult headTime)
      (polyTime_comp (polyTime_comp hresult tailTime) pointedTime)
      (initialFrom (polyTime_comp hfields leftTime) hcontext))

/-- Advance the weakened per-variable scan. The Boolean argument is only used
when the family is visiting a query state. -/
def move (settle : WeakenedFamily.Completed → Word) (p : Bool × Word) : Word :=
  let input := p.2
  if head input then
    if head (tail input) then input else doneState (tail (capOutputWord (body input)))
  else
    if head (tail input) then advanceFamily settle (p.1, body input) else groupAdvance (body input)

theorem moveTime {settle : WeakenedFamily.Completed → Word}
    (hs : polyTime WeakenedFamily.completedWord id settle) :
    polyTime advanceInput id (move settle) := by
  have hi := ScopeMask.pairSecond decisionBit (id : Word → Word)
  have ht := polyTime_comp hi tailTime
  have hb := polyTime_comp hi bodyTime
  have hh := polyTime_comp ht headTime
  have hp := ConsistencyTableWords.CapAssembly.pairFanoutTime (ScopeMask.pairFirst decisionBit id) hb
  have hc := polyTime_comp (g := capOutputWord) hb capOutputTime
  exact ifTime (polyTime_comp hi headTime)
    (ifTime hh hi (prependTime [true,true] (polyTime_comp hc tailTime)))
    (ifTime hh (polyTime_comp hp (advanceFamilyTime hs)) (polyTime_comp hb groupAdvanceTime))

theorem emit_canonical (input : Word) :
    ∃ t : Transition, emit input = transitionWord t ∧
      (match t with | .continue _ saved | .query _ saved => saved = [] | .finish _ => True) := by
  unfold emit
  split
  swap
  · exact ⟨.finish [false,false], rfl, trivial⟩
  unfold emitCore
  split
  · split
    · exact ⟨.finish (body input), rfl, trivial⟩
    · exact ⟨.continue (PairStage.capObservations (body input)) [], by simp [emitCap, transitionWord,
        OracleDriverSpec.transitionWord], rfl⟩
  · split
    · unfold emitFamily
      dsimp only
      split
      · split
        · exact ⟨.continue _ [], rfl, rfl⟩
        · exact ⟨.continue _ [], rfl, rfl⟩
      · split
        · exact ⟨.query _ [], rfl, rfl⟩
        · exact ⟨.continue _ [], rfl, rfl⟩
    · exact ⟨.continue (WeakenedFamily.groupObservation
        (left (groupPoint (body input)), right (groupPoint (body input)))) [],
        by simp [emitGroup, transitionWord, OracleDriverSpec.transitionWord], rfl⟩

@[simp] theorem initial_empty (entry : Word) : initial ([], entry, []) =
    doneState ([true,true] ++ entry) := rfl

@[simp] theorem initial_cap (entry cap : Word) : initial ([], entry, true :: cap) = capState cap := rfl

@[simp] theorem initial_group (entry nonlinear a : Word) (q : List Word) :
    initial (recordStream (a :: q), entry, nonlinear) =
      groupState (recordStream (a :: q)) entry nonlinear := by
  unfold initial
  rw [stream_cons]
  simp [TimeModelSpec.pairWords]

private theorem groupPoint_exact (x values pins entry nonlinear : Word) (q : List Word) :
    groupPoint (initialWord (recordStream (WeakenedQueue.group x values pins :: q), entry, nonlinear)) =
      separatePair (x, values) := by
  simp [groupPoint, initialWord, WeakenedQueue.group]

private theorem groupPins_exact (x values pins entry nonlinear : Word) (q : List Word) :
    groupPins (initialWord (recordStream (WeakenedQueue.group x values pins :: q), entry, nonlinear)) =
      pins := by simp [groupPins, initialWord, WeakenedQueue.group]

private theorem groupQueue_exact (group entry nonlinear : Word) (q : List Word) :
    groupQueue (initialWord (recordStream (group :: q), entry, nonlinear)) = recordStream q := by
  simp [groupQueue, initialWord]

@[simp] theorem emit_group (x values pins entry nonlinear : Word) (q : List Word) :
    emit (groupState (recordStream (WeakenedQueue.group x values pins :: q)) entry nonlinear) =
      transitionWord (.continue (WeakenedFamily.groupObservation (x,values)) []) := by
  simp only [emit, emitCore, List.isEmpty_cons, Bool.not_false, ite_true, groupState, head, tail, body, List.cons_append, List.nil_append,
    List.headD_cons, List.tail_cons, Bool.false_eq_true, ite_false, emitGroup, groupPoint_exact,
    left_pair, right_pair, transitionWord, OracleDriverSpec.transitionWord, List.append_nil]

@[simp] theorem emit_active_closure (family point queue entry nonlinear : Word) :
    emit (activeState ([false,false] ++ family) point queue entry nonlinear) =
      transitionWord (WeakenedFamily.renderClosure (family, [])) := by
  simp only [emit, emitCore, activeState, head, tail, body, emitFamily, List.cons_append, List.nil_append,
    List.tail_cons, List.isEmpty_cons, Bool.not_false, ite_true, List.headD_cons, Bool.false_eq_true,
    ite_false, left_pair]

@[simp] theorem emit_active_query (family point queue entry nonlinear : Word) :
    emit (activeState ([false,true] ++ family) point queue entry nonlinear) =
      transitionWord (WeakenedFamily.renderQuery (family, [])) := by
  simp only [emit, emitCore, activeState, head, tail, body, emitFamily, List.cons_append, List.nil_append,
    List.tail_cons, List.isEmpty_cons, Bool.not_false, ite_true, List.headD_cons, Bool.false_eq_true,
    ite_false, left_pair]

@[simp] theorem emit_active_reply (b : Bool) (family point queue entry nonlinear : Word) :
    emit (activeState ([true,b] ++ family) point queue entry nonlinear) =
      transitionWord (WeakenedFamily.renderReply b (family, [])) := by
  simp only [emit, emitCore, activeState, head, tail, body, emitFamily, List.cons_append, List.nil_append,
    List.tail_cons, List.isEmpty_cons, Bool.not_false, ite_true, List.headD_cons, Bool.false_eq_true,
    ite_false, left_pair]
  cases b <;> rfl

@[simp] theorem emit_pointed (cap : Word) :
    emit (capState cap) = transitionWord (.continue (PairStage.capObservations cap) []) := by
  simp [emit, emitCore, capState, head, tail, body, emitCap, transitionWord, OracleDriverSpec.transitionWord]

@[simp] theorem emit_done (outcome : Word) :
    emit (doneState outcome) = transitionWord (.finish outcome) := by
  simp [emit, emitCore, doneState, head, tail, body, transitionWord]

@[simp] theorem move_group {settle : WeakenedFamily.Completed → Word}
    (reply : Bool) (x values pins entry nonlinear : Word) (q : List Word) :
    move settle (reply, groupState (recordStream (WeakenedQueue.group x values pins :: q)) entry nonlinear) =
      if !pins.isEmpty then
        activeState ([false,false] ++ WeakenedFamily.stateWord (pins,[],[]))
          (separatePair (x, values)) (recordStream q) entry nonlinear
      else initial (recordStream q, entry, nonlinear) := by
  simp only [move, groupState, head, tail, body, List.cons_append, List.nil_append, List.headD_cons,
    List.tail_cons, Bool.false_eq_true, ite_false]
  simp only [groupAdvance, groupPoint_exact, groupPins_exact, groupQueue_exact, activeState, familyStart]
  unfold initialWord
  rw [right_pair, right_pair, left_pair]
  rfl

theorem move_active {settle : WeakenedFamily.Completed → Word}
    (reply : Bool) (family x values queue entry nonlinear : Word) :
    let next := WeakenedFamily.move (reply, family)
    move settle (reply, activeState family (separatePair (x,values)) queue entry nonlinear) =
      if !(WeakenedFamily.records (body next)).isEmpty then
        activeState next (separatePair (x,values)) queue entry nonlinear
      else
        let result := settle (entry,x,values,body next)
        if head result then pointed (tail result)
        else initial (queue, entry, nonlinear) := by
  simp only [move, activeState, head, tail, body, List.cons_append, List.nil_append, List.headD_cons,
    List.tail_cons, Bool.false_eq_true, ite_false, ite_true]
  simp [advanceFamily, nextFamily, activePoint, activeRest, initialWord, body, head, tail]

@[simp] theorem move_cap {settle : WeakenedFamily.Completed → Word} (b : Bool) (cap : Word) :
    move settle (b, capState cap) = doneState (capOutputWord cap).tail := by
  simp [move, capState, head, tail, body]

@[simp] theorem move_done {settle : WeakenedFamily.Completed → Word} (b : Bool) (outcome : Word) :
    move settle (b, doneState outcome) = doneState outcome := by
  simp [move, doneState, head, tail]

end TopicsUA.CSP.ConsistencyStage.WeakPhase

namespace TopicsUA.CSP.ConsistencyStage.WeakPhase

open FiniteDecisionSpec ConsistencyStageSpec
open TimeModelSpec (Word unary separatePair polyTime)
open FrameEncodingSpec (frameWord writeList)
open FrameWordScans (recordStream)
open ConsistencyTableWordsSpec (capAtResult capOutput pinAtResult capsWord)
open scoped BigOperators

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def observe {X : Type*} (e : Event w)
    (h : ∀ raw bit, e ≠ .query raw bit) (next : Script w X) : Script w X :=
  .observe e h next

def pointedScript (S : Frame.{u,0} w) (x : S.Variable) (allowed : Finset (S.D x)) :
    Script w (Outcome w) :=
  (reportCapAt S x allowed).bind fun _ => pure (restartOutcome (capAt S x allowed))

def nonlinearScript (data : FixedData w) (S : Frame.{u,0} w) : Script w (Outcome w) :=
  match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
  | none => pure (.affine S)
  | some p => pointedScript S p.1 p.2

def script (data : FixedData w) (S : Frame.{u,0} w) (indices : List S.Variable) :
    Script w (Outcome w) :=
  (scanWeakened S indices).bind fun
    | some raw => pure (restartOutcome raw)
    | none => nonlinearScript data S

theorem certifiedScript_eq (data : FixedData w) (S : Frame.{u,0} w) :
    CertifiedReplay.script data S = (scanComponents S (componentRoots S)).bind (fun
      | some raw => pure (restartOutcome raw)
      | none => script data S S.vars) := by
  unfold CertifiedReplay.script script
  apply congrArg (fun f => (scanComponents S (componentRoots S)).bind f)
  funext q
  cases q with
  | some raw => rfl
  | none =>
    dsimp only
    apply congrArg (fun f => (scanWeakened S S.vars).bind f)
    funext q
    cases q with
    | some raw => rfl
    | none =>
      dsimp only
      unfold nonlinearScript
      cases h : (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
      | none => rfl
      | some q => cases q; rfl

private def testedCaps (J : Frame.{u,0} w) (x : J.Variable) (a : J.D x) :
    ∀ y, Finset (J.D y) := fun y => if e : x = y then {e ▸ a} else Finset.univ

private def closureEvent (J : Frame.{u,0} w) (x : J.Variable) (a : J.D x) : Event w :=
  let C := testedCaps J x a
  .closure (J.vars.map fun y => (J.values y).filterMap fun b =>
      if b ∈ C y then some b.val else none)
    (decide (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (C y))))
    (∑ y, (C y).card ^ m)

private def foldFamily (J : Frame.{u,0} w) (x : J.Variable) (xs : List (J.D x))
    (allowed : Finset (J.D x)) : Script w (Finset (J.D x)) :=
  xs.foldlM (fun acc a => (runWeakenedPin J x a).bind fun b =>
    pure (if b then insert a acc else acc)) allowed

private def familyScript (data : FixedData w) (S : Frame.{u,0} w) (x : S.Variable)
    (vars : List S.Variable) (xs : List (S.D x)) (allowed : Finset (S.D x)) : Script w (Outcome w) :=
  (foldFamily (allWeakened S) x xs allowed).bind fun C =>
    if C = Finset.univ then script data S vars else pointedScript S x C

omit [Fintype A] [LinearOrder A] in
private theorem bind_assoc {X Y Z : Type*} (p : Script w X) (f : X → Script w Y)
    (g : Y → Script w Z) : (p.bind f).bind g = p.bind (fun x => (f x).bind g) := by
  induction p with
  | done a => rfl
  | observe event sig next ih => simp only [Script.bind, ih]
  | ask raw next ih =>
    simp only [Script.bind]
    congr
    funext b
    exact ih b

omit [Fintype A] [LinearOrder A] in
private theorem report_bind {Y : Type*} (event : Event w) (localEvent : ∀ raw bit, event ≠ .query raw bit)
    (k : PUnit.{1} → Script w Y) :
    (report event localEvent).bind k = observe event localEvent (k PUnit.unit) := rfl

private theorem scan_nil (data : FixedData w) (S : Frame.{u,0} w) :
    script data S [] = nonlinearScript data S := rfl

private theorem scan_cons (data : FixedData w) (S : Frame.{u,0} w) (x : S.Variable)
    (xs : List S.Variable) :
    script data S (x :: xs) =
      observe (.weakenedPins (S.vars.idxOf x) (S.values x).length) (by intro raw bit h; cases h)
        (familyScript data S x xs (S.values x) ∅) := by
  unfold script
  rw [scanWeakened, bind_assoc, report_bind, familyScript, foldFamily]
  congr 1
  rw [bind_assoc]
  congr 1
  funext allowed
  split
  · rfl
  · rw [bind_assoc]
    rfl

private theorem family_nil (data : FixedData w) (S : Frame.{u,0} w) (x : S.Variable)
    (vars : List S.Variable) (allowed : Finset (S.D x)) :
    familyScript data S x vars [] allowed =
      if allowed = Finset.univ then script data S vars else pointedScript S x allowed := rfl

private def replyScript (data : FixedData w) (S : Frame.{u,0} w) (x : S.Variable)
    (vars : List S.Variable) (a : S.D x) (xs : List (S.D x)) (allowed : Finset (S.D x))
    (reply : Bool) : Script w (Outcome w) :=
  observe (.pinReply a.val reply) (by intro raw bit h; cases h)
    (familyScript data S x vars xs (if reply then insert a allowed else allowed))

private def rawScript (data : FixedData w) (S : Frame.{u,0} w) (x : S.Variable)
    (vars : List S.Variable) (a : S.D x) (xs : List (S.D x)) (allowed : Finset (S.D x)) :
    Script w (Outcome w) :=
  match pinAt (allWeakened S) x a with
  | none => replyScript data S x vars a xs allowed false
  | some raw => .ask raw (replyScript data S x vars a xs allowed)

private theorem family_cons (data : FixedData w) (S : Frame.{u,0} w) (x : S.Variable)
    (vars : List S.Variable) (a : S.D x) (xs : List (S.D x)) (allowed : Finset (S.D x)) :
    familyScript data S x vars (a :: xs) allowed =
      observe (closureEvent (allWeakened S) x a) (by intro raw b h; cases h)
          (rawScript data S x vars a xs allowed) := by
  unfold familyScript foldFamily
  rw [List.foldlM_cons]
  change (Script.bind (Script.bind _ _) _).bind _ = _
  rw [bind_assoc, bind_assoc]
  unfold runWeakenedPin
  rw [bind_assoc]
  change (report _ _).bind _ = _
  rw [report_bind]
  congr 1
  unfold rawScript requestScript
  cases pin : pinAt (allWeakened S) x a
  · rfl
  · rfl

private def domainWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) : Word :=
  writeList unary ((S.values x).map fun a => (number a.val).val)

private def pointWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) : Word :=
  separatePair (unary (S.vars.idxOf x), domainWord number S x)

private def groups (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (indices : List S.Variable) : List Word :=
  indices.map fun x => WeakenedQueue.group (unary (S.vars.idxOf x)) (domainWord number S x)
    (WeakenedFamily.pinRecords number (allWeakened S) x (S.values x))

theorem groups_all (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    groups number S S.vars = CertifiedReplay.weakenedEntries number S := rfl

private def bitsOf {D : Type*} [DecidableEq D] (visited : List D) (allowed : Finset D) :
    Word := visited.map (fun a => decide (a ∈ allowed))

private def hit {D : Type*} [DecidableEq D] (allowed : Finset D) (a : D) (reply : Bool) : Finset D :=
  if reply then insert a allowed else allowed

private theorem bitsOf_snoc {D : Type*} [DecidableEq D] (visited : List D) (allowed : Finset D) (a : D)
    (b : Bool) (fresh : a ∉ visited) (bounded : allowed ⊆ visited.toFinset) :
    bitsOf (visited ++ [a]) (hit allowed a b) = bitsOf visited allowed ++ [b] := by
  have hn : a ∉ allowed := by
    intro ha
    exact fresh (List.mem_toFinset.mp (bounded ha))
  cases b with
  | false => simp [bitsOf, hit, hn]
  | true =>
    simp only [bitsOf, hit, ite_true, List.map_append, List.map_cons, List.map_nil,
      Finset.mem_insert_self, decide_true]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hne : v ≠ a := fun he => fresh (he ▸ hv)
    simp [Finset.mem_insert, hne]

private theorem hit_subset {D : Type*} [DecidableEq D] (visited : List D) (allowed : Finset D) (a : D)
    (reply : Bool) (bounded : allowed ⊆ visited.toFinset) :
    hit allowed a reply ⊆ (visited ++ [a]).toFinset := by
  intro v hv
  cases reply
  · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (bounded hv)))
  · simp only [hit, ite_true, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · simp
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (bounded hv)))

private theorem freshOfPrefix {D : Type*} {p xs : List D} {a : D}
    (h : (p ++ a :: xs).Nodup) : a ∉ p := by
  rw [List.nodup_append] at h
  exact fun ha => h.2.2 a ha a (by simp) rfl

private def pinStateWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable)
    (indices : List S.Variable) (remaining : List (S.D x)) (bits : Word) (tag : Word)
    (nonlinear : Word) : Word :=
  activeState (tag ++ WeakenedFamily.stateWord
    (WeakenedFamily.pinRecords number (allWeakened S) x remaining, [], bits))
    (pointWord number S x) (recordStream (groups number S indices)) (frameWord number S) nonlinear

private def finalReport (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (allowed : Finset (S.D x)) : Word :=
  capOutput (capsWord number S (fun y => if e : x = y then e ▸ allowed else Finset.univ))
    (decide (Frame.operationClosed (w := w) (Frame.eraseSubtype allowed))) (allowed.card ^ m)
    ((capAt S x allowed).map (frameWord number))

private theorem capAtResult_present (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (allowed : Finset (S.D x))
    (proper : allowed.Nonempty ∧ allowed ⊂ Finset.univ) :
    capAtResult number S x allowed = true :: finalReport number S x allowed := by
  rw [capAtResult, ite_eq_left proper]
  rfl

private theorem pointedScript_present (S : Frame.{u,0} w) (x : S.Variable) (allowed : Finset (S.D x))
    (proper : allowed.Nonempty ∧ allowed ⊂ Finset.univ) :
    pointedScript S x allowed =
      observe (capAtClosureEvent S x allowed) (by intro raw bit h; cases h)
        (pure (restartOutcome (capAt S x allowed))) := by
  rw [pointedScript, reportCapAt, ite_eq_left proper]
  rfl

/-- Association of wire states with the exact semantic residual. The prefix
is the original value list already visited in this variable's family. -/
inductive Rep (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    Word → Script w (Outcome w) → Prop
  | group (x : S.Variable) (xs : List S.Variable) (inOrder : (x :: xs).Sublist S.vars) :
      Rep data number S
        (groupState (recordStream (groups number S (x :: xs))) (frameWord number S)
          (CertifiedReplay.nonlinearResult data number S))
        (script data S (x :: xs))
  | closure (x : S.Variable) (vars : List S.Variable) (a : S.D x) (todo seen : List (S.D x))
      (allowed : Finset (S.D x)) (order : seen ++ a :: todo = S.values x)
      (bounded : allowed ⊆ seen.toFinset) (inOrder : vars.Sublist S.vars) :
      Rep data number S (pinStateWord number S x vars (a :: todo) (bitsOf seen allowed) [false,false]
        (CertifiedReplay.nonlinearResult data number S))
        (familyScript data S x vars (a :: todo) allowed)
  | ask (x : S.Variable) (vars : List S.Variable) (a : S.D x) (todo seen : List (S.D x))
      (allowed : Finset (S.D x)) (order : seen ++ a :: todo = S.values x) (bounded : allowed ⊆ seen.toFinset) (inOrder : vars.Sublist S.vars)
      (raw : Frame.{u,0} w) (hraw : pinAt (allWeakened S) x a = some raw) :
      Rep data number S (pinStateWord number S x vars (a :: todo) (bitsOf seen allowed) [false,true]
        (CertifiedReplay.nonlinearResult data number S))
        (.ask raw (replyScript data S x vars a todo allowed))
  | reply (x : S.Variable) (vars : List S.Variable) (a : S.D x) (todo seen : List (S.D x))
      (allowed : Finset (S.D x)) (order : seen ++ a :: todo = S.values x)
      (bounded : allowed ⊆ seen.toFinset) (inOrder : vars.Sublist S.vars) (reply : Bool) :
      Rep data number S (pinStateWord number S x vars (a :: todo) (bitsOf seen allowed) [true,reply]
        (CertifiedReplay.nonlinearResult data number S))
        (replyScript data S x vars a todo allowed reply)
  | cap (x : S.Variable) (allowed : Finset (S.D x)) (proper : allowed.Nonempty ∧ allowed ⊂ Finset.univ) :
      Rep data number S (capState (finalReport number S x allowed)) (pointedScript S x allowed)
  | affine : Rep data number S (doneState (outcomeWord number (.affine S))) (.done (.affine S))
  | rejected : Rep data number S (doneState (outcomeWord (w := w) number (.answer false))) (.done (.answer false))
  | restarted (x : S.Variable) (allowed : Finset (S.D x)) :
      Rep data number S (doneState (outcomeWord number (restartOutcome (capAt S x allowed))))
        (.done (restartOutcome (capAt S x allowed)))

private theorem rep_pointed (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) (allowed : Finset (S.D x)) :
    Rep data number S (pointed (capAtResult number S x allowed)) (pointedScript S x allowed) := by
  by_cases proper : allowed.Nonempty ∧ allowed ⊂ Finset.univ
  · rw [capAtResult_present number S x allowed proper]
    exact .cap _ _ proper
  · simp only [capAtResult, ite_eq_right proper, pointed, head, List.headD_nil, Bool.false_eq_true,
      ite_false, pointedScript, reportCapAt, capAt]
    exact Rep.rejected

private theorem nonlinear_proper (data : FixedData w) (S : Frame.{u,0} w)
    {p : Σ x : S.Variable, Finset (S.D x)}
    (h : (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) = some p) :
    p.2.Nonempty ∧ p.2 ⊂ Finset.univ := by
  cases hfirst : nonlinearPin data S false with
  | none => exact TableControl.nonlinearPin_proper data S true (by simpa [hfirst] using h)
  | some q =>
    have e : q = p := by simpa [hfirst] using h
    cases e
    exact TableControl.nonlinearPin_proper data S false hfirst

theorem rep_initial (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (indices : List S.Variable) (inOrder : indices.Sublist S.vars) :
    Rep data number S (initial (recordStream (groups number S indices), frameWord number S,
      CertifiedReplay.nonlinearResult data number S)) (script data S indices) := by
  cases indices with
  | nil =>
    rw [scan_nil]
    unfold CertifiedReplay.nonlinearResult nonlinearScript
    cases h : (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
    | none => exact Rep.affine
    | some p =>
      dsimp only
      rw [capAtResult_present number S p.1 p.2 (nonlinear_proper data S h)]
      exact Rep.cap _ _ (nonlinear_proper data S h)
  | cons x xs =>
    change Rep data number S (initial (recordStream (_ :: _), _, _)) _
    rw [initial_group]
    exact Rep.group _ _ inOrder

/-- Render the exact action without the continuation suffix, which the
invocation appends after inserting the new replay cursor. -/
def bare (number : A ≃ Fin (Fintype.card A)) : Script w (Outcome w) → Transition
  | .done out => .finish (outcomeWord number out)
  | .observe event _ _ => .continue (eventObservations number event) []
  | .ask raw _ => .query (rawQueryWord number raw) []

private theorem pinRecords_cons (number : A ≃ Fin (Fintype.card A)) (J : Frame.{u,0} w)
    (x : J.Variable) (a : J.D x) (as : List (J.D x)) :
    WeakenedFamily.pinRecords number J x (a :: as) = WeakenedFamily.push
      (unary (number a.val).val) (pinAtResult number J x a) (WeakenedFamily.pinRecords number J x as) := rfl

private theorem capOutputRaw (number : A ≃ Fin (Fintype.card A)) (J : Frame.{u,0} w)
    (x : J.Variable) (a : J.D x) :
    pinAtResult number J x a = capOutput (capsWord number J (testedCaps J x a))
      (decide (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (testedCaps J x a y))))
      (∑ y, (testedCaps J x a y).card ^ m) ((pinAt J x a).map (frameWord number)) := rfl

theorem rep_emit (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {input : Word} {residual : Script w (Outcome w)} (h : Rep data number S input residual) :
    emit input = transitionWord (bare number residual) := by
  cases h with
  | group x xs inOrder =>
    rw [scan_cons]
    change emit (groupState
      (recordStream (WeakenedQueue.group _ _ _ :: _)) _ _) = _
    rw [emit_group, domainWord, WeakenedFamily.groupObservation_exact number S x]
    rfl
  | closure x vars a todo seen allowed order bounded inOrder =>
    rw [family_cons]
    unfold pinStateWord
    rw [emit_active_closure, pinRecords_cons]
    unfold WeakenedFamily.renderClosure
    rw [WeakenedFamily.capReport_exact]
    change transitionWord (.continue _ []) = transitionWord (.continue _ [])
    apply congrArg (fun os => transitionWord (.continue os []))
    rw [capOutputRaw, PairStage.capOutputObservations]
    exact TableControl.capObservations_exact number _ _
  | ask x vars a todo seen allowed order bounded inOrder raw hraw =>
    unfold pinStateWord
    rw [emit_active_query, pinRecords_cons, capOutputRaw, hraw]
    exact congrArg transitionWord (WeakenedFamily.renderQuery_exact number raw _ _ _ _ _ _ _ _)
  | reply x vars a todo seen allowed order bounded inOrder reply =>
    unfold pinStateWord
    rw [emit_active_reply, pinRecords_cons, WeakenedFamily.renderReply_exact]
    rfl
  | cap x allowed proper =>
    rw [pointedScript_present S x allowed proper, emit_pointed]
    unfold finalReport
    rw [PairStage.capOutputObservations]
    exact congrArg (fun os => transitionWord (.continue os []))
      (TableControl.capAtObservations_exact number S x allowed)
  | affine | rejected | restarted => rw [emit_done]; rfl

/-- Exact native completion of a single fixed-variable weakened family. -/
def Settles (settle : WeakenedFamily.Completed → Word) (_data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) : Prop :=
  ∀ x (C : Finset (S.D x)) rest pending,
    settle (frameWord number S, unary (S.vars.idxOf x), domainWord number S x,
      WeakenedFamily.stateWord (rest, pending, bitsOf (S.values x) C)) =
        if C = Finset.univ then [] else true :: capAtResult number S x C

theorem settle_native (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ settle : WeakenedFamily.Completed → Word, polyTime WeakenedFamily.completedWord id settle ∧
      ∀ S, arityBounded data.arityBound S → Settles settle data number S := by
  obtain ⟨settle, htime, hexact⟩ := WeakenedFamily.settled_native data number
  exact ⟨settle, htime, fun S hS x allowed rest pending => hexact S x allowed rest pending hS⟩

private theorem pinRecords_cons_nonempty (number : A ≃ Fin (Fintype.card A)) (J : Frame.{u,0} w)
    (x : J.Variable) (a : J.D x) (as : List (J.D x)) :
    (!(WeakenedFamily.pinRecords number J x (a :: as)).isEmpty) = true := by
  rw [pinRecords_cons]
  simp [WeakenedFamily.push, TimeModelSpec.pairWords, TimeModelSpec.unary]

omit [Fintype A] in
private theorem emptyValues_univ (S : Frame.{u,0} w) (x : S.Variable) (h : S.values x = []) :
    (∅ : Finset (S.D x)) = Finset.univ := by
  ext a
  have ha : a ∈ S.values x := by simp [Frame.values]
  simp [h] at ha

private theorem rep_step_group (settle : WeakenedFamily.Completed → Word) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable) (xs : List S.Variable)
    (inOrder : (x :: xs).Sublist S.vars) :
    Rep data number S
      (move settle (false, groupState (recordStream (groups number S (x :: xs))) (frameWord number S)
        (CertifiedReplay.nonlinearResult data number S)))
      (familyScript data S x xs (S.values x) ∅) := by
  change Rep data number S (move settle (false, groupState
    (recordStream (WeakenedQueue.group _ _ _ :: _)) _ _)) _
  rw [move_group]
  cases family : S.values x with
  | nil =>
    rw [family_nil, ite_eq_left (emptyValues_univ S x family)]
    simpa only [groups, family, WeakenedFamily.pinRecords, List.foldr_nil, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ite_false] using rep_initial data number S xs ((List.sublist_cons_self x xs).trans inOrder)
  | cons a todo =>
    rw [pinRecords_cons_nonempty, ite_eq_left (show true = true from rfl)]
    exact .closure x xs a todo [] ∅ (by simp [family]) (by simp) ((List.sublist_cons_self x xs).trans inOrder)

private theorem rep_step_closure (settle : WeakenedFamily.Completed → Word) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable) (vars : List S.Variable)
    (a : S.D x) (todo seen : List (S.D x)) (allowed : Finset (S.D x))
    (order : seen ++ a :: todo = S.values x) (bounded : allowed ⊆ seen.toFinset)
    (inOrder : vars.Sublist S.vars) :
    Rep data number S
      (move settle (false, pinStateWord number S x vars (a :: todo) (bitsOf seen allowed) [false,false]
        (CertifiedReplay.nonlinearResult data number S)))
      (rawScript data S x vars a todo allowed) := by
  unfold pinStateWord pointWord
  rw [move_active]
  simp only [List.cons_append, List.nil_append]
  rw [WeakenedFamily.move_local _ _ (WeakenedFamily.asks_closure _)]
  have h := WeakenedFamily.advance_closure (unary (number a.val).val)
    (capsWord number (allWeakened S) (testedCaps (allWeakened S) x a))
    (WeakenedFamily.pinRecords number (allWeakened S) x todo) [] (bitsOf seen allowed)
    (decide (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (testedCaps (allWeakened S) x a y))))
    (∑ y, (testedCaps (allWeakened S) x a y).card ^ m)
    ((pinAt (allWeakened S) x a).map (frameWord number))
  dsimp only at h
  rw [← capOutputRaw number (allWeakened S) x a, ← pinRecords_cons number (allWeakened S) x a todo] at h
  simp only [List.cons_append, List.nil_append] at h
  unfold rawScript
  cases hp : pinAt (allWeakened S) x a with
  | none =>
    simp only [hp, Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false] at h
    rw [h]
    simp only [body, List.cons_append, List.nil_append, List.tail_cons, WeakenedFamily.records_exact,
      pinRecords_cons_nonempty, ite_true]
    exact .reply _ _ _ _ _ _ order bounded inOrder false
  | some raw =>
    simp only [hp, Option.map_some, Option.isSome_some, ite_true] at h
    rw [h]
    simp only [body, List.cons_append, List.nil_append, List.tail_cons, WeakenedFamily.records_exact,
      pinRecords_cons_nonempty, ite_true]
    exact .ask _ _ _ _ _ _ order bounded inOrder raw hp

private theorem rep_step_ask (settle : WeakenedFamily.Completed → Word) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable) (vars : List S.Variable)
    (a : S.D x) (todo seen : List (S.D x)) (allowed : Finset (S.D x))
    (order : seen ++ a :: todo = S.values x) (bounded : allowed ⊆ seen.toFinset)
    (inOrder : vars.Sublist S.vars) (reply : Bool) :
    Rep data number S
      (move settle (reply, pinStateWord number S x vars (a :: todo) (bitsOf seen allowed) [false,true]
        (CertifiedReplay.nonlinearResult data number S)))
      (replyScript data S x vars a todo allowed reply) := by
  unfold pinStateWord pointWord
  rw [move_active, WeakenedFamily.move_query]
  simp only [body, List.cons_append, List.nil_append, List.tail_cons, WeakenedFamily.records_exact,
    pinRecords_cons_nonempty, ite_true]
  exact .reply _ _ _ _ _ _ order bounded inOrder reply

private theorem rep_step_reply (settle : WeakenedFamily.Completed → Word) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (settles : Settles settle data number S) (x : S.Variable) (vars : List S.Variable)
    (a : S.D x) (todo seen : List (S.D x)) (allowed : Finset (S.D x))
    (order : seen ++ a :: todo = S.values x) (bounded : allowed ⊆ seen.toFinset)
    (inOrder : vars.Sublist S.vars) (reply : Bool) :
    Rep data number S
      (move settle (false, pinStateWord number S x vars (a :: todo) (bitsOf seen allowed) [true,reply]
        (CertifiedReplay.nonlinearResult data number S)))
      (familyScript data S x vars todo (hit allowed a reply)) := by
  have hnd : (S.values x).Nodup := Finset.sort_nodup _ _
  rw [← order] at hnd
  have fresh : a ∉ seen := freshOfPrefix hnd
  have newOrder : (seen ++ [a]) ++ todo = S.values x := by simpa using order
  have hb := bitsOf_snoc seen allowed a reply fresh bounded
  have hbounded := hit_subset seen allowed a reply bounded
  unfold pinStateWord pointWord
  rw [move_active]
  simp only [List.cons_append, List.nil_append]
  rw [WeakenedFamily.move_local _ _ (WeakenedFamily.asks_reply _ _)]
  have hstep := WeakenedFamily.advance_reply (unary (number a.val).val)
    (pinAtResult number (allWeakened S) x a)
    (WeakenedFamily.pinRecords number (allWeakened S) x todo) [] (bitsOf seen allowed) reply
  simp only [List.cons_append, List.nil_append] at hstep
  rw [pinRecords_cons number (allWeakened S) x a todo, hstep, ← hb]
  simp only [body, List.tail_cons, WeakenedFamily.records_exact]
  cases todo with
  | nil =>
    simp only [WeakenedFamily.pinRecords, List.foldr_nil, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ite_false]
    have o : seen ++ [a] = S.values x := by simpa using newOrder
    rw [o, settles x (hit allowed a reply) [] [], family_nil]
    by_cases full : hit allowed a reply = Finset.univ
    · rw [ite_eq_left full, ite_eq_left full]
      exact rep_initial data number S vars inOrder
    · rw [ite_eq_right full, ite_eq_right full]
      exact rep_pointed data number S x (hit allowed a reply)
  | cons a' todo =>
    rw [pinRecords_cons_nonempty, ite_eq_left (show true = true from rfl)]
    exact .closure _ _ _ _ _ _ newOrder hbounded inOrder

/-- The next observation consumes no reply. The next query accepts either
ordered bit and follows precisely its corresponding branch. -/
def StepExact (settle : WeakenedFamily.Completed → Word) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (input : Word) : Script w (Outcome w) → Prop
  | .done _ => True
  | .observe _ _ next => Rep data number S (move settle (false,input)) next
  | .ask _ next => ∀ reply, Rep data number S (move settle (reply,input)) (next reply)

/-- One outer advancement follows exactly one reference observation or
query. A local observation supplies no oracle bit. -/
theorem rep_step (settle : WeakenedFamily.Completed → Word) (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (settles : Settles settle data number S)
    {input : Word} {residual : Script w (Outcome w)} (h : Rep data number S input residual) :
    StepExact settle data number S input residual := by
  cases h with
  | group x xs inOrder =>
    rw [scan_cons]
    exact rep_step_group settle data number S x xs inOrder
  | closure x vars a todo seen allowed order bounded inOrder =>
    rw [family_cons]
    exact rep_step_closure settle data number S x vars a todo seen allowed order bounded inOrder
  | ask x vars a todo seen allowed order bounded inOrder raw hraw =>
    exact rep_step_ask settle data number S x vars a todo seen allowed order bounded inOrder
  | reply x vars a todo seen allowed order bounded inOrder reply =>
    exact rep_step_reply settle data number S settles x vars a todo seen allowed order bounded inOrder reply
  | cap x allowed proper =>
    rw [pointedScript_present S x allowed proper]
    change Rep data number S (move settle (false, capState (finalReport number S x allowed))) _
    rw [move_cap]
    unfold capOutputWord finalReport
    rw [Function.comp_apply, PairStage.capOutputRestart number]
    exact Rep.restarted _ _
  | affine | rejected | restarted => trivial

end TopicsUA.CSP.ConsistencyStage.WeakPhase

namespace TopicsUA.CSP.ConsistencyStage.WeakPhase

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word unary separatePair polyTime)
open FrameEncodingSpec (frameWord)
open FrameWordScans (recordStream)
open ConsistencyTableWordsSpec (capAtResult)
open Polynomial (X C)

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro n m h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (ihp h) (ihq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

private theorem stream_sublist {p q : List Word} (h : p.Sublist q) :
    (recordStream p).length ≤ (recordStream q).length := by
  unfold recordStream
  exact (h.flatMap _).length_le

private theorem queues_bound (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ p : Polynomial Nat, ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
      let n := (frameWord number S).length
      (recordStream (groups number S S.vars)).length ≤ p.eval n ∧
        (CertifiedReplay.nonlinearResult data number S).length ≤ p.eval n := by
  obtain ⟨prepare, htime, hexact⟩ := CertifiedReplay.initialFields_native data number
  obtain ⟨r⟩ := OracleDriver.WordRoutine.of_polyTime htime
  refine ⟨RoutineComposition.outputLengthBound r, ?_⟩
  intro S hS
  have h := RoutineComposition.outputLength_le r (frameWord number S)
  change (prepare (frameWord number S)).length ≤ _ at h
  rw [hexact S hS, ← groups_all] at h
  simp only [CertifiedReplay.initialFields, separatePair_length, id_eq] at h
  exact ⟨by omega, by omega⟩

private theorem group_member_bound (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) :
    (pointWord number S x).length ≤ (recordStream (groups number S S.vars)).length ∧
    (WeakenedFamily.pinRecords number (allWeakened S) x (S.values x)).length ≤
      (recordStream (groups number S S.vars)).length := by
  let packet := WeakenedQueue.group (unary (S.vars.idxOf x)) (domainWord number S x)
    (WeakenedFamily.pinRecords number (allWeakened S) x (S.values x))
  have hmem : packet ∈ groups number S S.vars := by
    unfold groups
    exact List.mem_map_of_mem (a := x) (by simp [Frame.vars])
  have hs : [packet].Sublist (groups number S S.vars) :=
    List.singleton_sublist.mpr hmem
  have hlen := stream_sublist hs
  have hslen : (recordStream [packet]).length = 2 * packet.length + 1 := by
    rw [stream_cons]
    simp [recordStream, pairWords_length]
  rw [hslen] at hlen
  dsimp only [packet, WeakenedQueue.group] at hlen
  simp only [separatePair_length] at hlen
  simp only [pointWord, separatePair_length]
  exact ⟨by omega, by omega⟩

private theorem pinRecords_suffix (number : A ≃ Fin (Fintype.card A))
    (J : Frame.{u,0} w) (x : J.Variable) (seen pending : List (J.D x)) :
    (WeakenedFamily.pinRecords number J x pending).length ≤
      (WeakenedFamily.pinRecords number J x (seen ++ pending)).length := by
  induction seen with
  | nil => exact le_rfl
  | cons a seen ih =>
    rw [List.cons_append, pinRecords_cons]
    simp only [WeakenedFamily.push, pairWords_length]
    omega

private theorem group_len (queue entry nonlinear : Word) :
    (groupState queue entry nonlinear).length = 4 + 2 * queue.length + 2 * entry.length + nonlinear.length := by
  simp only [groupState, initialWord, List.length_append, List.length_cons, List.length_nil, separatePair_length]
  omega

private theorem active_len (family point queue entry nonlinear : Word) :
    (activeState family point queue entry nonlinear).length =
      6 + 2 * family.length + 2 * point.length + 2 * queue.length + 2 * entry.length + nonlinear.length := by
  simp only [activeState, initialWord, List.length_append, List.length_cons, List.length_nil, separatePair_length]
  omega

private theorem pinState_bound (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (vars : List S.Variable) (seen remaining : List (S.D x))
    (order : seen ++ remaining = S.values x) (allowed : Finset (S.D x))
    (tag nonlinear : Word) (lenTag : tag.length = 2) (hvars : vars.Sublist S.vars)
    (budget : Nat) (fullQueue : (recordStream (groups number S S.vars)).length ≤ budget)
    (nonSize : nonlinear.length ≤ budget) :
    (pinStateWord number S x vars remaining (bitsOf seen allowed) tag nonlinear).length ≤
      9 * budget + 2 * (frameWord number S).length + 2 * Fintype.card A + 14 := by
  have points := (group_member_bound number S x).1.trans fullQueue
  have pins := pinRecords_suffix number (allWeakened S) x seen remaining
  rw [order] at pins
  have hpin := pins.trans ((group_member_bound number S x).2.trans fullQueue)
  have hqueue : (recordStream (groups number S vars)).length ≤ budget :=
    (stream_sublist (hvars.map _)).trans fullQueue
  have hv := pinFamilySize_le S x
  have hseen : seen.length ≤ Fintype.card A := by
    rw [← order, List.length_append] at hv
    omega
  simp only [pinStateWord, active_len, WeakenedFamily.stateWord, separatePair_length, lenTag,
    List.length_append, bitsOf, List.length_map, List.length_nil] 
  omega

private theorem completed_bound (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (allowed : Finset (S.D x)) (p : Nat)
    (hq : (recordStream (groups number S S.vars)).length ≤ p) :
    (WeakenedFamily.completedWord (frameWord number S, unary (S.vars.idxOf x), domainWord number S x,
      WeakenedFamily.stateWord ([], [], bitsOf (S.values x) allowed))).length ≤
      2 * (frameWord number S).length + 4 * p + Fintype.card A + 5 := by
  have points := (group_member_bound number S x).1.trans hq
  have hv := pinFamilySize_le S x
  simp only [WeakenedFamily.completedWord, WeakenedFamily.stateWord, separatePair_length, bitsOf,
    List.length_map, List.length_nil]
  simp only [pointWord, separatePair_length] at points
  omega

private theorem cap_bound (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (p : Polynomial Nat)
    (hp : ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
      (recordStream (groups number S S.vars)).length ≤ p.eval (frameWord number S).length) :
    ∃ cap : Polynomial Nat, ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
      ∀ (x : S.Variable) (C : Finset (S.D x)), C.Nonempty ∧ C ⊂ Finset.univ →
        (finalReport number S x C).length ≤ cap.eval (frameWord number S).length := by
  obtain ⟨settle, hsettle, exactSettle⟩ := settle_native data number
  obtain ⟨r⟩ := OracleDriver.WordRoutine.of_polyTime hsettle
  let budget : Polynomial Nat := 2 * X + 4 * p + C (Fintype.card A + 5)
  refine ⟨(RoutineComposition.outputLengthBound r).comp budget, ?_⟩
  intro S hS x allowed proper
  let input : WeakenedFamily.Completed := (frameWord number S, unary (S.vars.idxOf x),
    domainWord number S x, WeakenedFamily.stateWord ([],[],bitsOf (S.values x) allowed))
  have harg : (WeakenedFamily.completedWord input).length ≤ budget.eval (frameWord number S).length := by
    simpa [budget, input, Nat.add_assoc] using completed_bound number S x allowed _ (hp S hS)
  have houtput := RoutineComposition.outputLength_le r input
  change (settle input).length ≤ _ at houtput
  have h := exactSettle S hS x allowed [] []
  change settle input = _ at h
  have notFull : allowed ≠ Finset.univ := ne_of_lt proper.2
  rw [ite_eq_right notFull, capAtResult_present number S x allowed proper] at h
  rw [h, List.length_cons, List.length_cons] at houtput
  have hsize := houtput.trans (eval_mono _ harg)
  simp only [Polynomial.eval_comp]
  change _ ≤ (RoutineComposition.outputLengthBound r).eval (budget.eval (frameWord number S).length) at hsize
  omega

/-- Every reachable weakened replay state stores only a tail of the
original prepared queue, a fixed-size reply mask, and at most one cap result. -/
theorem rep_size (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    ∃ p : Polynomial Nat, ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
      ∀ {state : Word} {residual : Script w (Outcome w)}, Rep data number S state residual →
        state.length ≤ p.eval (frameWord number S).length := by
  obtain ⟨q, hq⟩ := queues_bound data number
  obtain ⟨cap, hcap⟩ := cap_bound data number q (fun S hS => (hq S hS).1)
  obtain ⟨done⟩ := OracleDriver.WordRoutine.of_polyTime capOutputTime
  let doneBound := RoutineComposition.outputLengthBound done
  let size : Polynomial Nat :=
    9 * q + 2 * X + C (2 * Fintype.card A + 16) + cap + doneBound.comp cap + C 4
  refine ⟨size, ?_⟩
  intro S hS state residual represented
  let n := (frameWord number S).length
  change state.length ≤ size.eval n
  have ⟨hqueue,hnon⟩ := hq S hS
  change _ ≤ q.eval n at hqueue hnon
  have hparts : ∀ (xs : List S.Variable), xs.Sublist S.vars →
      (recordStream (groups number S xs)).length ≤ q.eval n := by
    intro xs hl
    exact (stream_sublist (hl.map _)).trans hqueue
  have hactive : ∀ (x : S.Variable) (vars : List S.Variable) (a : S.D x) (todo seen : List (S.D x))
      (allowed : Finset (S.D x)), seen ++ a :: todo = S.values x →
      vars.Sublist S.vars → ∀ tag : Word, tag.length = 2 →
      (pinStateWord number S x vars (a :: todo) (bitsOf seen allowed) tag
        (CertifiedReplay.nonlinearResult data number S)).length ≤ size.eval n := by
    intro x vars a todo seen allowed order inOrder tag htag
    have h := pinState_bound number S x vars seen (a :: todo) order allowed tag _ htag inOrder _ hqueue hnon
    change _ ≤ 9 * q.eval n + 2 * n + 2 * Fintype.card A + 14 at h
    simp [size]
    omega
  cases represented with
  | group x xs inOrder =>
    have ht := hparts (x::xs) inOrder
    rw [group_len]
    change 4 + 2 * _ + 2 * n + _ ≤ _
    simp [size]
    omega
  | closure x vars a todo seen allowed order bounded inOrder =>
    exact hactive x vars a todo seen allowed order inOrder _ rfl
  | ask x vars a todo seen allowed order bounded inOrder raw hraw =>
    exact hactive x vars a todo seen allowed order inOrder _ rfl
  | reply x vars a todo seen allowed order bounded inOrder reply =>
    exact hactive x vars a todo seen allowed order inOrder _ rfl
  | cap x allowed proper =>
    have h := hcap S hS x allowed proper
    change _ ≤ cap.eval n at h
    simp [capState, size]
    omega
  | affine =>
    simp [doneState, outcomeWord, size, n]
    omega
  | rejected =>
    simp [doneState, outcomeWord, size]
  | restarted x allowed =>
    by_cases proper : allowed.Nonempty ∧ allowed ⊂ Finset.univ
    · have hc := hcap S hS x allowed proper
      have ho := RoutineComposition.outputLength_le done (finalReport number S x allowed)
      change (capOutputWord (finalReport number S x allowed)).length ≤ _ at ho
      have ho' := ho.trans (eval_mono doneBound hc)
      have hexact : capOutputWord (finalReport number S x allowed) =
          transitionWord (.finish (outcomeWord number (restartOutcome (capAt S x allowed)))) := by
        unfold capOutputWord finalReport
        rw [Function.comp_apply, PairStage.capOutputRestart number]
      rw [hexact] at ho'
      simp only [transitionWord, List.length_cons] at ho'
      change _ ≤ doneBound.eval (cap.eval n) at ho'
      simp [doneState, size]
      omega
    · have hn : capAt S x allowed = none := by rw [capAt, ite_eq_right proper]
      simp [hn, doneState, restartOutcome, outcomeWord, size]

end TopicsUA.CSP.ConsistencyStage.WeakPhase

namespace TopicsUA.CSP.ConsistencyStage.ClassPinWork

open TimeModelSpec (Word polyTime separatePair)
open FrameWordScans (polyTime_comp)
open OracleDriver (WordRoutine)

/-- The route code is bounded independently of the query cache size,
including when the supplied repin word is malformed. -/
theorem route_length_le (repin cache : Word) :
    (ClassPinReplay.pinRoute (repin,cache)).length ≤ 3 := by
  unfold ClassPinReplay.pinRoute
  cases hit : ClassPinReplay.cachedBit (repin,cache) with
  | some b =>
    rw [CacheEncoding.replyWord, ClassPinReplay.replyRoute_hit]
    simp
  | none =>
    simp only [CacheEncoding.replyWord]
    cases body : ClassPinReplay.resultBody repin with
    | nil => decide
    | cons tag tail =>
      cases tag with
      | false => rw [ClassPinReplay.replyRoute_query]; decide
      | true =>
        cases tail with
        | nil => decide
        | cons b t => rw [ClassPinReplay.replyRoute_singleton]; simp

/-- A prepared pin and its token bound the entire work packet. The cache
controls whether the work is needed but does not contribute to the output
payload, apart from the one-bit route decision. -/
theorem work_length_bound {repin cap : Word → Word} (hr : polyTime id id repin)
    (hc : polyTime id id cap) :
    ∃ p : Polynomial Nat, ∀ arg cache, (work repin cap (arg,cache)).length ≤ p.eval arg.length := by
  obtain ⟨kr⟩ := WordRoutine.of_polyTime (polyTime_comp hr ClassPinReplay.resultKeyTime)
  obtain ⟨rr⟩ := WordRoutine.of_polyTime (polyTime_comp
    (polyTime_comp hr ClassPinReplay.resultBodyTime) ClassPinReplay.rawCandidateTime)
  obtain ⟨cr⟩ := WordRoutine.of_polyTime hc
  let kb := RoutineComposition.outputLengthBound kr
  let rb := RoutineComposition.outputLengthBound rr
  let cb := RoutineComposition.outputLengthBound cr
  refine ⟨2 * kb + rb + 2 * cb + 9, ?_⟩
  intro arg cache
  have hk := RoutineComposition.outputLength_le kr arg
  have hr := RoutineComposition.outputLength_le rr arg
  have hc := RoutineComposition.outputLength_le cr arg
  have ht := route_length_le (repin arg) cache
  unfold work
  simp only [workWord, TopicsUA.CSP.separatePair_length, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, kb, rb, cb]
  split <;> simp_all <;> omega

universe u

theorem native_length_bound {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    ∃ p : Polynomial Nat, ∀ arg cache, (native number w k (arg,cache)).length ≤ p.eval arg.length :=
  work_length_bound (ClassPinPreparationWords.nativeRepin_time number w k)
    (ClassPinWords.repinCapWordTime number w k)

end TopicsUA.CSP.ConsistencyStage.ClassPinWork

namespace TopicsUA.CSP.ConsistencyStage.ClassInitial

open TimeModelSpec (Word unary separatePair pairWords unpairWords polyTime)
open OracleDriver (WordRoutine)


set_option backward.isDefEq.respectTransparency false

private theorem left_right_bound (input : Word) :
    (left input).length ≤ input.length ∧ (right input).length ≤ input.length := by
  cases h : FrameWordScansSpec.readSeparatePair input with
  | none =>
    simp [left, right, TableControl.PairLeft.read, ConsistencyTableWords.RecordOrdering.detach,
      ConsistencyTableWords.RecordOrdering.PayloadProjection.output, h]
  | some fields =>
    obtain ⟨a,b⟩ := fields
    have he : input = separatePair (a,b) := (FrameWordScans.separatePairCodec _ _ _).mp h
    rw [he, left_pair, right_pair, TopicsUA.CSP.separatePair_length]
    omega

private theorem packets_bound (input : Word) :
    (headPacket input).length ≤ input.length ∧ (tailPackets input).length ≤ input.length := by
  cases h : unpairWords input with
  | none => simp [headPacket, tailPackets, h]
  | some fields =>
    obtain ⟨a,b⟩ := fields
    have he : pairWords a b = input := (TopicsUA.CSP.unpairWords_exact _ _ _).mp h
    rw [← he, headPacket_cons, tailPackets_cons, TopicsUA.CSP.pairWords_length]
    omega

private theorem selected_bounds (input : Word) :
    (selectedComponent input).length ≤ 5 * input.length + 2 ∧
    (selectedPins input).length ≤ input.length := by
  have l := (left_right_bound input).1
  have r := (left_right_bound input).2
  have rl := ((left_right_bound (right input)).1).trans r
  have rr := ((left_right_bound (right input)).2).trans r
  have rrl := ((left_right_bound (right (right input))).1).trans rr
  have rrr := ((left_right_bound (right (right input))).2).trans rr
  simp only [selectedComponent, selectedPins, component, TopicsUA.CSP.separatePair_length]
  omega

/-- The saved class cursor retains the static input and fallback, two
ordered queue suffixes, one selected pin record, and the key cache. -/
inductive ContextFits (seed cacheBound : Nat) : Word → Prop
  | pack {e f rest c ps p q : Word} :
    e.length ≤ seed → f.length ≤ seed → rest.length ≤ seed →
      c.length ≤ 5 * seed + 2 → ps.length ≤ seed → p.length ≤ seed → q.length ≤ cacheBound →
      ContextFits seed cacheBound (context (environment e f rest) c ps p q)

theorem ContextFits.length_le {seed cacheBound : Nat} {ctx : Word}
    (h : ContextFits seed cacheBound ctx) : ctx.length ≤ 24 * seed + cacheBound + 12 := by
  cases h
  simp only [context, environment, TopicsUA.CSP.separatePair_length]
  omega

private theorem cache_fits {seed cacheBound : Nat} {ctx : Word}
    (h : ContextFits seed cacheBound ctx) : (cache ctx).length ≤ cacheBound := by
  cases h
  simpa only [cache, context, left_pair, right_pair]

private theorem nextPin_fits {seed cacheBound : Nat} {ctx newCache : Word}
    (h : ContextFits seed cacheBound ctx) {newBound : Nat} (hn : newCache.length ≤ newBound) :
    ContextFits seed newBound (nextPin ctx newCache) := by
  cases h with
  | pack he hf hr hc hps hpin hcache =>
    simp only [nextPin, remaining, env, comp, context, left_pair, right_pair]
    exact .pack he hf hr hc ((packets_bound _).2.trans hps) ((packets_bound _).1.trans hps) hn

private theorem nextComponent_fits {seed cacheBound : Nat} {ctx : Word}
    (h : ContextFits seed cacheBound ctx) :
    (nextComponent ctx).1.length ≤ seed ∧ (nextComponent ctx).2.1.length ≤ seed ∧
      (nextComponent ctx).2.2.length ≤ seed := by
  cases h with
  | pack he hf hr hc hps hpin hcache =>
    simp only [nextComponent, env, context, entry, later, fallback, environment, left_pair, right_pair]
    exact ⟨he, hr, hf⟩

private theorem enterContext_fits {seed cacheBound : Nat} {p : Initial}
    (he : p.1.length ≤ seed) (hq : p.2.1.length ≤ seed) (hf : p.2.2.length ≤ seed) :
    ContextFits seed cacheBound (enterContext p) := by
  let c := headPacket p.2.1
  have hc : c.length ≤ seed := (packets_bound _).1.trans hq
  have hps : (selectedPins c).length ≤ seed := ((selected_bounds c).2).trans hc
  have hcomp : (selectedComponent c).length ≤ 5 * seed + 2 :=
    (selected_bounds c).1.trans (by omega)
  exact .pack he hf ((packets_bound _).2.trans hq) hcomp
    ((packets_bound _).2.trans hps) ((packets_bound _).1.trans hps) (Nat.zero_le _)

private theorem monoEval (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro n m h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (ihp h) (ihq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

private theorem pinSaved_bound {seed cacheBound : Nat} {ctx : Word}
    (h : ContextFits seed cacheBound ctx) :
    (pin ctx).length ≤ seed ∧ (saved ctx).length ≤ seed := by
  cases h with
  | pack he hf hr hc hps hpin hcache =>
    simp only [pin, saved, packet, context, left_pair, right_pair]
    exact ⟨(left_right_bound _).1.trans hpin, (left_right_bound _).2.trans hpin⟩

universe u

/-- Bound the work for a new visit solely using the static queue budget.
No power of the preceding cache length is taken on a continuation step. -/
theorem currentWork_length_bound {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    ∃ p : Polynomial Nat, ∀ {seed cacheBound ctx}, ContextFits seed cacheBound ctx →
      (currentWork (Fintype.card A) (ClassPinWork.native number w k) ctx).length ≤ p.eval seed := by
  obtain ⟨p,hp⟩ := ClassPinWork.native_length_bound number w k
  obtain ⟨vf⟩ := WordRoutine.of_polyTime (ClassPinWords.valueFieldTime (Fintype.card A))
  let q := RoutineComposition.outputLengthBound vf
  refine ⟨p.comp (2 * Polynomial.X + 1 + q), fun {seed cacheBound ctx} h => ?_⟩
  have hs := pinSaved_bound h
  have hv := (RoutineComposition.outputLength_le vf (pin ctx)).trans ((monoEval q) hs.1)
  unfold currentWork
  apply (hp _ _).trans
  rw [Polynomial.eval_comp]
  apply (monoEval p)
  simp only [TopicsUA.CSP.pairWords_length, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  change (ClassPinWords.valueField (Fintype.card A) (pin ctx)).length ≤ q.eval seed at hv
  omega

/-- The two-bit phase tag is constant-size. The retained prepared work is
bounded separately from the accumulated cache. -/
inductive Fits (seed cacheBound workBound : Nat) : Word → Prop
  | pack {a b : Bool} {ctx work : Word} :
      ContextFits seed cacheBound ctx → work.length ≤ workBound →
      Fits seed cacheBound workBound ([a,b] ++ separatePair (ctx,work))

theorem Fits.length_le {seed cacheBound workBound : Nat} {state : Word}
    (h : Fits seed cacheBound workBound state) :
    state.length ≤ 48 * seed + 2 * cacheBound + workBound + 27 := by
  cases h with
  | pack h hw =>
    have hctx := h.length_le
    simp only [List.cons_append, List.nil_append, List.length_cons, TopicsUA.CSP.separatePair_length]
    omega

private theorem context_widen {seed a b : Nat} {ctx : Word} (h : ContextFits seed a ctx)
    (hab : a ≤ b) : ContextFits seed b ctx := by
  cases h with
  | pack h1 h2 h3 h4 h5 h6 h7 => exact .pack h1 h2 h3 h4 h5 h6 (h7.trans hab)

def fallbackWord (state : Word) : Word := fallback (env (stateContext state))

@[simp] private theorem fallbackWord_written (a b : Bool) (ctx work : Word) :
    fallbackWord (a :: b :: separatePair (ctx,work)) = fallback (env ctx) := by
  simp only [fallbackWord, stateContext, payload, List.tail_cons, left_pair]

private theorem startPin_fits {d : Nat} {work : Word × Word → Word}
    {seed cacheBound workBound : Nat} {ctx : Word}
    (h : ContextFits seed cacheBound ctx) (hw : (currentWork d work ctx).length ≤ workBound) :
    ∃ state, startPin d work ctx = false :: state ∧ Fits seed cacheBound workBound state ∧
      fallbackWord state = fallback (env ctx) := by
  unfold startPin startOn
  split
  · exact ⟨_, rfl, .pack h hw, fallbackWord_written _ _ _ _⟩
  · exact ⟨_, rfl, .pack h hw, fallbackWord_written _ _ _ _⟩

private theorem initial_fits_of_bound {d : Nat} {work : Word × Word → Word}
    {seed cacheBound workBound : Nat} {p : Initial}
    (he : p.1.length ≤ seed) (hq : p.2.1.length ≤ seed) (hf : p.2.2.length ≤ seed)
    (hWork : ∀ ctx, ContextFits seed cacheBound ctx → (currentWork d work ctx).length ≤ workBound) :
    (∃ state, initial d work p = false :: state ∧ Fits seed cacheBound workBound state ∧
      fallbackWord state = p.2.2) ∨
      (initial d work p = p.2.2 ∧ p.2.2.length ≤ seed) := by
  unfold initial
  split
  · have h := enterContext_fits (cacheBound := cacheBound) he hq hf
    obtain ⟨state, eq, fits, stays⟩ := startPin_fits h (hWork _ h)
    have hf' : fallback (env (enterContext p)) = p.2.2 := by
      simp only [enterContext, context, env, environment, fallback, left_pair, right_pair]
    exact .inl ⟨state, eq, fits, stays.trans hf'⟩
  · exact .inr ⟨rfl, hf⟩

/-- Initially no reply is cached. Entry and both queue words are already
accounted in the initial preparation. -/
theorem initial_fits {d : Nat} {work : Word × Word → Word}
    {seed workBound : Nat} {p : Initial}
    (he : p.1.length ≤ seed) (hq : p.2.1.length ≤ seed) (hf : p.2.2.length ≤ seed)
    (hWork : ∀ ctx, ContextFits seed 0 ctx → (currentWork d work ctx).length ≤ workBound) :
    (∃ state, initial d work p = false :: state ∧ Fits seed 0 workBound state ∧
      fallbackWord state = p.2.2) ∨
      (initial d work p = p.2.2 ∧ p.2.2.length ≤ seed) :=
  initial_fits_of_bound he hq hf hWork

private theorem key_bound (word : Word) : (key word).length ≤ word.length :=
  (left_right_bound word).1

private theorem cache_next {seed cacheBound workBound : Nat} {ctx work : Word} (b : Bool)
    (h : ContextFits seed cacheBound ctx) (hw : work.length ≤ workBound) :
    (freshCache b (ctx,work)).length ≤ cacheBound + 2 * workBound + 2 := by
  have hk := (key_bound work).trans hw
  have hc := cache_fits h
  unfold freshCache
  split
  · simp only [ClassPinReplay.insertReplyWord, List.length_cons, TopicsUA.CSP.separatePair_length]
    omega
  · change (cache ctx).length ≤ _
    omega

private theorem failInput_bound {seed cacheBound : Nat} {ctx newCache : Word}
    (h : ContextFits seed cacheBound ctx) :
    (failureWord (failInput (ctx,newCache))).length ≤ 34 * seed + newCache.length + 14 := by
  cases h with
  | pack he hf hr hc hps hpin hcache =>
    rename_i e f r c ps pinPacket cacheWord
    have hpin' := left_right_bound pinPacket
    have hr := (left_right_bound c).2
    have hpos := ((left_right_bound (right c)).1).trans hr
    have hframe := ((left_right_bound (right c)).2).trans hr
    simp only [failureWord, failInput, context, comp, env, environment, entry, positions, frame,
      pin, saved, packet, left_pair, right_pair, TopicsUA.CSP.separatePair_length]
    omega

/-- A class phase step stays in this phase with at most one new encoded
cache key, reaches its fallback, or passes a bounded argument to the
completion phase. -/
theorem move_fits {d : Nat} {work : Word × Word → Word} {fail : Failure → Word}
    {seed cacheBound workBound : Nat} {state : Word} (b : Bool)
    (h : Fits seed cacheBound workBound state)
    (hWork : ∀ ctx, ContextFits seed (cacheBound + 2 * workBound + 2) ctx →
      (currentWork d work ctx).length ≤ workBound) :
    (∃ state', move d work fail (b,state) = false :: state' ∧
      Fits seed (cacheBound + 2 * workBound + 2) workBound state' ∧
      fallbackWord state' = fallbackWord state) ∨
    (move d work fail (b,state) = fallbackWord state ∧ (fallbackWord state).length ≤ seed) ∨
    (∃ arg, move d work fail (b,state) = fail arg ∧
      (failureWord arg).length ≤ 34 * seed + (cacheBound + 2 * workBound + 2) + 14) := by
  cases h with
  | pack hctx hw =>
    rename_i a r ctx packet
    let newBound := cacheBound + 2 * workBound + 2
    have widen := context_widen hctx (b := newBound) (by dsimp [newBound]; omega)
    cases a with
    | false =>
      cases r with
      | false =>
        rw [show [false,false] ++ separatePair (ctx,packet) = closureState ctx packet from rfl,
          move_closure]
        split
        · exact .inl ⟨_, rfl, .pack widen hw, by simp [closureState, queryState, replyState]⟩
        · exact .inl ⟨_, rfl, .pack widen hw, by simp [closureState, queryState, replyState]⟩
      | true =>
        rw [show [false,true] ++ separatePair (ctx,packet) = queryState ctx packet from rfl, move_query]
        exact .inl ⟨_, rfl, .pack widen hw, by simp [closureState, queryState, replyState]⟩
    | true =>
      rw [show [true,r] ++ separatePair (ctx,packet) = replyState r ctx packet from rfl, move_reply]
      let nc := freshCache r (ctx,packet)
      have hn : nc.length ≤ newBound := cache_next r hctx hw
      simp only [replyState, List.cons_append, List.nil_append, fallbackWord_written]
      change (∃ state', afterRetainCache d work fail r (ctx,nc) = false :: state' ∧
        Fits seed newBound workBound state' ∧ fallbackWord state' = fallback (env ctx)) ∨
        (afterRetainCache d work fail r (ctx,nc) = fallback (env ctx) ∧
          (fallback (env ctx)).length ≤ seed) ∨
        (∃ arg, afterRetainCache d work fail r (ctx,nc) = fail arg ∧
          (failureWord arg).length ≤ 34 * seed + newBound + 14)
      cases r with
      | false =>
        exact .inr (.inr ⟨failInput (ctx,nc), rfl, (failInput_bound hctx).trans (by omega)⟩)
      | true =>
        unfold afterRetainCache
        rw [ite_eq_left rfl]
        by_cases has : present (remaining ctx)
        · rw [ite_eq_left has]
          have hNext := nextPin_fits hctx hn
          obtain ⟨state,eq,hf,hstay⟩ := startPin_fits hNext (hWork _ hNext)
          have sameEnv : env (nextPin ctx nc) = env ctx := by
            simp only [nextPin, context, env, left_pair]
          exact .inl ⟨state, eq, hf, by rw [hstay, sameEnv]⟩
        · rw [ite_eq_right has]
          obtain ⟨he,hq,hf⟩ := nextComponent_fits hctx
          obtain h | ⟨h,hl⟩ := initial_fits_of_bound he hq hf hWork
          · exact .inl h
          · exact .inr (.inl ⟨h, hl⟩)

end TopicsUA.CSP.ConsistencyStage.ClassInitial


namespace TopicsUA.CSP.ConsistencyStage.CertifiedPhase

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word polyTime separatePair)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open PairPropagationWords.PlanTiming (appendTime constantTime)

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (data : FixedData w) (number : A ≃ Fin (Fintype.card A))

noncomputable def enterFamily : ClassInitial.Failure → Word :=
  PhaseWire.familyState ∘ ClassFamily.start (Fintype.card A)

omit [LinearOrder A] in
theorem enterFamilyTime : polyTime ClassInitial.failureWord id (enterFamily (A := A)) := by
  have h := appendTime (constantTime ClassFamily.encodeInput [true, false])
    (ClassFamily.startTime (Fintype.card A))
  exact reencode (id : ClassInitial.Failure → _) (fun _ => rfl) (fun _ => rfl) h

noncomputable def initial (setup : Word → Word) : Word → Word :=
  PhaseWire.start (ClassInitial.initial (Fintype.card A)
    (ClassPinWork.native number w data.arityBound)) WeakPhase.initial ∘ setup

theorem initializeTime {setup : Word → Word} (time : polyTime id id setup) :
    polyTime id id (initial data number setup) :=
  polyTime_comp time (PhaseWire.startTime
    (ClassInitial.initialTime (Fintype.card A) (ClassPinWork.native number w data.arityBound) (ClassPinWork.nativeTime number w data.arityBound))
    WeakPhase.initialTime)

noncomputable def emit (complete : ClassPinCompletion.Input → Word) : Word → Word :=
  PhaseWire.emit (ClassInitial.emit (Fintype.card A))
    (ClassFamily.emit (Fintype.card A) (ClassPinWork.native number w data.arityBound) complete)
    WeakPhase.emit

theorem emitTime {complete : ClassPinCompletion.Input → Word}
    (time : polyTime ClassPinCompletion.encode id complete) :
    polyTime id id (emit data number complete) :=
  PhaseWire.emitTime (ClassInitial.emitTime (Fintype.card A))
    (ClassFamily.emitTime (Fintype.card A) (ClassPinWork.nativeTime number w data.arityBound) time)
    WeakPhase.emitTime

noncomputable def move (settle : WeakenedFamily.Completed → Word) : Bool × Word → Word :=
  PhaseWire.move
    (ClassInitial.move (Fintype.card A) (ClassPinWork.native number w data.arityBound)
      (enterFamily (A := A)))
    (ClassFamily.move (ClassPinWork.native number w data.arityBound))
    (WeakPhase.move settle)

theorem moveTime {settle : WeakenedFamily.Completed → Word}
    (time : polyTime WeakenedFamily.completedWord id settle) :
    polyTime PhaseWire.moveInput id (move data number settle) :=
  PhaseWire.moveTime
    (ClassInitial.moveTime (Fintype.card A) (ClassPinWork.native number w data.arityBound) (enterFamily (A := A)) (ClassPinWork.nativeTime number w data.arityBound)
      (enterFamilyTime (A := A)))
    (ClassFamily.moveTime (ClassPinWork.nativeTime number w data.arityBound))
    (WeakPhase.moveTime time)

theorem emit_canonical {complete : ClassPinCompletion.Input → Word}
    (family : PhaseWire.Canonical
      (ClassFamily.emit (Fintype.card A) (ClassPinWork.native number w data.arityBound) complete)) :
    PhaseWire.Canonical (emit data number complete) :=
  PhaseWire.emit_canonical (ClassInitial.emit_canonical (Fintype.card A)) family WeakPhase.emit_canonical

end TopicsUA.CSP.ConsistencyStage.CertifiedPhase

namespace TopicsUA.CSP.ConsistencyStage.CertifiedPhase

open ConsistencyStageSpec FiniteDecisionSpec
open IrreducibilityQueriesSpec (Pin FailedPin preparePin)
open ClassPinPreparationWordsSpec (componentRecord writePositionList writePin pinIndex writePrepared preparedRecord)
open TimeModelSpec (Word)
open FrameEncodingSpec (frameWord)
open FrameWordScans (recordStream)

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (data : FixedData w) (number : A ≃ Fin (Fintype.card A))

theorem weakened_follows (complete : ClassPinCompletion.Input → Word)
    (settle : WeakenedFamily.Completed → Word) (S : Frame.{u,0} w)
    (exactSettle : WeakPhase.Settles settle data number S)
    {state : Word} {residual : Script w (Outcome w)} (h : WeakPhase.Rep data number S state residual) :
    PhaseWire.Follows number (emit data number complete) (move data number settle) residual
      (PhaseWire.weakenedState state) := by
  let rel (input : Word) (p : Script w (Outcome w)) :=
    ∃ body, input = PhaseWire.weakenedState body ∧ WeakPhase.Rep data number S body p
  apply PhaseWire.Follows.of_steps number rel ?_ ?_ ?_ ⟨state, rfl, h⟩
  · rintro input p ⟨body, rfl, h⟩
    rw [emit, PhaseWire.emit_weakened, WeakPhase.rep_emit data number S h]
    cases p <;> rfl
  · rintro input event localEvent next ⟨body, rfl, h⟩
    rw [move, PhaseWire.move_weakened]
    exact ⟨_, rfl, WeakPhase.rep_step settle data number S exactSettle h⟩
  · rintro input raw next ⟨body, rfl, h⟩ b
    rw [move, PhaseWire.move_weakened]
    exact ⟨_, rfl, WeakPhase.rep_step settle data number S exactSettle h b⟩

end TopicsUA.CSP.ConsistencyStage.CertifiedPhase

namespace TopicsUA.CSP.ConsistencyStage.PhaseWire

open ConsistencyStageSpec
open TimeModelSpec (Word)

universe u

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

/-- Every step reduces the remaining script height on the selected branch. -/
theorem Steps.height_le [Fintype A] [LinearOrder A] {move : Bool × Word → Word}
    {start last : Script w (Outcome w) × Word} {n : Nat} (path : Steps move start n last) :
    last.1.height + n ≤ start.1.height := by
  induction path with
  | nil => simp
  | observe path ih =>
    simp only [Script.height] at ih ⊢
    omega
  | @query raw next work reply n last path ih =>
    simp only [Script.height] at ih ⊢
    cases reply with
    | false =>
      have hmax := Nat.le_max_left (next false).height (next true).height
      omega
    | true =>
      have hmax := Nat.le_max_right (next false).height (next true).height
      omega

theorem Steps.preserves [Fintype A] [LinearOrder A] {move : Bool × Word → Word}
    (good : Word → Script w (Outcome w) → Prop)
    (localStep : ∀ {state event localEvent next}, good state (.observe event localEvent next) →
      good (move (false, state)) next)
    (queryStep : ∀ {state raw next}, good state (.ask raw next) →
      ∀ b, good (move (b, state)) (next b))
    {start last : Script w (Outcome w) × Word} {n : Nat} (path : Steps move start n last)
    (before : good start.2 start.1) :
    good last.2 last.1 := by
  induction path with
  | nil => exact before
  | observe _ ih => exact ih (localStep before)
  | query _ ih => exact ih (queryStep before _)

end TopicsUA.CSP.ConsistencyStage.PhaseWire

namespace TopicsUA.CSP.ConsistencyStage.CertifiedPhase

open ConsistencyStageSpec FiniteDecisionSpec
open IrreducibilityQueriesSpec (Pin FailedPin preparePin)
open ClassPinPreparationWordsSpec (componentRecord writePositionList writePin pinIndex writePrepared preparedRecord)
open TimeModelSpec (Word)
open FrameEncodingSpec (frameWord)
open FrameWordScans (recordStream)

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (data : FixedData w) (number : A ≃ Fin (Fintype.card A))

/-- The active branch records the information needed to bound its stored
words. A family can still visit only a fixed number of events. -/
def Admissible (S : Frame.{u,0} w) (state : Word) (residual : Script w (Outcome w)) : Prop :=
  match state with
  | false :: _ => True
  | true :: false :: _ => residual.height ≤ 3 * Fintype.card A + 2
  | true :: true :: body => WeakPhase.Rep data number S body residual
  | _ => False

/-- Paths after entering the saved failed family never return to the class
scan. Their exact visited bits suffice to invoke its fixed-length size bound. -/
theorem family_path (settle : WeakenedFamily.Completed → Word)
    {start last : Script w (Outcome w) × Word} {n : Nat}
    (path : PhaseWire.Steps (move data number settle) start n last)
    {body : Word} (tag : start.2 = PhaseWire.familyState body) :
    ∃ bits : Word, bits.length = n ∧ last.2 = PhaseWire.familyState
      (ClassFamily.replayMoves (ClassPinWork.native number w data.arityBound) bits body) := by
  induction path generalizing body with
  | nil => exact ⟨[], rfl, tag⟩
  | @observe event localEvent next state n last path ih =>
    change state = _ at tag
    have tagged : move data number settle (false, state) = PhaseWire.familyState
        (ClassFamily.move (ClassPinWork.native number w data.arityBound) (false, body)) := by
      rw [tag, move, PhaseWire.move_family]
    obtain ⟨bits, count, eq⟩ := ih tagged
    exact ⟨false :: bits, by simp [count], eq⟩
  | @query raw next state reply n last path ih =>
    change state = _ at tag
    have tagged : move data number settle (reply, state) = PhaseWire.familyState
        (ClassFamily.move (ClassPinWork.native number w data.arityBound) (reply, body)) := by
      rw [tag, move, PhaseWire.move_family]
    obtain ⟨bits, count, eq⟩ := ih tagged
    exact ⟨reply :: bits, by simp [count], eq⟩

def Sound (complete : ClassPinCompletion.Input → Word) (settle : WeakenedFamily.Completed → Word)
    (S : Frame.{u,0} w) (state : Word) (residual : Script w (Outcome w)) : Prop :=
  PhaseWire.Follows number (emit data number complete) (move data number settle) residual state ∧
  ∀ {i : Nat} {last : Script w (Outcome w) × Word},
    PhaseWire.Steps (move data number settle) (residual, state) i last →
      Admissible data number S last.2 last.1

theorem weakened_sound (complete : ClassPinCompletion.Input → Word)
    (settle : WeakenedFamily.Completed → Word) (S : Frame.{u,0} w)
    (exactSettle : WeakPhase.Settles settle data number S)
    {state : Word} {residual : Script w (Outcome w)} (h : WeakPhase.Rep data number S state residual) :
    Sound data number complete settle S (PhaseWire.weakenedState state) residual := by
  refine ⟨weakened_follows data number complete settle S exactSettle h, ?_⟩
  intro i last path
  let rel (input : Word) (script : Script w (Outcome w)) :=
    ∃ body, input = PhaseWire.weakenedState body ∧ WeakPhase.Rep data number S body script
  have hlocal : ∀ {input event localEvent next}, rel input (.observe event localEvent next) →
      rel (move data number settle (false, input)) next := by
    rintro input event localEvent next ⟨body, rfl, h⟩
    rw [move, PhaseWire.move_weakened]
    exact ⟨_, rfl, WeakPhase.rep_step settle data number S exactSettle h⟩
  have hquery : ∀ {input raw next}, rel input (.ask raw next) →
      ∀ b, rel (move data number settle (b, input)) (next b) := by
    rintro input raw next ⟨body, rfl, h⟩ b
    rw [move, PhaseWire.move_weakened]
    exact ⟨_, rfl, WeakPhase.rep_step settle data number S exactSettle h b⟩
  obtain ⟨body, tagged, repr⟩ := path.preserves rel hlocal hquery ⟨state, rfl, h⟩
  rw [tagged]
  exact repr

theorem family_sound {complete : ClassPinCompletion.Input → Word}
    (settle : WeakenedFamily.Completed → Word)
    (completeExact : ∀ (S : Frame.{u,0} w) (root : S.Variable), arityBounded data.arityBound S →
      let C := testComponent S root
      ∀ (r : FailedPin C.D (Fintype.card A)) (allowed : Finset (C.D r.tested.val)),
        complete (frameWord number S, writePositionList (componentRecord number S root).1,
          frameWord number C, writePin (pinIndex number r.endpoint),
          (C.values r.tested.val).map fun a => decide (a ∈ allowed)) =
          ConsistencyTableWordsSpec.capAtResult number S r.tested.val.val allowed)
    (S : Frame.{u,0} w) (shape : arityBounded data.arityBound S) (root : S.Variable)
    (p : Pin (testComponent S root).D (Fintype.card A))
    (r : FailedPin (testComponent S root).D (Fintype.card A))
    (prepared : preparePin (testComponent S root).vars (testComponent S root).tables p = some r)
    (seen : PinCache (testComponent S root)) :
    let C := testComponent S root
    Sound data number complete settle S
      (enterFamily (A := A) (frameWord number S, writePositionList (componentRecord number S root).1,
        frameWord number C, writePin (pinIndex number p), writePrepared (preparedRecord number C r),
        ClassPinReplay.encodeCache number C seen))
      ((completeClassPins C r seen).bind fun allowed =>
        (reportCapAt S r.tested.val.val allowed).bind fun _ =>
          pure (restartOutcome (capAt S r.tested.val.val allowed))) := by
  dsimp only
  let rel (input : Word) (script : Script w (Outcome w)) :=
    ∃ body, input = PhaseWire.familyState body ∧ ClassFamily.Represents number root r body script
  have first := ClassFamily.start_represents number root r seen
  have ep := ClassPinWords.preparePin_endpoint (testComponent S root) p r prepared
  let state := enterFamily (A := A) (frameWord number S, writePositionList (componentRecord number S root).1,
    frameWord number (testComponent S root), writePin (pinIndex number p),
    writePrepared (preparedRecord number (testComponent S root) r),
    ClassPinReplay.encodeCache number (testComponent S root) seen)
  let script := (completeClassPins (testComponent S root) r seen).bind fun allowed =>
    (reportCapAt S r.tested.val.val allowed).bind fun _ =>
      pure (restartOutcome (capAt S r.tested.val.val allowed))
  change Sound data number complete settle S state script
  have valid : rel state script := by
    refine ⟨_, ?_, first⟩
    simp only [state, enterFamily, Function.comp_apply, ← ep]
    rfl
  refine ⟨PhaseWire.Follows.of_steps number rel ?_ ?_ ?_ valid, ?_⟩
  · rintro word script ⟨body, rfl, h⟩
    rw [emit, PhaseWire.emit_family, ClassFamily.emit_exact number root r completeExact shape p prepared h]
    cases script <;> rfl
  · rintro word event pLocal next ⟨body, rfl, h⟩
    rw [move, PhaseWire.move_family]
    exact ⟨_, rfl, ClassFamily.move_exact number root r shape p prepared h false⟩
  · rintro word raw next ⟨body, rfl, h⟩ b
    rw [move, PhaseWire.move_family]
    exact ⟨_, rfl, ClassFamily.move_exact number root r shape p prepared h b⟩
  · intro i last path
    obtain ⟨body, tag, _⟩ := valid
    obtain ⟨bits, _, ending⟩ := family_path data number settle path tag
    have h : script.height ≤ 3 * Fintype.card A + 2 := ClassFamily.family_height root r seen
    rw [ending]
    change last.1.height ≤ _
    have shorter := path.height_le
    exact (Nat.le_add_right _ _).trans (shorter.trans h)

theorem initial_sound {setup : Word → Word} {complete : ClassPinCompletion.Input → Word}
    {settle : WeakenedFamily.Completed → Word}
    (setupExact : ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
      setup (frameWord number S) =
        CertifiedReplay.initialFields (recordStream (ClassPinQueue.componentEntries number S))
          (recordStream (CertifiedReplay.weakenedEntries number S))
          (frameWord number S) (CertifiedReplay.nonlinearResult data number S))
    (settleExact : ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
      WeakPhase.Settles settle data number S)
    (completeExact : ∀ (S : Frame.{u,0} w) (root : S.Variable), arityBounded data.arityBound S →
      let C := testComponent S root
      ∀ (r : FailedPin C.D (Fintype.card A)) (allowed : Finset (C.D r.tested.val)),
        complete (frameWord number S, writePositionList (componentRecord number S root).1,
          frameWord number C, writePin (pinIndex number r.endpoint),
          (C.values r.tested.val).map fun a => decide (a ∈ allowed)) =
          ConsistencyTableWordsSpec.capAtResult number S r.tested.val.val allowed)
    {entry : Word} {S : Frame.{u,0} w}
    (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S) :
    Sound data number complete settle S (initial data number setup entry) (CertifiedReplay.script data S) := by
  obtain ⟨encoded, shape⟩ := FrameEncoding.parseExact number data.arityBound entry S parsed
  subst entry
  rw [initial, Function.comp_apply, setupExact S shape, PhaseWire.start_exact,
    ← ClassInitial.componentPackets_all, WeakPhase.certifiedScript_eq, ← WeakPhase.groups_all]
  let fallback := PhaseWire.weakenedState (WeakPhase.initial
    (recordStream (WeakPhase.groups number S S.vars), frameWord number S,
      CertifiedReplay.nonlinearResult data number S))
  let next : Option (Option (Frame.{u,0} w)) → Script w (Outcome w)
    | some raw => pure (restartOutcome raw)
    | none => WeakPhase.script data S S.vars
  let bank := ClassPinWork.native number w data.arityBound
  have create : ClassInitial.ObservationAndQuery number bank (enterFamily (A := A))
      (Sound data number complete settle S) := by
    constructor
    · intro input event localEvent next emitExact moveExact
      refine ⟨⟨emitExact, moveExact.1⟩, ?_⟩
      intro i last path
      cases path with
      | nil => trivial
      | observe path => exact moveExact.2 path
    · intro input raw next emitExact moveExact
      refine ⟨⟨emitExact, fun b => (moveExact b).1⟩, ?_⟩
      intro i last path
      cases path with
      | nil => trivial
      | query path => exact (moveExact _).2 path
  have rest : Sound data number complete settle S fallback (next none) :=
    weakened_sound data number complete settle S (settleExact S shape)
      (WeakPhase.rep_initial data number S S.vars (List.Sublist.refl _))
  exact ClassInitial.componentsRep number S shape (frameWord number S) fallback (componentRoots S)
    next (enterFamily (A := A)) (Sound data number complete settle S) create rest
      (fun root p r prepared updated =>
        family_sound data number settle completeExact S shape root p r prepared updated)

end TopicsUA.CSP.ConsistencyStage.CertifiedPhase

namespace TopicsUA.CSP.ConsistencyStage.PhaseWire

open ConsistencyStageSpec
open TimeModelSpec (Word)

universe u
variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

/-- Validity recorded for each prefix issued from a certified stage state. -/
def Below (step : Bool × Word → Word)
    (valid : Word → Script w (Outcome w) → Prop)
    (start : Script w (Outcome w) × Word) : Prop :=
  ∀ {n finish}, Steps step start n finish → valid finish.2 finish.1

theorem Below.observe {step : Bool × Word → Word} {valid : Word → Script w (Outcome w) → Prop}
    {event localEvent next state} (ok : Below step valid (.observe event localEvent next,state)) :
    Below step valid (next,step (false,state)) := fun path => ok (.observe path)

theorem Below.query {step : Bool × Word → Word} {valid : Word → Script w (Outcome w) → Prop}
    {raw next state} (ok : Below step valid (.ask raw next,state)) (b : Bool) :
    Below step valid (next b,step (b,state)) := fun path => ok (.query path)

/-- Weakening has no outgoing tag changes, even when its body rejects. -/
theorem weaken_stays {classes family weak : Bool × Word → Word}
    {p : Script w (Outcome w)} {s : Word} {n : Nat}
    {out : Script w (Outcome w) × Word}
    (path : Steps (move classes family weak) (p,weakenedState s) n out) :
    ∃ body, out.2 = weakenedState body := by
  induction n generalizing p s with
  | zero =>
    cases path
    exact ⟨s,rfl⟩
  | succ n ih =>
    cases path with
    | observe rest =>
      rw [move_weakened] at rest
      exact ih rest
    | query rest =>
      rw [move_weakened] at rest
      exact ih rest

section

variable {classes family weak : Bool × Word → Word}
variable {valid : Word → Script w (Outcome w) → Prop}
variable {rootFallback : Word} {seed workBound : Nat}
variable {d : Nat} {work : Word × Word → Word} {fail : ClassInitial.Failure → Word}

/-- Measure a mixed-phase prefix, using the increment per classes reply and
the dedicated bounds once the current phase reaches another tag. -/
theorem class_path_length
    (classStep : classes = ClassInitial.move d work fail)
    (workSize : ∀ {cacheBound ctx}, ClassInitial.ContextFits seed cacheBound ctx →
      (ClassInitial.currentWork d work ctx).length ≤ workBound)
    {size allowance : Nat}
    (classSize : 48 * seed + 2 * allowance + workBound + 28 ≤ size)
    (fallbackSize : ∀ {p : Script w (Outcome w)} {n : Nat}
      {out : Script w (Outcome w) × Word},
      Below (move classes family weak) valid (p,rootFallback) →
      Steps (move classes family weak) (p,rootFallback) n out → out.2.length ≤ size)
    (familySize : ∀ {arg : ClassInitial.Failure} {p : Script w (Outcome w)} {n : Nat}
      {out : Script w (Outcome w) × Word},
      (ClassInitial.failureWord arg).length ≤ 34 * seed + allowance + 14 →
      Below (move classes family weak) valid (p,fail arg) →
      Steps (move classes family weak) (p,fail arg) n out → out.2.length ≤ size)
    {cacheBound : Nat} {s : Word} {p : Script w (Outcome w)} {n : Nat}
    {out : Script w (Outcome w) × Word}
    (budget : cacheBound + n * (2 * workBound + 2) ≤ allowance)
    (fit : ClassInitial.Fits seed cacheBound workBound s)
    (kept : ClassInitial.fallbackWord s = rootFallback)
    (ok : Below (move classes family weak) valid (p,classState s))
    (path : Steps (move classes family weak) (p,classState s) n out) :
    out.2.length ≤ size := by
  induction n generalizing cacheBound p s with
  | zero =>
    cases path
    have hs := fit.length_le
    simp only [classState, List.length_cons, Nat.zero_mul, Nat.add_zero] at *
    omega
  | succ n ih =>
    let nextBound := cacheBound + 2 * workBound + 2
    have budget' : nextBound + n * (2 * workBound + 2) ≤ allowance := by
      rw [Nat.succ_mul] at budget
      dsimp only [nextBound]
      omega
    have advance {q : Script w (Outcome w)} (b : Bool)
        (nextOk : Below (move classes family weak) valid (q,move classes family weak (b,classState s)))
        (nextPath : Steps (move classes family weak) (q,move classes family weak (b,classState s)) n out) :
        out.2.length ≤ size := by
      have read : move classes family weak (b,classState s) = ClassInitial.move d work fail (b,s) := by
        rw [move_class, classStep]
      obtain ⟨s', more, sized, fallback⟩ | ⟨fallback, _⟩ | ⟨arg, starts, argSize⟩ :=
        ClassInitial.move_fits (fail := fail) b fit (fun _ => workSize)
      · rw [read, more] at nextOk nextPath
        exact ih budget' sized (fallback.trans kept) nextOk nextPath
      · rw [read, fallback, kept] at nextOk nextPath
        exact fallbackSize nextOk nextPath
      · rw [read, starts] at nextOk nextPath
        exact familySize (arg := arg) (argSize.trans (by omega)) nextOk nextPath
    cases path with
    | observe rest => exact advance false ok.observe rest
    | query rest => exact advance _ (ok.query _) rest

end
end TopicsUA.CSP.ConsistencyStage.PhaseWire

namespace TopicsUA.CSP.ConsistencyStage.CertifiedPhase

open ConsistencyStageSpec FiniteDecisionSpec
open TimeModelSpec (Word polyTime)
open FrameEncodingSpec (frameWord)
open FrameWordScans (recordStream)
open OracleDriver (WordRoutine)
open PhaseWire (Steps Below familyState weakenedState classState)

universe u

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (data : FixedData w) (number : A ≃ Fin (Fintype.card A))

/-- Bounds the partially consumed class queue, its growing cache, all
snapshots of the bounded failed family, and every weakened frontier. -/
theorem phaseSizes {setup : Word → Word} {settle : WeakenedFamily.Completed → Word}
    (setupTime : polyTime id id setup)
    (setupExact : ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
      setup (frameWord number S) =
        CertifiedReplay.initialFields (recordStream (ClassPinQueue.componentEntries number S))
          (recordStream (CertifiedReplay.weakenedEntries number S))
          (frameWord number S) (CertifiedReplay.nonlinearResult data number S))
    (valid : ∀ {entry : Word} {S : Frame.{u,0} w},
      FrameEncodingSpec.parseFrame number w data.arityBound entry = some S →
      Below (move data number settle) (Admissible data number S)
        (CertifiedReplay.script data S, initial data number setup entry)) :
    ∃ size : Polynomial Nat, PhaseWire.PhaseSizes (data := data) (number := number)
      (initial data number setup) (move data number settle) size := by
  obtain ⟨setupRoutine⟩ := WordRoutine.of_polyTime setupTime
  obtain ⟨weakStart⟩ := WordRoutine.of_polyTime WeakPhase.initialTime
  obtain ⟨familyStart⟩ := WordRoutine.of_polyTime (enterFamilyTime (A := A))
  obtain ⟨pinWork, pinWorkSize⟩ := ClassInitial.currentWork_length_bound number w data.arityBound
  obtain ⟨weakSize, weaker⟩ := WeakPhase.rep_size data number
  obtain ⟨familySize, fam⟩ := ClassFamily.replayMoves_size
    (ClassPinWork.nativeTime number w data.arityBound) (3 * Fintype.card A + 2)
  let setupLen := RoutineComposition.outputLengthBound setupRoutine
  let weakStartLen := RoutineComposition.outputLengthBound weakStart
  let familyStartLen := RoutineComposition.outputLengthBound familyStart
  let seedLen : Polynomial Nat := Polynomial.X + setupLen + weakStartLen.comp setupLen + 2
  let visitLen := pinWork.comp seedLen
  let cacheLen : Polynomial Nat := Polynomial.X * (2 * visitLen + 2)
  let classLen : Polynomial Nat := 48 * seedLen + 2 * cacheLen + visitLen + 28
  let familyArgLen : Polynomial Nat := 34 * seedLen + cacheLen + 14
  let boundedFamily : Polynomial Nat := familySize.comp (familyStartLen.comp familyArgLen) + 2
  let size : Polynomial Nat := classLen + boundedFamily + weakSize + 2
  refine ⟨size, ?_⟩
  intro entry phase i S residual parsed _ _ path
  obtain ⟨encoded, shape⟩ := FrameEncoding.parseExact number data.arityBound entry S parsed
  subst entry
  let e := frameWord number S
  let q := recordStream (ClassPinQueue.componentEntries number S)
  let wk := recordStream (CertifiedReplay.weakenedEntries number S)
  let nz := CertifiedReplay.nonlinearResult data number S
  let fallback := weakenedState (WeakPhase.initial (wk,e,nz))
  let B := e.length + (initial data number setup e).length + i + 1
  let seed := seedLen.eval B
  let workBound := visitLen.eval B
  have timeAvail : i ≤ B := by dsimp [B]; omega
  have entryLe : e.length ≤ B := by dsimp [B]; omega
  have hs : (CertifiedReplay.initialFields q wk e nz).length ≤ setupLen.eval B := by
    have hlen := RoutineComposition.outputLength_le setupRoutine e
    change (setup e).length ≤ setupLen.eval e.length at hlen
    rw [setupExact S shape] at hlen
    exact hlen.trans (RoutineComposition.eval_mono setupLen entryLe)
  have queueLe : q.length ≤ setupLen.eval B := by
    simp only [CertifiedReplay.initialFields, TopicsUA.CSP.separatePair_length] at hs
    omega
  have weakArg : (WeakPhase.initialWord (wk,e,nz)).length ≤ setupLen.eval B := by
    simp only [CertifiedReplay.initialFields, WeakPhase.initialWord, TopicsUA.CSP.separatePair_length] at hs ⊢
    omega
  have weakStartBound := (RoutineComposition.outputLength_le weakStart (wk,e,nz)).trans
    (RoutineComposition.eval_mono weakStartLen weakArg)
  have weakLe : fallback.length ≤ (weakStartLen.comp setupLen).eval B + 2 := by
    simp only [fallback, weakenedState, List.length_cons, Polynomial.eval_comp]
    change (WeakPhase.initial (wk,e,nz)).length ≤ weakStartLen.eval (setupLen.eval B) at weakStartBound
    omega
  have eSeed : e.length ≤ seed := by
    simp only [seed, seedLen, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have qSeed : q.length ≤ seed := by
    simp only [seed, seedLen, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have wkSeed : fallback.length ≤ seed := by
    simp only [seed, seedLen, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have bankSize (ctx : Word) {cache : Nat} (h : ClassInitial.ContextFits seed cache ctx) :
      (ClassInitial.currentWork (Fintype.card A) (ClassPinWork.native number w data.arityBound) ctx).length ≤
        workBound := by
    change _ ≤ (pinWork.comp seedLen).eval B
    rw [Polynomial.eval_comp]
    exact pinWorkSize h
  have caseClass : 48 * seed + 2 * cacheLen.eval B + workBound + 28 ≤ size.eval B := by
    simp only [size, classLen, seed, workBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  have caseWeak {p : Script w (Outcome w)} {n : Nat} {out : Script w (Outcome w) × Word}
      (ok : Below (move data number settle) (Admissible data number S) (p,fallback))
      (path : Steps (move data number settle) (p,fallback) n out) : out.2.length ≤ size.eval B := by
    obtain ⟨body,tag⟩ := PhaseWire.weaken_stays path
    have h := ok path
    rw [tag] at h ⊢
    change WeakPhase.Rep data number S body out.1 at h
    have hw := (weaker S shape h).trans (RoutineComposition.eval_mono weakSize entryLe)
    change body.length ≤ weakSize.eval B at hw
    simp only [weakenedState, List.length_cons, size, Polynomial.eval_add, Polynomial.eval_ofNat]
    omega
  have caseFamily {arg : ClassInitial.Failure} {p : Script w (Outcome w)} {n : Nat}
      {out : Script w (Outcome w) × Word}
      (argBound : (ClassInitial.failureWord arg).length ≤ 34 * seed + cacheLen.eval B + 14)
      (ok : Below (move data number settle) (Admissible data number S) (p,enterFamily (A := A) arg))
      (path : Steps (move data number settle) (p,enterFamily (A := A) arg) n out) :
      out.2.length ≤ size.eval B := by
    let body := ClassFamily.start (Fintype.card A) arg
    have tag : enterFamily (A := A) arg = familyState body := rfl
    have hh := ok (Steps.nil (start := (p,enterFamily (A := A) arg)))
    change p.height ≤ 3 * Fintype.card A + 2 at hh
    have count : n ≤ 3 * Fintype.card A + 2 := by
      have hp := path.height_le
      change out.1.height + n ≤ p.height at hp
      omega
    obtain ⟨bits, hbits, endTag⟩ := family_path data number settle path tag
    have hj := RoutineComposition.outputLength_le familyStart arg
    have hBody : body.length ≤ familyStartLen.eval (familyArgLen.eval B) := by
      have h := RoutineComposition.eval_mono familyStartLen (show (ClassInitial.failureWord arg).length ≤
          familyArgLen.eval B by
        simpa only [familyArgLen, seed, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat] using argBound)
      have hStart := hj.trans h
      rw [id_eq, tag, familyState] at hStart
      simp only [List.length_cons] at hStart
      omega
    have hb := (fam bits body (by rwa [hbits])).trans (RoutineComposition.eval_mono familySize hBody)
    change _ ≤ familySize.eval (familyStartLen.eval (familyArgLen.eval B)) at hb
    rw [endTag]
    simp only [familyState, List.length_cons, size, boundedFamily, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_ofNat]
    omega
  have classEntry : initial data number setup e =
      ClassInitial.initial (Fintype.card A) (ClassPinWork.native number w data.arityBound)
        (e,q,fallback) := by
    unfold initial
    rw [Function.comp_apply, setupExact S shape, PhaseWire.start_exact]
  have ok : Below (move data number settle) (Admissible data number S)
      (CertifiedReplay.script data S, initial data number setup e) := @valid e S parsed
  rw [classEntry] at ok path
  obtain ⟨own, tag, fit, kept⟩ | ⟨exhausted, _⟩ :=
    ClassInitial.initial_fits (d := Fintype.card A)
      (work := ClassPinWork.native number w data.arityBound) (p := (e,q,fallback))
      eSeed qSeed wkSeed (fun ctx fit => bankSize ctx fit)
  · rw [tag] at ok path
    exact PhaseWire.class_path_length (d := Fintype.card A)
      (work := ClassPinWork.native number w data.arityBound) (fail := enterFamily (A := A))
      rfl (fun h => bankSize _ h) caseClass caseWeak caseFamily
      (by
        simp only [Nat.zero_add, cacheLen, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_ofNat, workBound]
        exact Nat.mul_le_mul_right _ timeAvail) fit kept ok path
  · rw [exhausted] at ok path
    exact caseWeak ok path

end TopicsUA.CSP.ConsistencyStage.CertifiedPhase

namespace TopicsUA.CSP.ConsistencyStage

open ConsistencyStageSpec FiniteDecisionSpec

universe u

/-- The installed non-affine stage has uniform polynomial word size and
bit work for every ordered history of recursive replies. -/
theorem consistencyTime : ConsistencyStageSpec.ConsistencyTime.{u} := by
  apply consistencyTime_of_nativeEvaluator
  intro A finite ordered m w data number
  obtain ⟨setup, setupTime, setupExact⟩ := CertifiedReplay.initialFields_native data number
  obtain ⟨complete, completeTime, completeExact⟩ :=
    ClassPinCompletion.completion_native number w data.arityBound
  obtain ⟨settle, settleTime, settleExact⟩ := WeakPhase.settle_native data number
  have sound {entry : TimeModelSpec.Word} {S : Frame.{u,0} w}
      (parsed : FrameEncodingSpec.parseFrame number w data.arityBound entry = some S) :=
    CertifiedPhase.initial_sound data number setupExact settleExact completeExact parsed
  have correct : PhaseWire.InitialAgreement (data := data) (number := number)
      (CertifiedPhase.initial data number setup) (CertifiedPhase.emit data number complete)
      (CertifiedPhase.move data number settle) :=
    fun parsed _ _ => (sound parsed).1
  have shape := CertifiedPhase.emit_canonical data number (ClassFamily.emit_canonical (Fintype.card A)
    (ClassPinWork.native number w data.arityBound) complete)
  obtain ⟨size, bounded⟩ := CertifiedPhase.phaseSizes data number setupTime setupExact
    (fun {_ _} parsed {_ _} path => (sound parsed).2 path)
  obtain ⟨evaluate, exactStep, ⟨routine⟩⟩ := PhaseWire.install shape correct
    (CertifiedPhase.initializeTime data number setupTime) (CertifiedPhase.emitTime data number completeTime)
    (CertifiedPhase.moveTime data number settleTime) (PhaseWire.prefixBound_of_phaseSizes shape correct bounded)
  exact PairStage.install data number FrameEncoding.parseExact exactStep routine

end TopicsUA.CSP.ConsistencyStage
