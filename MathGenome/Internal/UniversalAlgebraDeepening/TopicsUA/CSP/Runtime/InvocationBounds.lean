import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.InvocationBounds
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ConsistencyStage
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineStage
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.InvocationBounds

open FiniteDecisionSpec
open FrameEncodingSpec (recordBound tableBound frameWord)
open TimeModelSpec (Word)
open Affine.LearningSpec (ExplicitTermination)
open Polynomial
open scoped BigOperators

universe u v

set_option linter.checkUnivs false

abbrev NormalizedFrame := @InvocationBoundsSpec.NormalizedFrame
abbrev QueryOccurrence := @InvocationBoundsSpec.QueryOccurrence
abbrev invocationLevel : InvocationBoundsSpec.invocationLevelType.{u,v} :=
  @InvocationBoundsSpec.invocationLevel

open private tableCount_le recordBound_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem tableBound_mono {d k n n' : Nat} (h : n ≤ n') :
    tableBound d k n ≤ tableBound d k n' := by
  unfold tableBound
  gcongr

theorem initialNormalized : InvocationBoundsSpec.initialNormalizedType.{u,v} := by
  intro L B _ m w rel symbols input I S k hk hdecode hnorm
  let number := Fintype.equivFin B.Carrier
  obtain ⟨_, _, _, hNormalized⟩ := FrameEncoding.externalSizeBound B number w rel symbols input I hdecode
  obtain ⟨ha, hn, hvars, _⟩ := hNormalized S hnorm
  exact ⟨fun T hT => (ha T hT).trans hk, hn, (Nat.le_add_right _ _).trans hvars⟩

theorem normalizedFrameBounds : InvocationBoundsSpec.normalizedFrameBoundsType.{u} := by
  intro A _ _ m w number k n S hd hS
  obtain ⟨ha, hnd, hvars⟩ := hS
  have ht := (tableCount_le S k hd ha hnd).trans (tableBound_mono hvars)
  exact ⟨ht, (FrameEncoding.rawSizeBound number S k hd ha).trans (recordBound_mono hvars ht)⟩

private theorem normalize_preserves {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} {k n : Nat} {raw next : Frame.{u,0} w}
    (ha : arityBounded k raw) (hv : Fintype.card raw.Variable ≤ n)
    (hn : raw.normalize = some next) : NormalizedFrame k n next := by
  obtain ⟨ha', hnd, _, hvars⟩ := FrameEncoding.normalizeShape raw next k hn ha
  exact ⟨ha', hnd, hvars.le.trans hv⟩

section Restarts

open private restart_some capAt_restart irreducibilityRestart_caps subdirectRestart_caps from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure

private theorem stage_restart_cap {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (S raw : Frame.{u,0} w)
    (hr : stage terminate data S call = .restart raw) :
    ∃ C : ∀ x, Finset (S.D x), S.cap C = some raw := by
  unfold stage at hr
  split at hr
  · contradiction
  · split at hr
    · contradiction
    · exact ⟨_, restart_some hr⟩
    · split at hr
      · next out h =>
        obtain ⟨C, he, _⟩ := irreducibilityRestart_caps S call (h.trans (congrArg some (restart_some hr)))
        exact ⟨C, he⟩
      · split at hr
        · next out h =>
          obtain ⟨C, he, _⟩ := subdirectRestart_caps S call (h.trans (congrArg some (restart_some hr)))
          exact ⟨C, he⟩
        · split at hr
          · obtain ⟨C, he, _⟩ := capAt_restart S _ _ (restart_some hr)
            exact ⟨C, he⟩
          · contradiction

theorem normalizedRestart : InvocationBoundsSpec.normalizedRestartType.{u} := by
  intro A _ _ m w data terminate call n S raw next hS hr hn
  obtain ⟨C, hc⟩ := stage_restart_cap data terminate call S raw hr
  obtain ⟨ha, _, hv⟩ := FrameEncoding.capShape S raw C data.arityBound hc hS.1
  obtain ⟨ha', hn', _, hv'⟩ := FrameEncoding.normalizeShape raw next data.arityBound hn ha
  have he := hv'.trans hv
  exact ⟨⟨ha', hn', he.le.trans hS.2.2⟩, he⟩

theorem totalSizeBound : InvocationBoundsSpec.totalSizeBoundType.{u} := by
  intro A _ _ m w S n hn
  unfold Frame.totalSize
  calc
    _ ≤ ∑ _ : S.Variable, Fintype.card A :=
      Finset.sum_le_sum fun x _ => Finset.card_le_univ (S.domains x)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (Fintype.card A) hn

end Restarts

section Rank

open InvocationBoundsSpec (tableRankLevels invocationDepth)

theorem invocationLevelRange : InvocationBoundsSpec.invocationLevelRangeType.{u,v} := by
  intro A _ _ m w k S h
  obtain ⟨hd, hr⟩ := FiniteDecision.frameRankBound S k h
  change S.tableRank k < tableRankLevels (Fintype.card A) k at hr
  unfold InvocationBoundsSpec.invocationLevel invocationDepth
  have h₁ := Nat.mul_le_mul_right (tableRankLevels (Fintype.card A) k) hd
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_of_le_of_lt h₁ hr

theorem invocationLevelDecreases : InvocationBoundsSpec.invocationLevelDecreasesType.{u,v} := by
  intro A _ _ m w data T S hT edge
  let b := tableRankLevels (Fintype.card A) data.arityBound
  have hr : T.tableRank data.arityBound < b := (FiniteDecision.frameRankBound T _ hT).2
  change T.maximumSize * b + T.tableRank data.arityBound <
    S.maximumSize * b + S.tableRank data.arityBound
  rcases edge with h | ⟨h, hh⟩
  · calc
      _ < (T.maximumSize + 1) * b := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
      _ ≤ S.maximumSize * b := Nat.mul_le_mul_right b h
      _ ≤ _ := Nat.le_add_right _ _
  · change T.maximumSize = S.maximumSize at h
    rw [h]
    exact Nat.add_lt_add_left hh _

theorem callBelowChild : InvocationBoundsSpec.callBelowChildType.{u} := by
  intro A _ _ m w data entry raw next recur n level ha hv hn hb edge hLevel
  have hNext := normalize_preserves ha hv hn
  have hlt := invocationLevelDecreases data next entry hNext.1 edge
  exact ⟨by simp only [callBelow, hn, hb, dite_eq_left edge], hNext, by omega, by omega⟩

end Rank
section Consistency

open ConsistencyStageSpec
open IrreducibilityQueriesSpec (FailedPin preparePin)
open private stageScript_RawFrames classQueryShape weakenedQueryShape emptyCarrier_baseCase_some
  finishFamilyBound ObservationShape stageScript_LocalEvents
  ConsistencyStageSpec.Script.LocalEvents.of_mem_ordinal
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ConsistencyStage
open private settle_spec mem_initial caps_iff mem_active
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.PairPropagation
open private completeLog cachedLog closureLog request scan weakenedLog pinLog capAtLog
  from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem consistencyQueryShape : InvocationBoundsSpec.consistencyQueryShapeType.{u} := by
  intro A _ _ m w data S call k raw b hS hmem
  by_cases hd : 0 < Fintype.card A
  · let P := fun (R : Frame.{u,0} w) =>
      arityBounded k R ∧ Fintype.card R.Variable ≤ Fintype.card S.Variable ∧
        R.tables.length ≤ S.tables.length * 2 ^ (Fintype.card A ^ k)
    have valid : (stageScript data S).RawFrames P := by
      apply stageScript_RawFrames
      · intro x
        dsimp only
        intro p rec prep a R hR
        obtain ⟨ha, hv, ht⟩ := classQueryShape FrameEncoding.capShape FrameEncoding.componentShape
          S hS x p rec prep a R hR
        exact ⟨ha, hv, ht.le.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))⟩
      · intro x a R hR
        obtain ⟨ha, hv, ht⟩ := weakenedQueryShape FrameEncoding.capShape
          FrameEncoding.weakeningShape S hS hd x a R hR
        exact ⟨ha, hv.le, ht⟩
    apply valid.of_mem call
    rw [ConsistencyStage.stageScript_run]
    exact hmem
  · obtain ⟨bit, base⟩ := emptyCarrier_baseCase_some S (by omega)
    simp [referenceLog, base] at hmem

omit [Fintype A] in
private theorem certifiedPairTables (S : Frame.{u,0} w)
    (h : PairPropagation.Recipe.test S.tables = .certify) : subdirectTables S := by
  let U := PairPropagation.Recipe.activeVariables S.tables
  let P := PairPropagation.Recipe.initial S.tables U
  let Q := (PairPropagation.Recipe.settle U (P.card + 1) P).1
  have hset : Q ⊆ P :=
    (settle_spec U (fun _ => True) (fun _ _ => trivial) (P.card + 1) P
      (Nat.lt_succ_self _) trivial).2.1
  have hfull : PairPropagation.Recipe.allowed U Q = Finset.univ := by
    change (if PairPropagation.Recipe.badInput S.tables then PairPropagation.Outcome.reject else
      if PairPropagation.Recipe.badPair U Q then PairPropagation.Outcome.reject else
        if PairPropagation.Recipe.allowed U Q = Finset.univ then PairPropagation.Outcome.certify else
          PairPropagation.Outcome.restrict (PairPropagation.Recipe.allowed U Q)) =
        PairPropagation.Outcome.certify at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · assumption
        · contradiction
  intro T hT i
  ext a
  constructor
  · intro _
    exact Set.mem_univ _
  · intro _
    have hTag : a ∈ PairPropagation.caps (PairPropagation.Recipe.allowed U Q) i.val := by
      change (⟨i.val, a⟩ : PairPropagation.Value S.D) ∈ PairPropagation.Recipe.allowed U Q
      rw [hfull]
      exact Finset.mem_univ _
    have hactive : i.val ∈ U := by
      apply (show i.val ∈ PairPropagation.Recipe.activeVariables S.tables ↔
        PairPropagation.activeSpec S.tables i.val from mem_active).2
      exact ⟨T, hT, i.property⟩
    have hq := (caps_iff.mp hTag).resolve_left (fun hn => hn hactive)
    obtain ⟨r, hr, ha, _⟩ :=
      (mem_initial.mp (hset hq)).2.2.2 T hT i.property i.property
    exact ⟨r, hr, ha⟩

omit [Fintype A] [LinearOrder A] in
private theorem restartOutcome_ne_affine (out : Option (Frame.{u,0} w))
    (T : Frame.{u,0} w) : restartOutcome out ≠ .affine T := by
  cases out <;> simp [restartOutcome]

theorem consistencyAffineSubdirect : InvocationBoundsSpec.consistencyAffineSubdirectType.{u} := by
  intro A _ _ m w data S T call h
  cases hb : S.baseCase with
  | some b => simp [referenceOutcome, hb] at h
  | none =>
    cases hp : PairPropagation.Recipe.test S.tables with
    | reject => simp [referenceOutcome, hb, hp] at h
    | restrict allowed =>
      simp only [referenceOutcome, hb, hp] at h
      exact (restartOutcome_ne_affine _ _ h).elim
    | certify =>
      cases hi : irreducibilityTest S call with
      | some out =>
        simp only [referenceOutcome, hb, hp, hi] at h
        exact (restartOutcome_ne_affine _ _ h).elim
      | none =>
        cases hw : subdirectTest S call with
        | some out =>
          simp only [referenceOutcome, hb, hp, hi, hw] at h
          exact (restartOutcome_ne_affine _ _ h).elim
        | none =>
          rcases hn : (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true)
            with _ | ⟨x, C⟩
          · simp only [referenceOutcome, hb, hp, hi, hw, hn, Outcome.affine.injEq] at h
            subst T
            exact ⟨rfl, certifiedPairTables S hp⟩
          · simp only [referenceOutcome, hb, hp, hi, hw, hn] at h
            exact (restartOutcome_ne_affine _ _ h).elim

theorem consistencyPassSteps : InvocationBoundsSpec.consistencyPassStepsType.{u} := by
  intro A _ _ m w data S call
  simpa only [finishFamilyBound] using ConsistencyStage.referenceLog_steps_le data S call

theorem consistencyPinCounts : InvocationBoundsSpec.consistencyPinCountsType.{u} := by
  intro A _ _ m w data S call i count membership
  let replies : Nat → Bool := fun j => ((queryReplies (referenceLog data S call))[j]?).getD false
  have runEq := ConsistencyStage.referenceRun_of_frameOracle data S call
  have shape := stageScript_LocalEvents data S le_rfl
    (fun root => (FrameEncoding.componentShape S root (Fintype.card S.Variable) (fun T _ =>
      Finset.card_le_univ T.scope)).2.1)
  have eventShape (event : Event w) (he : event ∈ referenceLog data S call) :
      ObservationShape S (Fintype.card S.Variable) event := by
    apply ConsistencyStageSpec.Script.LocalEvents.of_mem_ordinal (by intros; trivial) shape replies 0
    change event ∈ (referenceRun data S replies).2
    rw [runEq]
    exact he
  rcases membership with h | h
  · exact (eventShape _ h).2
  · exact (eventShape _ h).2

theorem singleDomainClosure : InvocationBoundsSpec.singleDomainClosureType.{u} := by
  intro A _ _ m w S x C
  change C.card ^ m ≤ Fintype.card A ^ m
  exact Nat.pow_le_pow_left ((Finset.card_le_univ C).trans
    (by simpa using Finset.card_le_univ (S.domains x))) _

private def isPinReply : Event w → Bool
  | .pinReply _ _ => true
  | _ => false

omit [Fintype A] [LinearOrder A] in
private theorem request_pinCount (call : Frame.{u,0} w → Bool) (q : Option (Frame.{u,0} w)) :
    (request call q).2.countP isPinReply = 0 := by
  cases q <;> simp [request, isPinReply]

private theorem cached_pinCount (C : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    (q : IrreducibilityQueriesSpec.Query C.D) (cache : PinCache C) :
    (cachedLog C q cache call).2.countP isPinReply = 0 := by
  unfold cachedLog
  split
  · rfl
  · split
    · rfl
    · simp [closureLog, isPinReply, request_pinCount]

theorem classCompletionPinCount : InvocationBoundsSpec.classCompletionPinCountType.{u} := by
  intro A _ _ m w S d rec cache call
  let step : PinCache S × Log w → S.D rec.tested.val → PinCache S × Log w :=
    fun (cache, log) a =>
      let ((b, next), more) := cachedLog S (rec.repin a) cache call
      (next, log ++ more ++ [Event.pinReply a.val b])
  have countFold (xs : List (S.D rec.tested.val)) (pair : PinCache S × Log w) :
      (xs.foldl step pair).2.countP isPinReply = pair.2.countP isPinReply + xs.length := by
    induction xs generalizing pair with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons, ih]
      obtain ⟨cache, log⟩ := pair
      simp [step, List.countP_append, cached_pinCount, isPinReply, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm]
  have exactCount :
      ((completeClassPins S rec cache).run call).2.countP isPinReply =
        (S.values rec.tested.val).length := by
    rw [ConsistencyStage.completeClassPins_run]
    change (Event.classPins _ _ :: ((S.values rec.tested.val).foldl step (cache, [])).2).countP
      isPinReply = _
    rw [List.countP_cons, countFold]
    simp [isPinReply]
  change ((completeClassPins S rec cache).run call).2.countP isPinReply = _ ∧
    ((completeClassPins S rec cache).run call).2.countP isPinReply ≤ _
  exact ⟨exactCount, exactCount.le.trans (ConsistencyStage.pinFamilySize_le S rec.tested.val)⟩

omit [Fintype A] [LinearOrder A] in
private theorem scan_pinCount_le {X : Type*} (work : X → Bool × Log w)
    (stop : Bool) (xs : List X) (d : Nat)
    (h : ∀ x ∈ xs, (work x).2.countP isPinReply ≤ d) :
    (scan work stop xs).countP isPinReply ≤ xs.length * d := by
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
      · rw [List.countP_append]
        exact (Nat.add_le_add ha (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))).trans_eq
          (Nat.add_comm _ _)

omit [Fintype A] in
private theorem capAt_pinCount (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    (capAtLog S x C).countP isPinReply = 0 := by
  unfold capAtLog
  split <;> rfl

private theorem pinLog_pinCount (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x)
    (call : Frame.{u,0} w → Bool) :
    (pinLog S x a call).2.countP isPinReply = 0 := by
  unfold pinLog
  generalize e : request call (pinAt S x a) = result
  obtain ⟨b, log⟩ := result
  have h := request_pinCount call (pinAt S x a)
  rw [e] at h
  simp [closureLog, isPinReply, h]

theorem weakenedScanPinCount : InvocationBoundsSpec.weakenedScanPinCountType.{u} := by
  intro A _ _ m w S call xs
  change ((scanWeakened S xs).run call).2.countP isPinReply ≤ _
  rw [ConsistencyStage.scanWeakened_run]
  apply scan_pinCount_le
  intro x _
  let visit : S.D x → Log w := fun a =>
    let (b, log) := pinLog (allWeakened S) x a call
    log ++ [Event.pinReply a.val b]
  have visitCount (a : S.D x) : (visit a).countP isPinReply = 1 := by
    have h := pinLog_pinCount (allWeakened S) x a call
    unfold visit
    cases e : pinLog (allWeakened S) x a call with
    | mk b log =>
      rw [e] at h
      simp [List.countP_append, isPinReply, h]
  have count (ys : List (S.D x)) : (ys.flatMap visit).countP isPinReply = ys.length := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      rw [List.flatMap_cons, List.countP_append, ih, visitCount, List.length_cons, Nat.add_comm]
  let allowed : Finset (S.D x) := Finset.univ.filter fun a =>
    ((pinAt (allWeakened S) x a).map call).getD false
  change ([Event.weakenedPins _ _] ++ (S.values x).flatMap visit ++ capAtLog S x allowed).countP
    isPinReply ≤ _
  rw [List.countP_append, List.countP_append, count, capAt_pinCount S x allowed]
  simpa [isPinReply] using ConsistencyStage.pinFamilySize_le S x

end Consistency
theorem affineQueryBounds : InvocationBoundsSpec.AffineQueryBounds.{u} := by
  intro A _ _ m w number data terminate S call n hA ha hnd hs hn raw reply hmem
  let d := Fintype.card A
  let k := data.arityBound
  have htableMono : FrameEncodingSpec.tableBound d k (Fintype.card S.Variable) ≤
      FrameEncodingSpec.tableBound d k n := by
    unfold FrameEncodingSpec.tableBound
    gcongr
  have ht : S.tables.length ≤ FrameEncodingSpec.tableBound d k n :=
    (tableCount_le S k hA ha hnd).trans htableMono
  have shape := AffineStage.affineLog_shape (@FrameEncoding.capShape)
    FiniteDecision.weakeningSchedule terminate data S call n (FrameEncodingSpec.tableBound d k n)
    hA ha hnd hs hn ht (.query raw reply) hmem
  obtain ⟨har, hnr, htr⟩ := shape
  exact ⟨har, hnr, htr, (FrameEncoding.rawSizeBound number raw k hA har).trans
    (recordBound_mono hnr htr)⟩

section QueryResources

open InvocationBoundsSpec (tableRankLevels affineQueryTables)

private noncomputable def recordSizePolynomial (d k : Nat) (tables : Polynomial Nat) : Polynomial Nat :=
  X + 1 + X * C (d + 1 + d * d) + (tables + 1) +
    tables * (C (k + 1) + C k * (X + 1) + C (d ^ k + 1) + C (d ^ k * (k + 1 + k * d)))

private theorem recordSizePolynomial_eval (d k : Nat) (tables : Polynomial Nat) (n : Nat) :
    (recordSizePolynomial d k tables).eval n = recordBound d k n (tables.eval n) := by
  simp only [recordSizePolynomial, recordBound, eval_add, eval_mul, eval_X, eval_one, eval_C]

theorem queryResources : InvocationBoundsSpec.queryResourcesType.{u} := by
  intro A _ _ m w data hd
  let d := Fintype.card A
  let k := data.arityBound
  let p : Nat := 2 ^ (d ^ k)
  let weight : Nat := (p + 1) ^ tableRankLevels d k
  let factor : Nat := p + weight + 1
  let tablePoly : Polynomial Nat := C (k + 1) * (X + 1) ^ k * C p * C factor + C p
  have hPoly (n : Nat) : tablePoly.eval n = tableBound d k n * factor + p := by
    simp only [tablePoly, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C, tableBound, p]
  have hfactor : 0 < factor := Nat.succ_pos _
  have hconsFactor : p ≤ factor := (Nat.le_add_right p weight).trans (Nat.le_succ _)
  have hAffineFactor : weight ≤ factor := (Nat.le_add_left weight p).trans (Nat.le_succ _)
  refine ⟨tablePoly, recordSizePolynomial d k tablePoly, ?_⟩
  intro terminate number call n S hS
  have ht := (normalizedFrameBounds number hd hS).1
  have wordBound (R : Frame.{u,0} w) (har : arityBounded k R)
      (hv : Fintype.card R.Variable ≤ n) (htr : R.tables.length ≤ tablePoly.eval n) :
      (frameWord number R).length ≤ (recordSizePolynomial d k tablePoly).eval n := by
    rw [recordSizePolynomial_eval]
    exact (FrameEncoding.rawSizeBound number R k hd har).trans (recordBound_mono hv htr)
  have htables : S.tables.length ≤ tablePoly.eval n := by
    rw [hPoly]
    exact ht.trans ((Nat.le_mul_of_pos_right _ hfactor).trans (Nat.le_add_right _ _))
  refine ⟨htables, wordBound S hS.1 hS.2.2 htables, ?_⟩
  intro raw b hOcc
  have hRaw : arityBounded k raw ∧ Fintype.card raw.Variable ≤ n ∧
      raw.tables.length ≤ tablePoly.eval n := by
    rcases hOcc with hCons | ⟨current, hOut, hAff⟩
    · obtain ⟨ha, hvars, hcount⟩ := consistencyQueryShape data S call raw b hS.1 hCons
      refine ⟨ha, hvars.trans hS.2.2, ?_⟩
      rw [hPoly]
      exact hcount.trans ((Nat.mul_le_mul ht hconsFactor).trans (Nat.le_add_right _ _))
    · obtain ⟨he, hs⟩ := consistencyAffineSubdirect data S current call hOut
      subst current
      obtain ⟨ha, hvars, hcount, _⟩ :=
        affineQueryBounds number data terminate S call n hd hS.1 hS.2.1 hs hS.2.2 raw b hAff
      refine ⟨ha, hvars, ?_⟩
      rw [hPoly]
      change raw.tables.length ≤ tableBound d k n * weight + p at hcount
      exact hcount.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hAffineFactor) _)
  obtain ⟨ha, hv, ht⟩ := hRaw
  exact ⟨ha, hv, ht, wordBound raw ha hv ht, fun _ hn => normalize_preserves ha hv hn⟩

end QueryResources
section PassBudgets

private theorem polynomial_eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro n n' h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (ihp h) (ihq h)
  | monomial j a =>
    intro n n' h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left a (Nat.pow_le_pow_left h j)

theorem passEventBound : InvocationBoundsSpec.passEventBoundType.{u} := by
  intro A _ _ m w data number recordSize tableCount
  let consistency := ConsistencyStage.transitionBound (Fintype.card A)
  let affine := AffineStage.affineEventPolynomial (Fintype.card A) data.arityBound m
  refine ⟨consistency.comp recordSize + affine.comp (Polynomial.X + tableCount), ?_⟩
  intro S call terminate n hNormalized hRecord hTables
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
  have hConsistency := ConsistencyStage.referenceLog_polynomial data S call number
  have hLog : (ConsistencyStageSpec.referenceLog data S call).length ≤
      consistency.eval (recordSize.eval n) :=
    (Nat.le_succ _).trans (hConsistency.trans (polynomial_eval_mono consistency hRecord))
  cases h : ConsistencyStageSpec.referenceOutcome data S call with
  | answer b => simpa using hLog.trans (Nat.le_add_right _ (affine.eval (n + tableCount.eval n)))
  | restart raw => simpa using hLog.trans (Nat.le_add_right _ (affine.eval (n + tableCount.eval n)))
  | affine current =>
    obtain ⟨hCurrent, hSubdirect⟩ := consistencyAffineSubdirect data S current call h
    subst current
    obtain ⟨hArity, hNodup, hVar⟩ := hNormalized
    have hAffine := AffineStage.affineLog_length_polynomial S data call terminate n
      (tableCount.eval n) hArity hNodup hSubdirect hVar hTables
    exact Nat.add_le_add hLog hAffine

theorem composeStageStepBudget : InvocationBoundsSpec.composeStageStepBudgetType := by
  intro recordSize tableCount consistencySteps affineSteps
  refine ⟨consistencySteps.comp recordSize + affineSteps.comp (Polynomial.X + tableCount), ?_⟩
  intro n recordLength variableCount tables consistencyEvents affineCount hRecord hVars hTables
    hConsistency hAffine
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
  exact Nat.add_le_add (hConsistency.trans (polynomial_eval_mono _ hRecord))
    (hAffine.trans (polynomial_eval_mono _ (Nat.add_le_add hVars hTables)))

private theorem strictChain_length_le {X : Type*} (measure : X → Nat) (entry : X)
    (rest : List X)
    (h : (entry :: rest).IsChain (fun current next => measure next < measure current)) :
    rest.length ≤ measure entry := by
  induction rest generalizing entry with
  | nil => simp
  | cons next tail ih =>
    obtain ⟨hStep, hTail⟩ := List.isChain_cons_cons.mp h
    exact Nat.succ_le_of_lt ((ih next hTail).trans_lt hStep)

private theorem sum_map_le {X : Type*} (xs : List X) (charge : X → Nat) (budget : Nat)
    (h : ∀ x ∈ xs, charge x ≤ budget) :
    (xs.map charge).sum ≤ xs.length * budget := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx := h x List.mem_cons_self
    have hTail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add hx hTail).trans_eq (Nat.add_comm _ _)

theorem restartChainBudget : InvocationBoundsSpec.restartChainBudgetType.{u} := by
  intro A _ _ m w localBudget
  refine ⟨(Polynomial.X * Polynomial.C (Fintype.card A) + 1) * localBudget, ?_⟩
  intro entry rest charge n hVars hChain hCharge
  have hLength := strictChain_length_le Frame.totalSize entry rest hChain
  have hTotal := totalSizeBound entry hVars
  have hPasses : (entry :: rest).length ≤ n * Fintype.card A + 1 :=
    Nat.succ_le_succ (hLength.trans hTotal)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  exact (sum_map_le _ _ _ hCharge).trans (Nat.mul_le_mul_right _ hPasses)

end PassBudgets
section RestartSchedule

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

abbrev RestartStep := @InvocationBoundsSpec.RestartStep

theorem normalizedRestartChain (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (n : Nat) (entry : Frame.{u,0} w)
    (rest : List (Frame.{u,0} w))
    (hEntry : InvocationBoundsSpec.NormalizedFrame data.arityBound n entry)
    (hChain : (entry :: rest).IsChain (RestartStep data terminate call)) :
    (entry :: rest).IsChain (fun current next => next.totalSize < current.totalSize) ∧
      ∀ current ∈ entry :: rest, InvocationBoundsSpec.NormalizedFrame data.arityBound n current := by
  induction rest generalizing entry with
  | nil =>
    exact ⟨by simp, by simpa only [List.mem_singleton, forall_eq] using hEntry⟩
  | cons next tail ih =>
    obtain ⟨⟨raw, hStage, hNormalize, hLess, _⟩, hRest⟩ := List.isChain_cons_cons.mp hChain
    have hNext := (normalizedRestart data terminate call hEntry hStage hNormalize).1
    obtain ⟨hStrict, hAll⟩ := ih next hNext hRest
    refine ⟨List.isChain_cons_cons.mpr ⟨hLess, hStrict⟩, ?_⟩
    intro current hCurrent
    rcases List.mem_cons.mp hCurrent with rfl | hTail
    · exact hEntry
    · exact hAll current hTail

/-- The actual pass logs across all accepted local restarts are jointly
polynomial in the original input length. -/
theorem restartChainEventsBound (data : FixedData w)
    (hCarrier : 0 < Fintype.card A) :
    ∃ budget : Polynomial Nat,
      ∀ (terminate : ExplicitTermination.{u,0}) (call : Frame.{u,0} w → Bool)
        (n : Nat) (entry : Frame.{u,0} w) (rest : List (Frame.{u,0} w)),
        InvocationBoundsSpec.NormalizedFrame data.arityBound n entry →
        (entry :: rest).IsChain (RestartStep data terminate call) →
        let charge := fun S =>
          (ConsistencyStageSpec.referenceLog data S call).length +
            match ConsistencyStageSpec.referenceOutcome data S call with
            | .affine current => (AffineStageSpec.affineLog terminate data current call).length
            | _ => 0
        ((entry :: rest).map charge).sum ≤ budget.eval n := by
  let number := Fintype.equivFin A
  obtain ⟨tableCount, recordSize, hResources⟩ := queryResources data hCarrier
  obtain ⟨events, hEvents⟩ := passEventBound data number recordSize tableCount
  obtain ⟨budget, hBudget⟩ := restartChainBudget (w := w) events
  refine ⟨budget, ?_⟩
  intro terminate call n entry rest hEntry hChain charge
  obtain ⟨hDecreasing, hNormalized⟩ := normalizedRestartChain
    data terminate call n entry rest hEntry hChain
  apply hBudget entry rest charge n hEntry.2.2 hDecreasing
  intro S hMem
  have hFrame := hNormalized S hMem
  have hBounds := hResources terminate number call hFrame
  exact hEvents S call terminate n hFrame hBounds.2.1 hBounds.1

end RestartSchedule
section InstalledPassBudget

/-- One installation supplies the ordered consistency run and the checked
affine run selected by it, with common bounds on local steps and bit work. -/
theorem installedPassStepBudget : InvocationBoundsSpec.installedPassStepBudgetType.{u} := by
  intro A _ _ m w data number recordSize tableCount
  obtain ⟨cp, ci, cSize, cSteps, cTime, cRun⟩ := ConsistencyStage.consistencyTime data number
  obtain ⟨am, af, aSize, aSteps, aTime, aRun⟩ := AffineStage.affineStageTime data number
  obtain ⟨steps, hSteps⟩ := composeStageStepBudget recordSize tableCount cSteps aSteps
  let workBudget := cTime.comp recordSize + aTime.comp (Polynomial.X + tableCount)
  refine ⟨cp, ci, am, af, cSize, aSize, steps, workBudget, ?_⟩
  intro terminate call S n hFrame input out log hInput hTables
  obtain ⟨hArity, hNodup, hVariables⟩ := hFrame
  let replies := fun i : Nat => ((ConsistencyStageSpec.queryReplies log)[i]?).getD false
  have hReply :
      ConsistencyStageSpec.referenceRun data S replies = (out, log) :=
    ConsistencyStage.referenceRun_of_frameOracle data S call
  have hCRun := cRun S hArity replies
  simp only [hReply] at hCRun
  obtain ⟨_, _, hConsSteps, cWork, hConsRun, hConsTime⟩ := hCRun
  have hBudget (count : Nat) (hCount : count ≤ aSteps.eval (n + tableCount.eval n)) :
      log.length + 1 + count ≤ steps.eval n :=
    hSteps n input.length n (tableCount.eval n) log.length count hInput
      (Nat.le_refl _) (Nat.le_refl _) hConsSteps hCount
  let consistencyWork := ConsistencyStageSpec.routineCharge input (cp.start input)
    (ci.start.work input) + cWork
  have hWork (cost : Nat) (hCost : cost ≤ aTime.eval (n + tableCount.eval n)) :
      consistencyWork + cost ≤ workBudget.eval n := by
    simp only [workBudget, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
    exact Nat.add_le_add (hConsTime.trans (polynomial_eval_mono _ hInput)) hCost
  refine ⟨cWork, hConsRun, by simpa only [Nat.add_zero] using hBudget 0 (Nat.zero_le _),
    by simpa only [Nat.add_zero] using hWork 0 (Nat.zero_le _), ?_⟩
  change (match ConsistencyStageSpec.referenceOutcome data S call with
    | .affine current =>
      ∃ count work, AffineStageSpec.AuditedRuns af (aSize.eval (n + tableCount.eval n))
          (am.entry (FrameEncodingSpec.frameWord number current))
          (affineStage terminate data current call)
          ((AffineStageSpec.affineAudit terminate data current call).flatMap
            (AffineStageSpec.auditWords number)) count work ∧
        log.length + 1 + count ≤ steps.eval n ∧
        consistencyWork + (OracleDriverSpec.callCost (FrameEncodingSpec.frameWord number current)
          (am.entry (FrameEncodingSpec.frameWord number current))
          (am.entryCode.work (FrameEncodingSpec.frameWord number current)) + work) ≤ workBudget.eval n
    | _ => True)
  split
  · rename_i current h
    obtain ⟨hCurrent, hSubdirect⟩ := consistencyAffineSubdirect data S current call h
    subst current
    obtain ⟨_, _, hRuns, hAgree⟩ := aRun S n (tableCount.eval n) hArity hNodup hSubdirect
      hVariables hTables
    have hChecked := hRuns (fun _ => call)
    simp only [(hAgree terminate call).1] at hChecked
    obtain ⟨_, _, _, _, _, count, work, hRun, hCount, hCost⟩ := hChecked
    exact ⟨count, work, hRun, hBudget count hCount, hWork _ hCost⟩
  · trivial

end InstalledPassBudget

end TopicsUA.CSP.Runtime.InvocationBounds
