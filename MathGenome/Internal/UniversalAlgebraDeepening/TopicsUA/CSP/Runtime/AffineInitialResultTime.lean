import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineInitialResultTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineQuotientScans
namespace TopicsUA.CSP.Runtime.AffineInitialResultTime

open TimeModelSpec (Word unary pairWords unpairWords separatePair optionalPair polyTime)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)
open AffineQuotientScansSpec (readQuotientWord ReadQuotientWordExact QuotientHeaderReplyTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode secondTime runOptional mapOptionalTime)

open private productWire optionWire bindTime keepTime pairSwap
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

private def headerPayloadWire (p : SpaceHeader × Word) : Word :=
  separatePair (writeSpaceHeader p.1, p.2)

private def successfulPayload : Word → Option Word
  | true :: payload => some payload
  | _ => none

private def parseQuotientHeader (m : Nat) (input : Word) : Option (SpaceHeader × Word) := do
  let (q, true :: payload) ← unpairWords input | none
  let record ← readQuotientWord m q
  pure (record.space, payload)

private def withQuotientHeader (m : Nat) (f : SpaceHeader × Word → Word) (input : Word) : Word :=
  ((parseQuotientHeader m input).map f).getD []

private theorem successfulPayload_time : polyTime id (optionWire id) successfulPayload := by
  let lookup : Word → Option Word
    | [true] => some []
    | _ => none
  have h := FrameEncoding.BoundedPrefix.time 1 0 lookup (by
    intro w result hw h
    unfold lookup at h
    split at h
    · cases Option.some.inj h
      simp
    · contradiction)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  rintro (_ | ⟨b, rest⟩)
  · rfl
  · cases b <;> rfl

private theorem parseQuotientHeader_time (hHeader : QuotientHeaderReplyTime) (m : Nat) :
    polyTime id (optionWire headerPayloadWire) (parseQuotientHeader m) := by
  let header (q : Word) : Option SpaceHeader := (readQuotientWord m q).map
    AffineQuotientScansSpec.QuotientRecord.space
  have hhead : polyTime id (optionWire writeSpaceHeader) header := by
    refine reencode (id : Word → Word) (fun _ => rfl) ?_ (hHeader m)
    intro q
    cases h : readQuotientWord m q <;>
      simp [header, h, optionWire, AffineQuotientScansSpec.quotientHeaderReply,
        FrameWordScansSpec.reply]
  have hfst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    FrameEncoding.ScopeMask.pairFirst id id
  let untag (p : Word × Word) := (successfulPayload p.2).map (p.1, ·)
  have huntag : polyTime separatePair (optionWire separatePair) untag :=
    keepTime hfst (polyTime_comp secondTime successfulPayload_time)
  let check (p : Word × Word) := (header p.1).map (·, p.2)
  have hcheck : polyTime separatePair (optionWire headerPayloadWire) check := by
    have hkeep := keepTime secondTime (polyTime_comp hfst hhead)
    have hswap := mapOptionalTime (pairSwap id writeSpaceHeader)
    refine reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
      (polyTime_comp hkeep hswap)
    intro p
    cases h : header p.1 <;> simp [check, h, optionWire, productWire, headerPayloadWire]
  have hunpair : polyTime id (optionWire separatePair) unpairWords := by
    refine reencode (id : Word → Word) (fun _ => rfl) ?_ TopicsUA.CSP.unpairWords_polyTime
    intro input
    change optionWire separatePair (unpairWords input) = optionalPair (unpairWords input)
    cases unpairWords input <;> rfl
  have h := bindTime (bindTime hunpair huntag) hcheck
  refine reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  rcases hu : unpairWords input with _ | ⟨q, _ | ⟨tag, rest⟩⟩
  · simp [parseQuotientHeader, hu, untag, successfulPayload]
  · simp [parseQuotientHeader, hu, untag, successfulPayload]
  · cases tag <;> cases hq : readQuotientWord m q <;>
      simp [parseQuotientHeader, hu, untag, successfulPayload, check, header, hq]

private theorem withQuotientHeader_time (hHeader : QuotientHeaderReplyTime) (m : Nat)
    {f : SpaceHeader × Word → Word} (hf : polyTime headerPayloadWire id f) :
    polyTime id id (withQuotientHeader m f) :=
  polyTime_comp (parseQuotientHeader_time hHeader m) (runOptional hf)

private theorem parseQuotientHeader_ordered (hExact : ReadQuotientWordExact)
    {m input header payload} (h : parseQuotientHeader m input = some (header, payload)) :
    (header.map Prod.fst).Pairwise (· < ·) := by
  rcases hu : unpairWords input with _ | ⟨q, _ | ⟨tag, rest⟩⟩
  · simp [parseQuotientHeader, hu] at h
  · simp [parseQuotientHeader, hu] at h
  cases tag with
  | false => simp [parseQuotientHeader, hu] at h
  | true =>
    cases hq : readQuotientWord m q with
    | none => simp [parseQuotientHeader, hu, hq] at h
    | some record =>
      simp [parseQuotientHeader, hu, hq] at h
      rw [← h.1]
      exact ((hExact m q record).mp hq).1.1.1

open FrameEncoding
open private AffineHeaderScans.completePairTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def eliminatePayload (p : SpaceHeader × Word) : Word :=
  FrameWordScansSpec.reply do
    let (_, []) ← AffineArrayScansSpec.readEquationList p.1 p.2 | none
    pure (unary 4 ++ writeSpaceHeader p.1 ++ p.2)

private theorem eliminatePayload_time :
    polyTime (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      id eliminatePayload := by
  let gate (p : SpaceHeader × Word) : Word :=
    match AffineArrayScansSpec.readEquationList p.1 p.2 with
    | some (_, []) => [true]
    | _ => []
  let equationReply (p : Option (List Word × Word)) : Word :=
    optionalPair (p.map fun (rows, tail) => (AffineArrayScansSpec.encodeEquationList rows, tail))
  have hcomplete : polyTime equationReply id
      (fun p => match p with | some (_, []) => [true] | _ => []) := by
    refine RetainedPair.reencode
      (fun p : Option (List Word × Word) =>
        p.map fun (rows, tail) => (AffineArrayScansSpec.encodeEquationList rows, tail))
      (fun _ => rfl) ?_ AffineHeaderScans.completePairTag_time
    rintro (_ | ⟨rows, tail⟩)
    · rfl
    cases tail <;> rfl
  have hgate : polyTime
      (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2)) id gate :=
    polyTime_comp AffineArrayScans.readEquationList_time hcomplete
  have hcat : polyTime
      (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      id (fun p => writeSpaceHeader p.1 ++ p.2) :=
    RetainedPair.reencode (fun p : SpaceHeader × Word => (writeSpaceHeader p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) RetainedPair.concatTime
  have hbody : polyTime
      (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      id (fun p => true :: (unary 4 ++ writeSpaceHeader p.1 ++ p.2)) := by
    have h := polyTime_comp hcat (FrameEncoding.TableReplyParts.prependTime (true :: unary 4))
    exact h
  have h := polyTime_comp (RetainedPair.fanout hbody hgate) RetainedPair.selectPayloadTime
  refine RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro p
  cases hp : AffineArrayScansSpec.readEquationList p.1 p.2 with
  | none =>
    simp [eliminatePayload, gate, hp, FrameWordScansSpec.reply, RetainedPair.selectPayload]
  | some data =>
    obtain ⟨rows, tail⟩ := data
    cases tail <;> simp [eliminatePayload, gate, hp, FrameWordScansSpec.reply,
      RetainedPair.selectPayload]

theorem eliminateInitialTime_conditional
    (hHeader : AffineQuotientScansSpec.QuotientHeaderReplyTime)
    (_hParts : AffineQuotientScansSpec.ReadQuotientPartsTime)
    (_hExact : AffineQuotientScansSpec.ReadQuotientWordExact)
    (_hSound : AffineQuotientScansSpec.ReadQuotientWordSound)
    (_hQuotient : AffineQuotientScansSpec.ReadQuotientWordTime) :
    AffineInitialResultTimeSpec.EliminateInitialTime := by
  intro m
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (withQuotientHeader_time hHeader m eliminatePayload_time)
  intro input
  change AffineInitialResultTimeSpec.eliminateInitial m input =
    withQuotientHeader m eliminatePayload input
  rcases hp : unpairWords input with _ | ⟨q, _ | ⟨flag, rows⟩⟩
  · simp [AffineInitialResultTimeSpec.eliminateInitial, withQuotientHeader, parseQuotientHeader,
      hp, FrameWordScansSpec.reply]
  · simp [AffineInitialResultTimeSpec.eliminateInitial, withQuotientHeader, parseQuotientHeader,
      hp, FrameWordScansSpec.reply]
  · cases flag with
    | false =>
      simp [AffineInitialResultTimeSpec.eliminateInitial, withQuotientHeader, parseQuotientHeader,
        hp, FrameWordScansSpec.reply]
    | true =>
      cases hq : readQuotientWord m q with
      | none =>
        simp [AffineInitialResultTimeSpec.eliminateInitial, withQuotientHeader, parseQuotientHeader,
          hp, hq, FrameWordScansSpec.reply]
      | some record =>
        simp [AffineInitialResultTimeSpec.eliminateInitial, withQuotientHeader, parseQuotientHeader,
          hp, hq, eliminatePayload, FrameWordScansSpec.reply]
        rfl

section

open TimeModelSpec (splitPrefix)
open AffineArrayScansSpec (DenseProfile denseInput writeDenseProfile
  eliminationChartHeader readDenseBlocksWord alignDenseProfile)
open FrameEncoding.RetainedPair (fanout selectPayload selectPayloadTime concatTime)
open FrameEncoding.ScopeMask (pairFirst pairSecond)

private theorem eliminationChartHeader_keys {ambient params : SpaceHeader} {payload dense : Word}
    (h : eliminationChartHeader ambient payload = some (params, dense)) :
    params.map Prod.fst = ambient.map Prod.fst := by
  induction ambient generalizing params payload dense with
  | nil =>
    simp only [eliminationChartHeader, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.1]
  | cons a ambient ih =>
    obtain ⟨p, n⟩ := a
    simp only [eliminationChartHeader, Option.bind_eq_bind] at h
    cases hs : splitPrefix n payload with
    | none => simp [hs] at h
    | some cut =>
      obtain ⟨bits, rest⟩ := cut
      simp only [hs, Option.bind_some] at h
      cases ht : eliminationChartHeader ambient rest with
      | none => simp [ht] at h
      | some trimmed =>
        obtain ⟨dims, tail⟩ := trimmed
        simp only [ht, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.map_cons, List.map_cons, ih ht]

private theorem alignDenseProfile_eq_zip {ambient params : SpaceHeader}
    (hn : (ambient.map Prod.fst).Nodup)
    (hk : params.map Prod.fst = ambient.map Prod.fst) :
    alignDenseProfile params ambient =
      List.zipWith (fun a b => (a.1, a.2, b.2)) ambient params := by
  induction ambient generalizing params with
  | nil => rfl
  | cons a ambient ih =>
    rcases params with _ | ⟨b, params⟩
    · simp at hk
    obtain ⟨p, n⟩ := a
    obtain ⟨q, m⟩ := b
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨hp, hk⟩ := hk
    subst q
    rw [List.map_cons, List.nodup_cons] at hn
    unfold alignDenseProfile at ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, List.find?_cons, beq_self_eq_true,
      Option.map_some, Option.getD_some]
    congr 1
    rw [← ih hn.2 hk]
    unfold alignDenseProfile
    apply List.map_congr_left
    rintro ⟨key, height⟩ ha
    have hm : key ∈ ambient.map Prod.fst := List.mem_map_of_mem ha
    have hne : (p == key) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hp
      exact hn.1 (by simpa [hp] using hm)
    simp [hne]

private theorem zipDenseProfile_headers {ambient params : SpaceHeader}
    (hk : params.map Prod.fst = ambient.map Prod.fst) :
    let profile := List.zipWith (fun (a b : Nat × Nat) => (a.1, a.2, b.2)) ambient params
    (profile.map fun (p, h, _) => (p, h)) = ambient ∧
      (profile.map fun (p, _, w) => (p, w)) = params := by
  induction ambient generalizing params with
  | nil =>
    cases params with
    | nil => simp
    | cons b params => simp at hk
  | cons a ambient ih =>
    rcases params with _ | ⟨b, params⟩
    · simp at hk
    obtain ⟨p, n⟩ := a
    obtain ⟨q, m⟩ := b
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨hp, hk⟩ := hk
    subst q
    simpa using ih hk

namespace DenseZip

open Function (update)
open Polynomial (C X)
open private Action Action.perform Action.push Action.pop
  Code Code.action Code.seq Code.loop Code.Runs Code.Runs.action Code.Runs.seq Code.Runs.stop
  Code.Runs.again Code.polyTime Store only moveStack moveStack_run readUnaryInto readUnaryInto_some
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private FreeMaskScan.untag FreeMaskScan.untag_run
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private inductive Port
  | input | ambient | reverse | scratch | output | error
  deriving DecidableEq, Fintype

private def stock (input ambient reverse scratch output : Word) : Store Port
  | .input => input
  | .ambient => ambient
  | .reverse => reverse
  | .scratch => scratch
  | .output => output
  | .error => []

@[local simp] private theorem stockInput (i a r s o w : Word) :
    update (stock i a r s o) Port.input w = stock w a r s o := by
  funext k
  cases k <;> rfl

@[local simp] private theorem stockAmbient (i a r s o w : Word) :
    update (stock i a r s o) Port.ambient w = stock i w r s o := by
  funext k
  cases k <;> rfl

@[local simp] private theorem stockReverse (i a r s o w : Word) :
    update (stock i a r s o) Port.reverse w = stock i a w s o := by
  funext k
  cases k <;> rfl

@[local simp] private theorem stockScratch (i a r s o w : Word) :
    update (stock i a r s o) Port.scratch w = stock i a r w o := by
  funext k
  cases k <;> rfl

@[local simp] private theorem stockOutput (i a r s o w : Word) :
    update (stock i a r s o) Port.output w = stock i a r s w := by
  funext k
  cases k <;> rfl

private def pushField (k : Port) : Code Port :=
  Code.seq (readUnaryInto k .reverse .error) (Code.action (Action.push .reverse false))

private theorem pushField_run (k : Port) (hk : k ≠ .reverse) (s : Store Port)
    (n : Nat) (tail : Word) :
    Code.Runs (pushField k) (update s k (unary n ++ tail))
      (update (update s k tail) .reverse ((unary n).reverse ++ s .reverse))
      (2 * n + 4) := by
  have hr := readUnaryInto_some k Port.reverse Port.error hk s n tail
  have hp := Code.Runs.action (Action.push Port.reverse false)
    (update (update s k tail) Port.reverse (List.replicate n true ++ s Port.reverse))
  simp only [Action.perform, Function.update_self, Function.update_idem] at hp
  rw [show false :: (List.replicate n true ++ s Port.reverse) =
      (unary n).reverse ++ s Port.reverse by simp [unary, List.reverse_replicate]] at hp
  simpa [pushField, Nat.add_assoc] using Code.Runs.seq hr hp

private def skipTrues (k : Port) : Code Port :=
  Code.loop k (· == some true) (Code.action (Action.pop k))

private theorem skipTrues_run (k : Port) (s : Store Port) (n : Nat) (tail : Word) :
    Code.Runs (skipTrues k) (update s k (unary n ++ tail))
      (update s k (false :: tail)) (2 * n + 1) := by
  induction n with
  | zero =>
    simpa [skipTrues, unary] using (Code.Runs.stop (k := k)
      (f := (· == some true)) (body := Code.action (Action.pop k))
      (s := update s k (false :: tail)) (by simp))
  | succ n ih =>
    have hp := Code.Runs.action (Action.pop k) (update s k (true :: (unary n ++ tail)))
    simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
    have hr := Code.Runs.again (k := k) (f := (· == some true)) (by simp) hp ih
    simpa [skipTrues, unary, List.replicate_succ, Nat.mul_succ, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hr

private def skipField (k : Port) : Code Port :=
  Code.seq (skipTrues k) (Code.action (Action.pop k))

private theorem skipField_run (k : Port) (s : Store Port) (n : Nat) (tail : Word) :
    Code.Runs (skipField k) (update s k (unary n ++ tail)) (update s k tail) (2 * n + 2) := by
  have hp := Code.Runs.action (Action.pop k) (update s k (false :: tail))
  simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
  simpa [skipField, Nat.add_assoc] using Code.Runs.seq (skipTrues_run k s n tail) hp

private def heightHeader (profile : DenseProfile) : AffineArrayScansSpec.SpaceHeader :=
  profile.map fun (p, h, _) => (p, h)

private def widthHeader (profile : DenseProfile) : AffineArrayScansSpec.SpaceHeader :=
  profile.map fun (p, _, w) => (p, w)

private def heightFields (profile : DenseProfile) : Word :=
  profile.flatMap fun (p, h, _) => unary p ++ unary h

private def widthFields (profile : DenseProfile) : Word :=
  profile.flatMap fun (p, _, w) => unary p ++ unary w

private def denseFields (profile : DenseProfile) : Word :=
  profile.flatMap fun (p, h, w) => unary p ++ unary h ++ unary w

private def encodeInput (profile : DenseProfile) : Word :=
  separatePair (AffineArrayScansSpec.writeSpaceHeader (heightHeader profile), AffineArrayScansSpec.writeSpaceHeader (widthHeader profile))

private theorem heightHeader_write (profile : DenseProfile) :
    AffineArrayScansSpec.writeSpaceHeader (heightHeader profile) = unary profile.length ++ heightFields profile := by
  simp [AffineArrayScansSpec.writeSpaceHeader, heightHeader, heightFields, ScopedFieldWordsSpec.encodeList, List.flatMap_map]

private theorem widthHeader_write (profile : DenseProfile) :
    AffineArrayScansSpec.writeSpaceHeader (widthHeader profile) = unary profile.length ++ widthFields profile := by
  simp [AffineArrayScansSpec.writeSpaceHeader, widthHeader, widthFields, ScopedFieldWordsSpec.encodeList, List.flatMap_map]

private def zipRow : Code Port :=
  Code.seq (pushField .ambient) (Code.seq (pushField .ambient)
    (Code.seq (skipField .input) (pushField .input)))

private theorem zipRow_run (p h w : Nat) (as ps rev : Word) :
    Code.Runs zipRow (stock (unary p ++ unary w ++ ps) (unary p ++ unary h ++ as) rev [] [])
      (stock ps as ((unary p ++ unary h ++ unary w).reverse ++ rev) [] [])
      ((2 * p + 4) + ((2 * h + 4) + ((2 * p + 2) + (2 * w + 4)))) := by
  have h₁ := pushField_run Port.ambient (by decide) (stock (unary p ++ unary w ++ ps) [] rev [] [])
    p (unary h ++ as)
  have h₂ := pushField_run Port.ambient (by decide)
    (stock (unary p ++ unary w ++ ps) [] ((unary p).reverse ++ rev) [] []) h as
  have h₃ := skipField_run Port.input (stock [] as ((unary h).reverse ++ (unary p).reverse ++ rev)
    [] []) p (unary w ++ ps)
  have h₄ := pushField_run Port.input (by decide)
    (stock [] as ((unary h).reverse ++ (unary p).reverse ++ rev) [] []) w ps
  simp only [stockAmbient, stockInput, stockReverse, stock, List.append_assoc] at h₁ h₂ h₃ h₄
  simpa only [zipRow, List.reverse_append, List.append_assoc] using
    Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))

private def zipRows : Code Port :=
  Code.loop .ambient Option.isSome zipRow

private theorem zipRows_run (profile : DenseProfile) (reverse : Word) :
    ∃ t, t ≤ 5 * ((heightFields profile).length + (widthFields profile).length) + 1 ∧
      Code.Runs zipRows (stock (widthFields profile) (heightFields profile) reverse [] [])
        (stock [] [] ((denseFields profile).reverse ++ reverse) [] []) t := by
  induction profile generalizing reverse with
  | nil =>
    refine ⟨1, by simp [heightFields, widthFields], ?_⟩
    simpa [zipRows, heightFields, widthFields, denseFields] using (Code.Runs.stop (k := Port.ambient)
      (f := Option.isSome) (body := zipRow) (s := stock [] [] reverse [] []) rfl)
  | cons item profile ih =>
    obtain ⟨p, h, w⟩ := item
    obtain ⟨t, ht, htail⟩ :=
      ih ((unary p ++ unary h ++ unary w).reverse ++ reverse)
    have hrow := zipRow_run p h w (heightFields profile) (widthFields profile) reverse
    have htest : ((stock (unary p ++ unary w ++ widthFields profile)
        (unary p ++ unary h ++ heightFields profile) reverse [] []) Port.ambient).head?.isSome = true := by
      cases p <;> simp [stock, unary, List.replicate_succ]
    have hr := Code.Runs.again (k := Port.ambient) (f := Option.isSome) htest hrow htail
    refine ⟨1 + ((2 * p + 4) + ((2 * h + 4) + ((2 * p + 2) + (2 * w + 4)))) + t, ?_, ?_⟩
    · simp only [heightFields, widthFields, List.flatMap_cons, List.length_append, unary,
        List.length_replicate, List.length_singleton] at ht ⊢
      omega
    · simpa only [zipRows, heightFields, widthFields, denseFields, List.flatMap_cons,
        List.reverse_append, List.append_assoc] using hr

private def decode : Code Port := Code.seq (FreeMaskScan.untag .input .scratch)
  (Code.seq (Code.action (Action.pop .input)) (moveStack .scratch .ambient))

private theorem decode_run (a p : Word) :
    Code.Runs decode (only .input (separatePair (a, p))) (stock p a [] [] [])
      ((3 * a.length + 1) + (1 + (2 * a.length + 1))) := by
  have hi : only Port.input (separatePair (a, p)) = stock (separatePair (a, p)) [] [] [] [] := by
    funext k
    cases k <;> rfl
  rw [hi]
  have hu := FreeMaskScan.untag_run Port.input Port.scratch (by decide) (stock [] [] [] [] []) a p
  have hp := Code.Runs.action (Action.pop Port.input) (stock (false :: p) [] [] a.reverse [])
  have hm := moveStack_run Port.scratch Port.ambient (by decide) (stock p [] [] a.reverse [])
  simp only [Action.perform, stockInput, stockScratch, stockAmbient, stock, List.append_nil,
    List.reverse_reverse, List.length_reverse] at hu hp hm
  exact Code.Runs.seq hu (Code.Runs.seq hp hm)

private def code : Code Port :=
  Code.seq decode (Code.seq (pushField .ambient) (Code.seq (skipField .input)
    (Code.seq zipRows (moveStack .reverse .output))))

private theorem denseLength_le (profile : DenseProfile) :
    (denseFields profile).length ≤ (heightFields profile).length + (widthFields profile).length := by
  induction profile with
  | nil => simp [denseFields, heightFields, widthFields]
  | cons a profile ih =>
    obtain ⟨p, h, w⟩ := a
    simp only [denseFields, heightFields, widthFields, List.flatMap_cons, List.length_append, unary,
      List.length_replicate, List.length_singleton] at ih ⊢
    omega

/-- Read the two headers in parallel and retain the common key, height and width
for each block, including blocks with a zero width. -/
private theorem zipTime : polyTime encodeInput writeDenseProfile (id : DenseProfile → DenseProfile) := by
  apply Code.polyTime code Port.input Port.output encodeInput writeDenseProfile id (C 12 * X + C 15)
  intro profile
  let n := profile.length
  let a := heightFields profile
  let p := widthFields profile
  let d := denseFields profile
  have h₁ := decode_run (unary n ++ a) (unary n ++ p)
  have h₂ := pushField_run Port.ambient (by decide) (stock (unary n ++ p) [] [] [] []) n a
  have h₃ := skipField_run Port.input (stock [] a (unary n).reverse [] []) n p
  obtain ⟨t, ht, h₄⟩ := zipRows_run profile (unary n).reverse
  have h₅ := moveStack_run Port.reverse Port.output (by decide)
    (stock [] [] (d.reverse ++ (unary n).reverse) [] [])
  simp only [stockAmbient, stockInput, stockReverse, stockOutput, stock, List.append_nil,
    List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse] at h₂ h₃ h₅
  have ho : stock [] [] [] [] (unary n ++ d) = only Port.output (writeDenseProfile (id profile)) := by
    funext k
    cases k <;> rfl
  rw [ho] at h₅
  rw [show encodeInput profile = separatePair (unary n ++ a, unary n ++ p) by
    simp [encodeInput, heightHeader_write, widthHeader_write, n, a, p]]
  refine ⟨_, ?_, Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ (Code.Runs.seq h₄ h₅)))⟩
  change t ≤ 5 * (a.length + p.length) + 1 at ht
  have hd : d.length ≤ a.length + p.length := denseLength_le profile
  rw [TopicsUA.CSP.separatePair_length]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    List.length_append, unary, List.length_replicate, List.length_singleton]
  omega

end DenseZip

namespace InitialChart

open private completePairTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def maskedWire (p : DenseProfile × Word) : Word :=
  separatePair (writeSpaceHeader (DenseZip.heightHeader p.1),
    separatePair (writeSpaceHeader (DenseZip.widthHeader p.1), p.2))

private def maskProfile (ambient params : SpaceHeader) : DenseProfile :=
  ambient.zipWith (fun a b => (a.1, a.2, b.2)) params

private def maskChart (p : SpaceHeader × Word) : Option (DenseProfile × Word) :=
  (eliminationChartHeader p.1 p.2).map fun (params, dense) => (maskProfile p.1 params, dense)

private theorem maskChart_time :
    polyTime headerPayloadWire (optionWire maskedWire) maskChart := by
  have hm : polyTime headerPayloadWire (optionWire headerPayloadWire)
      (fun p : SpaceHeader × Word => eliminationChartHeader p.1 p.2) := by
    have h := AffineArrayScans.FreeMaskScan.eliminationChartHeader_time
    apply reencode id (fun _ => rfl) ?_ h
    intro p
    change optionWire headerPayloadWire (eliminationChartHeader p.1 p.2) =
      AffineArrayScans.FreeMaskScan.outputWord (eliminationChartHeader p.1 p.2)
    cases eliminationChartHeader p.1 p.2 with
    | none => rfl
    | some fields => cases fields; rfl
  have ha : polyTime headerPayloadWire writeSpaceHeader (Prod.fst : SpaceHeader × Word → SpaceHeader) :=
    pairFirst writeSpaceHeader id
  have h := keepTime ha hm
  apply reencode id (fun _ => rfl) ?_ h
  rintro ⟨ambient, payload⟩
  cases he : eliminationChartHeader ambient payload with
  | none => simp [maskChart, he, optionWire]
  | some fields =>
    obtain ⟨params, dense⟩ := fields
    obtain ⟨ha, hp⟩ := zipDenseProfile_headers (eliminationChartHeader_keys he)
    have ha' : DenseZip.heightHeader (maskProfile ambient params) = ambient := ha
    have hp' : DenseZip.widthHeader (maskProfile ambient params) = params := hp
    simp [maskChart, he, optionWire, productWire, maskedWire, headerPayloadWire, ha', hp']

private def completeDense (p : DenseProfile × Word) : Option Word :=
  match readDenseBlocksWord p with
  | some (_, []) => some p.2
  | _ => none

private theorem completeDense_time : polyTime denseInput (optionWire id) completeDense := by
  have hkeep₀ : polyTime denseInput id (Prod.snd : DenseProfile × Word → Word) :=
    pairSecond writeDenseProfile id
  have hkeep := polyTime_comp hkeep₀ (prependTime [true])
  have hcheck := polyTime_comp AffineArrayScans.readDenseBlocksWord_time completePairTag_time
  have h := polyTime_comp (fanout hkeep hcheck) selectPayloadTime
  apply reencode id (fun _ => rfl) ?_ h
  intro p
  cases hread : readDenseBlocksWord p with
  | none => simp [completeDense, hread, optionWire, selectPayload]
  | some parts =>
    obtain ⟨rows, tail⟩ := parts
    cases tail <;> simp [completeDense, hread, optionWire, selectPayload]

private theorem checkedDense_time :
    polyTime maskedWire (optionWire id) completeDense := by
  let paramPayload := productWire writeSpaceHeader (id : Word → Word)
  have ha : polyTime maskedWire writeSpaceHeader
      (fun p : DenseProfile × Word => DenseZip.heightHeader p.1) :=
    reencode (fun p => (DenseZip.heightHeader p.1, (DenseZip.widthHeader p.1, p.2)))
      (fun _ => rfl) (fun _ => rfl) (pairFirst writeSpaceHeader paramPayload)
  have hp : polyTime maskedWire paramPayload
      (fun p : DenseProfile × Word => (DenseZip.widthHeader p.1, p.2)) :=
    reencode (fun p => (DenseZip.heightHeader p.1, (DenseZip.widthHeader p.1, p.2)))
      (fun _ => rfl) (fun _ => rfl) (pairSecond writeSpaceHeader paramPayload)
  have hb := polyTime_comp hp (pairFirst writeSpaceHeader (id : Word → Word))
  have hd := polyTime_comp hp (pairSecond writeSpaceHeader (id : Word → Word))
  have hpair : polyTime maskedWire DenseZip.encodeInput (fun p : DenseProfile × Word => p.1) := by
    apply reencode id (fun _ => rfl) ?_ (fanout ha hb)
    intro p
    rfl
  have hall := fanout (polyTime_comp hpair DenseZip.zipTime) hd
  have hformat : polyTime maskedWire denseInput (id : DenseProfile × Word → DenseProfile × Word) := by
    apply reencode id (fun _ => rfl) ?_ hall
    intro p
    rfl
  exact reencode id (fun _ => rfl) (fun _ => rfl) (polyTime_comp hformat completeDense_time)

private def packChart (params : SpaceHeader) (dense : Word) : Word :=
  true :: true :: pairWords (writeSpaceHeader params) dense

private def formatChart (p : DenseProfile × Word) : Word :=
  ((completeDense p).map (packChart (DenseZip.widthHeader p.1))).getD []

private theorem formatChart_time :
    polyTime maskedWire id formatChart := by
  let paramPayload := productWire writeSpaceHeader (id : Word → Word)
  have hright : polyTime maskedWire paramPayload
      (fun p : DenseProfile × Word => (DenseZip.widthHeader p.1, p.2)) :=
    reencode (fun p => (DenseZip.heightHeader p.1, (DenseZip.widthHeader p.1, p.2)))
      (fun _ => rfl) (fun _ => rfl) (pairSecond writeSpaceHeader paramPayload)
  have hp := polyTime_comp hright (pairFirst writeSpaceHeader (id : Word → Word))
  have hOpt : polyTime maskedWire (optionWire headerPayloadWire)
      (fun p : DenseProfile × Word => (completeDense p).map (fun w => (DenseZip.widthHeader p.1, w))) := by
    exact keepTime hp checkedDense_time
  have hpack : polyTime headerPayloadWire id (fun p : SpaceHeader × Word => packChart p.1 p.2) :=
    reencode (fun p => (writeSpaceHeader p.1, p.2)) (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp TopicsUA.CSP.pairWords_polyTime (prependTime [true, true]))
  have h := polyTime_comp hOpt (runOptional hpack)
  apply reencode id (fun _ => rfl) ?_ h
  intro p
  cases he : completeDense p <;> simp [formatChart, he]

private def chartWorker (p : SpaceHeader × Word) : Word :=
  ((maskChart p).map formatChart).getD []

private theorem chartWorker_time : polyTime headerPayloadWire id chartWorker :=
  polyTime_comp maskChart_time (runOptional formatChart_time)

private def chartPayload (p : SpaceHeader × Word) : Option (SpaceHeader × Word) :=
  (successfulPayload p.2).map fun payload => (p.1, payload)

private theorem chartPayload_time : polyTime headerPayloadWire (optionWire headerPayloadWire)
    chartPayload :=
  keepTime (pairFirst writeSpaceHeader (id : Word → Word))
    (polyTime_comp (pairSecond writeSpaceHeader (id : Word → Word)) successfulPayload_time)

private def inconsistency : Word → Word
  | [false] => [true, false]
  | _ => []

private theorem inconsistency_time : polyTime id id inconsistency := by
  apply FrameEncoding.ControlSummary.boundedLookup 1 inconsistency []
  · rintro (_ | ⟨b, _ | ⟨c, rest⟩⟩) h
    · simp at h
    · simp at h
    · cases b <;> rfl
  · simp

private def initialChartWorker (p : SpaceHeader × Word) : Word :=
  inconsistency p.2 ++ ((chartPayload p).map chartWorker).getD []

private theorem initialChartWorker_time :
    polyTime headerPayloadWire id initialChartWorker := by
  have hi := polyTime_comp (pairSecond writeSpaceHeader (id : Word → Word)) inconsistency_time
  have hc := polyTime_comp chartPayload_time (runOptional chartWorker_time)
  exact polyTime_comp (fanout hi hc) concatTime

private theorem chartWorker_exact
    (ambient : SpaceHeader) (payload : Word) (hSorted : (ambient.map Prod.fst).Pairwise (· < ·)) :
    chartWorker (ambient, payload) =
      FrameWordScansSpec.reply
        ((AffineInitialResultTimeSpec.readEliminationChart ambient payload).map
          fun (params, dense) => true :: pairWords (writeSpaceHeader params) dense) := by
  unfold chartWorker maskChart AffineInitialResultTimeSpec.readEliminationChart
  cases he : eliminationChartHeader ambient payload with
  | none => rfl
  | some fields =>
    obtain ⟨params, dense⟩ := fields
    have hk := eliminationChartHeader_keys he
    obtain ⟨_, hparams⟩ := zipDenseProfile_headers hk
    have hp : DenseZip.widthHeader (maskProfile ambient params) = params := hparams
    have ha : maskProfile ambient params = alignDenseProfile params ambient :=
      (alignDenseProfile_eq_zip hSorted.nodup hk).symm
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.getD_some, formatChart]
    change ((completeDense (maskProfile ambient params, dense)).map
      (packChart (DenseZip.widthHeader (maskProfile ambient params)))).getD [] = _
    rw [hp, ha]
    unfold completeDense
    unfold AffineArrayScansSpec.readDenseBlocks AffineArrayScansSpec.readDenseBlocksWord
    cases AffineArrayScansSpec.readDenseBlocksAligned (alignDenseProfile params ambient) dense with
    | none => rfl
    | some parts =>
      obtain ⟨rows, tail⟩ := parts
      cases tail <;> rfl

private theorem initialChartWorker_exact
    (ambient : SpaceHeader) (outcome : Word)
    (hSorted : (ambient.map Prod.fst).Pairwise (· < ·)) :
    initialChartWorker (ambient, outcome) =
      FrameWordScansSpec.reply
        (match outcome with
         | [false] => some [false]
         | true :: payload => (AffineInitialResultTimeSpec.readEliminationChart ambient payload).map
              fun (params, dense) => true :: pairWords (writeSpaceHeader params) dense
         | _ => none) := by
  cases outcome with
  | nil => rfl
  | cons b outcome =>
    cases b
    · cases outcome <;> rfl
    · simp only [initialChartWorker, inconsistency, chartPayload, successfulPayload, Option.map_some, Option.getD_some, List.nil_append]
      exact chartWorker_exact ambient outcome hSorted

end InitialChart

theorem materializeInitialChartTime_conditional
    (hHeader : AffineQuotientScansSpec.QuotientHeaderReplyTime)
    (_hParts : AffineQuotientScansSpec.ReadQuotientPartsTime)
    (hExact : AffineQuotientScansSpec.ReadQuotientWordExact)
    (_hSound : AffineQuotientScansSpec.ReadQuotientWordSound)
    (_hWord : AffineQuotientScansSpec.ReadQuotientWordTime) :
    AffineInitialResultTimeSpec.MaterializeInitialChartTime := by
  intro m
  have h := withQuotientHeader_time hHeader m InitialChart.initialChartWorker_time
  apply reencode id (fun _ => rfl) ?_ h
  intro input
  rcases hu : unpairWords input with _ | ⟨q, _ | ⟨tag, outcome⟩⟩
  · simp [AffineInitialResultTimeSpec.materializeInitialChart, withQuotientHeader,
      parseQuotientHeader, hu, FrameWordScansSpec.reply]
  · simp [AffineInitialResultTimeSpec.materializeInitialChart, withQuotientHeader,
      parseQuotientHeader, hu, FrameWordScansSpec.reply]
  cases tag with
  | false =>
    simp [AffineInitialResultTimeSpec.materializeInitialChart, withQuotientHeader,
      parseQuotientHeader, hu, FrameWordScansSpec.reply]
  | true =>
    cases hq : readQuotientWord m q with
    | none =>
      simp [AffineInitialResultTimeSpec.materializeInitialChart, withQuotientHeader,
        parseQuotientHeader, hu, hq, FrameWordScansSpec.reply]
    | some record =>
      have hp : parseQuotientHeader m input = some (record.space, outcome) := by
        simp [parseQuotientHeader, hu, hq]
      have hw := InitialChart.initialChartWorker_exact record.space outcome
        (parseQuotientHeader_ordered hExact hp)
      simp only [id_eq, withQuotientHeader, hp, Option.map_some, Option.getD_some]
      rw [hw]
      rcases outcome with _ | ⟨b, outcome⟩
      · simp [AffineInitialResultTimeSpec.materializeInitialChart, hu, hq]
      cases b
      · cases outcome <;> simp [AffineInitialResultTimeSpec.materializeInitialChart, hu, hq]
      · unfold AffineInitialResultTimeSpec.materializeInitialChart
        simp only [hu, hq, Option.bind_eq_bind, Option.bind_some]
        cases AffineInitialResultTimeSpec.readEliminationChart record.space outcome with
        | none => rfl
        | some p => cases p; rfl

end

end TopicsUA.CSP.Runtime.AffineInitialResultTime

theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineInitialResultTime».«eliminateInitialTime» : _root_.«TopicsUA».«CSP».«Runtime».«AffineInitialResultTimeSpec».«EliminateInitialTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineInitialResultTime».«eliminateInitialTime_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineInitialResultTime».«materializeInitialChartTime» : _root_.«TopicsUA».«CSP».«Runtime».«AffineInitialResultTimeSpec».«MaterializeInitialChartTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineInitialResultTime».«materializeInitialChartTime_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
