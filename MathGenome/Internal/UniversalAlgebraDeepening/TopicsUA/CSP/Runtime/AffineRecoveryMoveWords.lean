import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryMoveWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
import Mathlib.Data.List.Indexes
import Batteries.Tactic.OpenPrivate

/-! Checked word routines for single-coordinate affine recovery moves. -/

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

open Affine
open TimeModelSpec (Word unary readUnary polyTime separatePair optionalPair)
local notation "pairWords" => TimeModelSpec.pairWords
local notation "unpairWords" => TimeModelSpec.unpairWords
open FrameWordScans (polyTime_comp)
open FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private FrameWordScansSpec.readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

abbrev readRecord := AffineRecoveryMoveWordsSpec.readRecord

abbrev indexRecord := AffineRecoveryMoveWordsSpec.indexRecord

theorem readAgreement : AffineRecoveryMoveWordsSpec.ReadAgreement := by
  intro p i old a point
  simp only [AffineRecoveryMoveWordsSpec.readRecord, AffineRecoveryMoveWordsSpec.encodeRecord,
    List.append_assoc, readUnary_exact.mpr rfl, Option.bind_eq_bind, Option.bind_some, pure]

theorem indexWords : AffineRecoveryMoveWordsSpec.IndexWords := by
  refine ⟨FrameWordScans.accessTime, ?_⟩
  intro P t i
  let rs := AffineRecoveryMoveWordsSpec.records t
  have h : FrameWordScansSpec.readCounted (FrameWordScansSpec.writeCounted rs) = some (rs, []) := by
    simpa only [List.append_nil] using FrameWordScans.codec.1 rs []
  change FrameWordScansSpec.access (unary i ++ FrameWordScansSpec.writeCounted rs) =
    FrameWordScansSpec.reply rs[i]?
  simp only [FrameWordScansSpec.access, readUnary_exact.mpr rfl,
    FrameWordScansSpec.readWhole, h, Option.bind_eq_bind, Option.bind_some, pure]

theorem indexedView : AffineRecoveryMoveWordsSpec.IndexedView := by
  intro P t i
  rw [indexWords.2]
  simp only [AffineRecoveryMoveWordsSpec.records, List.getElem?_map]
  cases h : (AffineRecoveryMoveWordsSpec.alternatives t)[i]? with
  | none => rfl
  | some entry =>
    simp only [Option.map_some, FrameWordScansSpec.reply, AffineRecoveryMoveWordsSpec.encodeMove]
    exact readAgreement _ _ _ _ _

private theorem constantTime (bits : Word) : polyTime (id : Word → Word) id (fun _ => bits) := by
  apply ControlSummary.boundedLookup 0 _ bits (fun _ _ => rfl)
  intro _
  cases bits <;> simp

private theorem prependTime (bits : Word) : polyTime id id (fun w : Word => bits ++ w) := by
  have hid : polyTime (id : Word → Word) id id :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  simpa only [Function.comp_def, id_eq] using
    (polyTime_comp (RetainedPair.fanout (constantTime bits) hid) RetainedPair.concatTime)

/-- A fixed list of checked transformations can produce successive opaque
record streams from the same input. Each call and copying pass is charged. -/
theorem concatAlternativesTime {α : Type} (f : α → Word → Word)
    (hf : ∀ a, polyTime id id (f a)) (alternatives : List α) :
    polyTime id id (fun w => alternatives.flatMap fun a => f a w) := by
  induction alternatives with
  | nil => exact constantTime []
  | cons a as ih =>
    simpa only [List.flatMap_cons, Function.comp_def, id_eq] using
      (polyTime_comp (RetainedPair.fanout (hf a) ih) RetainedPair.concatTime)

/-- Turn a checked computation from a separated pair into a total computation
from a length-delimited pair, returning the empty word for a failed split. -/
theorem fromPairTime {f : Word × Word → Word} (hf : polyTime separatePair id f) :
    polyTime id id (fun w => ((unpairWords w).map f).getD []) := by
  have h : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map f).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional hf)
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime h

/-- Supply the unary operation tag after unpacking the two input fields. -/
def unpackTagged (tag : Nat) (w : Word) : Word :=
  ((unpairWords w).map (fun p => unary tag ++ p.1 ++ p.2)).getD []

theorem unpackTaggedTime (tag : Nat) : polyTime id id (unpackTagged tag) := by
  apply fromPairTime
  simpa only [Function.comp_def, List.append_assoc] using
    (polyTime_comp RetainedPair.concatTime (prependTime (unary tag)))

theorem unpackTagged_pair (tag : Nat) (left right : Word) :
    unpackTagged tag (pairWords left right) = unary tag ++ left ++ right := by
  rw [unpackTagged, FrameWordScans.codec.2.2 _ _ _ |>.mpr rfl]
  rfl

/-- Split a leading unary field without searching the remainder of the word. -/
def splitUnaryWord (w : Word) : Option (Word × Word) :=
  (readUnary w).map fun (n, tail) => (unary n, tail)

private def packedUnaryWord (w : Word) : Word :=
  (true :: FrameEncoding.DomainHeader.unaryPrefix w) ++ w

private theorem packedUnaryWord_split (w : Word) :
    unpairWords (packedUnaryWord w) = splitUnaryWord w := by
  cases h : readUnary w with
  | none =>
    have hu : FrameEncoding.DomainHeader.unaryPrefix w = [] := by
      simp [FrameEncoding.DomainHeader.unaryPrefix, h]
    simp [packedUnaryWord, hu, TimeModelSpec.unpairWords, readUnary, h, splitUnaryWord]
  | some entry =>
    obtain ⟨n, tail⟩ := entry
    have hu : FrameEncoding.DomainHeader.unaryPrefix w = unary n := by
      simp [FrameEncoding.DomainHeader.unaryPrefix, h]
    have hw := readUnary_exact.mp h
    have hpair : packedUnaryWord w = pairWords (unary n) tail := by
      rw [packedUnaryWord, hu, hw]
      simp [unary, TimeModelSpec.pairWords, List.replicate_succ, List.append_assoc]
    rw [hpair, (FrameWordScans.codec.2.2 _ _ _).mpr rfl, splitUnaryWord, h]
    rfl

theorem splitUnaryWordTime : polyTime id optionalPair splitUnaryWord := by
  have hp : polyTime id id packedUnaryWord := by
    have ht := polyTime_comp
      (RetainedPair.fanout
        (polyTime_comp FrameEncoding.DomainHeader.unaryPrefixTime (prependTime [true]))
        (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime))
      RetainedPair.concatTime
    change polyTime id id (fun w => true :: (FrameEncoding.DomainHeader.unaryPrefix w ++ w))
    simpa only [Function.comp_def, id_eq, List.cons_append, List.nil_append] using ht
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
    (fun w => congrArg optionalPair (packedUnaryWord_split w).symm)
    (polyTime_comp hp TopicsUA.CSP.unpairWords_polyTime)

/-- The complete counting pass removes the success tag after validating the
length-delimited record stream. -/
def countStream (w : Word) : Word := FrameEncoding.QueryDispatch.strip (FrameWordScansSpec.emit w)

theorem countStreamTime : polyTime id id countStream :=
  polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) FrameEncoding.QueryDispatch.stripTime

private theorem streamLength (records : List Word) :
    records.length ≤ (FrameWordScans.recordStream records).length := by
  induction records with
  | nil => simp [FrameWordScans.recordStream]
  | cons w rs ih =>
    simp only [FrameWordScans.recordStream, List.flatMap_cons, List.length_cons, List.length_append]
    change rs.length ≤ (rs.flatMap fun w => pairWords w []).length at ih
    have h : 1 ≤ (pairWords w []).length := by simp [TimeModelSpec.pairWords]; omega
    omega

private theorem readStream_records (records : List Word) (n : Nat) (hn : records.length ≤ n) :
    FrameWordScansSpec.readStream n (FrameWordScans.recordStream records) = some records := by
  induction records generalizing n with
  | nil =>
    cases n <;> rfl
  | cons w rs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hr : FrameWordScans.recordStream (w :: rs) =
          pairWords w (FrameWordScans.recordStream rs) := by
        simp [FrameWordScans.recordStream, TimeModelSpec.pairWords, List.append_assoc]
      have hu : unpairWords (FrameWordScans.recordStream (w :: rs)) =
          some (w, FrameWordScans.recordStream rs) :=
        (FrameWordScans.codec.2.2 _ _ _).mpr hr
      have hn' : rs.length ≤ n := Nat.le_of_succ_le_succ hn
      cases hw : FrameWordScans.recordStream (w :: rs) with
      | nil => simp [hw, TimeModelSpec.unpairWords, readUnary] at hu
      | cons b bs =>
        have hr' := ih n hn'
        simp only [FrameWordScansSpec.readStream, Option.bind_eq_bind, hw] at hu ⊢
        simp [hu, hr']

theorem countStream_records (records : List Word) :
    countStream (FrameWordScans.recordStream records) = FrameWordScansSpec.writeCounted records := by
  simp only [countStream, FrameWordScansSpec.emit, readStream_records _ _ (streamLength records),
    Option.map_some, FrameWordScansSpec.reply]
  rfl

end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords
namespace ScalarReplacement

open TimeModelSpec (Word unary readUnary polyTime)
open FrameWordScansSpec
open Turing
open Function (update)
open Polynomial (C X)
set_option backward.isDefEq.respectTransparency false
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private unary_prefix_runs readUnary_none_word from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

/-- Replace the ordinal unary scalar in a vector. The successful output uses a
presence bit, so failure is distinct from any legitimate suffix. -/
def replaceAt : Nat → Nat → Word → Option Word
  | 0, a, w => (readUnary w).map fun (_, tail) => unary a ++ tail
  | i + 1, a, w => do
    let (b, tail) ← readUnary w
    let rest ← replaceAt i a tail
    pure (unary b ++ rest)

def replaceWord (w : Word) : Word :=
  match (do
    let (i, rest) ← readUnary w
    let (a, vector) ← readUnary rest
    replaceAt i a vector) with
  | some out => true :: out
  | none => []

theorem replaceAt_encode (before suffix : List Nat) (old value : Nat) :
    replaceAt before.length value ((before ++ old :: suffix).flatMap unary) =
      some ((before ++ value :: suffix).flatMap unary) := by
  induction before with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.flatMap_cons, replaceAt,
      readUnary_exact.mpr rfl, Option.map_some]
  | cons n ns ih =>
    simp only [List.cons_append, List.length_cons, List.flatMap_cons, replaceAt,
      readUnary_exact.mpr rfl, Option.bind_eq_bind, Option.bind_some]
    rw [ih]
    rfl

theorem replaceWord_encode (before suffix : List Nat) (old value : Nat) :
    replaceWord (unary before.length ++ unary value ++
      (before ++ old :: suffix).flatMap unary) =
      true :: (before ++ value :: suffix).flatMap unary := by
  simp only [List.append_assoc, replaceWord, readUnary_exact.mpr rfl,
    Option.bind_eq_bind, Option.bind_some, replaceAt_encode]

private theorem replaceAt_length_le {i a : Nat} {w out : Word}
    (h : replaceAt i a w = some out) :
    out.length ≤ a + w.length := by
  induction i generalizing w out with
  | zero =>
    cases hs : readUnary w with
    | none => simp [replaceAt, hs] at h
    | some pair =>
      obtain ⟨b, tail⟩ := pair
      have hw := congrArg List.length (readUnary_exact.mp hs)
      simp only [List.length_append, unary, List.length_replicate,
        List.length_singleton] at hw
      simp only [replaceAt, hs, Option.map_some, Option.some.injEq] at h
      rw [← h]
      simp only [List.length_append, unary, List.length_replicate, List.length_singleton]
      omega
  | succ i ih =>
    cases hs : readUnary w with
    | none => simp [replaceAt, hs] at h
    | some pair =>
      obtain ⟨b, tail⟩ := pair
      cases hr : replaceAt i a tail with
      | none => simp [replaceAt, hs, hr] at h
      | some changed =>
        have hw := congrArg List.length (readUnary_exact.mp hs)
        have hh := ih hr
        simp only [List.length_append, unary, List.length_replicate,
          List.length_singleton] at hw
        simp only [replaceAt, hs, hr, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        rw [← h]
        simp only [List.length_append, unary, List.length_replicate, List.length_singleton]
        omega

/-- Replacing part of the vector never exceeds the original input's width,
even if the suffix has a malformed unary token. -/
theorem replaceWord_length_le (w : Word) : (replaceWord w).length ≤ w.length := by
  cases hi : readUnary w with
  | none => simp [replaceWord, hi]
  | some irest =>
    obtain ⟨i, rest⟩ := irest
    cases ha : readUnary rest with
    | none => simp [replaceWord, hi, ha]
    | some avector =>
      obtain ⟨a, vector⟩ := avector
      cases ho : replaceAt i a vector with
      | none => simp [replaceWord, hi, ha, ho]
      | some out =>
        have hsize := replaceAt_length_le ho
        have hw := congrArg List.length (readUnary_exact.mp hi)
        have hv := congrArg List.length (readUnary_exact.mp ha)
        simp only [List.length_append, unary, List.length_replicate,
          List.length_singleton] at hw hv
        simp only [replaceWord, hi, ha, ho, Option.bind_eq_bind, Option.bind_some,
          List.length_cons]
        omega

private inductive Register
  | input | index | value | acc | output
  deriving DecidableEq, Fintype

private inductive Label
  | readIndex | incIndex | readValue | incValue | index
  | copy | pushOne | pushZero | skip | emitValue | emitZero
  | collectTail | reverse | tag | failIndex | failValue | failAcc | halt
  deriving Fintype

private def code : Label → Instruction Register Label
  | .readIndex => .pop .input (unaryNext .incIndex .readValue .failIndex)
  | .incIndex => .push .index true .readIndex
  | .readValue => .pop .input (unaryNext .incValue .index .failIndex)
  | .incValue => .push .value true .readValue
  | .index => .pop .index (fun bit => if bit.isSome then .copy else .skip)
  | .copy => .pop .input (unaryNext .pushOne .pushZero .failIndex)
  | .pushOne => .push .acc true .copy
  | .pushZero => .push .acc false .index
  | .skip => .pop .input (unaryNext .skip .emitValue .failIndex)
  | .emitValue => .transfer .value .acc (by decide) .emitZero
  | .emitZero => .push .acc false .collectTail
  | .collectTail => .transfer .input .acc (by decide) .reverse
  | .reverse => .transfer .acc .output (by decide) .tag
  | .tag => .push .output true .halt
  | .failIndex => .discard .index .failValue
  | .failValue => .discard .value .failAcc
  | .failAcc => .discard .acc .halt
  | .halt => .stop

private def stackWords (input index value acc output : Word) : Register → Word
  | .input => input
  | .index => index
  | .value => value
  | .acc => acc
  | .output => output

@[local simp] private theorem updateInput (input index value acc output w : Word) :
    update (stackWords input index value acc output) .input w = stackWords w index value acc output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem updateIndex (input index value acc output w : Word) :
    update (stackWords input index value acc output) .index w = stackWords input w value acc output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem updateValue (input index value acc output w : Word) :
    update (stackWords input index value acc output) .value w = stackWords input index w acc output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem updateAcc (input index value acc output w : Word) :
    update (stackWords input index value acc output) .acc w = stackWords input index value w output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem updateOutput (input index value acc output w : Word) :
    update (stackWords input index value acc output) .output w = stackWords input index value acc w := by
  funext k
  cases k <;> rfl

private abbrev cfg (l : Label) (r : Option Bool) (input index value acc out : Word) :
    Config Register Label :=
  ⟨some l, r, stackWords input index value acc out⟩

private abbrev finished (out : Word) : Config Register Label :=
  ⟨none, none, stackWords [] [] [] [] out⟩

private def output (acc : Word) : Option Word → Word
  | none => []
  | some w => true :: (acc.reverse ++ w)

private theorem reject (index value acc : Word) :
    Runs code (cfg .failIndex none [] index value acc []) (finished [])
      (index.length + value.length + acc.length + 4) := by
  have h₁ := discard_runs code .failIndex .failValue .index rfl
    (stackWords [] index value acc []) none
  have h₂ := discard_runs code .failValue .failAcc .value rfl
    (stackWords [] [] value acc []) none
  have h₃ := discard_runs code .failAcc .halt .acc rfl
    (stackWords [] [] [] acc []) none
  have hh : ExactRuns code (cfg .halt none [] [] [] [] []) (finished []) 1 := ExactRuns.one rfl
  simp only [updateIndex, updateValue, updateAcc, stackWords] at h₁ h₂ h₃
  exact (((h₁.append h₂).append h₃).append hh).bounded (by omega)

private theorem accept (a : Nat) (tail acc : Word) :
    Runs code (cfg .emitValue (some false) tail [] (List.replicate a true) acc [])
      (finished (output acc (some (unary a ++ tail))))
      (3 * (a + tail.length + acc.length) + 7) := by
  have h₁ := transfer_runs code .emitValue .emitZero .value .acc (by decide) rfl
    (stackWords tail [] (List.replicate a true) acc []) (some false)
  simp only [stackWords, updateValue, updateAcc, List.reverse_replicate, List.length_replicate] at h₁
  let mid := false :: (List.replicate a true ++ acc)
  have h₂ : ExactRuns code
      (cfg .emitZero none tail [] [] (List.replicate a true ++ acc) [])
      (cfg .collectTail none tail [] [] mid []) 1 :=
    ExactRuns.one (by simp [compile, code, stackWords, mid])
  have h₃ := transfer_runs code .collectTail .reverse .input .acc (by decide) rfl
    (stackWords tail [] [] mid []) none
  have h₄ := transfer_runs code .reverse .tag .acc .output (by decide) rfl
    (stackWords [] [] [] (tail.reverse ++ mid) []) none
  simp only [stackWords, updateInput, updateAcc, updateOutput, List.reverse_append,
    List.reverse_reverse, List.append_nil] at h₃ h₄
  have h₅ : ExactRuns code (cfg .tag none [] [] [] [] (mid.reverse ++ tail))
      (cfg .halt none [] [] [] [] (true :: (mid.reverse ++ tail))) 1 :=
    ExactRuns.one (by simp [compile, code, stackWords])
  have h₆ : ExactRuns code (cfg .halt none [] [] [] [] (true :: (mid.reverse ++ tail)))
      (finished (true :: (mid.reverse ++ tail))) 1 := ExactRuns.one rfl
  have he : mid.reverse ++ tail = acc.reverse ++ (unary a ++ tail) := by
    simp [mid, List.reverse_cons, List.reverse_append, unary, List.append_assoc]
  have hlen : mid.length = a + acc.length + 1 := by simp [mid]
  rw [output, ← he]
  refine (((((h₁.append h₂).append h₃).append h₄).append h₅).append h₆).bounded ?_
  simp only [List.length_append, List.length_reverse, hlen]
  omega

private theorem scan (i a : Nat) (w acc : Word) (r : Option Bool) :
    Runs code (cfg .index r w (List.replicate i true) (List.replicate a true) acc [])
      (finished (output acc (replaceAt i a w)))
      (6 * w.length + 3 * (i + a + acc.length) + 10) := by
  induction i generalizing w acc r with
  | zero =>
    have hi : Runs code (cfg .index r w [] (List.replicate a true) acc [])
        (cfg .skip none w [] (List.replicate a true) acc []) 1 :=
      Runs.one (by simp [compile, code, stackWords])
    have hs := skipUnary_runs code .input .skip .emitValue .failIndex rfl
      (stackWords w [] (List.replicate a true) acc []) none w
    cases h : readUnary w with
    | none =>
      simp only [h, updateInput] at hs
      simp only [replaceAt, h, Option.map_none, List.replicate_zero, output]
      exact ((hi.append (hs.bounded le_rfl)).append (reject [] (List.replicate a true) acc)).mono
        (by simp only [List.length_nil, List.length_replicate]; omega)
    | some nt =>
      obtain ⟨n, tail⟩ := nt
      simp only [h, updateInput] at hs
      have hlen := congrArg List.length (readUnary_exact.mp h)
      simp only [List.length_append, unary, List.length_replicate, List.length_singleton] at hlen
      simp only [List.replicate_zero, replaceAt, h, Option.map_some]
      exact ((hi.append (hs.bounded le_rfl)).append (accept a tail acc)).mono (by omega)
  | succ i ih =>
    have hi : Runs code (cfg .index r w (List.replicate (i+1) true) (List.replicate a true) acc [])
        (cfg .copy (some true) w (List.replicate i true) (List.replicate a true) acc []) 1 :=
      Runs.one (by simp [compile, code, stackWords, List.replicate_succ])
    let idx := List.replicate i true
    let val := List.replicate a true
    cases h : readUnary w with
    | none =>
      have he := readUnary_none_word w h
      have hc := unary_prefix_runs code .input .acc (by decide) .copy .pushOne .pushZero .failIndex
        rfl rfl (stackWords w idx val acc []) (some true) w.length []
      simp only [updateInput, updateAcc, stackWords, List.append_nil, ← he, ite_self] at hc
      let ext := w ++ acc
      have hf : Runs code (cfg .copy (some true) [] idx val ext [])
          (cfg .failIndex none [] idx val ext []) 1 :=
        Runs.one (by simp [compile, code, stackWords, unaryNext])
      have hrun := (((hi.append hc).append hf).append (reject idx val ext))
      simp only [replaceAt, h, Option.bind_eq_bind, Option.bind_none, output]
      refine hrun.mono ?_
      simp only [idx, val, ext, List.length_append, List.length_replicate]
      omega
    | some nt =>
      obtain ⟨n, tail⟩ := nt
      have he : List.replicate n true ++ false :: tail = w := by
        rw [readUnary_exact.mp h]
        simp [unary]
      have hc := unary_prefix_runs code .input .acc (by decide) .copy .pushOne .pushZero .failIndex
        rfl rfl (stackWords w idx val acc []) (some true) n (false :: tail)
      simp only [updateInput, updateAcc, stackWords, he, ite_self] at hc
      let ext := false :: (List.replicate n true ++ acc)
      have hf : Runs code (cfg .copy (some true) (false :: tail) idx val (List.replicate n true ++ acc) [])
          (cfg .pushZero (some false) tail idx val (List.replicate n true ++ acc) []) 1 :=
        Runs.one (by simp [compile, code, stackWords, unaryNext])
      have hq : Runs code (cfg .pushZero (some false) tail idx val (List.replicate n true ++ acc) [])
          (cfg .index (some false) tail idx val ext []) 1 :=
        Runs.one (by simp [compile, code, stackWords, ext])
      have hext : ext.reverse = acc.reverse ++ unary n := by
        simp [ext, unary, List.reverse_cons, List.reverse_append, List.append_assoc]
      have hresult : output ext (replaceAt i a tail) = output acc (replaceAt (i+1) a w) := by
        cases hp : replaceAt i a tail <;>
          simp [output, replaceAt, h, hp, hext, List.append_assoc]
      have hlen := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_replicate] at hlen
      rw [← hresult]
      refine ((((hi.append hc).append hf).append hq).append (ih tail ext (some false))).mono ?_
      simp only [ext, List.length_cons, List.length_append, List.length_replicate]
      omega

private theorem allRuns (w : Word) :
    Runs code (cfg .readIndex none w [] [] [] []) (finished (replaceWord w))
      (12 * w.length + 16) := by
  have hi := FrameWordScansSpec.readUnary_runs code .input .index (by decide)
    .readIndex .incIndex .readValue .failIndex rfl rfl (stackWords w [] [] [] []) none w
  cases h : readUnary w with
  | none =>
    simp only [h, stackWords, List.append_nil, updateInput, updateIndex] at hi
    simp only [replaceWord, h, Option.bind_eq_bind, Option.bind_none]
    exact (hi.append (reject (List.replicate w.length true) [] [])).mono
      (by simp only [List.length_nil, List.length_replicate]; omega)
  | some qr =>
    obtain ⟨i, rest⟩ := qr
    simp only [h, stackWords, List.append_nil, updateInput, updateIndex] at hi
    have hv := FrameWordScansSpec.readUnary_runs code .input .value (by decide)
      .readValue .incValue .index .failIndex rfl rfl
      (stackWords rest (List.replicate i true) [] [] []) (some false) rest
    have hiLen := congrArg List.length (readUnary_exact.mp h)
    simp only [unary, List.length_replicate, List.length_append, List.length_singleton] at hiLen
    cases hs : readUnary rest with
    | none =>
      simp only [hs, stackWords, List.append_nil, updateInput, updateValue] at hv
      simp only [replaceWord, h, hs, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      exact ((hi.append hv).append
        (reject (List.replicate i true) (List.replicate rest.length true) [])).mono
        (by simp only [List.length_nil, List.length_replicate]; omega)
    | some av =>
      obtain ⟨a, vector⟩ := av
      simp only [hs, stackWords, List.append_nil, updateInput, updateValue] at hv
      have he : replaceWord w = output [] (replaceAt i a vector) := by
        simp only [replaceWord, h, hs, Option.bind_eq_bind, Option.bind_some]
        cases replaceAt i a vector <;> rfl
      have hLen := congrArg List.length (readUnary_exact.mp hs)
      simp only [unary, List.length_replicate, List.length_append, List.length_singleton] at hLen
      rw [he]
      exact ((hi.append hv).append (scan i a vector [] (some false))).mono
        (by simp only [List.length_nil]; omega)

/-- Total finite-alphabet routine for the scalar change. Every transition of
the input scan, ordinal search and output reversal is included in its bound. -/
theorem replaceWord_time : polyTime id id replaceWord := by
  let tm := machine code .input .output .readIndex
  apply words_polyTime_of_runs code .input .output .readIndex (C 12 * X + C 16)
  intro w
  have hi : initList tm w = cfg .readIndex none w [] [] [] [] := by
    unfold initList
    congr 1
    funext k
    change Register at k
    cases k <;> rfl
  have ho (out : Word) : haltList tm out = finished out := by
    unfold haltList
    congr 1
    funext k
    change Register at k
    cases k <;> rfl
  rw [hi, ho]
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    using allRuns w


section Coordinate

open Affine MembershipQuerySpec
open FieldArithmeticSpec (encodeVector)
open private coordinates_complete coordinates_nodup from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

private theorem point_as_unary {P : PrimeSpace} (x : P.Point) :
    encodeVector x = ((coordinates P).map (fun c => (x c.1 c.2).val)).flatMap unary := by
  rw [encodeVector, coordinates, List.flatMap_map, List.flatMap_assoc]
  congr 1
  funext p
  simp [List.flatMap_map]

private theorem replace_other {P : PrimeSpace} (t : P.Point) (c d : P.Coordinate)
    (a : P.Scalar c.1) (different : d ≠ c) :
    replace t c a d.1 d.2 = t d.1 d.2 := by
  obtain ⟨p, i⟩ := c
  obtain ⟨q, j⟩ := d
  by_cases hp : q = p
  · subst q
    have hi : j ≠ i := fun h => different (by cases h; rfl)
    simp [replace, Function.update_of_ne hi]
  · simp [replace, Function.update_of_ne hp]

/-- The ordinal replacement routine emits the published point encoding of the
exact one-coordinate move, including all prime blocks outside that coordinate. -/
theorem replaceWord_move {P : PrimeSpace} (t : P.Point) (c : P.Coordinate)
    (a : P.Scalar c.1) :
    replaceWord (unary ((coordinates P).idxOf c) ++ unary a.val ++ encodeVector t) =
      true :: encodeVector (replace t c a) := by
  obtain ⟨l, r, h⟩ := List.append_of_mem (coordinates_complete P c)
  have hn := coordinates_nodup P
  rw [h] at hn
  have hl : c ∉ l := by
    intro hc
    exact (List.nodup_append.mp hn).2.2 c hc c List.mem_cons_self rfl
  have hr : c ∉ r := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have hlMap : l.map (fun d : P.Coordinate => (replace t c a d.1 d.2).val) =
      l.map (fun d => (t d.1 d.2).val) :=
    List.map_congr_left fun d hd => by
      rw [replace_other t c d a (fun e => hl (e ▸ hd))]
  have hrMap : r.map (fun d : P.Coordinate => (replace t c a d.1 d.2).val) =
      r.map (fun d => (t d.1 d.2).val) :=
    List.map_congr_left fun d hd => by
      rw [replace_other t c d a (fun e => hr (e ▸ hd))]
  have here : replace t c a c.1 c.2 = a := by
    obtain ⟨p, i⟩ := c
    simp [replace]
  simp only [point_as_unary, h, List.idxOf_append_of_notMem hl, List.idxOf_cons_self,
    Nat.add_zero, List.map_append, List.map_cons, hlMap, hrMap, here]
  simpa only [List.length_map] using replaceWord_encode
    (l.map (fun d => (t d.1 d.2).val)) (r.map (fun d => (t d.1 d.2).val))
    (t c.1 c.2).val a.val

end Coordinate

end ScalarReplacement
end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

open TimeModelSpec (Word unary readUnary optionalPair separatePair pairWords polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open RetainedPair
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace Candidate

private def tagged {α : Type} (encode : α → Word) : Option α → Word
  | none => []
  | some x => true :: encode x

private def joinWord {α : Type} (encode : α → Word) (p : Word × α) : Word :=
  separatePair (p.1, encode p.2)

private abbrev Fields : Nat → Type
  | 0 => Word
  | n + 1 => Word × Fields n

private def fieldsWord : (n : Nat) → Fields n → Word
  | 0 => id
  | n + 1 => joinWord (fieldsWord n)

private def splitUnaryWord (w : Word) : Option (Word × Word) :=
  (readUnary w).map fun (n, tail) => (unary n, tail)

private def parseFields : (n : Nat) → Word → Option (Fields n)
  | 0, w => some w
  | n + 1, w => (splitUnaryWord w).bind fun (front, tail) =>
      (parseFields n tail).map fun fields => (front, fields)

private theorem extendParseTime {α : Type} {encode : α → Word} {read : Word → Option α}
    (hr : polyTime id (tagged encode) read) :
    polyTime separatePair (tagged (joinWord encode))
      (fun p : Word × Word => (read p.2).map fun value => (p.1, value)) := by
  have h₁ := RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl) hr
  have h₂ : polyTime separatePair
      (fun p : Word × Option α => separatePair (p.1, tagged encode p.2))
      (fun p : Word × Word => (p.1, read p.2)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h₁
  have hp := RetainedPair.promoteEncodedTime encode
  have h₃ : polyTime (fun p : Word × Option α => separatePair (p.1, tagged encode p.2))
      (tagged (joinWord encode)) (fun p => p.2.map fun value => (p.1, value)) := by
    apply RetainedPair.reencode (id : Word × Option α → Word × Option α) ?_ ?_ hp
    · rintro ⟨_, x⟩
      cases x <;> rfl
    · rintro ⟨_, x⟩
      cases x <;> rfl
  exact polyTime_comp h₂ h₃

private theorem parseFieldsTime
    (hs : polyTime id optionalPair splitUnaryWord) (n : Nat) :
    polyTime id (tagged (fieldsWord n)) (parseFields n) := by
  induction n with
  | zero =>
    have h := FrameEncoding.BoundedPrefix.time 0 0 (fun _ => some ([] : Word))
      (fun w ans hlen h => by cases h; simp)
    exact RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
      (fun _ => rfl) (fun _ => rfl) h
  | succ n ih =>
    have hinner := RetainedPair.runOptional (extendParseTime ih)
    have hstage : polyTime optionalPair (tagged (fieldsWord (n+1)))
        (fun p : Option (Word × Word) => p.bind fun (front, tail) =>
          (parseFields n tail).map fun fields => (front, fields)) := by
      apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
        (fun p => by cases p <;> rfl) ?_ hinner
      intro p
      cases p with
      | none => rfl
      | some p => obtain ⟨_, _⟩ := p; rfl
    exact polyTime_comp hs hstage

private theorem firstTime (encode : α → Word) :
    polyTime (joinWord encode) id (Prod.fst : Word × α → Word) :=
  RetainedPair.reencode (fun p : Word × α => (p.1, encode p.2))
    (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp RetainedPair.swapTime RetainedPair.secondTime)

private theorem restTime (encode : α → Word) :
    polyTime (joinWord encode) encode (Prod.snd : Word × α → α) :=
  RetainedPair.reencode (fun p : Word × α => (p.1, encode p.2))
    (fun _ => rfl) (fun _ => rfl) RetainedPair.secondTime

private theorem concatOn {α : Type} {encode : α → Word} {f g : α → Word}
    (hf : polyTime encode id f) (hg : polyTime encode id g) :
    polyTime encode id (fun q => f q ++ g q) := by
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hf hg
  exact polyTime_comp h RetainedPair.concatTime

private theorem constantOn (encode : α → Word) (w : Word) :
    polyTime encode id (fun _ => w) := by
  have h : polyTime (id : Word → Word) id (fun _ => w) := by
    apply ControlSummary.boundedLookup 0 _ w (fun _ _ => rfl)
    intro input
    cases w <;> simp
  exact RetainedPair.reencode encode (fun _ => rfl) (fun _ => rfl) h

private def primeFlag (a : Nat) (w : Word) : Word := [decide ((unary a).length < w.length)]
private def oldFlag (a : Nat) (w : Word) : Word := [decide (w ≠ unary a)]
private def bothFlags (w : Word) : Word := if w = [true, true] then [true] else []

private theorem primeFlag_time (a : Nat) : polyTime id id (primeFlag a) := by
  apply ControlSummary.boundedLookup (unary a).length _ [true]
  · intro w h
    simpa [primeFlag] using h
  · intro w
    simp [primeFlag]

private theorem oldFlag_time (a : Nat) : polyTime id id (oldFlag a) := by
  apply ControlSummary.boundedLookup (unary a).length _ [true]
  · intro w h
    have hn : w ≠ unary a := fun e => (Nat.ne_of_gt h) (congrArg List.length e)
    simp [oldFlag, hn]
  · intro w
    simp [oldFlag]

private theorem bothFlags_time : polyTime id id bothFlags := by
  apply ControlSummary.boundedLookup 2 _ []
  · intro w hw
    have hn : w ≠ [true, true] := by
      intro h
      subst w
      simp at hw
    simp [bothFlags, hn]
  · simp

private def stripSuccess (w : Word) : Word := (RetainedPair.nextArgument true w).getD []

private theorem stripSuccess_time : polyTime id id stripSuccess := by
  have hid : polyTime id id (id : Word → Word) :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hmap := RetainedPair.mapRight true hid
  have hm : polyTime separatePair separatePair (fun p : Word × Word => (p.1, stripSuccess p.2)) := by
    simpa only [stripSuccess, Option.map_id, id_eq] using hmap
  exact polyTime_comp (polyTime_comp RetainedPair.duplicateTime hm) RetainedPair.secondTime

private theorem selectOn {α : Type} {encode : α → Word} {f g : α → Word}
    (hf : polyTime encode id f) (hg : polyTime encode id g) :
    polyTime encode id (fun q => RetainedPair.selectPayload (f q, g q)) := by
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hf hg
  exact polyTime_comp h RetainedPair.selectPayloadTime

private def arguments (a : Nat) (q : Fields 4) : Word :=
  q.2.2.2.1 ++ unary a ++ q.2.2.2.2

private def metadata (a : Nat) (q : Fields 4) : Word :=
  q.1 ++ q.2.1 ++ q.2.2.1 ++ unary a

private def emit (a : Nat) (q : Fields 4) : Word :=
  let test := bothFlags (primeFlag a q.1 ++ oldFlag a q.2.2.1)
  let replacement := ScalarReplacement.replaceWord (arguments a q)
  let record := pairWords (metadata a q ++ stripSuccess replacement) []
  RetainedPair.selectPayload (RetainedPair.selectPayload (record, replacement), test)

private theorem emit_time (a : Nat) : polyTime (fieldsWord 4) id (emit a) := by
  have r₁ := restTime (fieldsWord 3)
  have r₂ := polyTime_comp r₁ (restTime (fieldsWord 2))
  have r₃ := polyTime_comp r₂ (restTime (fieldsWord 1))
  have r₄ := polyTime_comp r₃ (restTime (fieldsWord 0))
  have p₁ := firstTime (fieldsWord 3)
  have p₂ := polyTime_comp r₁ (firstTime (fieldsWord 2))
  have p₃ := polyTime_comp r₂ (firstTime (fieldsWord 1))
  have p₄ := polyTime_comp r₃ (firstTime (fieldsWord 0))
  have ha := constantOn (fieldsWord 4) (unary a)
  have hp : polyTime (fieldsWord 4) id (arguments a) := concatOn (concatOn p₄ ha) r₄
  have hm : polyTime (fieldsWord 4) id (metadata a) := concatOn (concatOn (concatOn p₁ p₂) p₃) ha
  have hf := polyTime_comp (concatOn (polyTime_comp p₁ (primeFlag_time a))
    (polyTime_comp p₃ (oldFlag_time a))) bothFlags_time
  have hr := polyTime_comp hp ScalarReplacement.replaceWord_time
  have hraw := polyTime_comp (concatOn hm (polyTime_comp hr stripSuccess_time))
    RetainedPair.frameReportTime
  exact selectOn (selectOn hraw hr) hf

/-- Parse four complete unary tokens, test this scalar candidate, and emit one framed move. -/
def candidateWord (a : Nat) (w : Word) : Word := ((parseFields 4 w).map (emit a)).getD []

theorem candidateWord_time
    (hs : polyTime id optionalPair
      (fun w => (readUnary w).map fun (n, tail) => (unary n, tail)))
    (a : Nat) : polyTime id id (candidateWord a) := by
  have ht : polyTime (tagged (fieldsWord 4)) id
      (fun p : Option (Fields 4) => (p.map (emit a)).getD []) := by
    apply RetainedPair.reencode (id : Option (Fields 4) → Option (Fields 4)) ?_ (fun _ => rfl)
      (RetainedPair.runOptional (emit_time a))
    intro p
    cases p <;> rfl
  exact polyTime_comp (parseFieldsTime hs 4) ht

private def rawFields : (n : Nat) → Fields n → Word
  | 0 => id
  | n + 1 => fun q => q.1 ++ rawFields n q.2

private theorem parseFields_raw {n : Nat} {w : Word} {q : Fields n}
    (h : parseFields n w = some q) : w = rawFields n q := by
  induction n generalizing w with
  | zero => simpa [parseFields, rawFields] using h
  | succ n ih =>
    cases hu : readUnary w with
    | none => simp [parseFields, splitUnaryWord, hu] at h
    | some pair =>
      obtain ⟨a, tail⟩ := pair
      cases hr : parseFields n tail with
      | none => simp [parseFields, splitUnaryWord, hu, hr] at h
      | some q' =>
        simp only [parseFields, splitUnaryWord, hu, Option.map_some, Option.bind_some,
          hr, Option.some.injEq] at h
        subst q
        simp only [rawFields, ← ih hr, readUnary_exact.mp hu]

private theorem stripSuccess_length (w : Word) : (stripSuccess w).length ≤ w.length := by
  cases w with
  | nil => simp [stripSuccess, RetainedPair.nextArgument]
  | cons b tail => cases b <;> simp [stripSuccess, RetainedPair.nextArgument]

private theorem emit_length_le (a : Nat) (q : Fields 4) :
    (emit a q).length ≤ 2 * (rawFields 4 q).length + 4 * a + 5 := by
  let b := 2 * (rawFields 4 q).length + 4 * a + 5
  let t := bothFlags (primeFlag a q.1 ++ oldFlag a q.2.2.1)
  let w := ScalarReplacement.replaceWord (arguments a q)
  let r := pairWords (metadata a q ++ stripSuccess w) []
  have harg : (metadata a q).length + (arguments a q).length =
      (rawFields 4 q).length + 2 * (a + 1) := by
    simp only [metadata, arguments, rawFields, List.length_append, TimeModelSpec.unary,
      List.length_replicate, List.length_singleton, id_eq]
    omega
  have hw₀ : w.length ≤ (arguments a q).length := ScalarReplacement.replaceWord_length_le _
  have hs : (stripSuccess w).length ≤ (arguments a q).length :=
    (stripSuccess_length w).trans hw₀
  have hw : w.length ≤ b := by
    dsimp [b]
    omega
  have hr : r.length ≤ b := by
    simp only [r, b, TopicsUA.CSP.pairWords_length, List.length_append, List.length_nil,
      Nat.add_zero]
    omega
  have ht : t.length ≤ b := by
    have h1 : t.length ≤ 1 := by by_cases H : primeFlag a q.1 ++ oldFlag a q.2.2.1 =
        [true, true] <;> simp [t, bothFlags, H]
    exact h1.trans (by dsimp [b]; omega)
  change (RetainedPair.selectPayload (RetainedPair.selectPayload (r, w), t)).length ≤ b
  simp only [RetainedPair.selectPayload]
  split
  · split <;> assumption
  · exact ht

/-- The word for one candidate has linear width on all inputs. -/
theorem candidateWord_length_le (a : Nat) (w : Word) :
    (candidateWord a w).length ≤ 2 * w.length + 4 * a + 5 := by
  cases h : parseFields 4 w with
  | none => simp [candidateWord, h]
  | some q =>
    simpa only [candidateWord, h, Option.map_some, Option.getD_some, ← parseFields_raw h]
      using emit_length_le a q

theorem candidateWord_encode_of_replace (p i old absolute a : Nat) (point out : Word)
    (h : ScalarReplacement.replaceWord (unary absolute ++ unary a ++ point) = true :: out) :
    candidateWord a (unary p ++ unary i ++ unary old ++ unary absolute ++ point) =
      if a < p ∧ a ≠ old then pairWords (unary p ++ unary i ++ unary old ++ unary a ++ out) []
      else [] := by
  have he : ScalarReplacement.replaceWord (unary absolute ++ (unary a ++ point)) =
      true :: out := by simpa only [List.append_assoc] using h
  simp only [candidateWord, parseFields, splitUnaryWord, List.append_assoc, readUnary_exact.mpr rfl,
    Option.map_some, Option.bind_some, Option.getD_some, emit, arguments, metadata, he]
  by_cases hp : a < p
  · by_cases ho : a = old
    · subst old
      simp [primeFlag, oldFlag, bothFlags, RetainedPair.selectPayload, hp]
    · have hun : unary old ≠ unary a := by
        intro e
        have he := congrArg List.length e
        simp only [unary, List.length_append, List.length_replicate, List.length_singleton] at he
        omega
      simp [primeFlag, oldFlag, bothFlags, RetainedPair.selectPayload, hp, ho, hun,
        stripSuccess, RetainedPair.nextArgument]
  · simp [primeFlag, oldFlag, bothFlags, RetainedPair.selectPayload, hp]

theorem candidateWord_encode (p i old absolute a : Nat) (point : Word) :
    candidateWord a (unary p ++ unary i ++ unary old ++ unary absolute ++ point) =
      if a < p ∧ a ≠ old then
        match ScalarReplacement.replaceWord (unary absolute ++ unary a ++ point) with
        | true :: out => pairWords (AffineRecoveryMoveWordsSpec.encodeRecord p i old a out) []
        | _ => []
      else [] := by
  cases h : ScalarReplacement.replaceWord (unary absolute ++ unary a ++ point) with
  | nil =>
    have he : ScalarReplacement.replaceWord (unary absolute ++ (unary a ++ point)) =
        [] := by simpa only [List.append_assoc] using h
    have ht : ∀ w : Word, bothFlags w = [true] ∨ bothFlags w = [] := by
      intro w
      by_cases hw : w = [true, true] <;> simp [bothFlags, hw]
    simp only [candidateWord, parseFields, splitUnaryWord, List.append_assoc, readUnary_exact.mpr rfl,
      Option.map_some, Option.bind_some, Option.getD_some, emit, arguments, he,
      RetainedPair.selectPayload, List.head?_nil, reduceCtorEq, ↓reduceIte, ite_self]
    rcases ht (primeFlag a (unary p) ++ oldFlag a (unary old)) with hflag | hflag <;> simp [hflag]
  | cons bit out =>
    cases bit with
    | true =>
      rw [candidateWord_encode_of_replace p i old absolute a point out h]
      rfl
    | false =>
      simp only [ScalarReplacement.replaceWord] at h
      split at h <;> simp at h

/-- The checked view returns the four unary metadata fields and the full point
as separately delimited payloads. -/
def recordViewWord (view : Option AffineRecoveryMoveWordsSpec.RecordView) : Word :=
  tagged (fun v => fieldsWord 4
    (unary v.prime, unary v.coordinate, unary v.old, unary v.replacement, v.point)) view

theorem readRecordViewTime
    (hs : polyTime id optionalPair
      (fun w => (readUnary w).map fun (n, tail) => (unary n, tail))) :
    polyTime id recordViewWord AffineRecoveryMoveWordsSpec.readRecord := by
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ (parseFieldsTime hs 4)
  intro w
  cases hp : readUnary w with
  | none => simp [AffineRecoveryMoveWordsSpec.readRecord, recordViewWord, tagged, parseFields,
      splitUnaryWord, hp]
  | some p =>
    obtain ⟨prime, tail⟩ := p
    cases hi : readUnary tail with
    | none => simp [AffineRecoveryMoveWordsSpec.readRecord, recordViewWord, tagged, parseFields,
        splitUnaryWord, hp, hi]
    | some i =>
      obtain ⟨coordinate, tail'⟩ := i
      cases ho : readUnary tail' with
      | none => simp [AffineRecoveryMoveWordsSpec.readRecord, recordViewWord, tagged, parseFields,
          splitUnaryWord, hp, hi, ho]
      | some o =>
        obtain ⟨old, tail''⟩ := o
        cases ha : readUnary tail'' with
        | none => simp [AffineRecoveryMoveWordsSpec.readRecord, recordViewWord, tagged, parseFields,
            splitUnaryWord, hp, hi, ho, ha]
        | some a =>
          obtain ⟨replacement, point⟩ := a
          simp [AffineRecoveryMoveWordsSpec.readRecord, recordViewWord, tagged, parseFields,
            splitUnaryWord, hp, hi, ho, ha]

/-- Read the ordinal record and split its fields in one checked pass through
the stored record list and selected record. -/
def indexedRecordView (w : Word) : Option AffineRecoveryMoveWordsSpec.RecordView :=
  (RetainedPair.nextArgument true (AffineRecoveryMoveWordsSpec.indexRecord w)).bind
    AffineRecoveryMoveWordsSpec.readRecord

theorem indexedRecordViewTime
    (hs : polyTime id optionalPair
      (fun w => (readUnary w).map fun (n, tail) => (unary n, tail))) :
    polyTime id recordViewWord indexedRecordView := by
  have hdecode (p : Option Word) :
      tagged id (RetainedPair.nextArgument true (FrameWordScansSpec.reply p)) =
        FrameWordScansSpec.reply p := by cases p <;> rfl
  have hindex : polyTime id (tagged (id : Word → Word))
      (fun w => RetainedPair.nextArgument true (AffineRecoveryMoveWordsSpec.indexRecord w)) := by
    apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
      (RetainedPair.forget FrameWordScans.accessTime)
    intro w
    exact hdecode _
  have hview : polyTime (tagged (id : Word → Word)) recordViewWord
      (fun p : Option Word => p.bind AffineRecoveryMoveWordsSpec.readRecord) := by
    apply RetainedPair.reencode (id : Option Word → Option Word) ?_ ?_
      (RetainedPair.runOptional (readRecordViewTime hs))
    · intro p
      cases p <;> rfl
    · intro p
      cases p <;> rfl
  exact polyTime_comp hindex hview

end Candidate
end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

open Affine Affine.MembershipQuerySpec

/-- A scalar appears in the schedule exactly when it is below the prime
and differs from the scalar being replaced, in increasing numerical order. -/
theorem scalars_erase_map_val {P : PrimeSpace} (p : P.primes) (old : P.Scalar p)
    {m : Nat} (hp : p.val ≤ m) :
    ((scalars P p).erase old).map ZMod.val =
      (List.range m).filter (fun a => decide (a < p.val ∧ a ≠ old.val)) := by
  have hval : (scalars P p).map ZMod.val = List.range p.val := by
    rw [scalars, List.map_map]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, List.getElem_range,
        Fin.val_cast]
      exact ZMod.val_natCast_of_lt (by simpa using h₂)
  have hprefix (bound num : Nat) (h : bound ≤ num) :
      (List.range num).filter (fun a => decide (a < bound)) = List.range bound := by
    induction num with
    | zero => have hb : bound = 0 := by omega
              simp [hb]
    | succ n ih =>
      by_cases he : bound ≤ n
      · rw [List.range_succ, List.filter_append, ih he]
        simp [show ¬ n < bound by omega]
      · have hb : bound = n + 1 := by omega
        subst bound
        apply List.filter_eq_self.mpr
        intro a ha
        simpa using ha
  rw [List.map_erase (ZMod.val_injective p.val), hval, List.nodup_range.erase_eq_filter]
  rw [← hprefix p.val m hp, List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases hlt : a < p.val <;> by_cases hne : a = old.val <;> simp [hlt, hne]

/-- A coordinate certifies that its block is nonempty, hence the prime
is a divisor of the positive number `m - 1`. -/
theorem coordinate_prime_le {P : PrimeSpace} {m : Nat}
    (valid : BasicSpec.validArity P m) (c : P.Coordinate) : c.1.val ≤ m - 1 := by
  exact Nat.le_of_dvd (by have hm := valid.1; omega)
    (valid.2 c.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt c.2.isLt)))


open AffineRecoveryMoveWordsSpec
open FieldArithmeticSpec (encodeSpace encodeVector)
open TimeModelSpec (Word unary pairWords)

theorem movesAgreement : MovesAgreement := by
  intro P t
  simp only [alternatives, moves, List.map_flatMap, List.map_map]
  rfl

private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

private theorem flatMap_length_le {α β : Type} (f : α → List β) (xs : List α) (size : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ size) :
    (xs.flatMap f).length ≤ xs.length * size := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

private theorem dimension_le_coordinates (P : PrimeSpace) (p : P.primes) :
    P.dimension p ≤ (coordinates P).length := by
  simp only [coordinates, List.length_flatMap, List.length_map, List.length_finRange]
  apply List.le_sum_of_mem
  apply List.mem_map_of_mem
  rw [Finset.mem_sort]
  exact Finset.mem_univ _

private theorem coordinates_length_le (P : PrimeSpace) : (coordinates P).length ≤ (encodeSpace P).length := by
  unfold encodeSpace FieldArithmeticSpec.encodeList
  simp only [coordinates, List.length_flatMap, List.length_map, List.length_finRange,
    List.length_append, unary_length]
  generalize (Finset.univ : Finset P.primes).sort = ps
  have hsum : (ps.map (fun p => P.dimension p)).sum ≤
      (ps.map (fun p => p.val + 1 + (P.dimension p + 1))).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  omega

private theorem coordinateCount_le_input {P : PrimeSpace} (t : P.Point) :
    (coordinates P).length ≤ (input t).length := by
  rw [input, TopicsUA.CSP.pairWords_length]
  have h := coordinates_length_le P
  omega

private theorem vector_length_le {P : PrimeSpace} {m : Nat}
    (valid : BasicSpec.validArity P m) (x : P.Point) :
    (encodeVector x).length ≤ (coordinates P).length * m := by
  have he :
      encodeVector x = (coordinates P).flatMap (fun c => unary (x c.1 c.2).val) := by
    rw [encodeVector, coordinates, List.flatMap_assoc]
    congr 1
    funext p
    simp [List.flatMap_map]
  rw [he]
  apply flatMap_length_le
  intro c _
  have hp := coordinate_prime_le valid c
  have ha := ZMod.val_lt (x c.1 c.2)
  rw [unary_length]
  omega

private theorem records_length_le {P : PrimeSpace} {m : Nat}
    (valid : BasicSpec.validArity P m) (t : P.Point) :
    (records t).length ≤ (input t).length * m := by
  simp only [records, List.length_map, alternatives]
  refine (flatMap_length_le _ _ m ?_).trans (Nat.mul_le_mul_right m (coordinateCount_le_input t))
  intro c _
  have he := List.length_erase_le (a := t c.1 c.2) (l := scalars P c.1)
  simp only [scalars, List.length_map, List.length_finRange] at he
  simp only [List.length_map]
  exact he.trans ((coordinate_prime_le valid c).trans (Nat.sub_le _ _))

private theorem record_length_le {P : PrimeSpace} {m : Nat}
    (valid : BasicSpec.validArity P m) (t : P.Point) (c : P.Coordinate) (a : P.Scalar c.1) :
    (encodeMove t c a).length ≤ (input t).length * (m + 1) + (3 * m + 1) := by
  have hp := coordinate_prime_le valid c
  have hold := ZMod.val_lt (t c.1 c.2)
  have hnew := ZMod.val_lt a
  have hi : c.2.val < (input t).length :=
    c.2.isLt.trans_le ((dimension_le_coordinates P c.1).trans (coordinateCount_le_input t))
  have hv : (encodeVector (replace t c a)).length ≤ (input t).length * m :=
    (vector_length_le valid _).trans (Nat.mul_le_mul_right m (coordinateCount_le_input t))
  simp only [encodeMove, encodeRecord, List.length_append, unary_length, Nat.mul_add, Nat.mul_one]
  omega

theorem recordWidths : RecordWidths := by
  intro m _
  let count : Polynomial Nat := Polynomial.X * Polynomial.C m
  let width : Polynomial Nat := Polynomial.X * Polynomial.C (m + 1) + Polynomial.C (3 * m + 1)
  refine ⟨count + 1 + width + count * (2 * width + 1), ?_⟩
  intro P valid t
  have hc := records_length_le valid t
  have hw : ∀ w ∈ records t, w.length ≤ (input t).length * (m + 1) + (3 * m + 1) := by
    intro w h
    obtain ⟨⟨c, a⟩, _, rfl⟩ := List.mem_map.mp h
    exact record_length_le valid t c a
  have hl :
      ((records t).flatMap (fun w => TimeModelSpec.pairWords w [])).length ≤
        (records t).length * (2 * ((input t).length * (m + 1) + (3 * m + 1)) + 1) := by
    apply flatMap_length_le
    intro w h
    rw [TopicsUA.CSP.pairWords_length]
    have hb := hw w h
    simp only [List.length_nil, Nat.add_zero]
    omega
  have hcounted := Nat.mul_le_mul_right
    (2 * ((input t).length * (m + 1) + (3 * m + 1)) + 1) hc
  simp only [count, width, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  refine ⟨by omega, fun w h => ?_, ?_⟩
  · have hb := hw w h
    omega
  · simp only [encodeMoves, FrameWordScansSpec.writeCounted, List.length_append, unary_length]
    omega

end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

open Affine Affine.MembershipQuerySpec
open TimeModelSpec (Word unary readUnary)

theorem coordinate_labels_from_shape {P : PrimeSpace} :
    ((Finset.univ : Finset P.primes).sort.map (fun p => (p.val, P.dimension p))).flatMap
      (fun (p, d) => (List.range d).map fun j => (p, j)) =
    (coordinates P).map (fun c => (c.1.val, c.2.val)) := by
  simp only [coordinates, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map]
  rfl

theorem vector_as_values {P : PrimeSpace} (t : P.Point) :
    FieldArithmeticSpec.encodeVector t = ((coordinates P).map fun c => (t c.1 c.2).val).flatMap unary := by
  simp [FieldArithmeticSpec.encodeVector, coordinates, List.map_flatMap, List.flatMap_map,
    List.flatMap_assoc, Function.comp_def]

theorem zip_two_coordinate_maps {P : PrimeSpace} (t : P.Point) :
    ((coordinates P).map fun c => (c.1.val, c.2.val)).zip
      ((coordinates P).map fun c => (t c.1 c.2).val) =
    (coordinates P).map (fun c => ((c.1.val, c.2.val), (t c.1 c.2).val)) := by
  generalize coordinates P = cs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ih]

theorem flatMap_zipIdx_eq {α β : Type} [DecidableEq α] {xs : List α} (hxs : xs.Nodup)
    (f : α → Nat → List β) :
    xs.zipIdx.flatMap (fun entry => f entry.1 entry.2) =
      xs.flatMap (fun a => f a (xs.idxOf a)) := by
  have h : xs.zipIdx = xs.map (fun a => (a, xs.idxOf a)) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_zipIdx, List.getElem_map,
        hxs.idxOf_getElem i (by simpa using h₂), Nat.zero_add]
  rw [h, List.flatMap_map]

/-- Recover the block-local number from a stream of ordered prime labels. -/
def scanAddresses (previous nextLocal : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | p :: ps =>
    let localIndex := if p = previous then nextLocal else 0
    (p, localIndex) :: scanAddresses p (localIndex + 1) ps

private theorem scanAddresses_repeat (p d k : Nat) (rest : List Nat) :
    scanAddresses p k (List.replicate d p ++ rest) =
      ((List.range' k d).map (fun i => (p, i))) ++ scanAddresses p (k + d) rest := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, List.range'_succ,
      List.map_cons, scanAddresses, ite_true, ih]
    rw [show k + 1 + d = k + (d + 1) by omega]

private theorem scanAddresses_new (p previous k d : Nat) (rest : List Nat)
    (h : p ≠ previous) :
    scanAddresses previous k (List.replicate (d + 1) p ++ rest) =
      ((List.range (d + 1)).map (fun i => (p, i))) ++ scanAddresses p (d + 1) rest := by
  simp only [List.replicate_succ, List.cons_append, scanAddresses, ite_eq_right h,
    Nat.zero_add, scanAddresses_repeat, List.range_eq_range', List.range'_succ (n := d) (s := 0),
    List.map_cons]
  rw [Nat.add_comm 1 d]

theorem scanAddresses_coordinates (P : PrimeSpace) :
    scanAddresses 0 0 ((coordinates P).map (fun c => c.1.val)) =
      (coordinates P).map (fun c => (c.1.val, c.2.val)) := by
  have hgo (ps : List P.primes) (hs : ps.Pairwise (fun p q => p.val < q.val))
      (previous k : Nat) (hp : ∀ p ∈ ps, previous < p.val) :
      scanAddresses previous k (ps.flatMap (fun p => List.replicate (P.dimension p) p.val)) =
        ps.flatMap fun p => (List.range (P.dimension p)).map fun i => (p.val, i) := by
    induction ps generalizing previous k with
    | nil => rfl
    | cons p ps ih =>
      have hp' := hp p List.mem_cons_self
      have ht := (List.pairwise_cons.mp hs)
      cases hdim : P.dimension p with
      | zero =>
        simp only [List.flatMap_cons, hdim, List.replicate_zero, List.nil_append, List.range_zero,
          List.map_nil]
        exact ih ht.2 previous k (fun q hq => hp q (List.mem_cons_of_mem p hq))
      | succ d =>
        simp only [List.flatMap_cons, hdim]
        rw [scanAddresses_new _ _ _ _ _ (Nat.ne_of_gt hp'), ih ht.2 _ _ ht.1]
  let ps := (Finset.univ : Finset P.primes).sort
  have hlabels : (coordinates P).map (fun c => c.1.val) =
      ps.flatMap fun p => List.replicate (P.dimension p) p.val := by
    simp only [coordinates, List.map_flatMap, List.map_map, Function.comp_def,
      List.map_const', List.length_finRange, ps]
  have haddresses : (coordinates P).map (fun c => (c.1.val, c.2.val)) =
      ps.flatMap fun p => (List.range (P.dimension p)).map fun i => (p.val, i) := by
    rw [← coordinate_labels_from_shape, List.flatMap_map]
  rw [hlabels, haddresses]
  apply hgo
  · exact (Finset.univ : Finset P.primes).sortedLT_sort.pairwise
  · intro p _
    exact (P.isPrime p.val p.property).pos

end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

open Affine Affine.MembershipQuerySpec
open TimeModelSpec
open FieldArithmeticSpec (encodeVector)
open AffineRecoveryMoveWordsSpec (encodeMove encodeRecord records)
open private coordinates_nodup from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

/-- Scan the bounded scalar table for one address in increasing order,
emitting a record only when the scalar replacement succeeds. -/
def numericMoveStream (m p j old i : Nat) (anchor : Word) : Word :=
  (List.range m).flatMap fun a =>
    Candidate.candidateWord a (unary p ++ unary j ++ unary old ++ unary i ++ anchor)

private theorem flatMap_ite_filter {α β : Type} (xs : List α)
    (p : α → Prop) [DecidablePred p] (f : α → List β) :
    (xs.flatMap fun a => if p a then f a else []) =
      (xs.filter fun a => decide (p a)).flatMap f := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases h : p a <;> simp [h, ih]

private theorem numericMoveStream_coordinate {P : PrimeSpace} {m : Nat}
    (valid : BasicSpec.validArity P m) (t : P.Point) (c : P.Coordinate) :
    numericMoveStream m c.1.val c.2.val (t c.1 c.2).val
      ((coordinates P).idxOf c) (encodeVector t) =
      ((scalars P c.1).erase (t c.1 c.2)).flatMap (fun a =>
        pairWords (encodeMove t c a) []) := by
  unfold numericMoveStream
  have h : ((List.range m).flatMap fun a => Candidate.candidateWord a
      (unary c.1.val ++ unary c.2.val ++ unary (t c.1 c.2).val ++
        unary ((coordinates P).idxOf c) ++ encodeVector t)) =
      (List.range m).flatMap fun a =>
        if a < c.1.val ∧ a ≠ (t c.1 c.2).val then
          match ScalarReplacement.replaceWord (unary ((coordinates P).idxOf c) ++ unary a ++
              encodeVector t) with
          | true :: out => pairWords (encodeRecord c.1.val c.2.val (t c.1 c.2).val a out) []
          | _ => []
        else [] := by
    apply List.flatMap_congr
    intro a _
    exact Candidate.candidateWord_encode _ _ _ _ _ _
  rw [h, flatMap_ite_filter, ← scalars_erase_map_val c.1 (t c.1 c.2)
    ((coordinate_prime_le valid c).trans (Nat.sub_le _ _)), List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  rw [ScalarReplacement.replaceWord_move t c a]
  rfl

theorem numericMoveStream_coordinates {P : PrimeSpace} {m : Nat}
    (valid : BasicSpec.validArity P m) (t : P.Point) :
    (((scanAddresses 0 0 ((coordinates P).map (fun c => c.1.val))).zip
        ((coordinates P).map (fun c => (t c.1 c.2).val))).zipIdx.flatMap
      (fun (((prime, localIndex), old), ordinal) =>
        numericMoveStream m prime localIndex old ordinal (encodeVector t))) =
      FrameWordScans.recordStream (records t) := by
  rw [scanAddresses_coordinates, zip_two_coordinate_maps, List.zipIdx_map, List.flatMap_map]
  change (coordinates P).zipIdx.flatMap (fun e =>
    numericMoveStream m e.1.1.val e.1.2.val (t e.1.1 e.1.2).val e.2 (encodeVector t)) = _
  rw [flatMap_zipIdx_eq (coordinates_nodup P)
    (fun c i => numericMoveStream m c.1.val c.2.val (t c.1 c.2).val i (encodeVector t))]
  unfold FrameWordScans.recordStream records AffineRecoveryMoveWordsSpec.alternatives
  simp only [List.flatMap_map, List.flatMap_assoc]
  apply List.flatMap_congr
  intro c _
  rw [numericMoveStream_coordinate valid]

end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords.MoveHeader

open TimeModelSpec (Word unary readUnary separatePair polyTime)
open Affine BasicSpec
open TopicsUA.CSP.Runtime.ScopedFieldWordsSpec (encodeSpace encodeVector)
open Polynomial (C X)
open Function (update update_comm)
set_option backward.isDefEq.respectTransparency false

open private
  Store Code Code.Runs Action Action.perform Code.polyTime
  Code.action Code.seq Code.test Code.loop Action.move Action.push Action.skip
  SelectBody.Register.work SelectBody.Register.output
  moveStack moveStack_run clearKeys clearKeys_run withoutKeys only stackLength_update
  Stacks SelectSubroutine.input SelectSubroutine.output SelectSubroutine.revLabels
  SelectSubroutine.err SelectSubroutine.total SelectSubroutine.buffer readHeader readHeader_run
  headerStream labelHeaderResult resultOf room prepared allStacks allStacks_mem labelBudget
  readSelectPayload readSelectPayload_eq readNumericSpace readNumericSpace_exact
  readSpace_exact shape expandedShape scalarLabels labels_shape
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev input := SelectSubroutine.input
private abbrev output := SelectSubroutine.output
private abbrev revLabels := SelectSubroutine.revLabels
private abbrev err := SelectSubroutine.err
private abbrev total := SelectSubroutine.total
private abbrev buffer := SelectSubroutine.buffer

/-- Reverse a stack onto another stack and precede each transferred bit
by a true marker. -/
private def tagStack {K : Type} (source dest : K) : Code K :=
  Code.loop source Option.isSome (Code.seq (Code.action (Action.move source dest)) (Code.action (Action.push dest true)))

private theorem tagStack_run {K : Type} [DecidableEq K]
    (source dest : K) (hne : source ≠ dest) (s : Store K) :
    Code.Runs (tagStack source dest) s
      (update (update s source []) dest
        ((s source).reverse.flatMap (fun b => [true, b]) ++ s dest))
      (3 * (s source).length + 1) := by
  have run (w : Word) (s : Store K) :
      Code.Runs (tagStack source dest) (update s source w)
        (update (update s source []) dest
          (w.reverse.flatMap (fun b => [true, b]) ++ s dest))
        (3 * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have he : update (update s source []) dest (s dest) = update s source [] := by
        rw [← Function.update_of_ne hne.symm _ s, Function.update_eq_self]
      simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, he, List.length_nil,
        Nat.mul_zero, Nat.zero_add]
      exact Code.Runs.stop (by simp)
    | cons b w ih =>
      let t := update s dest (true :: b :: s dest)
      have hmove := Code.Runs.action (Action.move source dest) (update s source (b :: w))
      simp only [Action.perform, Function.update_self, Function.update_idem,
        Function.update_of_ne hne.symm] at hmove
      have hpush := Code.Runs.action (Action.push dest true) (update (update s source w) dest (b :: s dest))
      simp only [Action.perform, Function.update_self, Function.update_idem] at hpush
      have hbody := Code.Runs.seq hmove hpush
      rw [update_comm hne] at hbody
      change Code.Runs (Code.seq (Code.action (Action.move source dest)) (Code.action (Action.push dest true)))
        (update s source (b :: w)) (update t source w) (1 + 1) at hbody
      have ht : t dest = true :: b :: s dest := by simp [t]
      have hout :
          update (update t source []) dest (w.reverse.flatMap (fun b => [true, b]) ++ t dest) =
          update (update s source []) dest ((b :: w).reverse.flatMap (fun b => [true, b]) ++ s dest) := by
        rw [ht, List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        simp only [List.cons_append, List.nil_append, t]
        rw [update_comm hne.symm, Function.update_idem]
      have hrun := Code.Runs.again (k := source) (f := Option.isSome) (by simp) hbody (ih t)
      rw [hout] at hrun
      convert hrun using 1 <;> first | rfl | (simp only [List.length_cons]; omega)
  simpa only [Function.update_eq_self] using run (s source) s

/-- Counted coordinate labels followed by the untouched point word. -/
def layout (ps : List Nat) (point : Word) : Word :=
  unary ps.length ++ separatePair (ps.flatMap unary, point)

def read (m : Nat) (w : Word) : Option (List Nat × Word) := readSelectPayload m w

def scan (m : Nat) (w : Word) : Word :=
  ((read m w).map fun (ps, point) => true :: layout ps point).getD []

private def writeHeader : Code Stacks :=
  Code.seq (moveStack input buffer)
    (Code.seq (moveStack buffer output)
      (Code.seq (Code.action (Action.push output false))
        (Code.seq (tagStack revLabels output)
          (Code.seq (Code.action (Action.push output false))
            (Code.seq (moveStack total output) (Code.action (Action.push output true)))))))

private theorem writeHeader_run (s : Store Stacks) (B : Nat) (ps : List Nat) (point : Word)
    (hb : ∀ k, (s k).length ≤ B) (hinput : s input = point)
    (hlabels : s revLabels = (ps.flatMap unary).reverse)
    (htotal : s total = List.replicate ps.length true)
    (hbuffer : s buffer = []) (houtput : s output = []) :
    ∃ t ≤ 9 * B + 7,
      Code.Runs writeHeader s (update (update (update s input []) revLabels []) total [] |> fun t =>
        update t output (true :: layout ps point)) t := by
  let L := ps.flatMap unary
  let s₁ := update (update s input []) buffer point.reverse
  let s₂ := update (update s input []) output point
  let s₃ := update (update s input []) output (false :: point)
  let s₄ := update (update (update s input []) revLabels []) output (separatePair (L, point))
  let s₅ := update (update (update s input []) revLabels []) output
      (false :: separatePair (L, point))
  have h₁ : Code.Runs (moveStack input buffer) s s₁ (2 * point.length + 1) := by
    simpa only [s₁, hinput, hbuffer, List.append_nil] using
      moveStack_run input buffer (by decide) s
  have h₂ : Code.Runs (moveStack buffer output) s₁ s₂ (2 * point.length + 1) := by
    have h := moveStack_run buffer output (by decide) s₁
    have hclear : update s₁ buffer [] = update s input [] := by
      simp only [s₁, Function.update_idem]
      apply Function.update_eq_self_iff.mpr
      simp [hbuffer]
    simpa [s₁, s₂, hclear, houtput, Function.update_of_ne (show buffer ≠ input by decide),
      Function.update_of_ne (show output ≠ buffer by decide),
      Function.update_of_ne (show output ≠ input by decide)] using h
  have h₃ : Code.Runs (Code.action (Action.push output false)) s₂ s₃ 1 := by
    simpa [s₂, s₃, Action.perform] using Code.Runs.action (Action.push output false) s₂
  have h₄ : Code.Runs (tagStack revLabels output) s₃ s₄ (3 * L.length + 1) := by
    have h := tagStack_run revLabels output (by decide) s₃
    have hswap : update (update (update s input []) output (false :: point)) revLabels [] =
        update (update (update s input []) revLabels []) output (false :: point) :=
      update_comm (by decide) _ _ _
    have hlabel : s₃ revLabels = L.reverse := by
      simpa only [s₃, Function.update_of_ne (show revLabels ≠ output by decide),
        Function.update_of_ne (show revLabels ≠ input by decide)] using hlabels
    have hout : s₃ output = false :: point := by simp [s₃]
    rw [hlabel, hout, List.reverse_reverse, List.length_reverse] at h
    have hp : separatePair (L, point) =
        L.flatMap (fun b => [true, b]) ++ false :: point := rfl
    simpa only [s₃, s₄, hswap, Function.update_idem, hp] using h
  have h₅ : Code.Runs (Code.action (Action.push output false)) s₄ s₅ 1 := by
    simpa [s₄, s₅, Action.perform] using Code.Runs.action (Action.push output false) s₄
  have h₆ := moveStack_run total output (by decide) s₅
  have hswap : update
      (update (update (update s input []) revLabels []) output (false :: separatePair (L, point)))
      total [] = update (update (update (update s input []) revLabels []) total [])
        output (false :: separatePair (L, point)) := update_comm (by decide) _ _ _
  have ht : s₅ total = List.replicate ps.length true := by
    simpa only [s₅, Function.update_of_ne (show total ≠ output by decide),
      Function.update_of_ne (show total ≠ input by decide),
      Function.update_of_ne (show total ≠ revLabels by decide)] using htotal
  have hout : s₅ output = false :: separatePair (L, point) := by simp [s₅]
  rw [ht, hout, List.reverse_replicate, List.length_replicate] at h₆
  have h₆' : Code.Runs (moveStack total output) s₅
      (update (update (update (update s input []) revLabels []) total [])
        output (layout ps point)) (2 * ps.length + 1) := by
    simpa only [s₅, hswap, Function.update_idem, layout, unary,
      List.append_assoc, List.singleton_append, L] using h₆
  let u := update (update (update (update s input []) revLabels []) total [])
    output (layout ps point)
  have h₇ : Code.Runs (Code.action (Action.push output true)) u (update u output
      (true :: layout ps point)) 1 := by
    simpa [u, Action.perform] using Code.Runs.action (Action.push output true) u
  have h₇' : Code.Runs (Code.action (Action.push output true)) u
      (update (update (update (update s input []) revLabels []) total [])
        output (true :: layout ps point)) 1 := by
    simpa only [u, Function.update_idem] using h₇
  have hp : point.length ≤ B := hinput ▸ hb input
  have hL : L.length ≤ B := by simpa [hlabels, L] using hb revLabels
  have hn : ps.length ≤ B := by simpa [htotal] using hb total
  refine ⟨(2 * point.length + 1) + ((2 * point.length + 1) +
    (1 + ((3 * L.length + 1) + (1 + ((2 * ps.length + 1) + 1))))), by omega, ?_⟩
  exact Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃
    (Code.Runs.seq h₄ (Code.Runs.seq h₅ (Code.Runs.seq h₆' h₇')))))

private noncomputable def otherStacks : List Stacks := allStacks.filter (· ≠ output)

private theorem mem_otherStacks (k : Stacks) : k ∈ otherStacks ↔ k ≠ output := by
  simp [otherStacks, allStacks_mem]

private noncomputable def finish : Code Stacks :=
  Code.test err Option.isSome (clearKeys allStacks) (Code.seq writeHeader (clearKeys otherStacks))

private theorem finish_run {m : Nat} {w : Word} (s : Store Stacks) (B : Nat)
    (hb : ∀ k, (s k).length ≤ B) (hr : resultOf s = headerStream m w)
    (hf : (resultOf s).isSome = true → prepared s) :
    ∃ t ≤ 9 * B + 8 + ((2 * B + 1) * (allStacks.length + otherStacks.length) + 1),
      Code.Runs finish s (only output (scan m w)) t := by
  cases hp : readSelectPayload m w with
  | none =>
    have hnone : resultOf s = none := by simpa [headerStream, hp] using hr
    have he : (s err).head?.isSome = true := by
      change labelHeaderResult input revLabels err total s = none at hnone
      cases h : s err <;> simp [labelHeaderResult, h] at hnone ⊢
    obtain ⟨t, ht, hc⟩ := clearKeys_run allStacks s B (fun k _ => hb k)
    have heq : withoutKeys allStacks s = only output (scan m w) := by
      funext k
      simp [withoutKeys, allStacks_mem, only, scan, read, hp]
    rw [heq] at hc
    exact ⟨1 + t, by rw [Nat.mul_add]; omega, Code.Runs.yes he hc⟩
  | some p =>
    obtain ⟨ps, point⟩ := p
    have hdr : resultOf s = some ((ps.flatMap unary).reverse, ps.length, point) := by
      simpa [headerStream, hp] using hr
    have hready := hf (by simp [hdr])
    have hparts : s err = [] ∧ s revLabels = (ps.flatMap unary).reverse ∧
        (s total).length = ps.length ∧ s input = point := by
      change labelHeaderResult input revLabels err total s = _ at hdr
      cases he : s err with
      | nil => simpa [labelHeaderResult, he] using hdr
      | cons b rest => simp [labelHeaderResult, he] at hdr
    have htotal : s total = List.replicate ps.length true := by
      simpa [hparts.2.2.1] using hready.1
    have hbuffer : s buffer = [] := hready.2 SelectBody.Register.work (by decide)
    have houtput : s output = [] := hready.2 SelectBody.Register.output (by decide)
    obtain ⟨a, ha, hw⟩ :=
      writeHeader_run s B ps point hb hparts.2.2.2 hparts.2.1 htotal hbuffer houtput
    let t := update (update (update (update s input []) revLabels []) total [])
      output (true :: layout ps point)
    change Code.Runs writeHeader s t a at hw
    have ht (k : Stacks) (hk : k ∈ otherStacks) : (t k).length ≤ B := by
      have hn := (mem_otherStacks k).mp hk
      have h₁ := stackLength_update s input [] B hb (by simp)
      have h₂ := stackLength_update _ revLabels [] B h₁ (by simp)
      have h₃ := stackLength_update _ total [] B h₂ (by simp)
      simpa only [t, Function.update_of_ne hn] using h₃ k
    obtain ⟨b, hb', hc⟩ := clearKeys_run otherStacks t B ht
    have heq : withoutKeys otherStacks t = only output (scan m w) := by
      funext k
      by_cases hk : k = output <;> simp [withoutKeys, mem_otherStacks, only, scan, read, hp, t, hk]
    rw [heq] at hc
    have he : (s err).head?.isSome = false := by simp [hparts.1]
    exact ⟨1 + (a + b), by rw [Nat.mul_add]; omega, Code.Runs.no he (Code.Runs.seq hw hc)⟩

private noncomputable def budget : Polynomial Nat :=
  let B := (X + 1) * X + 1
  labelBudget + C 2 * X + C 24 + (C 9 * B + C 8 +
    ((C 2 * B + 1) * C (allStacks.length + otherStacks.length) + 1)) + 1

/-- Normalize the checked shape header while retaining the untouched anchor. -/
theorem scan_time {m : Nat} (hm : 3 ≤ m) : polyTime id id (scan m) := by
  apply Code.polyTime (Code.seq (readHeader m) finish) input output id id (scan m) budget
  intro w
  obtain ⟨s, a, ha, hrun, hr, hb, hf⟩ := readHeader_run hm w
  obtain ⟨b, htime, hout⟩ := finish_run s (room w.length) hb hr hf
  refine ⟨a + b, ?_, Code.Runs.seq hrun hout⟩
  simp only [id, budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  unfold room at htime
  omega

/-- Header labels match the published coordinate order. -/
theorem read_valid {m : Nat} {P : PrimeSpace} (h : validArity P m) (point : P.Point) :
    read m (unary 7 ++ (encodeSpace P ++ encodeVector point)) =
      some (((MembershipQuerySpec.coordinates P).map fun c => c.1.val), encodeVector point) := by
  have hn : readNumericSpace m (encodeSpace P ++ encodeVector point) =
      some (shape P, encodeVector point) :=
    readNumericSpace_exact.mpr ⟨P, rfl, readSpace_exact.mpr ⟨h.2, rfl⟩⟩
  simp only [read, readSelectPayload_eq, readUnary_exact.mpr rfl, Option.bind_eq_bind,
    Option.bind_some, ite_true, hn, labels_shape, scalarLabels]


end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords.MoveHeader

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

open TimeModelSpec (Word unary readUnary separatePair polyTime)
open FrameEncoding
open Polynomial (C X)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

structure ScanState where
  previous : Nat
  nextLocal : Nat
  absolute : Nat
  labels : Word
  rest : Word
  full : Word
  stream : Word

namespace ScanState

def empty : ScanState := ⟨0, 0, 0, [], [], [], []⟩

def start (labels anchor : Word) : ScanState :=
  ⟨0, 0, 0, labels, anchor, anchor, []⟩

def encode (s : ScanState) : Word :=
  separatePair (unary s.previous ++ unary s.nextLocal ++ unary s.absolute ++ s.labels,
    separatePair (s.rest, separatePair (s.full, s.stream)))

def step (m : Nat) (s : ScanState) : ScanState :=
  match readUnary s.labels, readUnary s.rest with
  | some (p, labels), some (old, rest) =>
    let k := if p = s.previous then s.nextLocal else 0
    ⟨p, k + 1, s.absolute + 1, labels, rest, s.full,
      s.stream ++ numericMoveStream m p k old s.absolute s.full⟩
  | _, _ => empty

private def baseWidth (s : ScanState) : Nat :=
  s.previous + s.nextLocal + s.absolute + s.labels.length + s.rest.length + s.full.length

private theorem step_baseWidth (m : Nat) (s : ScanState) :
    (step m s).baseWidth ≤ s.baseWidth + 2 := by
  unfold step
  split
  · rename_i p labels old rest hl hr
    have hl' := congrArg List.length (readUnary_exact.mp hl)
    have hr' := congrArg List.length (readUnary_exact.mp hr)
    have hk : (if p = s.previous then s.nextLocal else 0) ≤ s.nextLocal := by split <;> omega
    simp only [List.length_append, unary, List.length_replicate, List.length_singleton] at hl' hr'
    simp only [baseWidth]
    omega
  · simp [empty, baseWidth]

private theorem stream_increment (m : Nat) (s : ScanState) :
    (step m s).stream.length ≤ s.stream.length + m * (4 * (s.baseWidth + m) + 13) := by
  unfold step
  split
  · rename_i p labels old rest hl hr
    let k := if p = s.previous then s.nextLocal else 0
    have hl' := congrArg List.length (readUnary_exact.mp hl)
    have hr' := congrArg List.length (readUnary_exact.mp hr)
    have hk : k ≤ s.nextLocal := by dsimp [k]; split <;> omega
    simp only [List.length_append, unary, List.length_replicate, List.length_singleton] at hl' hr'
    have hsum : p + k + old + s.absolute + s.full.length ≤ s.baseWidth := by
      unfold baseWidth
      omega
    have hm : (numericMoveStream m p k old s.absolute s.full).length ≤
        m * (4 * (s.baseWidth + m) + 13) := by
      let argument := unary p ++ unary k ++ unary old ++ unary s.absolute ++ s.full
      have harg : argument.length ≤ s.baseWidth + 4 := by
        simp only [argument, unary, List.length_append, List.length_replicate,
          List.length_singleton]
        omega
      change ((List.range m).flatMap (fun a => Candidate.candidateWord a argument)).length ≤ _
      rw [List.length_flatMap]
      have h (xs : List Nat) (hb : ∀ a ∈ xs, a < m) :
          (xs.map fun a => (Candidate.candidateWord a argument).length).sum ≤
            xs.length * (4 * (s.baseWidth + m) + 13) := by
        induction xs with
        | nil => simp
        | cons a as ih =>
          have h₁ := Candidate.candidateWord_length_le a argument
          have h₂ := hb a List.mem_cons_self
          have h₃ := ih (fun b ha => hb b (List.mem_cons_of_mem _ ha))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [Nat.succ_mul as.length (4 * (s.baseWidth + m) + 13)]
          omega
      simpa only [List.length_range] using h (List.range m) (fun _ => List.mem_range.mp)
    simp only [List.length_append]
    exact Nat.add_le_add_left hm _
  · simp [empty]

private theorem encode_length (s : ScanState) :
    s.baseWidth + s.stream.length ≤ s.encode.length ∧
      s.encode.length ≤ 2 * s.baseWidth + s.stream.length + 9 := by
  have hpair (x y : Word) : (TimeModelSpec.separatePair (x, y)).length =
      2 * x.length + 1 + y.length := by
    have h := TopicsUA.CSP.separatePair_length x y
    exact h
  simp only [baseWidth, encode, hpair, List.length_append, unary, List.length_replicate,
    List.length_singleton]
  omega

private theorem iterate_baseWidth (m : Nat) (s : ScanState) (i : Nat) :
    ((step m)^[i] s).baseWidth ≤ s.baseWidth + 2 * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := step_baseWidth m ((step m)^[i] s)
    omega

private theorem iterate_stream (m : Nat) (s : ScanState) (B : Nat)
    (i : Nat) (hb : s.baseWidth + 2 * i ≤ B) :
    ((step m)^[i] s).stream.length ≤ s.stream.length + i * (m * (4 * (B + m) + 13)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hm := stream_increment m ((step m)^[i] s)
    have hl := iterate_baseWidth m s i
    have hsize : ((step m)^[i] s).baseWidth ≤ B := by omega
    have hf : 4 * (((step m)^[i] s).baseWidth + m) + 13 ≤ 4 * (B + m) + 13 := by omega
    have hinc := hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left m hf) _)
    have ht := ih (by omega)
    rw [Nat.succ_mul]
    omega

noncomputable def width (m : Nat) : Polynomial Nat :=
  7 * X + 9 + X * (C m * (4 * (3 * X + C m) + 13))

theorem iterateWidth (m n : Nat) (s : ScanState) (i : Nat) (hi : i ≤ n) :
    (encode ((step m)^[i] s)).length ≤
      (width m).eval (CountedWordLoop.encodeWith encode (n, s)).length := by
  let N := (CountedWordLoop.encodeWith encode (n, s)).length
  have hN : N = n + 1 + s.encode.length := by
    simp [N, CountedWordLoop.encodeWith, unary, Nat.add_assoc, Nat.add_comm]
  have h₀ := (encode_length s).1
  have hb : s.baseWidth + 2 * i ≤ 3 * N := by omega
  have hi' : i ≤ N := by omega
  have h₁ := (iterate_baseWidth m s i).trans hb
  have h₂ := (iterate_stream m s (3 * N) i hb).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (m * (4 * (3 * N + m) + 13)) hi') _)
  have h₃ := (encode_length ((step m)^[i] s)).2
  change _ ≤ (width m).eval N
  simp only [width, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- After consuming one complete unary scalar per prime label, the loop
holds exactly the stream produced by the ordered numeric scan. -/
theorem iterate_exact (m : Nat) (labels values : List Nat) (hl : labels.length = values.length)
    (previous nextLocal absolute : Nat) (full stream : Word) :
    ((step m)^[labels.length]
      ⟨previous, nextLocal, absolute, labels.flatMap unary, values.flatMap unary, full, stream⟩).stream =
    stream ++ (((scanAddresses previous nextLocal labels).zip values).zipIdx absolute).flatMap
      (fun (((p, k), old), i) => numericMoveStream m p k old i full) := by
  induction labels generalizing values previous nextLocal absolute stream with
  | nil => simp [scanAddresses]
  | cons p ps ih =>
    cases values with
    | nil => simp at hl
    | cons old vs =>
      have he : ps.length = vs.length := by simpa using hl
      simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, step,
        readUnary_exact.mpr rfl, scanAddresses, List.zip_cons_cons, List.zipIdx_cons]
      rw [ih vs he]
      simp only [List.append_assoc]

end ScanState
end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords.ScanState

open TimeModelSpec (Word unary readUnary optionalPair separatePair polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open FrameWordScansSpec (compareIdentifiers)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem firstTime : polyTime separatePair id (Prod.fst : Word × Word → Word) := by
  have h := polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  exact h

private theorem sepTime {α : Type} {ea : α → Word} {f g : α → Word}
    (hf : polyTime ea id f) (hg : polyTime ea id g) :
    polyTime ea id (fun a => separatePair (f a, g a)) :=
  RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

private theorem catTime {α : Type} {ea : α → Word} {f g : α → Word}
    (hf : polyTime ea id f) (hg : polyTime ea id g) :
    polyTime ea id (fun a => f a ++ g a) :=
  polyTime_comp (RetainedPair.fanout hf hg) RetainedPair.concatTime

private def tailUnary (w : Word) : Word := ((readUnary w).map Prod.snd).getD []

private theorem tailUnary_time : polyTime id id tailUnary := by
  have h : polyTime optionalPair id (fun a : Option (Word × Word) => (a.map Prod.snd).getD []) := by
    exact RetainedPair.reencode id (fun a => by cases a <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional RetainedPair.secondTime)
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ (polyTime_comp splitUnaryWordTime h)
  intro w
  cases hw : readUnary w <;> simp [tailUnary, splitUnaryWord, hw]

private theorem headUnary_encode (n : Nat) (w : Word) :
    DomainHeader.unaryPrefix (unary n ++ w) = unary n := by
  simp [DomainHeader.unaryPrefix, readUnary_exact.mpr rfl]

private theorem tailUnary_encode (n : Nat) (w : Word) :
    tailUnary (unary n ++ w) = w := by
  simp [tailUnary, readUnary_exact.mpr rfl]

private def metadata (s : ScanState) : Word :=
  unary s.previous ++ unary s.nextLocal ++ unary s.absolute ++ s.labels

private theorem metadata_time : polyTime encode id metadata :=
  RetainedPair.reencode (fun s : ScanState =>
    (metadata s, separatePair (s.rest, separatePair (s.full, s.stream))))
    (fun _ => rfl) (fun _ => rfl) firstTime

private theorem previous_time : polyTime encode id (fun s => unary s.previous) := by
  apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_
    (polyTime_comp metadata_time DomainHeader.unaryPrefixTime)
  intro s
  simpa only [metadata, Function.comp_apply, id_eq, List.append_assoc] using
    (headUnary_encode s.previous (unary s.nextLocal ++ unary s.absolute ++ s.labels)).symm

private theorem metaTail_time :
    polyTime encode id (fun s => unary s.nextLocal ++ unary s.absolute ++ s.labels) := by
  apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_
    (polyTime_comp metadata_time tailUnary_time)
  intro s
  simpa only [metadata, Function.comp_apply, id_eq, List.append_assoc] using
    (tailUnary_encode s.previous (unary s.nextLocal ++ unary s.absolute ++ s.labels)).symm

private theorem nextLocal_time : polyTime encode id (fun s => unary s.nextLocal) := by
  apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_
    (polyTime_comp metaTail_time DomainHeader.unaryPrefixTime)
  intro s
  simpa only [Function.comp_apply, id_eq, List.append_assoc] using
    (headUnary_encode s.nextLocal (unary s.absolute ++ s.labels)).symm

private theorem metaLast_time : polyTime encode id (fun s => unary s.absolute ++ s.labels) := by
  apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_
    (polyTime_comp metaTail_time tailUnary_time)
  intro s
  simpa only [Function.comp_apply, id_eq, List.append_assoc] using
    (tailUnary_encode s.nextLocal (unary s.absolute ++ s.labels)).symm

private theorem absolute_time : polyTime encode id (fun s => unary s.absolute) := by
  apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_
    (polyTime_comp metaLast_time DomainHeader.unaryPrefixTime)
  intro s
  exact (headUnary_encode s.absolute s.labels).symm

private theorem labels_time : polyTime encode id labels := by
  apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_
    (polyTime_comp metaLast_time tailUnary_time)
  intro s
  exact (tailUnary_encode s.absolute s.labels).symm

private theorem right_time : polyTime encode separatePair
    (fun s => (s.rest, separatePair (s.full, s.stream))) :=
  RetainedPair.reencode (fun s : ScanState =>
    (metadata s, separatePair (s.rest, separatePair (s.full, s.stream))))
    (fun _ => rfl) (fun _ => rfl) RetainedPair.secondTime

private theorem rest_time : polyTime encode id rest := by
  have h := polyTime_comp right_time firstTime
  exact h

private theorem full_stream_time : polyTime encode separatePair (fun s => (s.full, s.stream)) :=
  RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp right_time RetainedPair.secondTime)

private theorem full_time : polyTime encode id full := by
  have h := polyTime_comp full_stream_time firstTime
  exact h

theorem stream_time : polyTime encode id stream := by
  have h := polyTime_comp full_stream_time RetainedPair.secondTime
  exact h

private def equalPrimeTag (w : Word) : Word :=
  [compareIdentifiers w == [true, false, true]]

private theorem equalPrimeTag_time : polyTime id id equalPrimeTag := by
  have h : polyTime id id (fun w : Word => [w == [true, false, true]]) := by
    apply RankSummary.finiteBitPolyTime 3 _ false
    intro w hw
    by_cases he : w = [true, false, true]
    · subst w
      simp at hw
    · simp [he]
  exact polyTime_comp (RetainedPair.forget FrameWordScans.compareIdentifiersTime) h

private theorem equalPrimeTag_encode (p q : Nat) :
    equalPrimeTag (unary p ++ unary q) = [decide (p = q)] := by
  have hq : readUnary (unary q) = some (q, []) :=
    readUnary_exact.mpr (List.append_nil _).symm
  unfold equalPrimeTag compareIdentifiers
  simp only [readUnary_exact.mpr rfl, hq, Option.bind_eq_bind, Option.bind_some, pure]
  cases h : compare p q with
  | lt => simp [FrameWordScansSpec.reply, FrameWordScansSpec.orderCode, ← Nat.compare_eq_eq, h]
  | eq => simp [FrameWordScansSpec.reply, FrameWordScansSpec.orderCode, ← Nat.compare_eq_eq, h]
  | gt => simp [FrameWordScansSpec.reply, FrameWordScansSpec.orderCode, ← Nat.compare_eq_eq, h]

private def primeWord (s : ScanState) : Word := DomainHeader.unaryPrefix s.labels
private def scalarWord (s : ScanState) : Word := DomainHeader.unaryPrefix s.rest

private theorem primeWord_time : polyTime encode id primeWord :=
  polyTime_comp labels_time DomainHeader.unaryPrefixTime

private theorem scalarWord_time : polyTime encode id scalarWord :=
  polyTime_comp rest_time DomainHeader.unaryPrefixTime

private def localWord (s : ScanState) : Word :=
  RetainedPair.selectPayload
    (unary s.nextLocal, equalPrimeTag (primeWord s ++ unary s.previous))

private theorem localWord_time : polyTime encode id localWord := by
  have hprev : polyTime encode id (fun s : ScanState => unary s.previous) := previous_time
  have hlocal : polyTime encode id (fun s : ScanState => unary s.nextLocal) := nextLocal_time
  have htest := polyTime_comp (catTime primeWord_time hprev) equalPrimeTag_time
  have h := polyTime_comp (RetainedPair.fanout hlocal htest) RetainedPair.selectPayloadTime
  exact h

private theorem localWord_encode (s : ScanState) (p : Nat) (tail : Word)
    (h : readUnary s.labels = some (p, tail)) :
    localWord s = unary (if p = s.previous then s.nextLocal else 0) := by
  unfold localWord primeWord DomainHeader.unaryPrefix
  simp only [h, Option.map_some, Function.comp_apply, Option.getD_some, equalPrimeTag_encode]
  by_cases e : p = s.previous <;> simp [RetainedPair.selectPayload, e, unary]

private def candidateArgument (s : ScanState) : Word :=
  primeWord s ++ localWord s ++ scalarWord s ++ unary s.absolute ++ s.full

private theorem candidateArgument_time : polyTime encode id candidateArgument := by
  have ha : polyTime encode id (fun s : ScanState => unary s.absolute) := absolute_time
  exact catTime (catTime (catTime (catTime primeWord_time localWord_time) scalarWord_time) ha) full_time

private def bodyOutput (move : Word → Word) (s : ScanState) : Word :=
  separatePair
    (primeWord s ++ (true :: localWord s) ++ unary (s.absolute + 1) ++ tailUnary s.labels,
    separatePair (tailUnary s.rest, separatePair (s.full, s.stream ++ move (candidateArgument s))))

private theorem bodyOutput_time {move : Word → Word} (hmove : polyTime id id move) :
    polyTime encode id (bodyOutput move) := by
  have incLocal := polyTime_comp localWord_time (prependTime [true])
  have ha : polyTime encode id (fun s : ScanState => unary s.absolute) := absolute_time
  have incAbs : polyTime encode id (fun s : ScanState => unary (s.absolute + 1)) := by
    apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_
      (polyTime_comp ha (prependTime [true]))
    intro s
    simp [unary, List.replicate_succ]
  have htLabels := polyTime_comp labels_time tailUnary_time
  have htRest := polyTime_comp rest_time tailUnary_time
  have hstream := catTime stream_time (polyTime_comp candidateArgument_time hmove)
  exact sepTime (catTime (catTime (catTime primeWord_time incLocal) incAbs) htLabels)
    (sepTime htRest (sepTime full_time hstream))

private def checkBody (move : Word → Word) (s : ScanState) : Word :=
  let w := bodyOutput move s
  let a := RetainedPair.selectPayload (w, optionalPair (splitUnaryWord s.labels))
  RetainedPair.selectPayload (a, optionalPair (splitUnaryWord s.rest))

private theorem checkBody_time {move : Word → Word} (hmove : polyTime id id move) :
    polyTime encode id (checkBody move) := by
  have hsplit : polyTime id id (fun w => optionalPair (splitUnaryWord w)) :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) splitUnaryWordTime
  have hl := polyTime_comp labels_time hsplit
  have ht := polyTime_comp rest_time hsplit
  have h₁ := polyTime_comp (RetainedPair.fanout (bodyOutput_time hmove) hl)
    RetainedPair.selectPayloadTime
  exact polyTime_comp (RetainedPair.fanout h₁ ht) RetainedPair.selectPayloadTime

/-- At a coordinate the checked scan reads its prime and old scalar,
updates both ordinals and charges the cost of appending all candidate records. -/
theorem step_time (m : Nat) {move : Word → Word} (hmove : polyTime id id move)
    (hm : ∀ (p i old a : Nat) (w : Word),
      move (unary p ++ unary i ++ unary old ++ unary a ++ w) = numericMoveStream m p i old a w) :
    polyTime encode encode (step m) := by
  have h := polyTime_comp (checkBody_time hmove) (ControlSummary.replyOr_polyTime (encode empty))
  apply RetainedPair.reencode (id : ScanState → ScanState) (fun _ => rfl) ?_ h
  intro s
  change (step m s).encode = ControlSummary.replyOr (encode empty) (checkBody move s)
  cases hp : readUnary s.labels with
  | none =>
    cases ho : readUnary s.rest with
    | none => simp [step, checkBody, hp, ho, splitUnaryWord, TimeModelSpec.optionalPair,
        RetainedPair.selectPayload, ControlSummary.replyOr]
    | some v =>
      obtain ⟨old, tail⟩ := v
      simp [step, checkBody, hp, ho, splitUnaryWord, TimeModelSpec.optionalPair,
        RetainedPair.selectPayload, ControlSummary.replyOr]
  | some x =>
    obtain ⟨p, labels⟩ := x
    cases ho : readUnary s.rest with
    | none => simp [step, checkBody, hp, ho, splitUnaryWord, TimeModelSpec.optionalPair,
        RetainedPair.selectPayload, ControlSummary.replyOr]
    | some y =>
      obtain ⟨old, tail⟩ := y
      simp only [step, checkBody, hp, ho, splitUnaryWord, TimeModelSpec.optionalPair,
        Option.map_some, RetainedPair.selectPayload, List.head?_cons, ite_true]
      simp only [bodyOutput, candidateArgument, primeWord, scalarWord, DomainHeader.unaryPrefix,
        tailUnary, hp, ho, Option.map_some, Function.comp_apply, Option.getD_some,
        localWord_encode s p labels hp, hm, encode, ControlSummary.replyOr]
      simp [TimeModelSpec.separatePair, List.isEmpty_iff, unary, List.replicate_succ]

end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords.ScanState

namespace TopicsUA.CSP.Runtime.AffineRecoveryMoveWords

open Affine
open MembershipQuerySpec (coordinates)
open TimeModelSpec (Word unary polyTime separatePair optionalPair)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev Layout := Nat × (Word × Word)

private def layoutWord (p : Layout) : Word := CountedWordLoop.encodeWith separatePair p

private def separateClock (p : Layout) : Word :=
  separatePair (unary p.1, separatePair p.2)

private theorem separateClockTime : polyTime layoutWord separateClock (id : Layout → Layout) := by
  have hstrip : polyTime optionalPair id (fun p => QueryDispatch.strip (optionalPair p)) :=
    RetainedPair.reencode optionalPair (fun _ => rfl) (fun _ => rfl) QueryDispatch.stripTime
  have h := polyTime_comp splitUnaryWordTime hstrip
  apply RetainedPair.reencode layoutWord (fun _ => rfl) ?_ h
  intro p
  have hp : splitUnaryWord (layoutWord p) = some (unary p.1, separatePair p.2) := by
    simp only [splitUnaryWord, layoutWord, CountedWordLoop.encodeWith, readUnary_exact.mpr rfl,
      Option.map_some]
  rw [Function.comp_apply, hp]
  rfl

private theorem startStateTime :
    polyTime separatePair ScanState.encode (fun (p : Word × Word) => ScanState.start p.1 p.2) := by
  have hlabels := ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)
  have hpoint := ScopeMask.pairSecond (id : Word → Word) (id : Word → Word)
  have hfront := polyTime_comp hlabels (prependTime (unary 0 ++ unary 0 ++ unary 0))
  have hempty : polyTime separatePair id (fun (_ : Word × Word) => ([] : Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) (constantTime [])
  have htail := RetainedPair.fanout hpoint hempty
  have hback := RetainedPair.fanout hpoint htail
  have h := RetainedPair.fanout hfront hback
  exact RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h

private theorem startLoopTime :
    polyTime layoutWord (CountedWordLoop.encodeWith ScanState.encode)
      (fun p => (p.1, ScanState.start p.2.1 p.2.2)) := by
  have hclk := ScopeMask.pairFirst unary separatePair
  have hin := polyTime_comp (ScopeMask.pairSecond unary separatePair) startStateTime
  have hboth := RetainedPair.fanout hclk hin
  have h := polyTime_comp separateClockTime (polyTime_comp hboth RetainedPair.concatTime)
  exact RetainedPair.reencode (id : Layout → Layout) (fun _ => rfl) (fun _ => rfl) h

private def scanOutput (m : Nat) (p : Layout) : Word :=
  let s := ScanState.start p.2.1 p.2.2
  ((ScanState.step m)^[p.1] s).stream

private theorem scanOutputTime (m : Nat)
    (hstep : polyTime ScanState.encode ScanState.encode (ScanState.step m))
    (hstream : polyTime ScanState.encode id ScanState.stream) :
    polyTime layoutWord id (scanOutput m) := by
  have h := polyTime_comp startLoopTime
    (CountedWordLoop.iterateEncodedTime hstep (ScanState.width m) (ScanState.iterateWidth m))
  exact polyTime_comp h hstream

private def markedLayout (p : Option Layout) : Word :=
  (p.map (fun q => true :: layoutWord q)).getD []

private def headerLayout (m : Nat) (w : Word) : Option Layout :=
  (MoveHeader.read m w).map fun (ps, point) => (ps.length, (ps.flatMap unary, point))

private theorem headerLayoutTime {m : Nat} (hm : 3 ≤ m) :
    polyTime id markedLayout (headerLayout m) := by
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ (MoveHeader.scan_time hm)
  intro w
  cases h : MoveHeader.read m w with
  | none => simp [MoveHeader.scan, markedLayout, headerLayout, h]
  | some r =>
    cases r
    simp [MoveHeader.scan, MoveHeader.layout, markedLayout, headerLayout, h,
      layoutWord, CountedWordLoop.encodeWith]

/-- Produce the ordered, counted replacement records with a total word routine. -/
def runMoves (m : Nat) (w : Word) : Word :=
  countStream (((headerLayout m (unpackTagged 7 w)).map (scanOutput m)).getD [])

theorem runMovesTime {m : Nat} (hm : 3 ≤ m) : polyTime id id (runMoves m) := by
  have hmove := concatAlternativesTime Candidate.candidateWord
    (Candidate.candidateWord_time splitUnaryWordTime) (List.range m)
  have hstep := ScanState.step_time m hmove (fun _ _ _ _ _ => rfl)
  have h := polyTime_comp (unpackTaggedTime 7) (headerLayoutTime hm)
  have hscan := RetainedPair.runOptional (scanOutputTime m hstep ScanState.stream_time)
  exact polyTime_comp (polyTime_comp h hscan) countStreamTime

theorem runMoves_valid {P : PrimeSpace} {m : Nat} (hv : BasicSpec.validArity P m) (t : P.Point) :
    runMoves m (AffineRecoveryMoveWordsSpec.input t) = AffineRecoveryMoveWordsSpec.encodeMoves t := by
  let ps := (coordinates P).map (fun c => c.1.val)
  let vals := (coordinates P).map (fun c => (t c.1 c.2).val)
  let a := FieldArithmeticSpec.encodeVector t
  let w := unary 7 ++ FieldArithmeticSpec.encodeSpace P ++ a
  have hread : MoveHeader.read m w = some (ps, a) := by
    simp only [w, List.append_assoc]
    exact MoveHeader.read_valid hv t
  unfold runMoves AffineRecoveryMoveWordsSpec.input
  rw [unpackTagged_pair]
  change countStream (((headerLayout m w).map (scanOutput m)).getD []) = _
  simp only [headerLayout, hread, Option.map_some, Option.getD_some, scanOutput]
  have ha : a = vals.flatMap unary := vector_as_values t
  have hlen : ps.length = vals.length := by simp [ps, vals]
  have he := ScanState.iterate_exact m ps vals hlen 0 0 0 a []
  simp only [List.nil_append] at he
  have hout : ((ScanState.step m)^[ps.length] (ScanState.start (ps.flatMap unary) a)).stream =
      FrameWordScans.recordStream (AffineRecoveryMoveWordsSpec.records t) := by
    simpa only [ScanState.start, ← ha] using he.trans (numericMoveStream_coordinates hv t)
  rw [hout]
  exact countStream_records _
  
theorem moveWords : AffineRecoveryMoveWordsSpec.MoveWords := by
  intro m hm
  exact ⟨runMoves m, runMovesTime hm, fun _ h t => runMoves_valid h t⟩

end TopicsUA.CSP.Runtime.AffineRecoveryMoveWords
