import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords

section Wire

open AffineRecoveryWordsSpec (Port encodeSelection portWord tagOption askInput PortWords)
open TimeModelSpec (Word pairWords unpairWords separatePair optionalPair polyTime)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)
open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

theorem portDone_time : polyTime id portWord Port.done :=
  reencode (eb := id) id (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [false])

theorem portSeed_time :
    polyTime separatePair portWord (fun p : Word × Word => Port.seed p.1 p.2) :=
  reencode id (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp TopicsUA.CSP.pairWords_polyTime
      (TableReplyParts.prependTime [true, false, false]))

theorem portAsk_time :
    polyTime askInput portWord
      (fun p : Option Word × (Word × Word) => Port.ask p.1 p.2.1 p.2.2) := by
  have packed : polyTime separatePair id (fun p : Word × Word => pairWords p.1 p.2) :=
    TopicsUA.CSP.pairWords_polyTime
  have step := RetainedPair.mapRightEncoded false separatePair
    (fun p : Word × Word => some p) (fun _ => rfl) packed
  have wire := polyTime_comp (polyTime_comp step packed)
    (TableReplyParts.prependTime [true, true])
  exact reencode (fun p : Option Word × (Word × Word) => (encodeSelection p.1, p.2))
    (fun _ => rfl) (fun _ => rfl) wire

theorem portScalar_time :
    polyTime separatePair portWord (fun p : Word × Word => Port.scalar p.1 p.2) :=
  reencode id (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp TopicsUA.CSP.pairWords_polyTime
      (TableReplyParts.prependTime [true, false, true]))

theorem portWords : PortWords :=
  ⟨portDone_time, portSeed_time, portAsk_time, portScalar_time,
    TopicsUA.CSP.pairWords_polyTime, TopicsUA.CSP.unpairWords_polyTime,
    TopicsUA.CSP.unpairWords_pair⟩

private def prefixLookup (tag seen : Word) : Option Word :=
  if seen = tag then some [] else none

/-- Remove a fixed port tag and keep the payload, including a successful empty payload. -/
def stripWirePrefix (tag input : Word) : Option Word :=
  (BoundedPrefix.read tag.length (prefixLookup tag) input).map Prod.snd

theorem stripWirePrefix_time (tag : Word) :
    polyTime id tagOption (stripWirePrefix tag) := by
  have h := BoundedPrefix.time tag.length 0 (prefixLookup tag) (by
    intro seen answer _ h
    by_cases he : seen = tag
    · simpa [prefixLookup, he] using congrArg (fun a : Option Word => (a.getD []).length) h.symm
    · simp [prefixLookup, he] at h)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  unfold stripWirePrefix BoundedPrefix.reply
  cases hread : BoundedPrefix.read tag.length (prefixLookup tag) w with
  | none => simp [hread, tagOption]
  | some p =>
    obtain ⟨answer, tail⟩ := p
    obtain ⟨used, _, _, hfound⟩ := BoundedPrefix.read_sound hread
    by_cases he : used = tag
    · simp [prefixLookup, he] at hfound
      subst answer
      simp [hread, tagOption]
    · simp [prefixLookup, he] at hfound

theorem stripWirePrefix_exact (tag input payload : Word) :
    stripWirePrefix tag input = some payload ↔ input = tag ++ payload := by
  constructor
  · intro h
    obtain ⟨p, hp, htail⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨answer, tail⟩ := p
    obtain ⟨used, _, hin, hfound⟩ := BoundedPrefix.read_sound hp
    change tail = payload at htail
    have he : used = tag := by
      by_contra hn
      simp [prefixLookup, hn] at hfound
    simpa [he, htail] using hin
  · rintro rfl
    unfold stripWirePrefix
    rw [BoundedPrefix.read_complete (used := tag) (tail := payload) (answer := [])
      le_rfl (by simp [prefixLookup]) (by
        intro seen _ hne
        simp [prefixLookup, hne])]
    rfl

end Wire

namespace UnaryFields

open TimeModelSpec (Word unary readUnary readList optionalPair separatePair polyTime)
open FrameWordScansSpec
open Function (update)
open Turing
open Polynomial (C X)
set_option backward.isDefEq.respectTransparency false
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private unary_prefix_runs readUnary_none_word from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

/-- Read a front of exactly n complete unary records. Payload bits are retained
in their original order and a short input fails. -/
abbrev split : Nat → Word → Option (Word × Word) := AffineRecoveryWordsSpec.UnaryFields.split

abbrev splitInput : Word → Option (Word × Word) := AffineRecoveryWordsSpec.UnaryFields.splitInput

theorem split_readList (n : Nat) (input : Word) :
    split n input = (readList readUnary n input).map (fun (values, tail) =>
      (values.flatMap unary, tail)) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    simp only [split, AffineRecoveryWordsSpec.UnaryFields.split, readList]
    cases h : readUnary input with
    | none => rfl
    | some v =>
      obtain ⟨a, tail⟩ := v
      simp only [Option.bind_eq_bind, Option.bind_some, ih]
      cases readList readUnary n tail with
      | none => rfl
      | some v => obtain ⟨xs, suffix⟩ := v; rfl

private inductive Stack
  | input | count | rev | tail | output
  deriving DecidableEq, Fintype

private inductive Label
  | start | increment | count | copy | one | zero
  | reverseTail | emitTail | tagTail | emitPrefix | tag
  | badCount | badPrefix | halt
  deriving Fintype

private def code : Label → Instruction Stack Label
  | .start => .pop .input (unaryNext .increment .count .badCount)
  | .increment => .push .count true .start
  | .count => .pop .count (fun bit => if bit.isSome then .copy else .reverseTail)
  | .copy => .pop .input (unaryNext .one .zero .badCount)
  | .one => .push .rev true .copy
  | .zero => .push .rev false .count
  | .reverseTail => .transfer .input .tail (by decide) .emitTail
  | .emitTail => .transfer .tail .output (by decide) .tagTail
  | .tagTail => .push .output false .emitPrefix
  | .emitPrefix => .tagTransfer .rev .output (by decide) .tag
  | .tag => .push .output true .halt
  | .badCount => .discard .count .badPrefix
  | .badPrefix => .discard .rev .halt
  | .halt => .stop

private def stack (input count rev tail output : Word) : Stack → Word
  | .input => input
  | .count => count
  | .rev => rev
  | .tail => tail
  | .output => output

@[local simp] private theorem setInput (i c r t o w : Word) :
    update (stack i c r t o) .input w = stack w c r t o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setCount (i c r t o w : Word) :
    update (stack i c r t o) .count w = stack i w r t o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setRev (i c r t o w : Word) :
    update (stack i c r t o) .rev w = stack i c w t o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setTail (i c r t o w : Word) :
    update (stack i c r t o) .tail w = stack i c r w o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setOutput (i c r t o w : Word) :
    update (stack i c r t o) .output w = stack i c r t w := by
  funext k; cases k <;> rfl

private abbrev cfg (l : Label) (v : Option Bool) (i c r t o : Word) : Config Stack Label :=
  ⟨some l, v, stack i c r t o⟩

private abbrev finished (out : Word) : Config Stack Label :=
  ⟨none, none, stack [] [] [] [] out⟩

private def result (rev : Word) (out : Option (Word × Word)) : Word :=
  optionalPair (out.map (fun (front, tail) => (rev.reverse ++ front, tail)))

private theorem reject (count rev : Word) :
    Runs code (cfg .badCount none [] count rev [] []) (finished [])
      (count.length + rev.length + 3) := by
  have h₁ := discard_runs code .badCount .badPrefix .count rfl
    (stack [] count rev [] []) none
  have h₂ := discard_runs code .badPrefix .halt .rev rfl (stack [] [] rev [] []) none
  have hh : ExactRuns code (cfg .halt none [] [] [] [] []) (finished []) 1 :=
    ExactRuns.one rfl
  simp only [stack, setCount, setRev] at h₁ h₂
  exact ((h₁.append h₂).append hh).bounded (by omega)

private theorem accept (input rev : Word) :
    Runs code (cfg .reverseTail none input [] rev [] []) (finished (result rev (some ([], input))))
      (2 * input.length + rev.length + 6) := by
  have h₁ := transfer_runs code .reverseTail .emitTail .input .tail (by decide) rfl
    (stack input [] rev [] []) none
  have h₂ := transfer_runs code .emitTail .tagTail .tail .output (by decide) rfl
    (stack [] [] rev input.reverse []) none
  have h₃ : ExactRuns code (cfg .tagTail none [] [] rev [] input)
      (cfg .emitPrefix none [] [] rev [] (false :: input)) 1 :=
    ExactRuns.one (by simp [compile, code, stack])
  have h₄ := tagTransfer_runs code .emitPrefix .tag .rev .output (by decide) rfl
    (stack [] [] rev [] (false :: input)) none
  simp only [stack, setInput, setRev, setTail, setOutput, List.append_nil,
    List.reverse_reverse, List.length_reverse] at h₁ h₂ h₄
  have h₅ : ExactRuns code
      (cfg .tag none [] [] [] [] (separatePair (rev.reverse, input)))
      (cfg .halt none [] [] [] [] (true :: separatePair (rev.reverse, input))) 1 :=
    ExactRuns.one (by simp [compile, code, stack])
  have h₆ : ExactRuns code
      (cfg .halt none [] [] [] [] (true :: separatePair (rev.reverse, input)))
      (finished (true :: separatePair (rev.reverse, input))) 1 := ExactRuns.one rfl
  have hr : result rev (some ([], input)) = true :: separatePair (rev.reverse, input) := by
    simp only [result, Option.map_some, TimeModelSpec.optionalPair, List.append_nil]
  rw [hr]
  exact (((((h₁.append h₂).append h₃).append h₄).append h₅).append h₆).bounded (by omega)

private theorem scan (n : Nat) (input rev : Word) (v : Option Bool) :
    Runs code (cfg .count v input (List.replicate n true) rev [] [])
      (finished (result rev (split n input))) (5 * input.length + n + rev.length + 7) := by
  induction n generalizing input rev v with
  | zero =>
    have hs : Runs code (cfg .count v input [] rev [] [])
        (cfg .reverseTail none input [] rev [] []) 1 :=
      Runs.one (by simp [compile, code, stack])
    exact (hs.append (accept input rev)).mono (by omega)
  | succ n ih =>
    let index := List.replicate n true
    have hs : Runs code (cfg .count v input (true :: index) rev [] [])
        (cfg .copy (some true) input index rev [] []) 1 :=
      Runs.one (by simp [compile, code, stack])
    cases h : readUnary input with
    | none =>
      have he := readUnary_none_word input h
      have hc := unary_prefix_runs code .input .rev (by decide) .copy .one .zero .badCount
        rfl rfl (stack input index rev [] []) (some true) input.length []
      simp only [setInput, setRev, stack, List.append_nil, ← he, ite_self] at hc
      have hz : Runs code (cfg .copy (some true) [] index (input ++ rev) [] [])
          (cfg .badCount none [] index (input ++ rev) [] []) 1 :=
        Runs.one (by simp [compile, code, stack, unaryNext])
      simp only [split, AffineRecoveryWordsSpec.UnaryFields.split, h, Option.bind_eq_bind,
        Option.bind_none, result, Option.map_none, optionalPair, List.replicate_succ]
      exact (((hs.append hc).append hz).append (reject index (input ++ rev))).mono
        (by simp only [index, List.length_append, List.length_replicate]; omega)
    | some aRest =>
      obtain ⟨a, rest⟩ := aRest
      have he : List.replicate a true ++ false :: rest = input := by
        rw [readUnary_exact.mp h]
        simp [unary]
      have hc := unary_prefix_runs code .input .rev (by decide) .copy .one .zero .badCount
        rfl rfl (stack input index rev [] []) (some true) a (false :: rest)
      simp only [setInput, setRev, stack, he, ite_self] at hc
      let ext := false :: (List.replicate a true ++ rev)
      have hz : Runs code (cfg .copy (some true) (false :: rest) index
          (List.replicate a true ++ rev) [] [])
          (cfg .zero (some false) rest index (List.replicate a true ++ rev) [] []) 1 :=
        Runs.one (by simp [compile, code, stack, unaryNext])
      have hq : Runs code (cfg .zero (some false) rest index (List.replicate a true ++ rev) [] [])
          (cfg .count (some false) rest index ext [] []) 1 :=
        Runs.one (by simp [compile, code, stack, ext])
      have hext : ext.reverse = rev.reverse ++ unary a := by
        simp [ext, unary, List.reverse_cons, List.reverse_append, List.append_assoc]
      have hresult : result ext (split n rest) = result rev (split (n+1) input) := by
        cases hn : split n rest with
        | none => simp [result, split, AffineRecoveryWordsSpec.UnaryFields.split, h, hn]
        | some p =>
          obtain ⟨front, suffix⟩ := p
          simp [result, split, AffineRecoveryWordsSpec.UnaryFields.split, h, hn, hext, List.append_assoc]
      have hlen := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_replicate] at hlen
      rw [← hresult, List.replicate_succ]
      exact ((((hs.append hc).append hz).append hq).append (ih rest ext (some false))).mono
        (by simp only [ext, List.length_cons, List.length_append, List.length_replicate]; omega)

private theorem allRuns (input : Word) :
    Runs code (cfg .start none input [] [] [] []) (finished (optionalPair (splitInput input)))
      (7 * input.length + 10) := by
  have hs := FrameWordScansSpec.readUnary_runs code .input .count (by decide)
    .start .increment .count .badCount rfl rfl (stack input [] [] [] []) none input
  cases h : readUnary input with
  | none =>
    simp only [h, stack, setInput, setCount, List.append_nil] at hs
    simp only [splitInput, AffineRecoveryWordsSpec.UnaryFields.splitInput, h, Option.bind_eq_bind,
      Option.bind_none, optionalPair]
    exact (hs.append (reject (List.replicate input.length true) [])).mono
      (by simp only [List.length_nil, List.length_replicate]; omega)
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [h, stack, setInput, setCount, List.append_nil] at hs
    have hlen := congrArg List.length (readUnary_exact.mp h)
    simp only [unary, List.length_append, List.length_replicate, List.length_singleton] at hlen
    have hi := (hs.append (scan n rest [] (some false))).mono
      (m := 7 * input.length + 10) (by simp only [List.length_nil]; omega)
    simpa [splitInput, AffineRecoveryWordsSpec.UnaryFields.splitInput, h, result] using hi

/-- A total finite-alphabet split including every consumed unary bit, the
reversal of the remaining word, and the copy into the output record. -/
theorem splitInput_time : polyTime id id (optionalPair ∘ splitInput) := by
  let tm := machine code .input .output .start
  apply words_polyTime_of_runs code .input .output .start (C 7 * X + C 10)
  intro input
  have hi : initList tm input = cfg .start none input [] [] [] [] := by
    unfold initList
    congr 1
    funext k
    change Stack at k
    cases k <;> rfl
  have ho (out : Word) : haltList tm out = finished out := by
    unfold haltList
    congr 1
    funext k
    change Stack at k
    cases k <;> rfl
  rw [hi, ho]
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Function.comp_apply] using allRuns input

theorem split_preserves {n : Nat} {input front tail : Word}
    (h : split n input = some (front, tail)) : input = front ++ tail := by
  induction n generalizing input front tail with
  | zero =>
    have he : some ([], input) = some (front, tail) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    rfl
  | succ n ih =>
    change (readUnary input).bind (fun (a, rest) =>
      (split n rest).bind (fun (mid, endWord) =>
        some (unary a ++ mid, endWord))) = some (front, tail) at h
    obtain ⟨⟨a, rest⟩, hr, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨mid, endWord⟩, hm, he⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    rw [readUnary_exact.mp hr, ih hm, List.append_assoc]

end UnaryFields

namespace ScalarClosure

open TimeModelSpec (Word unary readUnary optionalPair separatePair polyTime)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)

open private TableReplyParts.prependTime TableReplyParts.constantTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Drop the first bit of a raw word in polynomial bit time. -/
theorem tail_time : polyTime (id : Word → Word) id List.tail := by
  let lookup : Word → Option Word
    | [_] => some []
    | _ => none
  have ht : polyTime (id : Word → Word) id (BoundedPrefix.reply 1 lookup) :=
    BoundedPrefix.time 1 0 lookup (fun seen answer _ h => by
      cases seen with
      | nil => contradiction
      | cons b tail =>
        cases tail with
        | nil => cases h; rfl
        | cons => contradiction)
  have hid : polyTime (id : Word → Word) id id :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have h := polyTime_comp ht
    (polyTime_comp RetainedPair.duplicateTime
      (polyTime_comp (RetainedPair.mapRight true hid) RetainedPair.secondTime))
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  cases w <;> rfl


namespace UnaryPolynomial

set_option backward.isDefEq.respectTransparency false

def bits (n : Nat) : Word := List.replicate n true

section LengthScanner

open Turing FrameWordScansSpec
open Function (update)

private inductive Stack
  | input | output
  deriving DecidableEq, Fintype

private inductive Label
  | scan | tick | halt
  deriving Fintype

private def code : Label → Instruction Stack Label
  | .scan => .pop .input (fun b => if b.isSome then .tick else .halt)
  | .tick => .push .output true .scan
  | .halt => .stop

private def mem (input output : Word) : Stack → Word
  | .input => input
  | .output => output

@[local simp] private theorem putInput (i o w : Word) :
    update (mem i o) .input w = mem w o := by
  funext k; cases k <;> rfl

@[local simp] private theorem putOutput (i o w : Word) :
    update (mem i o) .output w = mem i w := by
  funext k; cases k <;> rfl

private abbrev cfg (l : Option Label) (reg : Option Bool) (i o : Word) : Config Stack Label :=
  ⟨l, reg, mem i o⟩

private theorem scan (input output : Word) (reg : Option Bool) :
    Runs code (cfg (some .scan) reg input output)
      (cfg none none [] (bits input.length ++ output)) (2 * input.length + 2) := by
  induction input generalizing output reg with
  | nil =>
    have hs : Runs code (cfg (some .scan) reg [] output) (cfg (some .halt) none [] output) 1 :=
      Runs.one (by simp [compile, code, mem])
    have hh : Runs code (cfg (some .halt) none [] output) (cfg none none [] output) 1 :=
      Runs.one rfl
    simpa [bits] using hs.append hh
  | cons b rest ih =>
    have hs : Runs code (cfg (some .scan) reg (b :: rest) output)
        (cfg (some .tick) (some b) rest output) 1 :=
      Runs.one (by simp [compile, code, mem])
    have ht : Runs code (cfg (some .tick) (some b) rest output)
        (cfg (some .scan) (some b) rest (true :: output)) 1 :=
      Runs.one (by simp [compile, code, mem])
    have hr := ((hs.append ht).append (ih (true :: output) (some b)))
    rw [List.length_cons, show bits (rest.length + 1) = bits rest.length ++ [true] by
      simp [bits, List.replicate_succ']]
    simp only [List.append_assoc, List.singleton_append]
    exact hr.mono (by omega)

theorem lengthBits_time : polyTime (id : Word → Word) id (fun w => bits w.length) := by
  let tm := machine code .input .output .scan
  apply words_polyTime_of_runs code .input .output .scan
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
  intro w
  have hi : initList tm w = cfg (some .scan) none w [] := by
    unfold initList
    congr 1
    funext k
    change Stack at k
    cases k <;> rfl
  have ho (out : Word) : haltList tm out = cfg none none [] out := by
    unfold haltList
    congr 1
    funext k
    change Stack at k
    cases k <;> rfl
  change Runs code (initList tm w) (haltList tm (bits w.length)) _
  rw [hi, ho]
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    List.append_nil] using scan w [] none

end LengthScanner

theorem strip_time : polyTime unary bits (id : Nat → Nat) := by
  have h := polyTime_comp tail_time lengthBits_time
  apply reencode unary (fun _ => rfl) ?_ h
  intro n
  simp only [id_eq, Function.comp_apply]
  have ht : (unary n).tail.length = n := by
    cases n <;> simp [unary, List.replicate_succ]
  rw [ht]

theorem addDelimiter_time : polyTime bits unary (id : Nat → Nat) := by
  have h : polyTime (id : Word → Word) id id :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have h' := polyTime_comp
    (RetainedPair.fanout h (TableReplyParts.constantTime [false]))
    RetainedPair.concatTime
  exact reencode bits (fun _ => rfl) (fun _ => rfl) h'

private theorem bits_length (n : Nat) : (bits n).length = n := by simp [bits]

private theorem add_bits (a b : Nat) : bits a ++ bits b = bits (a + b) := by
  rw [bits, bits, bits, List.replicate_add]

private def addSetting (p : Nat × Nat) : Word := separatePair (bits p.1, bits p.2)

private theorem plus_time : polyTime addSetting bits (fun p => p.1 + p.2) :=
  reencode (fun p : Nat × Nat => (bits p.1, bits p.2)) (fun _ => rfl)
    (fun p => (add_bits p.1 p.2).symm) RetainedPair.concatTime

private def repeatBits (p : Word × Word) : Word × Word := (p.1, p.1 ++ p.2)

private theorem repeatBits_time : polyTime separatePair separatePair repeatBits := by
  have first : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ fun p : Word × Word => (p.2, p.1)) from
      polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  have h := RetainedPair.fanout first RetainedPair.concatTime
  exact reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h

private theorem repeatBits_fst (p : Word × Word) (n : Nat) :
    (repeatBits^[n] p).1 = p.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', repeatBits, ih]

private theorem repeatBits_length (p : Word × Word) (n : Nat) :
    (repeatBits^[n] p).2.length = p.1.length * n + p.2.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', repeatBits]
    simp only [List.length_append, repeatBits_fst, ih, Nat.mul_succ]
    omega

private theorem repeatBits_iterate :
    polyTime (CountedWordLoop.encodeWith separatePair) separatePair
      (fun p : Nat × (Word × Word) => repeatBits^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime repeatBits_time
    (Polynomial.X ^ 2 + Polynomial.X)
  intro n p i hi
  let w := CountedWordLoop.encodeWith separatePair (n, p)
  have hw : w.length = n + 1 + (2 * p.1.length + 1 + p.2.length) := by
    change (unary n ++ separatePair p).length = _
    rw [List.length_append, show separatePair p = separatePair (p.1,p.2) from by cases p; rfl,
      TopicsUA.CSP.separatePair_length]
    simp [unary]
  have hi' : i ≤ w.length := by omega
  have hp : p.1.length ≤ w.length := by omega
  have hm := Nat.mul_le_mul hp hi'
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  change (separatePair (repeatBits^[i] p)).length ≤ w.length ^ 2 + w.length
  rw [pow_two, show separatePair (repeatBits^[i] p) = separatePair
    ((repeatBits^[i] p).1, (repeatBits^[i] p).2) from rfl, TopicsUA.CSP.separatePair_length,
    repeatBits_fst, repeatBits_length]
  omega

private def mulSetting (p : Nat × Nat) : Word := separatePair (unary p.1, bits p.2)

private theorem mulPrepare_time :
    polyTime mulSetting (CountedWordLoop.encodeWith separatePair)
      (fun p : Nat × Nat => (p.1, bits p.2, [])) := by
  have hfirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ fun p : Word × Word => (p.2, p.1)) from
      polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  have hout : polyTime (id : Word → Word) separatePair (fun w => (w, ([] : Word))) := by
    have hid : polyTime (id : Word → Word) id id :=
      polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
    exact RetainedPair.fanout hid (TableReplyParts.constantTime [])
  have h := polyTime_comp (RetainedPair.fanout hfirst
    (polyTime_comp RetainedPair.secondTime hout)) RetainedPair.concatTime
  exact reencode (fun p : Nat × Nat => (unary p.1, bits p.2)) (fun _ => rfl)
    (fun _ => rfl) h

private theorem repeatBits_value (a b d : Nat) :
    (repeatBits^[a] (bits b, bits d)).2 = bits (b * a + d) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', repeatBits]
    simp only [repeatBits_fst, ih, add_bits, Nat.mul_succ]
    congr 1
    omega

private theorem mult_time : polyTime mulSetting bits (fun p => p.1 * p.2) := by
  have h := polyTime_comp (polyTime_comp mulPrepare_time repeatBits_iterate) RetainedPair.secondTime
  apply reencode (id : Nat × Nat → Nat × Nat) (fun _ => rfl) ?_ h
  intro p
  change bits (p.1 * p.2) = (repeatBits^[p.1] (bits p.2, [])).2
  rw [show ([] : Word) = bits 0 from rfl, repeatBits_value, Nat.add_zero, Nat.mul_comm]

private theorem mult_bits_time : polyTime addSetting bits (fun p => p.1 * p.2) := by
  have h := RetainedPair.mapLeft (f := fun w => w ++ [false]) (by
    have hid : polyTime (id : Word → Word) id id :=
      polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
    exact polyTime_comp
      (RetainedPair.fanout hid (TableReplyParts.constantTime [false]))
      RetainedPair.concatTime)
  have hh : polyTime addSetting mulSetting (id : Nat × Nat → Nat × Nat) :=
    reencode (fun p : Nat × Nat => (bits p.1, bits p.2)) (fun _ => rfl) (fun _ => rfl) h
  exact polyTime_comp hh mult_time

private theorem combine_time {f g : Nat → Nat} (hf : polyTime bits bits f)
    (hg : polyTime bits bits g) (op : Nat × Nat → Nat)
    (ho : polyTime addSetting bits op) :
    polyTime bits bits (fun n => op (f n, g n)) := by
  have h : polyTime bits addSetting (fun n => (f n, g n)) :=
    reencode (id : Nat → Nat) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)
  exact polyTime_comp h ho

private theorem power_time (k : Nat) : polyTime bits bits (fun n => n ^ k) := by
  induction k with
  | zero =>
    exact reencode bits (fun _ => rfl) (fun _ => rfl)
      (TableReplyParts.constantTime (bits 1))
  | succ k ih =>
    have hid : polyTime bits bits (id : Nat → Nat) :=
      ⟨Turing.idComputableInPolyTime bits, ⟨fun _ => Bool.fintype⟩⟩
    simpa only [pow_succ, id_eq] using combine_time ih hid _ mult_bits_time

private theorem eval_bits_time (p : Polynomial Nat) :
    polyTime bits bits p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using combine_time hp hq _ plus_time
  | monomial k a =>
    have ha : polyTime bits bits (fun _ : Nat => a) :=
      reencode bits (fun _ => rfl) (fun _ => rfl)
        (TableReplyParts.constantTime (bits a))
    simpa only [Polynomial.eval_monomial] using combine_time ha (power_time k) _ mult_bits_time

theorem eval_time (p : Polynomial Nat) :
    polyTime unary unary p.eval :=
  polyTime_comp (polyTime_comp strip_time (eval_bits_time p)) addDelimiter_time

end UnaryPolynomial

abbrev unarySplitWord : Option (Nat × Word) → Word := AffineRecoveryWordsSpec.unarySplitWord

theorem readUnary_time : polyTime id unarySplitWord readUnary := by
  have pre : polyTime id id (fun w => unary 1 ++ w) := TableReplyParts.prependTime _
  have h := polyTime_comp pre UnaryFields.splitInput_time
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  simp only [unarySplitWord, AffineRecoveryWordsSpec.unarySplitWord, Function.comp_apply,
    UnaryFields.splitInput, AffineRecoveryWordsSpec.UnaryFields.splitInput, readUnary_encode,
    Option.bind_eq_bind, Option.bind_some, id_eq]
  cases hn : readUnary w with
  | none => simp [AffineRecoveryWordsSpec.UnaryFields.split, hn]
  | some q => obtain ⟨n, rest⟩ := q; simp [AffineRecoveryWordsSpec.UnaryFields.split, hn]

end ScalarClosure

namespace Entry

open Affine Affine.BasicSpec ScopedFieldWords
open AffineRecoveryWordsSpec
open FieldArithmeticSpec (Request encodeList encodeSpace encodeVector)
open TimeModelSpec (Word unary readUnary readList separatePair optionalPair unpairWords pairWords polyTime)

open private readSeedDimension readSeedDimension_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private StackProgram.Code.polyTime StackProgram.seedReader StackProgram.seedReader_run
  StackProgram.seedReaderBudget StackProgram.markedDimension
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private SeedMachineComposition.SeedStacks SeedMachineComposition.seedCleanupKeys
  SeedMachineComposition.seedCleanupKeys_mem SeedMachineComposition.seedDimensionOf_seedPayload
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private SeedWriter.Stack SeedHeader SeedHeaderControl headerSlot entrySlot entryRegisters
  HeaderEntry.EntryRegister HeaderEntry.readHeaderEntries HeaderEntry.readHeaderEntries_middle
  HeaderEntry.headerBudget HeaderEntry.seedPayload
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

/-- Stop the checked field header scanner before it regenerates any seed rows.
The successful result contains a marker followed by the dimension tally. -/
def dimensionWord (m : Nat) (input : Word) : Word :=
  StackProgram.markedDimension (readSeedDimension m input)

theorem dimensionWord_time {m : Nat} (hm : 3 ≤ m) : polyTime id id (dimensionWord m) := by
  let input := headerSlot SeedHeaderControl.input
  let count := headerSlot SeedHeaderControl.count
  let error := entrySlot HeaderEntry.EntryRegister.error
  let total := entrySlot HeaderEntry.EntryRegister.total
  let middle := HeaderEntry.readHeaderEntries entryRegisters m (.inl input) (.inl count)
  let keys := SeedMachineComposition.seedCleanupKeys SeedHeader
  let code := StackProgram.seedReader (.inl input) (.inl count) (.inl error) (.inl total)
    (.inr SeedWriter.Stack.left) keys middle
  apply StackProgram.Code.polyTime code (.inl input) (.inr SeedWriter.Stack.left) id id _
    (StackProgram.seedReaderBudget HeaderEntry.headerBudget keys.length + 1)
  intro w
  obtain ⟨steps, hle, hrun⟩ := StackProgram.seedReader_run
    (.inl input) (.inl count) (.inl error) (.inl total) (.inr SeedWriter.Stack.left) keys middle
    (by decide) (by decide) (by decide) (by simp) (by simp) (by simp) (by simp)
    (SeedMachineComposition.seedCleanupKeys_mem SeedHeader) HeaderEntry.headerBudget
    (HeaderEntry.seedPayload m) (fun n w N hN =>
      HeaderEntry.readHeaderEntries_middle entryRegisters (.inl input) (.inl count)
        (.inr SeedWriter.Stack.left) (by decide) (by decide)
        (fun i h => by simp [entryRegisters, input, headerSlot, entrySlot] at h)
        (fun i h => by simp [entryRegisters, count, headerSlot, entrySlot] at h)
        (fun i h => by simp [entryRegisters] at h) hm n w N hN) w
  rw [SeedMachineComposition.seedDimensionOf_seedPayload] at hrun
  exact ⟨steps, by simpa only [Polynomial.eval_add, Polynomial.eval_one, id_eq] using
    Nat.add_le_add_right hle 1, hrun⟩

theorem dimensionWord_header {P : PrimeSpace} {m : Nat} (valid : validArity P m) :
    dimensionWord m (unary 9 ++ encodeSpace P) =
      false :: List.replicate (Fintype.card P.Coordinate) false := by
  have he : readSeedDimension m (unary 9 ++ encodeSpace P) =
      some (Fintype.card P.Coordinate) := readSeedDimension_exact.mpr ⟨P, valid.2, rfl, rfl⟩
  simp [dimensionWord, he, StackProgram.markedDimension]


open FrameEncoding
open FrameEncoding.RetainedPair (reencode fanout)
open FrameWordScans (polyTime_comp)

open private TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private encodeVector_flat from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

def ordinaryDimension (m : Nat) (w : Word) : Word :=
  DomainHeader.unaryPrefix
    (QueryDispatch.strip (pairWords (dimensionWord m (unary 9 ++ w)) []))

theorem ordinaryDimension_time {m : Nat} (hm : 3 ≤ m) :
    polyTime id id (ordinaryDimension m) := by
  have h := polyTime_comp (TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime (unary 9))
    (dimensionWord_time hm)
  have hf := polyTime_comp h RetainedPair.frameReportTime
  have hs := polyTime_comp hf QueryDispatch.stripTime
  exact polyTime_comp hs DomainHeader.unaryPrefixTime

theorem ordinaryDimension_encode {m : Nat} {P : PrimeSpace} (hP : validArity P m) :
    ordinaryDimension m (encodeSpace P) = unary (Fintype.card P.Coordinate) := by
  unfold ordinaryDimension
  rw [dimensionWord_header hP]
  let n := Fintype.card P.Coordinate
  have hpair : pairWords (false :: List.replicate n false) [] =
      true :: (unary n ++ false :: List.replicate n false) := by
    simp [TimeModelSpec.pairWords, unary, List.replicate_succ, List.append_assoc]
  rw [hpair]
  change ((readUnary (unary n ++ false :: List.replicate n false)).map (unary ∘ Prod.fst)).getD [] = _
  rw [readUnary_encode]
  rfl

theorem splitTime : polyTime id optionalPair UnaryFields.splitInput :=
  reencode (f := optionalPair ∘ UnaryFields.splitInput) (g := UnaryFields.splitInput) id
    (fun _ => rfl) (fun _ => rfl) UnaryFields.splitInput_time

theorem split_fields (xs : List Nat) (tail : Word) :
    UnaryFields.split xs.length (xs.flatMap unary ++ tail) = some (xs.flatMap unary, tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [UnaryFields.split, AffineRecoveryWordsSpec.UnaryFields.split, List.append_assoc, readUnary_encode, ih]

private theorem firstProjection : polyTime separatePair id (Prod.fst : (Word × Word) → Word) :=
  ScopeMask.pairFirst id id

private theorem optionalFirstProjection :
    polyTime optionalPair tagOption (Option.map (Prod.fst : (Word × Word) → Word)) :=
  reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
    (RetainedPair.mapOptionalTime firstProjection)

/-- The layout is supplied as a unary dimension. Return one vector's unchanged
scalar bits and the untouched suffix of the seed payload. -/
def splitPoint (dimension payload : Word) : Option (Word × Word) :=
  UnaryFields.splitInput (DomainHeader.unaryPrefix dimension ++ payload)

theorem splitPoint_time :
    polyTime separatePair optionalPair (fun p : Word × Word => splitPoint p.1 p.2) := by
  have hc := polyTime_comp (RetainedPair.mapLeft DomainHeader.unaryPrefixTime)
    RetainedPair.concatTime
  exact polyTime_comp hc splitTime

private theorem splitPoint_supply {dimension payload point tail : Word}
    (h : splitPoint dimension payload = some (point, tail)) :
    tail.length ≤ payload.length ∧ point.length ≤ payload.length := by
  unfold splitPoint DomainHeader.unaryPrefix at h
  cases hd : readUnary dimension with
  | none =>
    simp only [hd, Option.map_none, Option.getD_none, List.nil_append] at h
    unfold UnaryFields.splitInput AffineRecoveryWordsSpec.UnaryFields.splitInput at h
    obtain ⟨⟨d, rest⟩, hr, hs⟩ := Option.bind_eq_some_iff.mp h
    rw [readUnary_exact.mp hr, UnaryFields.split_preserves hs]
    simp only [List.length_append]
    omega
  | some p =>
    obtain ⟨d, rest⟩ := p
    simp only [hd, Option.map_some, Option.getD_some, Function.comp_apply] at h
    have hs : UnaryFields.split d payload = some (point, tail) := by
      simpa only [UnaryFields.splitInput, AffineRecoveryWordsSpec.UnaryFields.splitInput, readUnary_encode, Option.bind_eq_bind,
        Option.bind_some] using h
    rw [UnaryFields.split_preserves hs]
    simp only [List.length_append]
    omega

private theorem splitPoint_bound (dimension payload point tail : Word)
    (h : splitPoint dimension payload = some (point, tail)) :
    tail.length ≤ payload.length ∧ point.length ≤ 1 * (dimension.length + payload.length + 1) := by
  have he := splitPoint_supply h
  simp only [Nat.one_mul]
  omega

theorem splitPoint_encode {P : PrimeSpace} (point : P.Point) (tail : Word) :
    splitPoint (unary (Fintype.card P.Coordinate)) (encodeVector point ++ tail) =
      some (encodeVector point, tail) := by
  have h := split_fields ((MembershipQuerySpec.coordinates P).map
    (fun c => (point c.1 c.2).val)) tail
  have he : encodeVector point = (MembershipQuerySpec.coordinates P).flatMap
      (fun c => unary (point c.1 c.2).val) := encodeVector_flat point
  rw [List.length_map, ScopedFieldWords.coordinateCount, List.flatMap_map, ← he] at h
  let d := Fintype.card P.Coordinate
  have hu : readUnary (unary d) = some (d, []) := by
    simpa only [List.append_nil] using (readUnary_encode d [])
  have hPrefix : DomainHeader.unaryPrefix (unary d) = unary d := by
    unfold DomainHeader.unaryPrefix
    rw [hu]
    rfl
  rw [splitPoint, hPrefix]
  simp only [UnaryFields.splitInput, AffineRecoveryWordsSpec.UnaryFields.splitInput, readUnary_encode, Option.bind_eq_bind, Option.bind_some]
  exact h

private def countedPoints (p : Word × Word) : Option (Word × Word) :=
  TableScan.collect splitPoint (some (p.1, QueryDispatch.strip p.2))

private theorem countedPoints_time : polyTime separatePair optionalPair countedPoints := by
  have hscan := TableScan.collectTypedTime splitPoint 1 splitPoint_bound
    (TableScan.stepStateTime splitPoint splitPoint_time)
  have hstrip := RetainedPair.mapRight false QueryDispatch.stripTime
  have hs : polyTime separatePair separatePair
      (fun p : Word × Word => (p.1, QueryDispatch.strip p.2)) := by
    simpa only [RetainedPair.nextArgument, Bool.false_eq_true, ite_false, Option.map_some,
      Option.getD_some] using hstrip
  have htag : polyTime separatePair optionalPair (fun p : Word × Word => some p) :=
    reencode (eb := (id : Word → Word)) (f := fun input => [true] ++ input)
      (g := fun p : Word × Word => some p)
      separatePair (fun _ => rfl) (fun _ => rfl)
      (TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime [true])
  exact polyTime_comp (polyTime_comp hs htag) hscan

private def countField (p : Word × Word) : Word :=
  DomainHeader.unaryPrefix (QueryDispatch.strip p.2)

/-- Change a successful compact seed list into counted opaque point records.
This retains every actual seed value and validates its occurrence boundary. -/
def seedRecords (p : Word × Word) : Option Word :=
  (countedPoints p).map fun (_, points) => countField p ++ points

theorem seedRecords_time : polyTime separatePair tagOption seedRecords := by
  let mid (p : Word × Word) := (countField p, (countedPoints p).map Prod.swap)
  have swap := RetainedPair.mapOptionalTime RetainedPair.swapTime
  have hswap : polyTime optionalPair optionalPair (Option.map
      (Prod.swap : Word × Word → Word × Word)) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun o => by cases o <;> rfl) (fun o => by cases o <;> rfl) swap
  have hs := polyTime_comp RetainedPair.secondTime QueryDispatch.stripTime
  have count : polyTime separatePair id countField :=
    polyTime_comp hs DomainHeader.unaryPrefixTime
  have hpair : polyTime separatePair RetainedPair.spliceEncoding mid :=
    reencode (eb := separatePair) (id : Word × Word → Word × Word)
      (fun _ => rfl) (fun _ => rfl)
      (fanout count (polyTime_comp countedPoints_time hswap))
  refine reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp (polyTime_comp hpair RetainedPair.spliceTime) optionalFirstProjection)
  intro p
  cases h : countedPoints p with
  | none => simp [mid, seedRecords, Function.comp_def, h]
  | some v =>
    obtain ⟨x, y⟩ := v
    simp [mid, seedRecords, Function.comp_def, h]

private theorem readPointList {P : PrimeSpace} (points : List P.Point) (tail : Word) :
    readList (splitPoint (unary (Fintype.card P.Coordinate))) points.length
      (points.flatMap (fun x => encodeVector x) ++ tail) =
      some (points.map (fun x => encodeVector x), tail) := by
  induction points with
  | nil => rfl
  | cons point points ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList, splitPoint_encode,
      Option.bind_eq_bind, Option.bind_some, ih, List.map_cons]
    rfl

theorem seedRecords_encode (P : PrimeSpace) (points : List P.Point) :
    seedRecords (unary (Fintype.card P.Coordinate), encodeSeedBatch P points) =
      some (FrameWordScansSpec.writeCounted (points.map (fun x => encodeVector x))) := by
  have hs : QueryDispatch.strip (encodeSeedBatch P points) =
      unary points.length ++ points.flatMap (fun x => encodeVector x) := rfl
  have hr := readPointList points []
  simp only [List.append_nil] at hr
  simp only [seedRecords, countedPoints, TableScan.collect, countField, hs, readUnary_encode, hr,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, DomainHeader.unaryPrefix,
    Option.getD_some, Function.comp_apply]
  simp [FrameWordScansSpec.writeCounted, FrameWordScans.recordStream]


/-- Read a linked-entry input into an opaque counted list, keeping the values
from the seed result rather than constructing new points from the header. -/
def linkedSeedRecords (m : Nat) (input : Word) : Option Word :=
  (unpairWords input).bind fun (header, seeds) => seedRecords (ordinaryDimension m header, seeds)

theorem linkedSeedRecords_time {m : Nat} (hm : 3 ≤ m) :
    polyTime id tagOption (linkedSeedRecords m) := by
  have readPoints := polyTime_comp (RetainedPair.mapLeft (ordinaryDimension_time hm)) seedRecords_time
  let readPacked (p : Option (Word × Word)) : Word :=
    (p.map fun (header, seeds) => tagOption (seedRecords (ordinaryDimension m header, seeds))).getD []
  have h : polyTime optionalPair id readPacked := by
    have hp := RetainedPair.runOptional readPoints
    exact reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun x => by cases x <;> rfl) (fun _ => rfl) hp
  refine reencode (id : Word → Word) (fun _ => rfl) ?_
    (polyTime_comp TopicsUA.CSP.unpairWords_polyTime h)
  intro w
  cases hw : unpairWords w with
  | none => simp [linkedSeedRecords, readPacked, hw, tagOption]
  | some pair =>
    obtain ⟨header, seed⟩ := pair
    simp [linkedSeedRecords, readPacked, hw]

theorem linkedSeedRecords_encode {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m)
    (points : List P.Point) :
    linkedSeedRecords m (linkedBatchInput P points) =
      some (FrameWordScansSpec.writeCounted (points.map (fun x => encodeVector x))) := by
  simp only [linkedSeedRecords, linkedBatchInput, TopicsUA.CSP.unpairWords_pair, Option.bind_some,
    ordinaryDimension_encode valid, seedRecords_encode]


end Entry

theorem entryWords : AffineRecoveryWordsSpec.EntryWords :=
  ⟨Entry.ordinaryDimension, Entry.splitPoint, Entry.seedRecords, Entry.linkedSeedRecords,
    fun _ hm => Entry.ordinaryDimension_time hm,
    fun _ _ valid => Entry.ordinaryDimension_encode valid,
    Entry.splitPoint_time, fun _ point tail => Entry.splitPoint_encode point tail,
    Entry.seedRecords_time, Entry.seedRecords_encode,
    fun _ hm => Entry.linkedSeedRecords_time hm,
    fun _ _ points valid => Entry.linkedSeedRecords_encode valid points⟩

namespace ProjectionFields

open Affine
open AffineRecoveryWordsSpec (encodeCoordinate encodeProjected projectedFromInput tagOption)
open AffineRecoveryWordsSpec.ProjectionFields
open FieldArithmeticSpec (encodeList encodeSelected encodeSpace)
open TimeModelSpec (Word unary readUnary readList splitPrefix separatePair optionalPair
  pairWords unpairWords polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open ScalarClosure (readUnary_time)
open ScalarClosure.UnaryPolynomial (bits strip_time lengthBits_time addDelimiter_time eval_time)

open private TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime
  TopicsUA.CSP.FrameEncoding.TableReplyParts.constantTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode readUnary_exact splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

private def productWord {α β : Type} (ea : α → Word) (eb : β → Word)
    (p : α × β) : Word :=
  separatePair (ea p.1, eb p.2)

private def resultWord {α : Type} (e : α → Word) (o : Option α) : Word :=
  (o.map (fun a => true :: e a)).getD []

private theorem resultPair_eq : resultWord (productWord (id : Word → Word) id) = optionalPair := by
  funext o
  cases o <;> rfl

private theorem encode_value_time {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (h : polyTime ea eb f) : polyTime ea id (eb ∘ f) :=
  RetainedPair.reencode (eb := eb) (id : α → α) (fun _ => rfl) (fun _ => rfl) h

private theorem first_time {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (productWord ea eb) ea Prod.fst := ScopeMask.pairFirst ea eb

private theorem second_time {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (productWord ea eb) eb Prod.snd := ScopeMask.pairSecond ea eb

private theorem pair_time {α β γ : Type} {ea : α → Word} {eb : β → Word}
    {ec : γ → Word} {f : α → β} {g : α → γ}
    (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (productWord eb ec) (fun x => (f x, g x)) :=
  RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout hf hg)

private theorem append_time {α : Type} {ea : α → Word} {f g : α → Word}
    (hf : polyTime ea id f) (hg : polyTime ea id g) :
    polyTime ea id (fun x => f x ++ g x) :=
  polyTime_comp (RetainedPair.fanout hf hg) RetainedPair.concatTime

private theorem composeOption_time {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → Option β} (hf : polyTime ea (resultWord eb) f) :
    polyTime (resultWord ea) (resultWord eb) (fun o : Option α => o.bind f) := by
  apply RetainedPair.reencode (id : Option α → Option α) (fun _ => rfl) ?_
    (RetainedPair.runOptional hf)
  intro o
  cases o <;> rfl

private theorem optionDefault_time {α : Type} {ea : α → Word} {f : α → Word}
    (hf : polyTime ea id f) :
    polyTime (resultWord ea) id (fun o : Option α => (o.map f).getD []) := by
  unfold resultWord
  simpa only [Function.comp_def, id_eq] using
    (RetainedPair.runOptional (eb := (id : Word → Word)) hf)

private theorem promote_time {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (productWord ea (resultWord eb)) (resultWord (productWord ea eb))
      (fun p : α × Option β => p.2.map (Prod.mk p.1)) := by
  apply RetainedPair.reencode (fun p : α × Option β => (ea p.1, p.2)) ?_ ?_
    (RetainedPair.promoteEncodedTime eb)
  · rintro ⟨x, o⟩
    cases o <;> rfl
  · rintro ⟨x, o⟩
    cases o <;> rfl

private theorem withLeft_time {α β γ : Type} {ea : α → Word} {eb : β → Word}
    {ec : γ → Word} {f : α → β} {g : α → Option γ}
    (hf : polyTime ea eb f) (hg : polyTime ea (resultWord ec) g) :
    polyTime ea (resultWord (productWord eb ec))
      (fun x => (g x).map (Prod.mk (f x))) :=
  polyTime_comp (pair_time hf hg) (promote_time eb ec)

private theorem id_time : polyTime (id : Word → Word) id id :=
  ⟨Turing.idComputableInPolyTime id, ⟨fun _ => Bool.fintype⟩⟩

private theorem unaryRead_time :
    polyTime id (resultWord (productWord unary id)) readUnary := by
  have he : resultWord (productWord unary id) = ScalarClosure.unarySplitWord := by
    funext o
    cases o <;> rfl
  rw [he]
  exact readUnary_time

private theorem splitInput_time :
    polyTime id (resultWord (productWord id id)) UnaryFields.splitInput := by
  rw [resultPair_eq]
  exact RetainedPair.reencode (eb := (id : Word → Word)) (id : Word → Word)
    (fun _ => rfl) (fun _ => rfl) UnaryFields.splitInput_time

private theorem unaryDouble_time : polyTime unary unary (fun n : Nat => n + n) := by
  apply RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) ?_
    (eval_time (Polynomial.X * Polynomial.C 2))
  intro n
  simp [Polynomial.eval_mul, Nat.mul_two]

private def countedPairsBody (p : Nat × Word) : Option (Word × Word) :=
  (UnaryFields.split (p.1 + p.1) p.2).map fun q => (unary p.1 ++ q.1, q.2)

private theorem countedPairsBody_time :
    polyTime (productWord unary id) (resultWord (productWord id id)) countedPairsBody := by
  have hfront : polyTime (productWord unary id) id
      (fun p : Nat × Word => unary (p.1 + p.1) ++ p.2) :=
    append_time (encode_value_time (polyTime_comp (first_time unary id) unaryDouble_time))
      (second_time unary id)
  have hsplit : polyTime (productWord unary id) optionalPair
      (fun p : Nat × Word => UnaryFields.split (p.1+p.1) p.2) := by
    apply RetainedPair.reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) ?_
      (polyTime_comp hfront splitInput_time)
    intro p
    have h : UnaryFields.splitInput (unary (p.1 + p.1) ++ p.2) =
        UnaryFields.split (p.1+p.1) p.2 := by
      simp [UnaryFields.splitInput, AffineRecoveryWordsSpec.UnaryFields.splitInput, readUnary_encode]
    simp only [Function.comp_apply, id_eq, h, resultPair_eq]
  have h := RetainedPair.fanout (first_time unary id) hsplit
  have hpair : polyTime (productWord unary id) RetainedPair.spliceEncoding
      (fun p : Nat × Word => (unary p.1, UnaryFields.split (p.1+p.1) p.2)) :=
    RetainedPair.reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) (fun _ => rfl) h
  apply RetainedPair.reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) ?_
    (polyTime_comp hpair RetainedPair.spliceTime)
  intro p
  simp only [countedPairsBody, Function.comp_apply, id_eq, resultPair_eq]

/-- Split a counted sequence of pairs of unary fields, preserving the count,
both fields in every pair, and the untouched suffix. -/
def splitCountedPairs (input : Word) : Option (Word × Word) :=
  (readUnary input).bind countedPairsBody

theorem splitCountedPairs_time : polyTime id optionalPair splitCountedPairs := by
  rw [← resultPair_eq]
  exact polyTime_comp unaryRead_time (composeOption_time countedPairsBody_time)

private theorem split_pairFields (pairs : List (Nat × Nat)) (tail : Word) :
    UnaryFields.split (pairs.length + pairs.length)
      (pairs.flatMap (fun p => unary p.1 ++ unary p.2) ++ tail) =
      some (pairs.flatMap (fun p => unary p.1 ++ unary p.2), tail) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    have h : (p :: ps).length + (p :: ps).length = ps.length + ps.length + 1 + 1 := by
      simp only [List.length_cons]
      omega
    rw [h]
    simp only [List.flatMap_cons, List.append_assoc, UnaryFields.split,
      AffineRecoveryWordsSpec.UnaryFields.split, readUnary_encode, Option.bind_eq_bind,
      Option.bind_some, ih]
    rfl

theorem splitCountedPairs_encode (pairs : List (Nat × Nat)) (suffix : Word) :
    let front := encodeList (fun p => unary p.1 ++ unary p.2) pairs
    splitCountedPairs (front ++ suffix) = some (front, suffix) := by
  simp [splitCountedPairs, countedPairsBody, encodeList, List.append_assoc, readUnary_encode,
    split_pairFields]

theorem splitCountedPairs_preserves {input front tail : Word}
    (h : splitCountedPairs input = some (front, tail)) : input = front ++ tail := by
  obtain ⟨⟨n, rest⟩, hn, hs⟩ := Option.bind_eq_some_iff.mp h
  unfold countedPairsBody at hs
  cases hp : UnaryFields.split (n+n) rest with
  | none => simp [hp] at hs
  | some q =>
    obtain ⟨mid, endWord⟩ := q
    simp only [hp, Option.map_some] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    rw [readUnary_exact.mp hn, UnaryFields.split_preserves hp, List.append_assoc]

/-- The second unary field of a header pair supplies one block's dimension. -/
private def blockTally (_ : Word) (input : Word) : Option (Word × Word) := do
  let (_, body) ← readUnary input
  let (n, rest) ← readUnary body
  return (bits n, rest)

private theorem blockTally_time :
    polyTime separatePair optionalPair (fun p : Word × Word => blockTally p.1 p.2) := by
  have hconversion : polyTime (productWord unary id) (productWord bits id)
      (id : Nat × Word → Nat × Word) := by
    have hm : polyTime (productWord unary id) bits (Prod.fst : Nat × Word → Nat) :=
      polyTime_comp (g := (id : Nat → Nat)) (first_time unary id) strip_time
    exact pair_time hm (second_time unary id)
  have hrecord : polyTime id (resultWord (productWord bits id)) readUnary := by
    have h := polyTime_comp unaryRead_time (RetainedPair.mapOptionalTime hconversion)
    apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro w
    simp only [Function.comp_apply, id_eq, Option.map_id]
    cases readUnary w <;> rfl
  have hmain := polyTime_comp unaryRead_time
    (composeOption_time (polyTime_comp (second_time unary id) hrecord))
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp (second_time id id) hmain)
  rintro ⟨store, w⟩
  simp only [blockTally, Function.comp_apply, id_eq]
  cases hfirst : readUnary w with
  | none => rfl
  | some p =>
    obtain ⟨prime, body⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases readUnary body with
    | none => rfl
    | some q => cases q; rfl

private theorem blockTally_bound (store input tally tail : Word)
    (h : blockTally store input = some (tally, tail)) :
    tail.length ≤ input.length ∧ tally.length ≤ 1 * (store.length + input.length + 1) := by
  obtain ⟨⟨p, body⟩, hp, hn⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n, rest⟩, hr, he⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  rw [readUnary_exact.mp hp, readUnary_exact.mp hr]
  simp only [List.length_append, bits, List.length_replicate, unary, List.length_singleton,
    Nat.one_mul]
  omega

private def tallyReports (input : Word) : Option (Word × Word) :=
  TableScan.collect blockTally (some ([], input))

private theorem tallyReports_time : polyTime id optionalPair tallyReports := by
  have hp : polyTime id separatePair (fun input : Word => (([] : Word), input)) :=
    RetainedPair.fanout (TopicsUA.CSP.FrameEncoding.TableReplyParts.constantTime []) id_time
  have htag : polyTime separatePair optionalPair (fun p : Word × Word => some p) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) (TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime [true])
  exact polyTime_comp (polyTime_comp hp htag)
    (TableScan.collectTypedTime blockTally 1 blockTally_bound
      (TableScan.stepStateTime blockTally blockTally_time))

private def tallyCounted (input : Word) : Word :=
  ((tallyReports input).map fun p => DomainHeader.unaryPrefix input ++ p.2).getD []

private theorem tallyCounted_time : polyTime id id tallyCounted := by
  have hreport : polyTime id (resultWord (productWord id id)) tallyReports := by
    rw [resultPair_eq]
    exact tallyReports_time
  have hkeep := withLeft_time DomainHeader.unaryPrefixTime hreport
  have hjoin : polyTime (productWord id (productWord id id)) id
      (fun p : Word × Word × Word => p.1 ++ p.2.2) :=
    append_time (first_time id _) (polyTime_comp (second_time id _) (second_time id id))
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (polyTime_comp hkeep (optionDefault_time hjoin))
  intro w
  simp only [tallyCounted, Function.comp_apply, id_eq]
  cases tallyReports w <;> rfl

private def tallyBits (input : Word) : Word :=
  ((readUnary (CountedRecords.flatten (tallyCounted input)).tail).map Prod.snd).getD []

private theorem tallyBits_time : polyTime id id tallyBits := by
  have hf := polyTime_comp tallyCounted_time CountedRecords.flattenTime
  have h := polyTime_comp (polyTime_comp hf ScalarClosure.tail_time)
    (polyTime_comp unaryRead_time (optionDefault_time (second_time unary id)))
  exact h

private def headerTally (input : Word) : Nat := (tallyBits input).length

private theorem headerTally_time : polyTime id unary headerTally := by
  have hlength : polyTime (id : Word → Word) bits (List.length : Word → Nat) :=
    RetainedPair.reencode (eb := (id : Word → Word)) (f := fun w : Word => bits w.length)
      (id : Word → Word) (fun _ => rfl) (fun _ => rfl) lengthBits_time
  have ht : polyTime id bits headerTally := polyTime_comp tallyBits_time hlength
  exact polyTime_comp (g := (id : Nat → Nat)) ht addDelimiter_time

private theorem blockTally_list {α : Type} (prime dimension : α → Nat)
    (xs : List α) (tail : Word) :
    readList (blockTally []) xs.length
      (xs.flatMap (fun p => unary (prime p) ++ unary (dimension p)) ++ tail) =
      some (xs.map (fun p => bits (dimension p)), tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [readList, blockTally, List.append_assoc, readUnary_encode, ih]

private theorem headerTally_list {α : Type} (prime dimension : α → Nat) (order : List α) :
    headerTally (encodeList (fun p => unary (prime p) ++ unary (dimension p)) order) =
      (order.map dimension).sum := by
  let write := fun p : α => unary (prime p) ++ unary (dimension p)
  let tallies := order.map (fun p => bits (dimension p))
  have hu := readUnary_encode order.length (order.flatMap write)
  have hd := blockTally_list prime dimension order []
  rw [List.append_nil] at hd
  change readList (blockTally []) order.length (order.flatMap write) = some (tallies, []) at hd
  have hcount : tallyCounted (encodeList write order) = FrameWordScansSpec.writeCounted tallies := by
    unfold tallyCounted tallyReports encodeList TableScan.collect DomainHeader.unaryPrefix
    change (((do
      let (store, header) ← some ([], unary order.length ++ order.flatMap write)
      let (n, body) ← readUnary header
      let (reports, []) ← readList (blockTally store) n body | none
      some (store, recordStream reports)).map fun p : Word × Word =>
      ((readUnary (unary order.length ++ order.flatMap write)).map (unary ∘ Prod.fst)).getD [] ++
      p.2).getD []) = _
    simp only [hu, hd, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.getD_some,
      Function.comp_apply]
    simp [FrameWordScansSpec.writeCounted, recordStream, tallies]
  unfold headerTally tallyBits
  rw [hcount, CountedRecords.flatten_writeCounted]
  change (((readUnary (unary tallies.length ++ tallies.flatten)).map Prod.snd).getD []).length = _
  rw [readUnary_encode]
  simp [tallies, List.length_flatten, bits, Function.comp_def]

private theorem headerTally_encode (P : PrimeSpace) :
    headerTally (encodeSpace P) = (MembershipQuerySpec.coordinates P).length := by
  rw [encodeSpace, headerTally_list]
  simp [MembershipQuerySpec.coordinates, List.length_flatMap]

private def readMask (p : Nat × Word × Word) : Option (Word × Word × Word) :=
  (splitPrefix p.1 p.2.2).map (Prod.mk p.2.1)

private theorem readMask_time :
    polyTime (productWord unary (productWord id id))
      (resultWord (productWord id (productWord id id))) readMask := by
  have hbody : polyTime (productWord unary (productWord id id)) id
      (fun p : Nat × Word × Word => unary p.1 ++ p.2.2) :=
    append_time (encode_value_time (first_time unary (productWord id id)))
      (polyTime_comp (second_time unary _) (second_time id id))
  have hsplit : polyTime (productWord unary (productWord id id))
      (resultWord (productWord id id)) (fun p : Nat × Word × Word => splitPrefix p.1 p.2.2) := by
    apply RetainedPair.reencode (id : Nat × Word × Word → Nat × Word × Word)
      (fun _ => rfl) ?_ (polyTime_comp hbody TopicsUA.CSP.unpairWords_polyTime)
    intro p
    have h : unpairWords (unary p.1 ++ p.2.2) = splitPrefix p.1 p.2.2 := by
      simp [TimeModelSpec.unpairWords, readUnary_encode]
    simp only [Function.comp_apply, id_eq]
    rw [h, resultPair_eq]
  exact withLeft_time (polyTime_comp (second_time unary _) (first_time id id)) hsplit

private def pendingWithWidth (p : Word × Word) : Option (Nat × Word × Word) :=
  (splitCountedPairs p.2).map (Prod.mk (headerTally p.1))

private theorem pendingWithWidth_time :
    polyTime separatePair (resultWord (productWord unary (productWord id id))) pendingWithWidth := by
  have hsplit : polyTime id (resultWord (productWord id id)) splitCountedPairs := by
    rw [resultPair_eq]
    exact splitCountedPairs_time
  have hwidth : polyTime separatePair unary (fun p : Word × Word => headerTally p.1) :=
    polyTime_comp (g := headerTally) (first_time id id) headerTally_time
  exact withLeft_time hwidth (polyTime_comp (second_time id id) hsplit)

private def afterHeader (p : Word × Word) : Option Fields :=
  ((pendingWithWidth p).bind readMask).map (Prod.mk p.1)

private theorem stateEncoding :
    productWord id (productWord id (productWord id id)) = encodeFields := by
  funext fields
  obtain ⟨header, pending, mask, rows⟩ := fields
  rfl

private theorem stateResultEncoding :
    resultWord (productWord id (productWord id (productWord id id))) = optionalFields := by
  rw [stateEncoding]
  funext o
  cases o <;> rfl

private theorem afterHeader_time : polyTime separatePair optionalFields afterHeader := by
  rw [← stateResultEncoding]
  exact withLeft_time (first_time id id)
    (polyTime_comp pendingWithWidth_time (composeOption_time readMask_time))

/-- Read only the header, pending addresses, and fixed-width mask. The entire
counted row suffix passes through as one opaque word. -/
def splitState (input : Word) : Option Fields :=
  (splitCountedPairs input).bind afterHeader

theorem splitState_time : polyTime id optionalFields splitState := by
  rw [← stateResultEncoding]
  have hs : polyTime id (resultWord (productWord id id)) splitCountedPairs := by
    rw [resultPair_eq]
    exact splitCountedPairs_time
  have ha : polyTime (productWord id id)
      (resultWord (productWord id (productWord id (productWord id id)))) afterHeader := by
    rw [stateResultEncoding]
    exact afterHeader_time
  exact polyTime_comp hs (composeOption_time ha)

private theorem splitHeader_encode (P : PrimeSpace) (tail : Word) :
    splitCountedPairs (encodeSpace P ++ tail) = some (encodeSpace P, tail) := by
  simpa [encodeSpace, encodeList, List.flatMap_map] using
    (splitCountedPairs_encode ((Finset.univ : Finset P.primes).sort.map
      (fun p => (p.val, P.dimension p))) tail)

private theorem splitPending_encode (P : PrimeSpace) (cs : List P.Coordinate) (tail : Word) :
    splitCountedPairs (encodeList encodeCoordinate cs ++ tail) =
      some (encodeList encodeCoordinate cs, tail) := by
  have h := splitCountedPairs_encode (cs.map (fun c => (c.1.val, c.2.val))) tail
  dsimp only at h
  simp only [encodeList, List.length_map, List.flatMap_map] at h
  exact h

/-- Split a persisted state with a counted address prefix, a mask whose
width is the sum of the header dimensions, and an arbitrary row suffix. -/
theorem splitState_layout (header pending : List (Nat × Nat)) (mask rowSuffix : Word)
    (width : mask.length = (header.map Prod.snd).sum) :
    let write := fun p : Nat × Nat => unary p.1 ++ unary p.2
    let h := encodeList write header
    let p := encodeList write pending
    splitState (assemble (h, p, mask, rowSuffix)) = some (h, p, mask, rowSuffix) := by
  dsimp only
  have hm : splitPrefix
      (headerTally (encodeList (fun p : Nat × Nat => unary p.1 ++ unary p.2) header))
      (mask ++ rowSuffix) = some (mask, rowSuffix) :=
    splitPrefix_exact.mpr ⟨width.trans (headerTally_list Prod.fst Prod.snd header).symm, rfl⟩
  simp [assemble, splitState, List.append_assoc, splitCountedPairs_encode, afterHeader,
    pendingWithWidth, readMask, hm]

theorem splitState_rawRows (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rowSuffix : Word) :
    splitState (assemble (encodeSpace P, encodeList encodeCoordinate cs,
          encodeSelected P free, rowSuffix)) =
      some (encodeSpace P, encodeList encodeCoordinate cs, encodeSelected P free, rowSuffix) := by
  have hm : splitPrefix (headerTally (encodeSpace P))
      (encodeSelected P free ++ rowSuffix) =
      some (encodeSelected P free, rowSuffix) :=
    splitPrefix_exact.mpr ⟨by simp [headerTally_encode, encodeSelected], rfl⟩
  simp [splitState, assemble, List.append_assoc, splitHeader_encode, afterHeader,
    pendingWithWidth, splitPending_encode, readMask, hm]

theorem splitState_projectedFromInput (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (LiftingQueriesSpec.ProjectedEquation P)) :
    splitState (projectedFromInput P cs free rows) = some (projectedFields P cs free rows) :=
  splitState_rawRows P cs free (encodeList encodeProjected rows)

theorem splitState_assemble (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (LiftingQueriesSpec.ProjectedEquation P)) :
    splitState (assemble (projectedFields P cs free rows)) =
      some (projectedFields P cs free rows) :=
  splitState_projectedFromInput P cs free rows

theorem assemble_splitState {input : Word} {fields : Fields}
    (h : splitState input = some fields) : assemble fields = input := by
  obtain ⟨⟨header, body⟩, hh, hafter⟩ := Option.bind_eq_some_iff.mp h
  unfold afterHeader pendingWithWidth at hafter
  cases hp : splitCountedPairs body with
  | none => simp [hp] at hafter
  | some p =>
    obtain ⟨pending, rest⟩ := p
    simp only [hp, Option.map_some, Option.bind_some, readMask] at hafter
    cases hm : splitPrefix (headerTally header) rest with
    | none => simp [hm] at hafter
    | some q =>
      obtain ⟨mask, rows⟩ := q
      simp only [hm, Option.map_some] at hafter
      cases Option.some.inj hafter
      rw [splitCountedPairs_preserves hh, splitCountedPairs_preserves hp,
        (splitPrefix_exact.mp hm).2]
      simp [assemble, List.append_assoc]

/-- Increase the row count and prepend the supplied row to the opaque payload. -/
def prependRow (p : Word × Word) : Option Word := do
  let (n, oldRows) ← readUnary p.2
  some (true :: (unary n ++ p.1 ++ oldRows))

private def emitNewRow (p : Word × Nat × Word) : Word :=
  true :: (unary p.2.1 ++ p.1 ++ p.2.2)

private theorem emitNewRow_time :
    polyTime (productWord id (productWord unary id)) id emitNewRow := by
  have ht := second_time (id : Word → Word) (productWord unary (id : Word → Word))
  have hn : polyTime (productWord id (productWord unary id)) id
      (fun p : Word × Nat × Word => unary p.2.1) :=
    RetainedPair.reencode (id : Word × Nat × Word → Word × Nat × Word)
      (fun _ => rfl) (fun _ => rfl) (polyTime_comp ht (first_time unary id))
  have h := append_time hn (append_time (first_time id (productWord unary id))
    (polyTime_comp ht (second_time unary id)))
  exact RetainedPair.reencode (id : Word × Nat × Word → Word × Nat × Word)
    (fun _ => rfl) (fun p => by simp [emitNewRow])
    (polyTime_comp h (TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime [true]))

theorem prependRow_time : polyTime separatePair tagOption prependRow := by
  have h := withLeft_time (first_time id id)
    (polyTime_comp (second_time id id) unaryRead_time)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp h (RetainedPair.mapOptionalTime emitNewRow_time))
  rintro ⟨row, input⟩
  cases hread : readUnary input with
  | none => simp [prependRow, hread, tagOption]
  | some p =>
    obtain ⟨n, tail⟩ := p
    simp [prependRow, hread, tagOption, emitNewRow]

theorem prependRow_count (row : Word) (n : Nat) (suffix : Word) :
    prependRow (row, unary n ++ suffix) = some (unary (n + 1) ++ row ++ suffix) := by
  simp only [prependRow, readUnary_encode, Option.bind_eq_bind, Option.bind_some]
  simp [unary, List.replicate_succ, List.append_assoc]

theorem prependRow_encode {P : PrimeSpace} (row : LiftingQueriesSpec.ProjectedEquation P)
    (rows : List (LiftingQueriesSpec.ProjectedEquation P)) :
    prependRow (encodeProjected row, encodeList encodeProjected rows) =
      some (encodeList encodeProjected (row :: rows)) := by
  rw [encodeList, prependRow_count]
  simp [encodeList, List.append_assoc]



open Affine
open Affine.LiftingQueriesSpec (ProjectedEquation)
open AffineRecoveryWordsSpec (projectedFromInput)
open AffineRecoveryWordsSpec.ProjectionFields (Fields encodeFields assemble projectedFields Assemblies)
open TimeModelSpec (Word polyTime separatePair)
open FrameEncoding.RetainedPair (concatTime mapRightEncoded reencode)
open FrameWordScans (polyTime_comp)

private theorem concatRight_time {A : Type} {encode : A → Word} {f : A → Word}
    (h : polyTime encode id f) :
    polyTime (fun p : Word × A => separatePair (p.1, encode p.2)) id
      (fun p => p.1 ++ f p.2) :=
  polyTime_comp (mapRightEncoded false encode some (fun _ => rfl) h) concatTime

theorem assemble_time : polyTime encodeFields id assemble :=
  reencode (id : Fields → Fields) (fun _ => rfl)
    (fun fields => by simp [assemble, List.append_assoc])
    (concatRight_time (concatRight_time concatTime))

theorem assemble_projectedFields (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) :
    assemble (projectedFields P cs free rows) = projectedFromInput P cs free rows :=
  rfl

theorem assemblies : Assemblies :=
  ⟨assemble_time, assemble_projectedFields⟩

theorem stateWords : AffineRecoveryWordsSpec.ProjectionFields.StateWords :=
  ⟨splitCountedPairs, splitState, prependRow, splitCountedPairs_time, splitCountedPairs_encode,
    splitState_time, splitState_projectedFromInput, splitState_layout,
    fun _ _ => assemble_splitState, prependRow_time, prependRow_count⟩

end ProjectionFields

end TopicsUA.CSP.Runtime.AffineRecoveryWords
