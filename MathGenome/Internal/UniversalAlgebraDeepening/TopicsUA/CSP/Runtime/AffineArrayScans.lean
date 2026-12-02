import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineArrayScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineArrayScans

open TimeModelSpec (Word unary readList readUnary unpairWords polyTime)

abbrev SpaceHeader := AffineArrayScansSpec.SpaceHeader
abbrev writeSpaceHeader := AffineArrayScansSpec.writeSpaceHeader

/-- Count the free coordinates in each ambient block. All keys stay in their
original order, even when a block has no free coordinates. -/
abbrev eliminationChartHeader := AffineArrayScansSpec.eliminationChartHeader

section AdapterPairParsing

open TimeModelSpec (optionalPair separatePair unpairWords)
open FrameEncoding.RetainedPair (reencode mapRightEncoded nextArgument spliceEncoding
  promoteOptionalTime runOptional)

/-- Split the common quotient, chart or selection, and payload fields.
Both length prefixes are checked even on arbitrary input words. -/
def parseAdapterTriple (bits : Word) : Option (Word × Word × Word) := do
  let (quotient, saved) ← unpairWords bits
  let (context, payload) ← unpairWords saved
  pure (quotient, context, payload)

def adapterTripleEncoding (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

def adapterTripleReply (p : Option (Word × Word × Word)) : Word :=
  (p.map (fun triple => true :: adapterTripleEncoding triple)).getD []

/-- The two nested length delimiters incur actual finite-alphabet work. -/
theorem parseAdapterTriple_time :
    polyTime id adapterTripleReply parseAdapterTriple := by
  let next : Word × Word → Word × Option (Word × Word) :=
    fun p => (p.1, unpairWords p.2)
  have decodeRight : polyTime separatePair spliceEncoding next := by
    have h := mapRightEncoded false (id : Word → Word) some (fun _ => rfl)
      TopicsUA.CSP.unpairWords_polyTime
    apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
    intro p
    rfl
  let accept : Word × Word → Option (Word × Word × Word) :=
    fun p => (unpairWords p.2).map fun pair => (p.1, pair)
  have checked : polyTime separatePair adapterTripleReply accept := by
    have h := FrameWordScans.polyTime_comp decodeRight promoteOptionalTime
    apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
    intro p
    cases hp : unpairWords p.2 <;>
      simp [accept, next, hp, adapterTripleReply, adapterTripleEncoding, TimeModelSpec.optionalPair]
  have finish : polyTime optionalPair adapterTripleReply
      (fun p : Option (Word × Word) => p.bind accept) := by
    apply reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) ?_ (runOptional checked)
    intro p
    cases p <;> rfl
  have h := FrameWordScans.polyTime_comp TopicsUA.CSP.unpairWords_polyTime finish
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro bits
  cases hfirst : unpairWords bits with
  | none => simp [parseAdapterTriple, hfirst]
  | some fields =>
    obtain ⟨quotient, rest⟩ := fields
    cases hrest : unpairWords rest <;> simp [parseAdapterTriple, accept, hfirst, hrest]

theorem withAdapterTriple_time {f : Word × Word × Word → Word}
    (hf : polyTime adapterTripleEncoding id f) :
    polyTime id id (fun bits => ((parseAdapterTriple bits).map f).getD []) := by
  exact FrameWordScans.polyTime_comp parseAdapterTriple_time (runOptional hf)

end AdapterPairParsing

/-- Keep the actual chart payload when both success and consistency are tagged. -/
def readEliminationSuccess : Word → Word
  | true :: true :: payload => true :: payload
  | _ => []

private def eliminationPrefix : Word → Option Word
  | [true, true] => some []
  | _ => none

/-- The controller can classify the two result tags without scanning the
payload as a typed chart. It only copies the remaining word on success. -/
theorem readEliminationSuccess_time : polyTime id id readEliminationSuccess := by
  have h := FrameEncoding.BoundedPrefix.time 2 0 eliminationPrefix (by
    intro w result hw h
    unfold eliminationPrefix at h
    split at h
    · cases Option.some.inj h
      simp
    · contradiction)
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  rcases w with _ | ⟨b, _ | ⟨c, tail⟩⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> cases c <;> rfl

namespace FreeMaskScan

open TimeModelSpec (Word unary splitPrefix separatePair optionalPair polyTime)
open Function (update)
open Polynomial (C X)
open private Action Action.perform Action.skip Action.push Action.pop Action.move
  Code Code.action Code.seq Code.test Code.loop Code.Runs Code.Runs.action Code.Runs.seq
  Code.Runs.yes Code.Runs.no Code.Runs.stop Code.Runs.again Store only
  Code.polyTime readUnaryInto readUnaryInto_some clearStack clearStack_run moveStack moveStack_run
  readPairWith readPairWith_some pairFields
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

variable {K : Type} [DecidableEq K]

private def untag (input reverse : K) : Code K :=
  Code.loop input (· == some true) (Code.seq (Code.action (Action.pop input)) (Code.action (Action.move input reverse)))

private theorem untag_run (input reverse : K) (hne : input ≠ reverse) (s : Store K) (w t : Word) :
    Code.Runs (untag input reverse)
      (update s input (separatePair (w, t)))
      (update (update s input (false :: t)) reverse (w.reverse ++ s reverse))
      (3 * w.length + 1) := by
  induction w generalizing s with
  | nil =>
    have hs : update (update s input (false :: t)) reverse ([] ++ s reverse) =
        update s input (false :: t) := by
      rw [List.nil_append, ← Function.update_of_ne hne.symm _ s, Function.update_eq_self]
    simp only [List.reverse_nil, hs, List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact Code.Runs.stop (by simp [separatePair])
  | cons b w ih =>
    let s' := update s reverse (b :: s reverse)
    let rest := separatePair (w, t)
    have hp := Code.Runs.action (Action.pop input) (update s input (true :: b :: rest))
    have hm := Code.Runs.action (Action.move input reverse) (update s input (b :: rest))
    simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
    simp only [Action.perform, Function.update_self, Function.update_idem,
      Function.update_of_ne hne.symm] at hm
    rw [Function.update_comm hne] at hm
    change Code.Runs (Code.action (Action.move input reverse)) _ (update s' input rest) 1 at hm
    have hout : update (update s' input (false :: t)) reverse (w.reverse ++ s' reverse) =
        update (update s input (false :: t)) reverse ((b :: w).reverse ++ s reverse) := by
      simp only [s', List.reverse_cons, List.append_assoc, List.singleton_append,
        Function.update_self]
      rw [Function.update_comm hne.symm, Function.update_idem]
    have hr := Code.Runs.again (k := input) (f := fun bit => bit == some true) (by simp)
      (Code.Runs.seq hp hm) (ih s')
    simpa [hout, untag, separatePair, rest, List.length_cons, Nat.mul_succ,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

private def tagReversed (reverse output : K) : Code K :=
  Code.loop reverse Option.isSome (Code.seq (Code.action (Action.move reverse output)) (Code.action (Action.push output true)))

private theorem tagReversed_run (reverse output : K) (hne : reverse ≠ output)
    (s : Store K) (w t : Word) :
    Code.Runs (tagReversed reverse output) (update (update s reverse w) output t)
      (update (update s reverse []) output
        (w.reverse.flatMap (fun b => [true, b]) ++ t)) (3 * w.length + 1) := by
  induction w generalizing t s with
  | nil =>
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    exact Code.Runs.stop (by simp [Function.update_of_ne hne])
  | cons b w ih =>
    let initial := update (update s reverse (b :: w)) output t
    let mid := update (update s reverse w) output (b :: t)
    have hm := Code.Runs.action (Action.move reverse output) initial
    have hp := Code.Runs.action (Action.push output true) mid
    have hmid : Action.perform (Action.move reverse output) initial = mid := by
      simp only [initial, Action.perform, Function.update_of_ne hne, Function.update_self]
      rw [Function.update_comm hne.symm, Function.update_idem, Function.update_idem]
      simp [mid]
    have hout : Action.perform (Action.push output true) mid =
        update (update s reverse w) output (true :: b :: t) := by
      simp [Action.perform, mid]
    rw [hmid] at hm
    rw [hout] at hp
    have hr := Code.Runs.again (k := reverse) (f := Option.isSome)
      (by simp [initial, Function.update_of_ne hne]) (Code.Runs.seq hm hp) (ih s (true :: b :: t))
    simpa [tagReversed, initial, List.reverse_cons, List.flatMap_append, List.append_assoc,
      List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

/- A mask-field counter consumes up to its requested width. After a short field,
the counter alone is drained and the remaining mask is empty. -/
private def consumeMask (count input selected error : K) : Code K :=
  Code.loop count Option.isSome
    (Code.seq (Code.action (Action.pop count))
      (Code.test input Option.isSome
        (Code.seq (Code.test input (· == some true) (Code.action (Action.push selected true)) (Code.action Action.skip))
          (Code.action (Action.pop input)))
        (Code.action (Action.push error true))))

private def maskState (count input selected error : K) (s : Store K)
    (n : Nat) (bits : Word) (number missed : Nat) : Store K :=
  update (update (update (update s count (List.replicate n true)) input bits)
    selected (List.replicate number true)) error (List.replicate missed true)

private theorem consumeMask_run (count input selected error : K)
    (hci : count ≠ input) (hcs : count ≠ selected) (hce : count ≠ error)
    (his : input ≠ selected) (hie : input ≠ error) (hse : selected ≠ error)
    (s : Store K) (n : Nat) (bits : Word) (number missed : Nat) :
    ∃ t ≤ 6 * n + 1, Code.Runs (consumeMask count input selected error)
      (maskState count input selected error s n bits number missed)
      (maskState count input selected error s 0 (bits.drop n)
        (number + ((bits.take n).filter id).length) (missed + (n - bits.length))) t := by
  induction n generalizing bits number missed with
  | zero =>
    exact ⟨1, by simp, by simpa [maskState, consumeMask] using
      (Code.Runs.stop (k := count) (f := Option.isSome) (body :=
        Code.seq (Code.action (Action.pop count))
          (Code.test input Option.isSome
            (Code.seq (Code.test input (· == some true) (Code.action (Action.push selected true)) (Code.action Action.skip))
              (Code.action (Action.pop input)))
            (Code.action (Action.push error true)))) (s :=
        maskState count input selected error s 0 bits number missed)
        (by simp [maskState, hce, hcs, hci]))⟩
  | succ n ih =>
    let start := maskState count input selected error s (n+1) bits number missed
    let popped := maskState count input selected error s n bits number missed
    have hc : Action.perform (Action.pop count) start = popped := by
      funext k
      by_cases hk : k = count
      · subst k
        simp [Action.perform, start, popped, maskState, hce, hcs, hci, List.replicate_succ]
      · simp [Action.perform, start, popped, maskState, Function.update_apply, hk]
    have hhead : (start count).head?.isSome = true := by
      simp [start, maskState, hce, hcs, hci, List.replicate_succ]
    have hp := Code.Runs.action (Action.pop count) start
    rw [hc] at hp
    cases bits with
    | nil =>
      have ht : (popped input).head?.isSome = false := by simp [popped, maskState, hie, his]
      have hu := Code.Runs.action (Action.push error true) popped
      have he : Action.perform (Action.push error true) popped =
          maskState count input selected error s n [] number (missed + 1) := by
        simp [Action.perform, popped, maskState, List.replicate_succ]
      rw [he] at hu
      obtain ⟨t, ht', hr⟩ := ih [] number (missed + 1)
      have h := Code.Runs.again hhead (Code.Runs.seq hp (Code.Runs.no
        (a := Code.seq (Code.test input (· == some true) (Code.action (Action.push selected true)) (Code.action Action.skip))
          (Code.action (Action.pop input))) ht hu)) hr
      refine ⟨4 + t, by omega, ?_⟩
      have h' : missed + 1 + n = missed + (n + 1) := by omega
      simpa [consumeMask, start, h'] using h
    | cons b bits =>
      have ht : (popped input).head?.isSome = true := by simp [popped, maskState, hie, his]
      cases b with
      | false =>
        have hbit : ((popped input).head? == some true) = false := by
          simp [popped, maskState, hie, his]
        have hskip := Code.Runs.action (Action.skip : Action K) popped
        have hpop := Code.Runs.action (Action.pop input) popped
        have he : Action.perform (Action.pop input) popped =
            maskState count input selected error s n bits number missed := by
          funext k
          by_cases hk : k = input
          · subst k
            simp [Action.perform, popped, maskState, hie, his]
          · simp [Action.perform, popped, maskState, Function.update_apply, hk]
        rw [he] at hpop
        obtain ⟨t, hbound, hr⟩ := ih bits number missed
        have h := Code.Runs.again hhead (Code.Runs.seq hp (Code.Runs.yes
          (b := Code.action (Action.push error true)) ht (Code.Runs.seq (Code.Runs.no
            (a := Code.action (Action.push selected true)) hbit hskip) hpop))) hr
        refine ⟨6 + t, by omega, ?_⟩
        simpa [consumeMask, start, Action.perform, List.take_succ_cons,
          List.drop_succ_cons, List.filter, Nat.succ_sub_succ_eq_sub] using h
      | true =>
        have hbit : ((popped input).head? == some true) = true := by
          simp [popped, maskState, hie, his]
        have hpush := Code.Runs.action (Action.push selected true) popped
        have he : Action.perform (Action.push selected true) popped =
            maskState count input selected error s n (true :: bits) (number + 1) missed := by
          funext k
          by_cases hk : k = selected
          · subst k
            simp [Action.perform, popped, maskState, hse, List.replicate_succ]
          · simp [Action.perform, popped, maskState, Function.update_apply, hk]
        rw [he] at hpush
        have hpop := Code.Runs.action (Action.pop input)
          (maskState count input selected error s n (true :: bits) (number + 1) missed)
        have hend : Action.perform (Action.pop input)
            (maskState count input selected error s n (true :: bits) (number + 1) missed) =
            maskState count input selected error s n bits (number + 1) missed := by
          funext k
          by_cases hk : k = input
          · subst k
            simp [Action.perform, maskState, hie, his]
          · simp [Action.perform, maskState, Function.update_apply, hk]
        rw [hend] at hpop
        obtain ⟨t, hbound, hr⟩ := ih bits (number + 1) missed
        have h := Code.Runs.again hhead (Code.Runs.seq hp (Code.Runs.yes
          (b := Code.action (Action.push error true)) ht (Code.Runs.seq (Code.Runs.yes
            (b := Code.action Action.skip) hbit hpush) hpop))) hr
        refine ⟨6 + t, by omega, ?_⟩
        simpa [consumeMask, start, List.take_succ_cons, List.drop_succ_cons, List.filter,
          Nat.succ_sub_succ_eq_sub, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using h


private def pushUnaryRev (tally dest : K) : Code K :=
  Code.seq (moveStack tally dest) (Code.action (Action.push dest false))

private theorem pushUnaryRev_run (tally dest : K) (hd : tally ≠ dest) (s : Store K)
    (n : Nat) (hn : s tally = List.replicate n true) :
    Code.Runs (pushUnaryRev tally dest) s
      (update (update s tally []) dest ((unary n).reverse ++ s dest)) (2 * n + 2) := by
  have hm := moveStack_run tally dest hd s
  rw [hn, List.reverse_replicate, List.length_replicate] at hm
  let mid := update (update s tally []) dest (List.replicate n true ++ s dest)
  have hp := Code.Runs.action (Action.push dest false) mid
  have hs : Action.perform (Action.push dest false) mid =
      update (update s tally []) dest ((unary n).reverse ++ s dest) := by
    simp [Action.perform, mid, unary, List.reverse_append]
  rw [hs] at hp
  have h := Code.Runs.seq hm hp
  have ht : (2 * n + 1) + 1 = 2 * n + 2 := by omega
  rw [ht] at h
  exact h


private inductive Port
  | input | header | prime | dim | selected | count | error | accum | temp | output
  deriving DecidableEq

private instance : Fintype Port :=
  ⟨{.input, .header, .prime, .dim, .selected, .count, .error, .accum, .temp, .output},
    by intro k; cases k <;> decide⟩

private def headerFields (header : SpaceHeader) : Word :=
  header.flatMap (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2)

private def stock (header input accum : Word) (count missed : Nat) : Store Port
  | .header => header
  | .input => input
  | .accum => accum
  | .count => List.replicate count true
  | .error => List.replicate missed true
  | _ => []

private def emitBlock : Code Port :=
  Code.seq (pushUnaryRev .prime .accum) (pushUnaryRev .selected .accum)

private def stepBlock : Code Port :=
  readPairWith .header .prime .dim .error
    (Code.seq (consumeMask .dim .input .selected .error) emitBlock)

private def blockWord (p n : Nat) : Word := unary p ++ unary n

private theorem blockWord_length (p n : Nat) : (blockWord p n).length = p + n + 2 := by
  simp [blockWord, unary]
  omega

private theorem blockStep_run (p d n : Nat) (header input accum : Word) :
    let new := ((input.take d).filter id).length
    ∃ t ≤ 4 * p + 10 * d + 13,
      Code.Runs stepBlock (stock (blockWord p d ++ header) input accum n 0)
        (stock header (input.drop d) ((blockWord p new).reverse ++ accum) n (d - input.length)) t := by
  intro new
  let start := stock header input accum n 0
  let base := update start Port.prime (List.replicate p true)
  let s₁ := maskState Port.dim Port.input Port.selected Port.error base d input 0 0
  let missed := d - input.length
  let tail := input.drop d
  let s₂ := maskState Port.dim Port.input Port.selected Port.error base 0 tail new missed
  obtain ⟨tc, htc, hc⟩ := consumeMask_run Port.dim Port.input Port.selected Port.error
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) base d input 0 0
  simp only [Nat.zero_add] at hc
  change Code.Runs (consumeMask .dim .input .selected .error) s₁ s₂ tc at hc
  have hp : s₂ .prime = List.replicate p true := by simp [s₂, base, maskState]
  have hr₁ := pushUnaryRev_run Port.prime Port.accum (by decide) s₂ p hp
  let s₃ := update (update s₂ Port.prime []) Port.accum ((unary p).reverse ++ s₂ .accum)
  have hsel : s₃ .selected = List.replicate new true := by
    simp [s₃, s₂, maskState]
  have hr₂ := pushUnaryRev_run Port.selected Port.accum (by decide) s₃ new hsel
  have hOut : update (update s₃ Port.selected []) Port.accum
      ((unary new).reverse ++ s₃ .accum) =
      stock header tail ((blockWord p new).reverse ++ accum) n missed := by
    funext k
    cases k <;> simp [s₃, s₂, base, start, stock, maskState, blockWord, List.reverse_append,
      List.append_assoc]
  rw [hOut] at hr₂
  have ht : Code.Runs ((Code.seq (consumeMask .dim .input .selected .error) emitBlock))
      s₁ _ (tc + ((2 * p + 2) + (2 * new + 2))) :=
    Code.Runs.seq hc (Code.Runs.seq hr₁ hr₂)
  have hIn : pairFields start Port.header Port.prime Port.dim p d header = s₁ := by
    funext k
    cases k <;> simp [start, s₁, base, stock, pairFields, maskState]
  have hr := readPairWith_some Port.header Port.prime Port.dim Port.error
    (Code.seq (consumeMask .dim .input .selected .error) emitBlock)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    start _ rfl rfl rfl p d header _ (hIn ▸ ht)
  have ht' : update start Port.header (unary p ++ unary d ++ header) =
      stock (blockWord p d ++ header) input accum n 0 := by
    funext k
    cases k <;> simp [start, stock, blockWord, List.append_assoc]
  rw [ht'] at hr
  refine ⟨2 * (p + d) + 8 + (tc + ((2 * p + 2) + (2 * new + 2))), ?_, hr⟩
  have hnew : new ≤ d :=
    (List.length_filter_le _ _).trans (by simp)
  omega

private structure WalkResult where
  tail : Word
  accumulated : Word
  missed : Nat

private def walk (input accum : Word) : SpaceHeader → WalkResult
  | [] => ⟨input, accum, 0⟩
  | (p, d) :: header =>
    let new := ((input.take d).filter id).length
    let r := (blockWord p new).reverse ++ accum
    if d ≤ input.length then walk (input.drop d) r header
    else ⟨[], r, d - input.length⟩

private def scanBlocks : Code Port :=
  Code.loop .header Option.isSome
    (Code.test .error Option.isSome (clearStack .header) stepBlock)

private theorem scanBlock_run (header : SpaceHeader) (input accum : Word) (n : Nat) :
    let r := walk input accum header
    ∃ t ≤ 10 * (headerFields header).length + 1,
      Code.Runs scanBlocks (stock (headerFields header) input accum n 0)
        (stock [] r.tail r.accumulated n r.missed) t := by
  induction header generalizing input accum with
  | nil =>
    exact ⟨1, by simp [headerFields], Code.Runs.stop rfl⟩
  | cons row header ih =>
    obtain ⟨p, d⟩ := row
    let new := ((input.take d).filter id).length
    let r := (blockWord p new).reverse ++ accum
    let s := stock (blockWord p d ++ headerFields header) input accum n 0
    let mid := stock (headerFields header) (input.drop d) r n (d - input.length)
    obtain ⟨t, ht, hstep⟩ := blockStep_run p d n (headerFields header) input accum
    change Code.Runs stepBlock s mid t at hstep
    have hhead : (s .header).head?.isSome = true := by simp [s, stock, blockWord, unary]
    have hblock := Code.Runs.no (a := clearStack Port.header)
      (k := Port.error) (f := Option.isSome) (by simp [s, stock]) hstep
    have hL : (headerFields ((p, d) :: header)).length =
        p + d + 2 + (headerFields header).length := by
      change (blockWord p d ++ headerFields header).length = _
      simp [blockWord_length]
    by_cases h : d ≤ input.length
    · have hm : d - input.length = 0 := Nat.sub_eq_zero_of_le h
      have he : mid = stock (headerFields header) (input.drop d) r n 0 := by simp only [mid, hm]
      rw [he] at hblock
      obtain ⟨u, hu, hr⟩ := ih (input.drop d) r
      refine ⟨1 + (1 + t) + u, by omega, ?_⟩
      have hrun := Code.Runs.again hhead hblock hr
      show Code.Runs scanBlocks s (stock [] (walk _ _ _).tail
        (walk _ _ _).accumulated n (walk _ _ _).missed) _
      simpa [scanBlocks, walk, r, new, h] using hrun
    · have hdrop : input.drop d = [] := List.drop_eq_nil_of_le (by omega)
      let done := stock [] [] r n (d - input.length)
      rw [show mid = stock (headerFields header) [] r n (d - input.length) by
        simp only [mid, hdrop]] at hblock
      have hrest : ∃ u ≤ 2 * (headerFields header).length + 4,
          Code.Runs scanBlocks (stock (headerFields header) [] r n (d - input.length)) done u := by
        cases hh : headerFields header with
        | nil => exact ⟨1, by simp, Code.Runs.stop rfl⟩
        | cons a tail =>
          let start := stock (headerFields header) [] r n (d - input.length)
          have h₁ := clearStack_run Port.header start
          have hlen : (start .header).length = (headerFields header).length := rfl
          rw [hlen] at h₁
          have hclear : update start Port.header [] = done := by
            funext k
            cases k <;> simp [start, done, stock]
          rw [hclear] at h₁
          have herr : (start .error).head?.isSome = true := by
            have hn : d - input.length ≠ 0 := by omega
            cases hd : d - input.length with
            | zero => contradiction
            | succ d' => simp [start, stock, hd, List.replicate_succ]
          have hgo : (start .header).head?.isSome = true := by simp [start, stock, hh]
          have hrun := Code.Runs.again (k := Port.header) (f := Option.isSome) hgo
            (Code.Runs.yes (k := Port.error) (f := Option.isSome) (b := stepBlock) herr h₁)
            (Code.Runs.stop (s := done) (by simp [done, stock]))
          refine ⟨1 + (1 + (2 * (headerFields header).length + 1)) + 1, by rw [hh]; omega, ?_⟩
          simpa [scanBlocks, start, hh] using hrun
      obtain ⟨u, hu, hr⟩ := hrest
      refine ⟨1 + (1 + t) + u, by omega, ?_⟩
      have hrun := Code.Runs.again hhead hblock hr
      simpa [scanBlocks, s, headerFields, blockWord, walk, done, r, new, h] using hrun


private theorem splitPrefix_eq (d : Nat) (w : Word) :
    splitPrefix d w = if d ≤ w.length then some (w.take d, w.drop d) else none := by
  induction d generalizing w with
  | zero => simp [splitPrefix]
  | succ d ih =>
    cases w with
    | nil => simp [splitPrefix]
    | cons b w =>
      simp only [splitPrefix, ih, List.length_cons, Nat.succ_le_succ_iff]
      split <;> rfl

private theorem walk_correct (header : SpaceHeader) (input accum : Word) :
    match eliminationChartHeader header input with
      | none => (walk input accum header).missed ≠ 0
      | some (params, tail) =>
        walk input accum header = ⟨tail, (headerFields params).reverse ++ accum, 0⟩ ∧
          params.length = header.length := by
  induction header generalizing input accum with
  | nil => simp [AffineArrayScansSpec.eliminationChartHeader, walk, headerFields]
  | cons row header ih =>
    obtain ⟨p, d⟩ := row
    let new := ((input.take d).filter id).length
    let block := (blockWord p new).reverse ++ accum
    by_cases h : d ≤ input.length
    · have hi := ih (input.drop d) block
      cases htail : eliminationChartHeader header (input.drop d) with
      | none =>
        simpa [AffineArrayScansSpec.eliminationChartHeader, splitPrefix_eq, walk, h, htail, block, new] using hi
      | some pr =>
        obtain ⟨params, tail⟩ := pr
        simp only [htail] at hi
        obtain ⟨heq, hlen⟩ := hi
        have hh : (headerFields ((p, new) :: params)).reverse ++ accum =
            (headerFields params).reverse ++ block := by
          change (blockWord p new ++ headerFields params).reverse ++ accum = _
          simp [List.reverse_append, List.append_assoc, block]
        simp [AffineArrayScansSpec.eliminationChartHeader, splitPrefix_eq, walk, h, htail, block, new,
          hlen, hh, heq]
    · have hm : d - input.length ≠ 0 := by omega
      simpa [AffineArrayScansSpec.eliminationChartHeader, splitPrefix_eq, walk, h] using hm

private theorem walk_bounded (header : SpaceHeader) (input accum : Word) :
    let r := walk input accum header
    r.tail.length ≤ input.length ∧ r.accumulated.length ≤ (headerFields header).length + accum.length ∧
      r.missed ≤ (headerFields header).length := by
  induction header generalizing input accum with
  | nil => simp [walk, headerFields]
  | cons row header ih =>
    obtain ⟨p, d⟩ := row
    let new := ((input.take d).filter id).length
    let block := (blockWord p new).reverse ++ accum
    have hn : new ≤ d := (List.length_filter_le _ _).trans (by simp)
    have hh : (headerFields ((p, d) :: header)).length =
        p + d + 2 + (headerFields header).length := by
      change (blockWord p d ++ headerFields header).length = _
      simp [blockWord_length]
    have hb : block.length = p + new + 2 + accum.length := by simp [block, blockWord_length]
    by_cases h : d ≤ input.length
    · have hi := ih (input.drop d) block
      obtain ⟨ht, ha, hm⟩ := hi
      have hd : (input.drop d).length ≤ input.length := by simp
      simpa only [walk, ite_eq_left h, hh, block, new] using
        (show (walk (input.drop d) block header).tail.length ≤ input.length ∧
          (walk (input.drop d) block header).accumulated.length ≤
            p + d + 2 + (headerFields header).length + accum.length ∧
          (walk (input.drop d) block header).missed ≤
            p + d + 2 + (headerFields header).length from ⟨ht.trans hd, by omega, by omega⟩)
    · have hh' : (walk input accum ((p, d) :: header)) =
          ⟨[], block, d - input.length⟩ := ite_eq_right h
      rw [hh', hh]
      dsimp
      omega

private def decodePair : Code Port :=
  Code.seq (untag .input .temp)
    (Code.seq (Code.action (Action.pop .input))
      (Code.seq (moveStack .temp .header) (readUnaryInto .header .count .error)))

private theorem decodePair_run (header : SpaceHeader) (input : Word) :
    Code.Runs decodePair (only .input (separatePair (writeSpaceHeader header, input)))
      (stock (headerFields header) input [] header.length 0)
      (5 * (writeSpaceHeader header).length + 2 * header.length + 6) := by
  let base : Store Port := fun _ => []
  let word := writeSpaceHeader header
  let tail := headerFields header
  let mid₁ := update (update base Port.input (false :: input)) Port.temp word.reverse
  let mid₂ := update (update base Port.input input) Port.temp word.reverse
  let mid₃ := update (update base Port.input input) Port.header word
  have h₀ : update base Port.input (separatePair (word, input)) =
      only .input (separatePair (word, input)) := by
    funext k
    cases k <;> rfl
  have h₁ := untag_run Port.input Port.temp (by decide) base word input
  rw [h₀] at h₁
  rw [show base Port.temp = [] from rfl, List.append_nil] at h₁
  change Code.Runs (untag .input .temp) _ mid₁ _ at h₁
  have h₂ := Code.Runs.action (Action.pop Port.input) mid₁
  have hout₂ : Action.perform (Action.pop Port.input) mid₁ = mid₂ := by
    funext k
    cases k <;> simp [Action.perform, mid₁, mid₂]
  rw [hout₂] at h₂
  have h₃ := moveStack_run Port.temp Port.header (by decide) mid₂
  have htemp : mid₂ .temp = word.reverse := by simp [mid₂]
  rw [htemp, List.length_reverse, List.reverse_reverse] at h₃
  have hout₃ : update (update mid₂ Port.temp []) Port.header (word ++ mid₂ .header) = mid₃ := by
    funext k
    cases k <;> simp [mid₃, mid₂, base]
  rw [hout₃] at h₃
  let base₄ := update base Port.input input
  have h₄ := readUnaryInto_some Port.header Port.count Port.error (by decide)
    base₄ header.length tail
  change Code.Runs _ mid₃ _ _ at h₄
  have hout₄ : update (update base₄ Port.header tail) Port.count
      (List.replicate header.length true ++ base₄ .count) =
      stock tail input [] header.length 0 := by
    funext k
    cases k <;> simp [base₄, base, stock]
  rw [hout₄] at h₄
  have h := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))
  have ht : 3 * word.length + 1 + (1 + (2 * word.length + 1 + (2 * header.length + 3))) =
      5 * word.length + 2 * header.length + 6 := by omega
  rw [ht] at h
  exact h

private def drainToOutput : Code Port :=
  Code.seq (moveStack .input .temp) (moveStack .temp .output)

private theorem drainToOutput_run (s : Store Port) (ht : s .temp = []) :
    Code.Runs drainToOutput s (update (update s Port.input []) Port.output (s .input ++ s .output))
      (4 * (s .input).length + 2) := by
  let mid := update (update s Port.input []) Port.temp (s .input).reverse
  have h₁ := moveStack_run Port.input Port.temp (by decide) s
  rw [ht, List.append_nil] at h₁
  change Code.Runs _ s mid _ at h₁
  have h₂ := moveStack_run Port.temp Port.output (by decide) mid
  have hm : mid .temp = (s .input).reverse := by simp [mid]
  have ho : mid .output = s .output := by simp [mid]
  rw [hm, ho, List.reverse_reverse, List.length_reverse] at h₂
  have he : update (update mid Port.temp []) Port.output (s .input ++ s .output) =
      update (update s Port.input []) Port.output (s .input ++ s .output) := by
    funext k
    cases k <;> simp [mid, ht]
  rw [he] at h₂
  have hr := Code.Runs.seq h₁ h₂
  have htime : (2 * (s .input).length + 1) + (2 * (s .input).length + 1) =
      4 * (s .input).length + 2 := by omega
  rw [htime] at hr
  exact hr

private def acceptResult : Code Port :=
  Code.seq drainToOutput
    (Code.seq (Code.action (Action.push .output false))
      (Code.seq (tagReversed .accum .output)
        (Code.seq (Code.action (Action.push .output false))
          (Code.seq (Code.action (Action.push .output true))
            (Code.seq (tagReversed .count .output) (Code.action (Action.push .output true)))))))

private theorem acceptResult_run (shape : SpaceHeader) (payload : Word) :
    Code.Runs acceptResult (stock [] payload (headerFields shape).reverse shape.length 0)
      (only .output (optionalPair (some (writeSpaceHeader shape, payload))))
      (3 * shape.length + 3 * (headerFields shape).length + 4 * payload.length + 8) := by
  let s := stock [] payload (headerFields shape).reverse shape.length 0
  let rev := (headerFields shape).reverse
  let mid₁ := update (stock [] [] rev shape.length 0) Port.output payload
  have h₁ := drainToOutput_run s rfl
  have he₁ : update (update s Port.input []) Port.output (s .input ++ s .output) = mid₁ := by
    funext k
    cases k <;> simp [s, mid₁, stock, rev]
  rw [he₁] at h₁
  let mid₂ := update (stock [] [] rev shape.length 0) Port.output (false :: payload)
  have h₂ := Code.Runs.action (Action.push Port.output false) mid₁
  have he₂ : Action.perform (Action.push Port.output false) mid₁ = mid₂ := by
    simp [Action.perform, mid₁, mid₂]
  rw [he₂] at h₂
  let base := stock [] [] [] shape.length 0
  let packed := separatePair (headerFields shape, payload)
  let mid₃ := update base Port.output packed
  have h₃ := tagReversed_run Port.accum Port.output (by decide) base rev (false :: payload)
  have he₃ : update (update base Port.accum rev) Port.output (false :: payload) = mid₂ := by
    funext k
    cases k <;> simp [base, mid₂, stock]
  have ho₃ : update (update base Port.accum []) Port.output
      (rev.reverse.flatMap (fun b => [true, b]) ++ false :: payload) = mid₃ := by
    funext k
    cases k <;> simp [base, stock, rev, packed, mid₃, TimeModelSpec.separatePair]
  rw [he₃, ho₃] at h₃
  let mid₄ := update base Port.output (false :: packed)
  have h₄ := Code.Runs.action (Action.push Port.output false) mid₃
  have he₄ : Action.perform (Action.push Port.output false) mid₃ = mid₄ := by
    simp [Action.perform, mid₃, mid₄]
  rw [he₄] at h₄
  let mid₅ := update base Port.output (true :: false :: packed)
  have h₅ := Code.Runs.action (Action.push Port.output true) mid₄
  have he₅ : Action.perform (Action.push Port.output true) mid₄ = mid₅ := by
    simp [Action.perform, mid₄, mid₅]
  rw [he₅] at h₅
  let z : Store Port := fun _ => []
  let mid₆ := only Port.output (separatePair (writeSpaceHeader shape, payload))
  have h₆ := tagReversed_run Port.count Port.output (by decide) z
    (List.replicate shape.length true) (true :: false :: packed)
  have he₆ : update (update z Port.count (List.replicate shape.length true)) Port.output
      (true :: false :: packed) = mid₅ := by
    funext k
    cases k <;> simp [base, mid₅, stock, z]
  have ho₆ : update (update z Port.count []) Port.output
      ((List.replicate shape.length true).reverse.flatMap (fun b => [true, b]) ++
        true :: false :: packed) = mid₆ := by
    funext k
    cases k <;> simp [z, only, mid₆, packed, TimeModelSpec.separatePair, writeSpaceHeader, AffineArrayScansSpec.writeSpaceHeader,
      ScopedFieldWordsSpec.encodeList, unary, headerFields, List.flatMap_append, List.append_assoc]
  rw [he₆, ho₆, List.length_replicate] at h₆
  have h₇ := Code.Runs.action (Action.push Port.output true) mid₆
  have ho₇ : Action.perform (Action.push Port.output true) mid₆ =
      only .output (optionalPair (some (writeSpaceHeader shape, payload))) := by
    funext k
    cases k <;> simp [Action.perform, only, TimeModelSpec.optionalPair, mid₆]
  rw [ho₇] at h₇
  have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃
    (Code.Runs.seq h₄ (Code.Runs.seq h₅ (Code.Runs.seq h₆ h₇)))))
  have ht : (4 * (s .input).length + 2) + (1 + ((3 * rev.length + 1) +
      (1 + (1 + ((3 * shape.length + 1) + 1))))) =
      3 * shape.length + 3 * (headerFields shape).length + 4 * payload.length + 8 := by
    simp only [s, stock, rev, List.length_reverse]
    omega
  rw [ht] at hr
  exact hr

private def rejectResult : Code Port :=
  Code.seq (clearStack .input)
    (Code.seq (clearStack .accum) (Code.seq (clearStack .count) (clearStack .error)))

private theorem rejectResult_run (payload accum : Word) (count missed : Nat) :
    Code.Runs rejectResult (stock [] payload accum count missed)
      (only .output []) (2 * (payload.length + accum.length + count + missed) + 4) := by
  let s := stock [] payload accum count missed
  let mid₁ := stock [] [] accum count missed
  let mid₂ := stock [] [] [] count missed
  let mid₃ := stock [] [] [] 0 missed
  let mid₄ := stock [] [] [] 0 0
  have h₁ := clearStack_run Port.input s
  have h₂ := clearStack_run Port.accum mid₁
  have h₃ := clearStack_run Port.count mid₂
  have h₄ := clearStack_run Port.error mid₃
  have he₁ : update s Port.input [] = mid₁ := by funext k; cases k <;> simp [s, mid₁, stock]
  have he₂ : update mid₁ Port.accum [] = mid₂ := by funext k; cases k <;> simp [mid₁, mid₂, stock]
  have he₃ : update mid₂ Port.count [] = mid₃ := by funext k; cases k <;> simp [mid₂, mid₃, stock]
  have he₄ : update mid₃ Port.error [] = mid₄ := by funext k; cases k <;> simp [mid₃, mid₄, stock]
  have he : mid₄ = only .output [] := by funext k; cases k <;> simp [mid₄, only, stock]
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [he₃] at h₃
  rw [he₄, he] at h₄
  have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))
  simp only [s, mid₁, mid₂, mid₃, stock, List.length_replicate] at hr
  convert hr using 1 <;> first | rfl | omega

private def fullScan : Code Port :=
  Code.seq decodePair (Code.seq scanBlocks
    (Code.test .error Option.isSome rejectResult acceptResult))

def inputWord (p : SpaceHeader × Word) : Word :=
  separatePair (writeSpaceHeader p.1, p.2)

def outputWord (p : Option (SpaceHeader × Word)) : Word :=
  optionalPair (p.map fun q => (writeSpaceHeader q.1, q.2))

/-- The free-coordinate scan reads one Boolean per ambient coordinate and
writes the new widths in the original prime order. Short masks reject. -/
theorem eliminationChartHeader_time : polyTime inputWord outputWord
    (fun p => eliminationChartHeader p.1 p.2) := by
  apply Code.polyTime fullScan .input .output inputWord outputWord _ (C 36 * X + C 24)
  rintro ⟨shape, input⟩
  let word := writeSpaceHeader shape
  let r := walk input [] shape
  have hin : (inputWord (shape, input)).length = 2 * word.length + 1 + input.length := by
    simp [inputWord, TimeModelSpec.separatePair, word]
    omega
  have hwidth : word.length = shape.length + 1 + (headerFields shape).length := by
    simp [word, AffineArrayScansSpec.writeSpaceHeader, headerFields, ScopedFieldWordsSpec.encodeList, unary]
    omega
  have h₁ := decodePair_run shape input
  obtain ⟨t, ht, h₂⟩ := scanBlock_run shape input [] shape.length
  have hh := walk_correct shape input []
  have hhB := walk_bounded shape input []
  simp only [inputWord, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [show (separatePair (writeSpaceHeader shape, input)).length = 2 * word.length + 1 + input.length
    from hin]
  cases hspec : eliminationChartHeader shape input with
  | none =>
    simp only [hspec] at hh
    change r.missed ≠ 0 at hh
    have hbool : ((stock [] r.tail r.accumulated shape.length r.missed) .error).head?.isSome = true := by
      cases he : r.missed with
      | zero => contradiction
      | succ m => simp [stock, List.replicate_succ]
    have h₃ := Code.Runs.yes (k := Port.error) (f := Option.isSome) (b := acceptResult)
      hbool (rejectResult_run r.tail r.accumulated shape.length r.missed)
    have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂ h₃)
    have ht' : r.tail.length ≤ input.length := hhB.1
    have ha : r.accumulated.length ≤ (headerFields shape).length := by simpa [r] using hhB.2.1
    have hm : r.missed ≤ (headerFields shape).length := hhB.2.2
    refine ⟨_, ?_, hr⟩
    change (5 * word.length + 2 * shape.length + 6) +
      (t + (1 + (2 * (r.tail.length + r.accumulated.length + shape.length + r.missed) + 4))) + 1 ≤ _
    omega
  | some p =>
    obtain ⟨params, tail⟩ := p
    simp only [hspec, List.append_nil] at hh
    obtain ⟨he, hn⟩ := hh
    rw [he] at h₂
    have hbool : ((stock [] tail (headerFields params).reverse params.length 0) .error).head?.isSome =
        false := rfl
    have h₃ := Code.Runs.no (k := Port.error) (f := Option.isSome) (a := rejectResult)
      hbool (acceptResult_run params tail)
    rw [hn] at h₃
    have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂ h₃)
    rw [he] at hhB
    have htail : tail.length ≤ input.length := hhB.1
    have ha : (headerFields params).length ≤ (headerFields shape).length := by simpa using hhB.2.1
    refine ⟨_, ?_, hr⟩
    change (5 * word.length + 2 * shape.length + 6) +
      (t + (1 + (3 * shape.length + 3 * (headerFields params).length + 4 * tail.length + 8))) + 1 ≤ _
    omega

end FreeMaskScan
section FramedRowPayloads

open TimeModelSpec (Word optionalPair pairWords unpairWords separatePair polyTime unary readList)
open FrameEncoding
open FrameEncoding.RetainedPair
open FrameWordScans (recordStream)
open private readList_length splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def successfulPayload : Word → Option Word
  | true :: payload => some payload
  | _ => none

private def taggedWord : Option Word → Word :=
  fun v => (v.map fun payload => true :: payload).getD []

private def takeSuccessfulPayload : Word → Word :=
  taggedWord ∘ successfulPayload

private theorem takeSuccessfulPayload_time : polyTime id id takeSuccessfulPayload := by
  let lookup : Word → Option Word
    | [true] => some []
    | _ => none
  have h := FrameEncoding.BoundedPrefix.time 1 0 lookup (by
    intro before after _ he
    cases before with
    | nil => cases he
    | cons b before => cases b <;> cases before <;> cases he <;> simp)
  refine RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro w
  rcases w with _ | ⟨a,w⟩
  · rfl
  cases a <;> rfl

private def acceptFramedPayload (p : Word × Word) : Option (Word × Word) :=
  (successfulPayload p.1).map (fun payload => (payload, p.2))

private theorem acceptFramedPayload_time :
    polyTime separatePair optionalPair acceptFramedPayload := by
  have h := RetainedPair.mapRight false takeSuccessfulPayload_time
  let next (p : Word × Word) := (p.2, successfulPayload p.1)
  have hswap : polyTime separatePair
      (fun p : Word × Option Word => separatePair (p.1, taggedWord p.2)) next :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl)
      (FrameWordScans.polyTime_comp RetainedPair.swapTime h)
  have hpromote : polyTime (fun p : Word × Option Word => separatePair (p.1, taggedWord p.2))
      optionalPair (fun p => p.2.map (fun row => (p.1, row))) :=
    RetainedPair.reencode id (fun ⟨_,p⟩ => by cases p <;> rfl) (fun ⟨_,p⟩ => by cases p <;> rfl)
      (RetainedPair.promoteEncodedTime (id : Word → Word))
  have hswap₂ : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (p.2, p.1))) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime RetainedPair.swapTime)
  have all := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hswap hpromote) hswap₂
  refine RetainedPair.reencode id (fun _ => rfl) ?_ all
  rintro ⟨row, tail⟩
  cases hr : successfulPayload row <;> simp [acceptFramedPayload, next, hr, Function.comp_def]

/-- Read a single length-framed success reply. The inner success marker
is checked and stripped without scanning the unconsumed suffix. -/
abbrev readFramedPayload := AffineArrayScansSpec.readFramedPayload

private theorem readFramedPayload_eq (input : Word) :
    readFramedPayload input = (TimeModelSpec.unpairWords input).bind acceptFramedPayload := by
  change AffineArrayScansSpec.readFramedPayload input = _
  unfold AffineArrayScansSpec.readFramedPayload
  cases h : TimeModelSpec.unpairWords input with
  | none => rfl
  | some parts =>
    rcases parts with ⟨record, suffix⟩
    rcases record with _ | ⟨bit, body⟩
    · rfl
    · cases bit <;> rfl

theorem readFramedPayload_time :
    polyTime id optionalPair readFramedPayload := by
  let doubleOptional := fun p : Option (Option (Word × Word)) =>
    (p.map fun row => true :: optionalPair row).getD []
  have ht : polyTime optionalPair doubleOptional (Option.map acceptFramedPayload) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.mapOptionalTime acceptFramedPayload_time)
  have h := FrameWordScans.polyTime_comp TopicsUA.CSP.unpairWords_polyTime ht
  -- Flatten the outer optional tag, keeping the reader's sole success tag.
  have hcopy : polyTime optionalPair id (optionalPair : Option (Word × Word) → Word) :=
    RetainedPair.reencode optionalPair (fun _ => rfl) (fun _ => rfl)
      (FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
  have hall := FrameWordScans.polyTime_comp h (RetainedPair.runOptional hcopy)
  refine RetainedPair.reencode id (fun _ => rfl) ?_ hall
  intro w
  cases ho : unpairWords w <;> simp [readFramedPayload_eq, ho, Function.comp_def, TimeModelSpec.optionalPair] <;> rfl

theorem readFramedPayload_bounds {input report tail : Word}
    (h : readFramedPayload input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ input.length := by
  rw [readFramedPayload_eq] at h
  obtain ⟨⟨record, rest⟩, hp, hr⟩ := Option.bind_eq_some_iff.mp h
  have hi := (TopicsUA.CSP.unpairWords_exact input record rest).mp hp
  cases record with
  | nil => cases hr
  | cons bit body =>
    cases bit
    · cases hr
    · injection hr with he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      change rest.length ≤ input.length ∧ body.length ≤ input.length
      rw [← hi, TopicsUA.CSP.pairWords_length, List.length_cons]
      omega

private theorem readFramedPayload_list (n : Nat) (input : Word) :
    readList readFramedPayload n input =
      (readList unpairWords n input).bind (fun (records, tail) =>
        (records.mapM successfulPayload).map (fun payloads => (payloads, tail))) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases hp : unpairWords input with
    | none => simp [readFramedPayload_eq, readList, hp]
    | some p =>
      obtain ⟨record, rest⟩ := p
      cases ht : readList unpairWords n rest with
      | none => simp [readFramedPayload_eq, readList, hp, ih, ht, acceptFramedPayload,
          Option.bind_assoc]
      | some p =>
        obtain ⟨records, tail⟩ := p
        cases hg : successfulPayload record <;>
          cases hs : records.mapM successfulPayload <;>
          simp [readFramedPayload_eq, readList, hp, ih, ht, acceptFramedPayload,
            hg, hs, List.mapM_cons]

private theorem readStream_recordStream (records : List Word)
    (fuel : Nat) (hlen : records.length ≤ fuel) :
    readStream fuel (recordStream records) = some records := by
  induction records generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons row rest ih =>
    obtain _ | fuel := fuel
    · simp at hlen
    · have hb : recordStream (row :: rest) = pairWords row (recordStream rest) := by
        simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]
      rw [hb]
      have hh : unpairWords (pairWords row (recordStream rest)) = some (row, recordStream rest) :=
        TopicsUA.CSP.unpairWords_pair _ _
      have hn : pairWords row (recordStream rest) ≠ [] := by
        simp [TimeModelSpec.pairWords]
      cases he : pairWords row (recordStream rest) with
      | nil => contradiction
      | cons b bs =>
        simp only [he] at hh
        have il := ih fuel (by simpa using hlen)
        simp [readStream, hh, il]

private theorem recordStream_length_ge_count (records : List Word) :
    records.length ≤ (recordStream records).length := by
  induction records with
  | nil => simp
  | cons row rest ih =>
    change (row :: rest).length ≤ (pairWords row [] ++ recordStream rest).length
    simp only [List.length_cons, List.length_append, TopicsUA.CSP.pairWords_length, List.length_nil]
    omega

private theorem emit_recordStream (records : List Word) :
    FrameWordScansSpec.emit (recordStream records) =
      true :: FrameWordScansSpec.writeCounted records := by
  simp [FrameWordScansSpec.emit, FrameWordScansSpec.reply,
    readStream_recordStream _ _ (recordStream_length_ge_count records)]

private def flattenPayloads : Option (Word × Word) → Word :=
  fun o => (o.map (fun p => FrameEncoding.CountedRecords.flatten
    ((FrameWordScansSpec.emit p.2).drop 1))).getD []

private theorem flattenPayloads_time : polyTime optionalPair id flattenPayloads := by
  have he : polyTime id id FrameWordScansSpec.emit :=
    RetainedPair.forget FrameWordScans.emitTime
  let dropSuccess : Word → Word
    | true :: payload => payload
    | _ => []
  have hd : polyTime id id dropSuccess := by
    have ht : polyTime id id (id : Word → Word) :=
      RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl)
        (FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
    have h := RetainedPair.retain ht
    unfold FrameEncodingSpec.RetainingTime at h
    have hk : polyTime id separatePair (fun w : Word => (w, w)) :=
      RetainedPair.duplicateTime
    have hm := FrameWordScans.polyTime_comp hk
      (RetainedPair.mapRight true ht)
    exact RetainedPair.reencode id (fun _ => rfl) (by
      intro w
      rcases w with _ | ⟨a,w⟩
      · rfl
      cases a <;> rfl) (FrameWordScans.polyTime_comp hm RetainedPair.secondTime)
  have h := FrameWordScans.polyTime_comp RetainedPair.secondTime
    (FrameWordScans.polyTime_comp he
      (FrameWordScans.polyTime_comp hd FrameEncoding.CountedRecords.flattenTime))
  refine RetainedPair.reencode id (fun o => by cases o <;> rfl) ?_ (RetainedPair.runOptional h)
  intro o
  cases o with
  | none => rfl
  | some p =>
    unfold flattenPayloads
    cases he : readStream p.2.length p.2 <;>
      simp [FrameWordScansSpec.emit, FrameWordScansSpec.reply, dropSuccess, he, Function.comp_def]

/-- Validate all frames and reply tags in the list. On success the result
is the tagged row count followed by the actual concatenated row payloads. -/
def flattenFramedPayloads (input : Word) : Word :=
  FrameWordScansSpec.reply do
    let records ← FrameWordScansSpec.readWhole input
    let rows ← records.mapM successfulPayload
    pure (unary rows.length ++ rows.flatten)

theorem flattenFramedPayloads_time : polyTime id id flattenFramedPayloads := by
  let readOne : Word → Word → Option (Word × Word) := fun _ w => readFramedPayload w
  have hs : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2) :=
    FrameWordScans.polyTime_comp RetainedPair.secondTime readFramedPayload_time
  have h := FrameEncoding.TableScan.collectTypedTime readOne 1
    (by
      intro store input report tail h
      obtain ⟨ha, hb⟩ := readFramedPayload_bounds h
      exact ⟨ha, by simpa using hb.trans (by omega : input.length ≤ store.length + input.length + 1)⟩)
    (FrameEncoding.TableScan.stepStateTime readOne hs)
  have hi : polyTime id optionalPair (fun w : Word => some (([] : Word), w)) :=
    RetainedPair.reencode id (eb := id) (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime
      [true, false])
  have hall := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hi h) flattenPayloads_time
  refine RetainedPair.reencode id (fun _ => rfl) ?_ hall
  intro input
  unfold flattenFramedPayloads FrameWordScansSpec.readWhole FrameWordScansSpec.readCounted
    FrameWordScansSpec.readCountedWith FrameEncoding.TableScan.collect
  simp only [Function.comp_apply, Bind.bind, Option.bind_some, id_eq]
  by_cases hn : TimeModelSpec.readUnary input = none
  · simp [hn, flattenPayloads, FrameWordScansSpec.reply]
  · obtain ⟨⟨n, tail⟩, hr⟩ := Option.ne_none_iff_exists'.mp hn
    simp only [hr, Option.bind_some]
    dsimp only [readOne]
    rw [readFramedPayload_list]
    cases hl : readList unpairWords n tail with
    | none => rfl
    | some p =>
      obtain ⟨records, remaining⟩ := p
      cases remaining <;> cases hs : records.mapM successfulPayload <;>
        simp [hs, flattenPayloads, FrameWordScansSpec.reply, emit_recordStream,
          FrameEncoding.CountedRecords.flatten_writeCounted]

end FramedRowPayloads


section Vectors

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open private readUnary_exact readUnary_encode readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

abbrev readResidue := AffineArrayScansSpec.readResidue
abbrev readResidues := AffineArrayScansSpec.readResidues
abbrev readVectorBlocks := AffineArrayScansSpec.readVectorBlocks
abbrev writeVectorBlocks := AffineArrayScansSpec.writeVectorBlocks
abbrev readCountedVectors := AffineArrayScansSpec.readCountedVectors
abbrev readResidueWord := AffineArrayScansSpec.readResidueWord
abbrev readResiduesWord := AffineArrayScansSpec.readResiduesWord
abbrev readVectorBlocksWord := AffineArrayScansSpec.readVectorBlocksWord
abbrev readCountedVectorsWord := AffineArrayScansSpec.readCountedVectorsWord

theorem readResidue_exact : AffineArrayScansSpec.ReadResidueExact := by
  intro p x input rest
  change readResidue p input = some (x, rest) ↔ _
  constructor
  · intro h
    obtain ⟨⟨n, tail⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hlt : n < p
    · have he : (n, tail) = (x, rest) := by simpa [hlt, pure] using h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hlt, readUnary_exact.mp hread⟩
    · simp [hlt] at h
  · rintro ⟨h, rfl⟩
    simp [AffineArrayScansSpec.readResidue, readUnary_encode, h]

private theorem encodedReadList {α : Type} (parse : Word → Option (α × Word))
    (write : α → Word) (hparse : ∀ {input a rest}, parse input = some (a, rest) →
      input = write a ++ rest) :
    ∀ {n input xs rest}, readList parse n input = some (xs, rest) →
      input = xs.flatMap write ++ rest := by
  intro n
  induction n with
  | zero =>
    intro input xs rest h
    change some ([], input) = some (xs, rest) at h
    cases h
    rfl
  | succ n ih =>
    intro input xs rest h
    change (parse input >>= fun q => readList parse n q.2 >>= fun r =>
      some (q.1 :: r.1, r.2)) = some (xs, rest) at h
    obtain ⟨⟨a, tail⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨as, endWord⟩, has, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    change readList parse n tail = some (as, endWord) at has
    rw [hparse ha, ih has, List.flatMap_cons, List.append_assoc]

theorem readVectorBlocks_splits : AffineArrayScansSpec.ReadVectorBlocksSplits := by
  intro header
  induction header with
  | nil =>
    intro blocks input rest h
    change some ([], input) = some (blocks, rest) at h
    cases h
    rfl
  | cons entry header ih =>
    obtain ⟨p, n⟩ := entry
    intro blocks input rest h
    change (readResidues p n input >>= fun q => readVectorBlocks header q.2 >>= fun r =>
      some (q.1 :: r.1, r.2)) = some (blocks, rest) at h
    obtain ⟨⟨values, tail⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨vs, endWord⟩, hvs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hs := encodedReadList (readResidue p) unary (fun h => (readResidue_exact.mp h).2) hv
    change readVectorBlocks header tail = some (vs, endWord) at hvs
    rw [hs, ih hvs]
    simp [AffineArrayScansSpec.writeVectorBlocks, List.append_assoc]

theorem readCountedVectors_splits : AffineArrayScansSpec.ReadCountedVectorsSplits := by
  intro header vs input rest h
  change (readUnary input >>= fun p => readList (readVectorBlocks header) p.1 p.2) =
    some (vs, rest) at h
  obtain ⟨⟨n, tail⟩, hn, hvs⟩ := Option.bind_eq_some_iff.mp h
  change readList (readVectorBlocks header) n tail = some (vs, rest) at hvs
  have hlen := readList_length (readVectorBlocks header) hvs
  have hs := encodedReadList (readVectorBlocks header) writeVectorBlocks
    (fun h => readVectorBlocks_splits h) hvs
  rw [readUnary_exact.mp hn, hlen, hs, List.append_assoc]

end Vectors

section NumericArrayMachine

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open Function (update)
open Polynomial (C X)
open private readUnary_exact readUnary_encode readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private Action Action.perform Action.skip Action.push Action.pop Action.move
  Code Code.action Code.seq Code.test Code.loop Code.Runs Code.Runs.action Code.Runs.seq
  Code.Runs.yes Code.Runs.no Code.Runs.stop Code.Runs.again Store only
  Code.polyTime readUnaryInto readUnaryInto_some readUnaryInto_none readUnary_none_iff
  clearStack clearStack_run moveStack moveStack_run copyStack copyStack_run
  readPairWith readPairWith_some pairFields appendCoordinateLabels appendCoordinateLabels_run
  repeatOnes repeatOnes_run
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private StackProgram.ScalarRegister StackProgram.ScalarRegister.input
  StackProgram.ScalarRegister.labels StackProgram.ScalarRegister.emitted
  StackProgram.ScalarRegister.errors StackProgram.ScalarRegister.val
  StackProgram.ScalarRegister.prime StackProgram.ScalarRegister.temporary
  StackProgram.validateScalars StackProgram.validateScalars_store_run StackProgram.scanScalars
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

namespace NumericArrayMachine


private def labelsOf (profile : SpaceHeader) : List Nat :=
  profile.flatMap fun pn => List.replicate pn.2 pn.1

private def fields (profile : SpaceHeader) : Word :=
  profile.flatMap fun pn => unary pn.1 ++ unary pn.2

private theorem header_fields (profile : SpaceHeader) :
    writeSpaceHeader profile = unary profile.length ++ fields profile := rfl

private def parseScalars (labels : List Nat) (input : Word) : Option (Word × Word) :=
  let result := StackProgram.scanScalars labels input
  if result.2.2 = 0 then some (result.2.1, result.1) else none

private theorem parseScalars_cons (p : Nat) (labels : List Nat) (input : Word) :
    parseScalars (p :: labels) input =
      (readResidue p input).bind (fun q =>
        (parseScalars labels q.2).map (fun r => (unary q.1 ++ r.1, r.2))) := by
  change _ = ((readUnary input).bind fun q =>
    if q.1 < p then some q else none).bind _
  unfold parseScalars
  cases h : readUnary input with
  | none => simp [StackProgram.scanScalars, h]
  | some val =>
    obtain ⟨n, tail⟩ := val
    by_cases hlt : n < p
    · simp only [StackProgram.scanScalars, h, hlt, ite_true, Nat.add_zero, Option.bind_some]
      split <;> rfl
    · simp [StackProgram.scanScalars, h, hlt]

private theorem parseScalars_append (ps qs : List Nat) (input : Word) :
    parseScalars (ps ++ qs) input =
      (parseScalars ps input).bind (fun q =>
        (parseScalars qs q.2).map (fun r => (q.1 ++ r.1, r.2))) := by
  induction ps generalizing input with
  | nil =>
    change parseScalars qs input = (parseScalars qs input).map (fun q => ([] ++ q.1, q.2))
    cases h : parseScalars qs input with
    | none => rfl
    | some q => cases q; rfl
  | cons p ps ih =>
    simp only [List.cons_append, parseScalars_cons]
    cases h : readResidue p input with
    | none => rfl
    | some v =>
      obtain ⟨x, tail⟩ := v
      simp only [Option.bind_some, ih]
      cases h₁ : parseScalars ps tail with
      | none => rfl
      | some a =>
        obtain ⟨w, rest⟩ := a
        cases h₂ : parseScalars qs rest <;> simp [h₂, List.append_assoc]

private theorem parseScalars_replicate (p n : Nat) (input : Word) :
    parseScalars (List.replicate n p) input = readResiduesWord ((p, n), input) := by
  induction n generalizing input with
  | zero => simp [parseScalars, StackProgram.scanScalars, AffineArrayScansSpec.readResiduesWord,
      AffineArrayScansSpec.readResidues, readList]
  | succ n ih =>
    rw [List.replicate_succ, parseScalars_cons]
    simp only [ih]
    change _ = (readList (readResidue p) (n + 1) input).map _
    rw [readList]
    cases h : readResidue p input with
    | none => rfl
    | some val =>
      obtain ⟨v, tail⟩ := val
      cases ht : readList (readResidue p) n tail <;>
        simp [AffineArrayScansSpec.readResiduesWord, AffineArrayScansSpec.readResidues, ht]

private theorem parseScalars_blocks (profile : SpaceHeader) (input : Word) :
    parseScalars (labelsOf profile) input = readVectorBlocksWord (profile, input) := by
  induction profile generalizing input with
  | nil => simp [labelsOf, parseScalars, StackProgram.scanScalars,
      AffineArrayScansSpec.readVectorBlocksWord, AffineArrayScansSpec.readVectorBlocks,
      AffineArrayScansSpec.writeVectorBlocks]
  | cons entry profile ih =>
    obtain ⟨p, n⟩ := entry
    change parseScalars (List.replicate n p ++ labelsOf profile) input = _
    rw [parseScalars_append, parseScalars_replicate]
    change _ = (readVectorBlocks ((p, n) :: profile) input).map _
    have he : readVectorBlocks ((p, n) :: profile) input =
        (readResidues p n input).bind (fun q =>
          (readVectorBlocks profile q.2).bind (fun r => some (q.1 :: r.1,r.2))) := rfl
    rw [he]
    simp only [AffineArrayScansSpec.readResiduesWord, AffineArrayScansSpec.readResidues]
    cases h : readList (readResidue p) n input with
    | none => rfl
    | some vals =>
      obtain ⟨xs, tail⟩ := vals
      simp only [Option.map_some, Option.bind_some, ih, AffineArrayScansSpec.readVectorBlocksWord]
      cases ht : readVectorBlocks profile tail <;>
        simp [ht, AffineArrayScansSpec.writeVectorBlocks]

private theorem scanScalars_sizes (ps : List Nat) (w : Word) :
    (StackProgram.scanScalars ps w).1.length + (StackProgram.scanScalars ps w).2.1.length ≤ w.length ∧
      (StackProgram.scanScalars ps w).2.2 ≤ ps.length := by
  induction ps generalizing w with
  | nil => simp [StackProgram.scanScalars]
  | cons p ps ih =>
    cases h : readUnary w with
    | none =>
      have h₀ := ih []
      simp only [List.length_nil] at h₀
      simp only [StackProgram.scanScalars, h, List.length_cons]
      change (StackProgram.scanScalars ps []).1.length +
        (StackProgram.scanScalars ps []).2.1.length ≤ w.length ∧
        (StackProgram.scanScalars ps []).2.2 + 1 ≤ ps.length + 1
      omega
    | some v =>
      obtain ⟨n, tail⟩ := v
      have hw := readUnary_exact.mp h
      have hs := ih tail
      have hb : (if n < p then 0 else 1 : Nat) ≤ 1 := by split <;> decide
      simp only [StackProgram.scanScalars,h,List.length_cons]
      change (StackProgram.scanScalars ps tail).1.length +
        (unary n ++ (StackProgram.scanScalars ps tail).2.1).length ≤ w.length ∧
        (StackProgram.scanScalars ps tail).2.2 + (if n < p then 0 else 1) ≤ ps.length + 1
      rw [hw, List.length_append, List.length_append]
      omega

private inductive Port
  | input | blockCount | key | width | reverseProfile | labels | emitted
  | error | val | prime | scratch | output | buffer | vectorCount
  deriving DecidableEq

private instance : Fintype Port :=
  ⟨{.input, .blockCount, .key, .width, .reverseProfile, .labels, .emitted,
    .error, .val, .prime, .scratch, .output, .buffer, .vectorCount}, by
    intro p; cases p <;> simp⟩

private def scalarPort (r : StackProgram.ScalarRegister) : Port := by
  cases r
  · exact .input
  · exact .labels
  · exact .emitted
  · exact .error
  · exact .val
  · exact .prime
  · exact .scratch

private theorem scalarPort_injective : Function.Injective scalarPort := by
  intro i j h
  cases i <;> cases j <;> first | rfl | (simp [scalarPort] at h)

private def stock (w : Word) (blocks : Nat) (ls out err : Word) : Store Port
  | .input => w
  | .blockCount => List.replicate blocks true
  | .reverseProfile => ls
  | .emitted => out
  | .error => err
  | _ => []

private def expandOne : Code Port :=
  readPairWith .input .key .width .error
    (Code.seq (appendCoordinateLabels .key .width .reverseProfile .scratch)
      (clearStack .key))

private theorem expandOne_run (p width blocks : Nat) (rest labels out : Word) :
    ∃ steps ≤ 2 * (p + width) + 8 + ((6 * p + 5) * width + 1 + (2 * p + 1)),
      Code.Runs expandOne (stock (unary p ++ unary width ++ rest) blocks labels out [])
        (stock rest blocks (((List.replicate width p).flatMap unary).reverse ++ labels) out []) steps := by
  let s := stock rest blocks labels out []
  let t := pairFields s Port.input Port.key Port.width p width rest
  have hkey : t .key = List.replicate p true := by rfl
  obtain ⟨n, hn, h₁⟩ := appendCoordinateLabels_run Port.key Port.width Port.reverseProfile Port.scratch
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t p width hkey (by rfl)
  let ls := ((List.replicate width p).flatMap unary).reverse ++ labels
  let t' := update (stock rest blocks ls out []) Port.key (List.replicate p true)
  have ht : t .reverseProfile = labels := rfl
  have hwidth : update t Port.width (List.replicate width true) = t := by
    funext k; cases k <;> rfl
  rw [ht, hwidth, show update (update t Port.reverseProfile ls) Port.width [] = t' by
    funext k; cases k <;> rfl] at h₁
  have h₂ := clearStack_run Port.key t'
  have he : update t' Port.key [] = stock rest blocks ls out [] := by
    funext k; cases k <;> rfl
  rw [he, show t' Port.key = List.replicate p true from rfl, List.length_replicate] at h₂
  have h := readPairWith_some Port.input Port.key Port.width Port.error _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    s (stock rest blocks ls out []) (by rfl) (by rfl) (by rfl) p width rest _ (Code.Runs.seq h₁ h₂)
  refine ⟨2 * (p + width) + 8 + (n + (2 * p + 1)), by omega, ?_⟩
  have he : update s Port.input (unary p ++ unary width ++ rest) =
      stock (unary p ++ unary width ++ rest) blocks labels out [] := by
    funext k; cases k <;> rfl
  rwa [he] at h


private def expandAll : Code Port := repeatOnes .blockCount expandOne

private def expansionCost (N : Nat) : Nat := (6 * N + 5) * N + 8 * N + 12

private theorem expandAll_run (profile : SpaceHeader) (data acc out : Word) (N : Nat)
    (hbound : (fields profile).length ≤ N) :
    ∃ steps ≤ expansionCost N * profile.length + 1,
      Code.Runs expandAll (stock (fields profile ++ data) profile.length acc out [])
        (stock data 0 (((labelsOf profile).flatMap unary).reverse ++ acc) out []) steps := by
  induction profile generalizing data acc out with
  | nil =>
    exact ⟨1, by simp, by simpa [expandAll, repeatOnes, fields, labelsOf] using
      (Code.Runs.stop (k := Port.blockCount) (f := (· == some true))
        (body := Code.seq (Code.action (Action.pop .blockCount)) expandOne)
        (s := stock data 0 acc out []) rfl)⟩
  | cons pn ps ih =>
    obtain ⟨p, width⟩ := pn
    have hh : p + 1 + (width + 1) + (fields ps).length ≤ N := by
      simp only [fields, List.flatMap_cons, List.length_append, unary, List.length_replicate,
        List.length_cons, List.length_nil, Nat.zero_add] at hbound ⊢
      omega
    obtain ⟨n, hn, h₁⟩ := expandOne_run p width ps.length (fields ps ++ data) acc out
    let ls := ((List.replicate width p).flatMap unary).reverse ++ acc
    obtain ⟨j, hj, h₂⟩ := ih data ls out (by omega)
    let z := stock (fields ((p, width) :: ps) ++ data) (((p, width) :: ps).length) acc out []
    have hpop := Code.Runs.action (Action.pop .blockCount) z
    have hz : Action.perform (Action.pop .blockCount) z =
        stock (unary p ++ unary width ++ (fields ps ++ data)) ps.length acc out [] := by
      funext k
      cases k <;> simp [z, fields, stock, Action.perform, List.append_assoc, List.replicate_succ]
    rw [hz] at hpop
    have hguard : (z .blockCount).head? = some true := by simp [z, stock, List.replicate_succ]
    have he : ((labelsOf ((p, width) :: ps)).flatMap unary).reverse ++ acc =
        ((labelsOf ps).flatMap unary).reverse ++ ls := by
      simp [labelsOf, ls, List.flatMap_append, List.reverse_append, List.append_assoc]
    rw [he]
    refine ⟨1 + (1 + n) + j, ?_, ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]
      have hmul := Nat.mul_le_mul (show 6 * p + 5 ≤ 6 * N + 5 by omega)
        (show width ≤ N by omega)
      simp only [expansionCost] at hj ⊢
      omega
    · change Code.Runs expandAll z _ _
      simpa [expandAll, repeatOnes] using
        (Code.Runs.again (k := Port.blockCount) (f := (· == some true))
          (by simp [hguard]) (Code.Runs.seq hpop h₁) h₂)

private def expand : Code Port :=
  Code.seq (readUnaryInto .input .blockCount .error) expandAll

private theorem expand_run (profile : SpaceHeader) (input : Word) (N : Nat)
    (hbound : (fields profile).length ≤ N) :
    ∃ steps ≤ 2 * profile.length + 3 + (expansionCost N * profile.length + 1),
      Code.Runs expand (only .input (writeSpaceHeader profile ++ input))
        (stock input 0 ((labelsOf profile).flatMap unary).reverse [] []) steps := by
  let source := fields profile ++ input
  let s := stock source 0 [] [] []
  have h₁ := readUnaryInto_some Port.input Port.blockCount Port.error (by decide)
    s profile.length source
  have hstart : update s Port.input (unary profile.length ++ source) =
      only .input (writeSpaceHeader profile ++ input) := by
    funext k
    cases k <;> simp [s, header_fields, only, stock, source, List.append_assoc]
  have hmid : update (update s Port.input source) Port.blockCount (List.replicate profile.length true ++ s .blockCount) =
      stock source profile.length [] [] [] := by
    funext k
    cases k <;> simp [s, stock]
  rw [hstart, hmid] at h₁
  obtain ⟨t, ht, h₂⟩ := expandAll_run profile input [] [] N hbound
  rw [List.append_nil] at h₂
  exact ⟨_, by omega, Code.Runs.seq h₁ h₂⟩

private def accept : Code Port :=
  Code.seq (moveStack .input .buffer)
    (Code.seq (moveStack .buffer .output)
      (Code.seq (Code.action (Action.push .output false))
        (Code.seq (FreeMaskScan.tagReversed .emitted .output)
          (Code.action (Action.push .output true)))))

private theorem accept_run (tail payload : Word) :
    Code.Runs accept (stock tail 0 [] payload.reverse [])
      (only .output (optionalPair (some (payload, tail))))
      (4 * tail.length + 3 * payload.length + 5) := by
  let s₀ := stock tail 0 [] payload.reverse []
  let s₁ := update (stock [] 0 [] payload.reverse []) Port.buffer tail.reverse
  let s₂ := update (stock [] 0 [] payload.reverse []) Port.output tail
  let s₃ := update (stock [] 0 [] payload.reverse []) Port.output (false :: tail)
  let s₄ := only Port.output (separatePair (payload, tail))
  have h₁ := moveStack_run Port.input Port.buffer (by decide) s₀
  have h₂ := moveStack_run Port.buffer Port.output (by decide) s₁
  have h₃ := Code.Runs.action (Action.push .output false) s₂
  have h₄ := FreeMaskScan.tagReversed_run Port.emitted Port.output (by decide) s₃
    payload.reverse (false :: tail)
  have h₅ := Code.Runs.action (Action.push .output true) s₄
  have he₁ : update (update s₀ Port.input []) Port.buffer
      ((s₀ .input).reverse ++ s₀ .buffer) = s₁ := by funext k; cases k <;> simp [s₀,s₁,stock]
  have he₂ : update (update s₁ Port.buffer []) Port.output
      ((s₁ .buffer).reverse ++ s₁ .output) = s₂ := by funext k; cases k <;> simp [s₁,s₂,stock]
  have he₃ : Action.perform (Action.push .output false) s₂ = s₃ := by
    funext k; cases k <;> simp [s₂,s₃,stock,Action.perform]
  have he₄ : update (update s₃ Port.emitted payload.reverse) Port.output (false :: tail) = s₃ := by
    funext k; cases k <;> simp [s₃,stock]
  have he₅ : update (update s₃ Port.emitted []) Port.output
      (payload.reverse.reverse.flatMap (fun b => [true,b]) ++ false :: tail) = s₄ := by
    funext k; cases k <;> simp [s₃,s₄,stock,only,TimeModelSpec.separatePair]
  have he₆ : Action.perform (Action.push .output true) s₄ =
      only .output (optionalPair (some (payload,tail))) := by
    funext k; cases k <;> simp [s₄,only,TimeModelSpec.optionalPair,Action.perform]
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [he₃] at h₃
  rw [he₄,he₅] at h₄
  rw [he₆] at h₅
  have h := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ (Code.Runs.seq h₄ h₅)))
  convert h using 1 <;> first | rfl | (simp [s₀,s₁,stock]; omega)

private def reject : Code Port :=
  Code.seq (clearStack .input) (Code.seq (clearStack .emitted) (clearStack .error))

private theorem reject_run (tail payload error : Word) :
    Code.Runs reject (stock tail 0 [] payload error) (only .output [])
      (2 * (tail.length + payload.length + error.length) + 3) := by
  have h₁ := clearStack_run Port.input (stock tail 0 [] payload error)
  have h₂ := clearStack_run Port.emitted (stock [] 0 [] payload error)
  have h₃ := clearStack_run Port.error (stock [] 0 [] [] error)
  have he₁ : update (stock tail 0 [] payload error) Port.input [] =
      stock [] 0 [] payload error := by funext k; cases k <;> rfl
  have he₂ : update (stock [] 0 [] payload error) Port.emitted [] =
      stock [] 0 [] [] error := by funext k; cases k <;> rfl
  have he₃ : update (stock [] 0 [] [] error) Port.error [] =
      only .output [] := by funext k; cases k <;> rfl
  rw [he₁] at h₁
  rw [he₂] at h₂
  rw [he₃] at h₃
  have h := Code.Runs.seq h₁ (Code.Runs.seq h₂ h₃)
  convert h using 1 <;> first | rfl | (simp [stock]; omega)

private def runScalars : Code Port :=
  Code.seq (moveStack .reverseProfile .labels)
    (Code.seq (StackProgram.validateScalars scalarPort) (Code.test .error Option.isSome reject accept))

private theorem count_le_labelLength (ps : List Nat) : ps.length ≤ (ps.flatMap unary).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hp : (unary p).length = p + 1 := by simp [unary]
    omega

private theorem runScalars_run (ps : List Nat) (input saved : Word) :
    ∃ steps ≤ 20 * input.length + 25 * (ps.flatMap unary).length + 3 * saved.length + 9,
      Code.Runs runScalars (stock input 0 (ps.flatMap unary).reverse saved.reverse [])
        (only .output (optionalPair ((parseScalars ps input).map fun (w, t) => (saved ++ w, t)))) steps := by
  let s := stock input 0 (ps.flatMap unary).reverse saved.reverse []
  let m := update (stock input 0 [] saved.reverse []) Port.labels (ps.flatMap unary)
  let r := StackProgram.scanScalars ps input
  let e := List.replicate r.2.2 true
  let d := stock r.1 0 [] (r.2.1.reverse ++ saved.reverse) e
  have h₁ := moveStack_run Port.reverseProfile Port.labels (by decide) s
  have he₁ : update (update s Port.reverseProfile []) Port.labels
      ((s .reverseProfile).reverse ++ s .labels) = m := by
    funext k; cases k <;> simp [s,m,stock]
  rw [he₁] at h₁
  obtain ⟨t, ht, h₂⟩ := StackProgram.validateScalars_store_run scalarPort scalarPort_injective m ps
    (by rfl) (by rfl) (by rfl) (by rfl)
  change t ≤ 15 * input.length + 21 * (ps.flatMap unary).length + 1 at ht
  have he₂ : update (update (update (update m Port.input r.1) Port.labels [])
      Port.emitted (r.2.1.reverse ++ saved.reverse)) Port.error e = d := by
    funext k; cases k <;> rfl
  have he' : m (scalarPort StackProgram.ScalarRegister.errors) = [] := rfl
  rw [he', List.append_nil] at h₂
  change Code.Runs (StackProgram.validateScalars scalarPort) m
    (update (update (update (update m Port.input r.1) Port.labels [])
      Port.emitted (r.2.1.reverse ++ saved.reverse)) Port.error e) t at h₂
  rw [he₂] at h₂
  have hs := (scanScalars_sizes ps input).1
  have herror := (scanScalars_sizes ps input).2.trans (count_le_labelLength ps)
  change r.1.length + r.2.1.length ≤ input.length at hs
  change r.2.2 ≤ (ps.flatMap unary).length at herror
  by_cases hz : r.2.2 = 0
  · have hc : (d .error).head?.isSome = false := by simp [d,stock,e,hz]
    have h₃ := accept_run r.1 (saved ++ r.2.1)
    rw [List.reverse_append] at h₃
    have hd : d = stock r.1 0 [] (r.2.1.reverse ++ saved.reverse) [] := by simp [d,e,hz]
    rw [← hd] at h₃
    have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂
      (Code.Runs.no (a := reject) hc h₃))
    refine ⟨2 * (s .reverseProfile).length + 1 +
      (t + (1 + (4 * r.1.length + 3 * (saved ++ r.2.1).length + 5))), ?_, ?_⟩
    · simp only [s,stock,List.length_reverse,List.length_append]
      omega
    · have ho : parseScalars ps input = some (r.2.1, r.1) := if_pos hz
      rw [ho]
      exact hr
  · have hc : (d .error).head?.isSome = true := by
      cases he : r.2.2 with
      | zero => exact False.elim (hz he)
      | succ n => simp [d,stock,e,he,List.replicate_succ]
    have h₃ := reject_run r.1 (r.2.1.reverse ++ saved.reverse) e
    have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂
      (Code.Runs.yes (b := accept) hc h₃))
    refine ⟨2 * (s .reverseProfile).length + 1 +
      (t + (1 + (2 * (r.1.length + (r.2.1.reverse ++ saved.reverse).length + e.length) + 3))), ?_, ?_⟩
    · simp only [s,stock,e,List.length_replicate,List.length_reverse,List.length_append]
      omega
    · have ho : parseScalars ps input = none := if_neg hz
      rw [ho]
      exact hr

private theorem labelsOf_length (profile : SpaceHeader) (N : Nat)
    (h : (fields profile).length ≤ N) :
    ((labelsOf profile).flatMap unary).length ≤ N * (fields profile).length := by
  induction profile with
  | nil => simp [labelsOf,fields]
  | cons pn ps ih =>
    obtain ⟨p, n⟩ := pn
    have hl : (fields ((p,n) :: ps)).length = p + 1 + (n + 1) + (fields ps).length := by
      simp [fields,unary]
      omega
    have hm := Nat.mul_le_mul_right n (show p + 1 ≤ N by omega)
    have htail := ih (by omega)
    rw [hl, Nat.mul_add]
    have hc : ((labelsOf ((p,n) :: ps)).flatMap unary).length =
        n * (p + 1) + ((labelsOf ps).flatMap unary).length := by
      simp [labelsOf,List.flatMap_append,List.length_flatMap,unary]
    rw [hc]
    calc
      _ ≤ N * n + N * (fields ps).length := Nat.add_le_add (by simpa [Nat.mul_comm] using hm) htail
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

private def scanVector : Code Port := Code.seq expand runScalars

private theorem plainVectorTime :
    polyTime (fun p : SpaceHeader × Word => writeSpaceHeader p.1 ++ p.2)
      optionalPair readVectorBlocksWord := by
  let b : Polynomial Nat := C 120 * (X + C 1)^3
  apply Code.polyTime scanVector .input .output _ _ _ b
  rintro ⟨profile, input⟩
  let N := (writeSpaceHeader profile ++ input).length
  have hlen : N = profile.length + 1 + (fields profile).length + input.length := by
    simp [N,header_fields,unary,List.append_assoc]
    omega
  have hprof : (fields profile).length ≤ N := by omega
  obtain ⟨n, hn, h₁⟩ := expand_run profile input N hprof
  obtain ⟨j, hj, h₂⟩ := runScalars_run (labelsOf profile) input []
  have hL := labelsOf_length profile N hprof
  have hL' := hL.trans (Nat.mul_le_mul_left N hprof)
  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.add_zero,
    parseScalars_blocks] at h₂ hj
  have h₂' : Code.Runs runScalars (stock input 0 ((labelsOf profile).flatMap unary).reverse [] [])
      (only Port.output (optionalPair (readVectorBlocksWord (profile,input)))) j := by
    cases h : readVectorBlocksWord (profile,input) with
    | none => simpa only [h, Option.map_none] using h₂
    | some q =>
      obtain ⟨w,t⟩ := q
      simpa only [h, Option.map_some] using h₂
  refine ⟨n + j, ?_, Code.Runs.seq h₁ h₂'⟩
  change n + j + 1 ≤ b.eval N
  have hn' : n ≤ 2 * N + 3 + (expansionCost N * N + 1) := by
    have h := Nat.mul_le_mul_left (expansionCost N) (show profile.length ≤ N by omega)
    omega
  have hj' : j ≤ 20 * N + 25 * (N * N) + 9 := by omega
  simp only [b,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X]
  simp only [expansionCost] at hn'
  nlinarith

end NumericArrayMachine

theorem readVectorBlocks_time : AffineArrayScansSpec.ReadVectorBlocksTime := by
  have hinput : polyTime (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      (fun p : SpaceHeader × Word => writeSpaceHeader p.1 ++ p.2) id :=
    FrameEncoding.RetainedPair.reencode (fun p : SpaceHeader × Word => (writeSpaceHeader p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) FrameEncoding.RetainedPair.concatTime
  change polyTime (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
    optionalPair readVectorBlocksWord
  have h := FrameWordScans.polyTime_comp hinput NumericArrayMachine.plainVectorTime
  exact FrameEncoding.RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h

theorem readResidues_time : AffineArrayScansSpec.ReadResiduesTime := by
  let view (p : (Nat × Nat) × Word) : SpaceHeader × Word := ([p.1], p.2)
  let encode (p : (Nat × Nat) × Word) :=
    separatePair (unary p.1.1 ++ unary p.1.2, p.2)
  have hconcat : polyTime encode id
      (fun p => (unary p.1.1 ++ unary p.1.2) ++ p.2) :=
    FrameEncoding.RetainedPair.reencode
      (fun p : (Nat × Nat) × Word => (unary p.1.1 ++ unary p.1.2, p.2))
      (fun _ => rfl) (fun _ => rfl) FrameEncoding.RetainedPair.concatTime
  have hinput : polyTime encode
      (fun p : SpaceHeader × Word => writeSpaceHeader p.1 ++ p.2) view := by
    have h := FrameWordScans.polyTime_comp hconcat
      (FrameEncoding.TableReplyParts.prependTime (unary 1))
    apply FrameEncoding.RetainedPair.reencode id (fun _ => rfl) ?_ h
    intro p
    simp [view, NumericArrayMachine.header_fields, NumericArrayMachine.fields, List.append_assoc]
  have h := FrameWordScans.polyTime_comp hinput NumericArrayMachine.plainVectorTime
  apply FrameEncoding.RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro ⟨⟨p,n⟩, input⟩
  change optionalPair (readResiduesWord ((p,n), input)) =
    optionalPair (readVectorBlocksWord ([(p,n)], input))
  rw [← NumericArrayMachine.parseScalars_blocks]
  have he : NumericArrayMachine.labelsOf [(p,n)] = List.replicate n p := by
    simp [NumericArrayMachine.labelsOf]
  rw [he, NumericArrayMachine.parseScalars_replicate]

open private FrameEncoding.TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding in
theorem readResidue_time : AffineArrayScansSpec.ReadResidueTime := by
  let view (p : Nat × Word) : (Nat × Nat) × Word := ((p.1, 1), p.2)
  have hid : polyTime id id (id : Word → Word) :=
    FrameWordScans.polyTime_comp FrameEncoding.RetainedPair.duplicateTime FrameEncoding.RetainedPair.secondTime
  have hpost : polyTime id id (fun w : Word => w ++ unary 1) :=
    show polyTime id id ((fun p : Word × Word => p.1 ++ p.2) ∘ (fun w : Word => (w, unary 1))) from
      FrameWordScans.polyTime_comp
        (FrameEncoding.RetainedPair.fanout (ec := (id : Word → Word)) hid
          (FrameEncoding.TableReplyParts.constantTime (unary 1)))
        FrameEncoding.RetainedPair.concatTime
  have hinput : polyTime (fun p : Nat × Word => separatePair (unary p.1,p.2))
      (fun p : (Nat × Nat) × Word => separatePair (unary p.1.1 ++ unary p.1.2,p.2)) view :=
    FrameEncoding.RetainedPair.reencode (fun p : Nat × Word => (unary p.1,p.2))
      (fun _ => rfl) (fun _ => rfl) (FrameEncoding.RetainedPair.mapLeft hpost)
  have h := FrameWordScans.polyTime_comp hinput readResidues_time
  apply FrameEncoding.RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro ⟨p,input⟩
  change optionalPair (readResidueWord (p,input)) = optionalPair (readResiduesWord ((p,1),input))
  change optionalPair ((readResidue p input).map _) =
    optionalPair ((readList (readResidue p) 1 input).map _)
  rw [readList]
  cases readResidue p input with
  | none => rfl
  | some a =>
    obtain ⟨n,t⟩ := a
    simp [readList, Option.bind_eq_bind, List.append_nil]

end NumericArrayMachine


section DenseArray

open TimeModelSpec (Word unary readList polyTime optionalPair separatePair)

abbrev DenseProfile := AffineArrayScansSpec.DenseProfile

abbrev alignDenseProfile := AffineArrayScansSpec.alignDenseProfile
abbrev readDenseBlocksAligned := AffineArrayScansSpec.readDenseBlocksAligned
abbrev readDenseBlocks := AffineArrayScansSpec.readDenseBlocks
abbrev writeDenseBlocks := AffineArrayScansSpec.writeDenseBlocks
abbrev writeDenseProfile := AffineArrayScansSpec.writeDenseProfile
abbrev denseInput := AffineArrayScansSpec.denseInput
abbrev readDenseBlocksWord := AffineArrayScansSpec.readDenseBlocksWord

namespace DenseArray

open private Action Action.perform Action.push Action.pop
  Code Code.action Code.seq Code.loop Code.Runs Code.Runs.action Code.Runs.seq Code.Runs.stop
  Code.Runs.again Code.polyTime Store only moveStack moveStack_run clearStack clearStack_run
  readUnaryInto readUnaryInto_some readPairWith readPairWith_some pairFields copyStack copyStack_run
  repeatOnes from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

private def flattened (profile : DenseProfile) : SpaceHeader :=
  profile.map fun (prime, height, width) => (prime, height * (width + 1))

private theorem readList_join {α : Type} (read : Word → Option (α × Word))
    (n m : Nat) (input : Word) :
    readList read (n + m) input =
      (do
        let (first, rest) ← readList read n input
        let (second, tail) ← readList read m rest
        pure (first ++ second, tail)) := by
  induction n generalizing input with
  | zero => simp [readList]
  | succ n ih =>
    rw [Nat.succ_add]
    cases hr : read input with
    | none => simp [readList, hr]
    | some pair =>
      obtain ⟨x, rest⟩ := pair
      simp only [readList, hr, Option.bind_eq_bind, Option.bind_some, ih]
      cases readList read n rest with
      | none => simp
      | some pair =>
        obtain ⟨first, mid⟩ := pair
        cases h₂ : readList read m mid <;> simp [h₂]

private theorem readList_rectangle (read : Word → Option (Nat × Word))
    (height width : Nat) (input : Word) :
    (readList (readList read width) height input).map (fun (rows, rest) => (rows.flatten, rest)) =
      readList read (height * width) input := by
  induction height generalizing input with
  | zero => simp [readList]
  | succ height ih =>
    rw [show (height + 1) * width = width + height * width by
      simp [Nat.add_mul, Nat.add_comm], readList_join read width (height * width) input]
    simp only [readList]
    cases readList read width input with
    | none => simp
    | some pair =>
      obtain ⟨row, tail⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [← ih tail]
      cases readList (readList read width) height tail <;> rfl

private theorem flatten_rows (rows : List (List Nat)) :
    rows.flatten.flatMap unary = rows.flatMap (List.flatMap unary) := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [ih]

private theorem readDense_flatten (profile : DenseProfile) (input : Word) :
    AffineArrayScansSpec.readVectorBlocks (flattened profile) input =
      (AffineArrayScansSpec.readDenseBlocksAligned profile input).map (fun (blocks, rest) => (blocks.map List.flatten, rest)) := by
  induction profile generalizing input with
  | nil => rfl
  | cons item profile ih =>
    obtain ⟨p, height, width⟩ := item
    have hr := readList_rectangle (readResidue p) height (width + 1) input
    change AffineArrayScansSpec.readVectorBlocks ((p, height * (width + 1)) :: flattened profile) input = _
    rw [AffineArrayScansSpec.readVectorBlocks]
    simp only [AffineArrayScansSpec.readDenseBlocksAligned, AffineArrayScansSpec.readResidues,
      Option.bind_eq_bind]
    rw [← hr]
    cases h : readList (readList (readResidue p) (width + 1)) height input with
    | none => rfl
    | some result =>
      obtain ⟨rows, tail⟩ := result
      simp only [Option.map_some, Option.bind_some]
      rw [show AffineArrayScansSpec.readVectorBlocks (flattened profile) tail =
        (AffineArrayScansSpec.readDenseBlocksAligned profile tail).map (fun (blocks, rest) => (blocks.map List.flatten, rest)) from ih tail]
      cases AffineArrayScansSpec.readDenseBlocksAligned profile tail <;> rfl

private theorem denseVector_agrees (profile : DenseProfile) (input : Word) :
    readDenseBlocksWord (profile, input) = readVectorBlocksWord (flattened profile, input) := by
  change AffineArrayScansSpec.readDenseBlocksWord (profile, input) =
    AffineArrayScansSpec.readVectorBlocksWord (flattened profile, input)
  unfold AffineArrayScansSpec.readDenseBlocksWord AffineArrayScansSpec.readVectorBlocksWord
  change (AffineArrayScansSpec.readDenseBlocksAligned profile input).map _ =
    (AffineArrayScansSpec.readVectorBlocks (flattened profile) input).map _
  rw [readDense_flatten]
  cases AffineArrayScansSpec.readDenseBlocksAligned profile input with
  | none => rfl
  | some pair =>
    obtain ⟨blocks, rest⟩ := pair
    simp [AffineArrayScansSpec.writeDenseBlocks, AffineArrayScansSpec.writeVectorBlocks,
      List.flatMap_map, flatten_rows]

private inductive Port
  | input | output | reverse | height | width | temp | error
  deriving DecidableEq

private instance : Fintype Port :=
  ⟨{.input, .output, .reverse, .height, .width, .temp, .error}, by intro k; cases k <;> decide⟩

private def tally (n : Nat) : Word := List.replicate n true

private def stock (input reverse : Word) (height width : Nat) : Store Port
  | .input => input
  | .reverse => reverse
  | .height => tally height
  | .width => tally width
  | _ => []

private def copyWidth : Code Port := copyStack .width .reverse .temp

private def multiply : Code Port := repeatOnes .height copyWidth

private theorem multiply_run (input reverse : Word) (height width : Nat) :
    Code.Runs multiply (stock input reverse height width)
      (stock input (tally (height * width) ++ reverse) 0 width)
      ((6 * width + 4) * height + 1) := by
  induction height generalizing reverse with
  | zero =>
    simpa [multiply, repeatOnes, tally] using (Code.Runs.stop (k := Port.height)
      (f := (· == some true)) (body := Code.seq (Code.action (Action.pop Port.height)) copyWidth)
      (s := stock input reverse 0 width) (by simp [stock, tally]))
  | succ height ih =>
    let start := stock input reverse (height + 1) width
    let mid := stock input reverse height width
    let next := stock input (tally width ++ reverse) height width
    have hp := Code.Runs.action (Action.pop Port.height) start
    have hpop : Action.perform (Action.pop Port.height) start = mid := by
      funext k
      cases k <;> simp [Action.perform, stock, tally, start, mid, List.replicate_succ]
    rw [hpop] at hp
    have hc := copyStack_run Port.width Port.reverse Port.temp (by decide) (by decide) (by decide)
      mid (by rfl)
    have hout : Function.update mid Port.reverse (mid Port.width ++ mid Port.reverse) = next := by
      funext k
      cases k <;> simp [mid, next, stock]
    rw [hout] at hc
    have hcost : (mid Port.width).length = width := by simp [mid, stock, tally]
    rw [hcost] at hc
    have hi := ih (tally width ++ reverse)
    have hend : tally (height * width) ++ (tally width ++ reverse) =
        tally ((height + 1) * width) ++ reverse := by
      rw [Nat.succ_mul]
      simp only [tally, List.replicate_add, List.append_assoc]
    rw [hend] at hi
    have hhead : ((start Port.height).head? == some true) = true := by
      simp [start, stock, tally, List.replicate_succ]
    have hr := Code.Runs.again (k := Port.height) (f := (· == some true)) hhead
      (Code.Runs.seq hp hc) hi
    have ht : 1 + (1 + (6 * width + 2)) + ((6 * width + 4) * height + 1) =
        (6 * width + 4) * (height + 1) + 1 := by
      rw [Nat.mul_succ]
      omega
    rw [ht] at hr
    exact hr

private def emitCount : Code Port :=
  Code.seq (Code.action (Action.push .width true))
    (Code.seq multiply
      (Code.seq (Code.action (Action.push .reverse false)) (clearStack .width)))

private theorem emitCount_run (input reverse : Word) (height width : Nat) :
    Code.Runs emitCount (stock input reverse height width)
      (stock input ((unary (height * (width + 1))).reverse ++ reverse) 0 0)
      (1 + ((6 * (width + 1) + 4) * height + 1) + 1 + (2 * (width + 1) + 1)) := by
  let mid := stock input reverse height (width + 1)
  let next := stock input (tally (height * (width + 1)) ++ reverse) 0 (width + 1)
  let out := stock input ((unary (height * (width + 1))).reverse ++ reverse) 0 (width + 1)
  have h₁ := Code.Runs.action (Action.push Port.width true) (stock input reverse height width)
  have he₁ : Action.perform (Action.push Port.width true) (stock input reverse height width) = mid := by
    funext k
    cases k <;> simp [Action.perform, stock, tally, mid, List.replicate_succ]
  rw [he₁] at h₁
  have h₂ := multiply_run input reverse height (width + 1)
  change Code.Runs multiply mid next _ at h₂
  have h₃ := Code.Runs.action (Action.push Port.reverse false) next
  have he₃ : Action.perform (Action.push Port.reverse false) next = out := by
    funext k
    cases k <;> simp [Action.perform, stock, tally, next, out, unary, List.reverse_replicate]
  rw [he₃] at h₃
  have h₄ := clearStack_run Port.width out
  have he₄ : Function.update out Port.width [] =
      stock input ((unary (height * (width + 1))).reverse ++ reverse) 0 0 := by
    funext k
    cases k <;> simp [out, stock, tally]
  rw [he₄, show (out Port.width).length = width + 1 by simp [out, stock, tally]] at h₄
  have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))
  rw [show 1 + (((6 * (width + 1) + 4) * height + 1) + (1 + (2 * (width + 1) + 1))) =
    1 + ((6 * (width + 1) + 4) * height + 1) + 1 + (2 * (width + 1) + 1) by omega] at hr
  exact hr

private def pushUnaryField : Code Port :=
  Code.seq (readUnaryInto .input .reverse .error) (Code.action (Action.push .reverse false))

private theorem pushUnaryField_run (p : Nat) (input reverse : Word) :
    Code.Runs pushUnaryField (stock (unary p ++ input) reverse 0 0)
      (stock input ((unary p).reverse ++ reverse) 0 0) (2 * p + 4) := by
  let base := stock [] reverse 0 0
  let mid := stock input (tally p ++ reverse) 0 0
  have h₁ := readUnaryInto_some Port.input Port.reverse Port.error (by decide) base p input
  have he₀ : Function.update base Port.input (unary p ++ input) =
      stock (unary p ++ input) reverse 0 0 := by
    funext k
    cases k <;> simp [base, stock]
  have he₁ : Function.update (Function.update base Port.input input) Port.reverse
      (List.replicate p true ++ base Port.reverse) = mid := by
    funext k
    cases k <;> simp [base, stock, mid, tally]
  rw [he₀, he₁] at h₁
  have h₂ := Code.Runs.action (Action.push Port.reverse false) mid
  have he₂ : Action.perform (Action.push Port.reverse false) mid =
      stock input ((unary p).reverse ++ reverse) 0 0 := by
    funext k
    cases k <;> simp [Action.perform, stock, mid, tally, unary, List.reverse_replicate]
  rw [he₂] at h₂
  simpa only [pushUnaryField, show 2 * p + 3 + 1 = 2 * p + 4 by omega] using
    Code.Runs.seq h₁ h₂

private def processBlock : Code Port :=
  Code.seq pushUnaryField (readPairWith .input .height .width .error emitCount)

private def profileEntry (p h w : Nat) : Word := unary p ++ unary h ++ unary w

private def flatEntry (p h w : Nat) : Word := unary p ++ unary (h * (w + 1))

private theorem processBlock_run (p h w : Nat) (input reverse : Word) :
    Code.Runs processBlock (stock (profileEntry p h w ++ input) reverse 0 0)
      (stock input ((flatEntry p h w).reverse ++ reverse) 0 0)
      (2 * p + 4 + (2 * (h + w) + 8 +
        (1 + ((6 * (w + 1) + 4) * h + 1) + 1 + (2 * (w + 1) + 1)))) := by
  let middle := stock [] ((unary p).reverse ++ reverse) 0 0
  have h₁ := pushUnaryField_run p (unary h ++ unary w ++ input) reverse
  have h₂ := emitCount_run input ((unary p).reverse ++ reverse) h w
  have hm : pairFields middle Port.input Port.height Port.width h w input =
      stock input ((unary p).reverse ++ reverse) h w := by
    funext k
    cases k <;> simp [pairFields, middle, stock, tally]
  rw [← hm] at h₂
  have h₃ := readPairWith_some Port.input Port.height Port.width Port.error emitCount
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    middle _ rfl rfl rfl h w input _ h₂
  have he : Function.update middle Port.input (unary h ++ unary w ++ input) =
      stock (unary h ++ unary w ++ input) ((unary p).reverse ++ reverse) 0 0 := by
    funext k
    cases k <;> simp [middle, stock]
  rw [he] at h₃
  simpa only [processBlock, profileEntry, flatEntry, List.reverse_append, List.append_assoc] using
    Code.Runs.seq h₁ h₃

private def profileFields (profile : DenseProfile) : Word :=
  profile.flatMap fun (p, h, w) => profileEntry p h w

private def flatFields (profile : DenseProfile) : Word :=
  profile.flatMap fun (p, h, w) => flatEntry p h w

private def processProfile : Code Port := Code.loop .input Option.isSome processBlock

private theorem processProfile_run (profile : DenseProfile) (reverse : Word)
    (B : Nat) (hB : (profileFields profile).length ≤ B) :
    ∃ t ≤ (6 * B + 40) * (profileFields profile).length + 1,
      Code.Runs processProfile (stock (profileFields profile) reverse 0 0)
        (stock [] ((flatFields profile).reverse ++ reverse) 0 0) t := by
  induction profile generalizing reverse with
  | nil =>
    refine ⟨1, by simp [profileFields], ?_⟩
    simpa [processProfile, profileFields, flatFields] using
      (Code.Runs.stop (k := Port.input) (f := Option.isSome) (body := processBlock)
        (s := stock [] reverse 0 0) rfl)
  | cons blk profile ih =>
    obtain ⟨p, h, w⟩ := blk
    let fields := profileFields profile
    have hL : (profileFields ((p, h, w) :: profile)).length =
        p + h + w + 3 + fields.length := by
      simp [profileFields, profileEntry, unary, fields]
      omega
    have hsmall : fields.length ≤ B := by omega
    obtain ⟨t, ht, htail⟩ := ih ((flatEntry p h w).reverse ++ reverse) hsmall
    have hstep := processBlock_run p h w fields reverse
    have hhead : ((stock (profileEntry p h w ++ fields) reverse 0 0) Port.input).head?.isSome =
        true := by
      cases p <;> simp [stock, profileEntry, unary, List.replicate_succ]
    have hr := Code.Runs.again (k := Port.input) (f := Option.isSome) hhead hstep htail
    refine ⟨1 + (2 * p + 4 + (2 * (h + w) + 8 +
      (1 + ((6 * (w + 1) + 4) * h + 1) + 1 + (2 * (w + 1) + 1)))) + t, ?_, ?_⟩
    · rw [hL, Nat.mul_add (6 * B + 40) (p + h + w + 3)]
      change t ≤ (6 * B + 40) * fields.length + 1 at ht
      have hw : w ≤ B := by omega
      have hprice : (6 * (w + 1) + 4) * h + (2 * p + 2 * (h + w) + 2 * (w + 1) + 18) ≤
          (6 * B + 40) * (p + h + w + 3) := by
        rw [show p + h + w + 3 = h + (p + w + 3) by omega, Nat.mul_add (6 * B + 40) h]
        have hextra := Nat.mul_le_mul_right (p + w + 3) (show 40 ≤ 6 * B + 40 by omega)
        have hheight := Nat.mul_le_mul_right h (show 6 * (w + 1) + 6 ≤ 6 * B + 40 by omega)
        rw [show 6 * (w + 1) + 6 = (6 * (w + 1) + 4) + 2 by omega, Nat.add_mul] at hheight
        omega
      omega
    · simpa only [processProfile, fields, profileFields, flatFields, List.flatMap_cons,
        List.reverse_append, List.append_assoc] using hr

private theorem flatFields_length (profile : DenseProfile) (B : Nat)
    (hB : (profileFields profile).length ≤ B) :
    (flatFields profile).length ≤ (B + 3) * (profileFields profile).length := by
  induction profile with
  | nil => simp [flatFields, profileFields]
  | cons item profile ih =>
    obtain ⟨p, h, w⟩ := item
    have hdr : (profileFields ((p, h, w) :: profile)).length =
        p + h + w + 3 + (profileFields profile).length := by
      simp [profileFields, profileEntry, unary]
      omega
    have hdl : (flatFields ((p, h, w) :: profile)).length =
        p + h * (w + 1) + 2 + (flatFields profile).length := by
      simp [flatFields, flatEntry, unary]
      omega
    rw [hdr] at hB
    rw [hdr, hdl, Nat.mul_add (B + 3) (p + h + w + 3)]
    have hi := ih (show (profileFields profile).length ≤ B by omega)
    have ha := Nat.mul_le_mul_left h (show w + 1 ≤ B + 3 by omega)
    have hd := Nat.mul_le_mul_right (p + w + 3) (show 1 ≤ B + 3 by omega)
    rw [Nat.one_mul] at hd
    rw [show p + h + w + 3 = h + (p + w + 3) by omega, Nat.mul_add (B + 3) h,
      Nat.mul_comm (B + 3) h]
    omega

private def formatProfile : Code Port :=
  Code.seq pushUnaryField (Code.seq processProfile (moveStack .reverse .output))

private theorem formatProfile_time :
    polyTime writeDenseProfile writeSpaceHeader flattened := by
  apply Code.polyTime formatProfile .input .output writeDenseProfile writeSpaceHeader flattened
    (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 15)
  intro profile
  let input := writeDenseProfile profile
  let fields := profileFields profile
  let reverse := (unary profile.length).reverse
  let out := writeSpaceHeader (flattened profile)
  have hf : input = unary profile.length ++ fields := rfl
  have hs : (fields.length + profile.length + 1) = input.length := by
    simp [hf, unary]
    omega
  have hi : only Port.input input = stock (unary profile.length ++ fields) [] 0 0 := by
    funext k
    cases k <;> simp [only, stock, hf, tally]
  have h₁ := pushUnaryField_run profile.length fields []
  rw [← hi, List.append_nil] at h₁
  have hfl : (profileFields profile).length ≤ input.length := by
    change fields.length ≤ input.length
    omega
  obtain ⟨t, ht, h₂⟩ := processProfile_run profile reverse input.length hfl
  change t ≤ (6 * input.length + 40) * fields.length + 1 at ht
  let endState := stock [] ((flatFields profile).reverse ++ reverse) 0 0
  have h₃ := moveStack_run Port.reverse Port.output (by decide) endState
  have hu : out = unary profile.length ++ flatFields profile := by
    simp [out, AffineArrayScansSpec.writeSpaceHeader, ScopedFieldWordsSpec.encodeList, flattened,
      flatFields, flatEntry, List.flatMap_map]
  have hout : (endState Port.reverse).reverse = out := by
    simp [endState, stock, reverse, hu]
  have hclean : Function.update (Function.update endState Port.reverse []) Port.output
      ((endState Port.reverse).reverse ++ endState Port.output) = only Port.output out := by
    rw [hout]
    funext k
    cases k <;> simp [endState, stock, tally, only]
  rw [hclean] at h₃
  have hlen : (endState Port.reverse).length = out.length := by
    rw [← hout, List.length_reverse]
  rw [hlen] at h₃
  have hfield := flatFields_length profile input.length hfl
  change (flatFields profile).length ≤ (input.length + 3) * fields.length at hfield
  have hO : out.length = profile.length + 1 + (flatFields profile).length := by
    simp [hu, unary, Nat.add_assoc, Nat.add_comm]
  refine ⟨_, ?_, Code.Runs.seq h₁ (Code.Runs.seq h₂ h₃)⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hmul := Nat.mul_le_mul_left (6 * input.length + 40)
    (show fields.length ≤ input.length by omega)
  have hmul' := Nat.mul_le_mul_left (input.length + 3)
    (show fields.length ≤ input.length by omega)
  rw [Nat.add_mul, Nat.mul_assoc] at hmul
  rw [Nat.add_mul] at hmul'
  rw [pow_two]
  nlinarith only [hs, ht, hfield, hO, hmul, hmul']

private theorem flattenedInput_time :
    polyTime denseInput (fun q : SpaceHeader × Word => separatePair (writeSpaceHeader q.1, q.2))
      (fun q : DenseProfile × Word => (flattened q.1, q.2)) := by
  exact FrameEncoding.RetainedPair.reencode (id : DenseProfile × Word → DenseProfile × Word)
    (fun _ => rfl) (fun _ => rfl) (FrameEncoding.RetainedPair.mapLeftEncoded formatProfile_time)

end DenseArray

theorem readDenseBlocksWord_splits : AffineArrayScansSpec.ReadDenseBlocksWordSplits := by
  intro profile input record tail h
  change readDenseBlocksWord (profile, input) = some (record, tail) at h
  rw [DenseArray.denseVector_agrees] at h
  obtain ⟨⟨blocks, rest⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
  change (writeVectorBlocks blocks, rest) = (record, tail) at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact readVectorBlocks_splits hp

theorem readDenseBlocksWord_time : AffineArrayScansSpec.ReadDenseBlocksWordTime := by
  change polyTime denseInput optionalPair readDenseBlocksWord
  apply FrameEncoding.RetainedPair.reencode (id : DenseProfile × Word → DenseProfile × Word)
    (fun _ => rfl) _ (FrameWordScans.polyTime_comp DenseArray.flattenedInput_time readVectorBlocks_time)
  rintro ⟨profile, input⟩
  change optionalPair (readDenseBlocksWord (profile, input)) =
    optionalPair (readVectorBlocksWord (DenseArray.flattened profile, input))
  rw [DenseArray.denseVector_agrees]

end DenseArray


namespace EquationNonzero

open TimeModelSpec (Word polyTime separatePair optionalPair)
open FrameEncoding.RetainedPair
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private Action Action.perform Action.skip Action.push Action.pop
  Code Code.action Code.seq Code.loop Code.test Code.Runs Code.Runs.action Code.Runs.seq
  Code.Runs.stop Code.Runs.again Code.Runs.yes Code.Runs.no Code.polyTime Store only
  clearStack clearStack_run from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

private inductive Port
  | input | output
  deriving DecidableEq

private instance : Fintype Port :=
  ⟨{.input, .output}, by intro p; cases p <;> decide⟩

private def skipFalse : Code Port :=
  Code.loop .input (· == some false) (Code.action (Action.pop .input))

private def consume : Code Port :=
  Code.seq skipFalse
    (Code.test .input Option.isSome
      (Code.seq (clearStack .input) (Code.action (Action.push .output true)))
      (Code.action Action.skip))

private theorem skipFalse_run (input : Word) :
    ∃ n ≤ 2 * input.length + 1, Code.Runs skipFalse (only .input input)
      (only .input (input.dropWhile (!·))) n := by
  induction input with
  | nil => exact ⟨1, by simp, Code.Runs.stop rfl⟩
  | cons b input ih =>
    cases b
    · obtain ⟨n, hn, hrun⟩ := ih
      have hp := Code.Runs.action (Action.pop Port.input) (only Port.input (false :: input))
      have he : Action.perform (Action.pop Port.input) (only Port.input (false :: input)) =
          only Port.input input := by
        funext k
        cases k <;> simp [Action.perform, only]
      rw [he] at hp
      refine ⟨1 + 1 + n, by simp only [List.length_cons]; omega, ?_⟩
      exact Code.Runs.again (k := Port.input) (f := (· == some false)) rfl hp hrun
    · exact ⟨1, by simp, Code.Runs.stop rfl⟩

private theorem dropFalse_any (input : Word) :
    (input.dropWhile (!·)).head?.isSome = input.any id := by
  induction input with
  | nil => rfl
  | cons b input ih =>
    cases b <;> simp [ih]

private theorem dropFalse_length (input : Word) :
    (input.dropWhile (!·)).length ≤ input.length := by
  induction input with
  | nil => simp
  | cons b rest ih =>
    cases b
    · simpa using ih.trans (Nat.le_succ rest.length)
    · simp

theorem hasTrueBit_time :
    polyTime (id : Word → Word) id (fun input => if input.any id then [true] else []) := by
  apply Code.polyTime consume .input .output id id _ (Polynomial.C 4 * Polynomial.X + Polynomial.C 5)
  intro input
  let tail := input.dropWhile (!·)
  obtain ⟨t, ht, hrun⟩ := skipFalse_run input
  let empty : Store Port := fun _ => []
  have hlen : tail.length ≤ input.length := dropFalse_length input
  have hzero : only Port.input [] = empty := by
    funext k
    simp [only, empty]
  have hnone : only Port.output [] = empty := by
    funext k
    simp [only, empty]
  have htest : ((only Port.input tail) Port.input).head?.isSome = input.any id := by
    simpa [only, tail] using dropFalse_any input
  simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  cases h : input.any id with
  | false =>
    have hn : tail = [] := by
      simpa [only, h] using htest
    change Code.Runs skipFalse _ (only Port.input tail) _ at hrun
    rw [hn, hzero] at hrun
    have he : (empty Port.input).head?.isSome = false := rfl
    have hf := Code.Runs.no (k := Port.input) (f := Option.isSome)
      (a := Code.seq (clearStack Port.input) (Code.action (Action.push Port.output true))) he
      (Code.Runs.action Action.skip empty)
    simp only [Action.perform] at hf
    refine ⟨t + 2, by omega, ?_⟩
    simpa only [consume, Bool.false_eq_true, ↓reduceIte, hnone, h] using Code.Runs.seq hrun hf
  | true =>
    have hc := clearStack_run Port.input (only Port.input tail)
    have hclear : Function.update (only Port.input tail) Port.input [] = empty := by
      funext k
      cases k <;> simp [only, empty]
    rw [hclear, show (only Port.input tail Port.input).length = tail.length by simp [only]] at hc
    have hp := Code.Runs.action (Action.push Port.output true) empty
    have he : Action.perform (Action.push Port.output true) empty = only Port.output [true] := by
      funext k
      cases k <;> simp [Action.perform, empty, only]
    rw [he] at hp
    have hs := Code.Runs.yes (k := Port.input) (f := Option.isSome)
      (b := Code.action Action.skip) (by rwa [h] at htest) (Code.Runs.seq hc hp)
    refine ⟨t + (1 + (2 * tail.length + 1 + 1)), by omega, ?_⟩
    simpa only [consume, ↓reduceIte, h] using Code.Runs.seq hrun hs

theorem filterCoefficientTime :
    polyTime optionalPair optionalPair
      (fun p : Option (Word × Word) => p.filter fun q => q.1.any id) := by
  have hfirst : polyTime separatePair id (Prod.fst : Word × Word → Word) := by
    simpa [Function.comp_def] using (FrameWordScans.polyTime_comp swapTime secondTime)
  have hcheck := FrameWordScans.polyTime_comp hfirst hasTrueBit_time
  have hkeep : polyTime separatePair id (fun p : Word × Word => true :: separatePair p) :=
    reencode separatePair (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime [true])
  have hselect := FrameWordScans.polyTime_comp (fanout hkeep hcheck) selectPayloadTime
  have hfilter : polyTime separatePair id
      (fun p : Word × Word => if p.1.any id then true :: separatePair p else []) := by
    apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) _ hselect
    intro p
    change (if p.1.any id then true :: separatePair p else []) =
      selectPayload (true :: separatePair p, if p.1.any id then [true] else [])
    cases p.1.any id <;> rfl
  have ht := runOptional hfilter
  apply reencode (id : Option (Word × Word) → Option (Word × Word)) ?_ ?_ ht
  · intro p
    cases p <;> rfl
  · intro p
    cases p with
    | none => rfl
    | some p =>
      change optionalPair (if p.1.any id then some p else none) =
        (if p.1.any id then true :: separatePair p else [])
      cases p.1.any id <;> rfl

end EquationNonzero


section EquationWords

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open private readUnary_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Read one equation and retain its canonical bytes and unread suffix. -/
def readEquationWord := AffineArrayScansSpec.readEquationWord

/-- Read a unary-counted list of equations and retain its unread suffix. -/
def readEquationList := AffineArrayScansSpec.readEquationList

/-- Read a complete counted sequence of individually framed successful replies. -/
def readLearnedReplies := AffineArrayScansSpec.readLearnedReplies

private theorem equationResidue_splits {p x : Nat} {input rest : Word}
    (h : AffineArrayScansSpec.readResidue p input = some (x, rest)) :
    input = unary x ++ rest := by
  unfold AffineArrayScansSpec.readResidue at h
  obtain ⟨⟨y, ys⟩, hu, hy⟩ := Option.bind_eq_some_iff.mp h
  change (if y < p then some (y, ys) else none) = some (x, rest) at hy
  split at hy
  · cases Option.some.inj hy
    exact readUnary_exact.mp hu
  · contradiction

private theorem equationResidues_splits {p : Nat} (n : Nat) {input rest : Word}
    {xs : List Nat}
    (h : readList (AffineArrayScansSpec.readResidue p) n input = some (xs, rest)) :
    input = xs.flatMap unary ++ rest := by
  induction n generalizing input xs rest with
  | zero =>
    change some ([], input) = some (xs, rest) at h
    cases Option.some.inj h
    rfl
  | succ n ih =>
    simp only [readList, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, tail⟩, hx, ⟨ys, ending⟩, hy, hz⟩ := h
    change readList (AffineArrayScansSpec.readResidue p) n tail = some (ys, ending) at hy
    have hz' : some (x :: ys, ending) = some (xs, rest) := hz
    cases Option.some.inj hz'
    rw [equationResidue_splits hx, ih hy, List.flatMap_cons, List.append_assoc]

theorem readEquationWord_splits {ambient : SpaceHeader} {input row rest : Word}
    (h : readEquationWord ambient input = some (row, rest)) : input = row ++ rest := by
  cases input with
  | nil => contradiction
  | cons tag input =>
    cases tag
    · cases input with
      | nil => contradiction
      | cons flag input =>
        change some ([false, flag], input) = some (row, rest) at h
        cases Option.some.inj h
        rfl
    · simp only [readEquationWord, AffineArrayScansSpec.readEquationWord, bind,
        Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, tail⟩, hp, h⟩ := h
      split at h
      · obtain ⟨⟨b, mid⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨coeff, ending⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
        change AffineArrayScansSpec.readResidue p tail = some (b, mid) at hb
        change readList (AffineArrayScansSpec.readResidue p) _ mid = some (coeff, ending) at hc
        change (if coeff.any (· != 0) then
          some (true :: (unary p ++ unary b ++ coeff.flatMap unary), ending)
          else none) = some (row, rest) at h
        split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          rw [readUnary_exact.mp hp, equationResidue_splits hb, equationResidues_splits _ hc]
          simp [List.append_assoc]
        · contradiction
      · contradiction

end EquationWords

namespace EquationDimension

open TimeModelSpec (Word unary polyTime)
open Function (update)
open Polynomial (C X)

open private Action
  Action.perform
  Action.skip Action.push
  Action.pop
  Code Code.action
  Code.seq Code.test
  Code.loop Code.Runs
  Code.Runs.action Code.Runs.seq
  Code.Runs.yes Code.Runs.no
  Code.Runs.stop Code.Runs.again
  Code.polyTime Store
  only
  copyStack copyStack_run
  moveStack moveStack_run
  clearStack clearStack_run
  readUnaryInto readUnaryInto_some
  readPairWith readPairWith_some
  pairFields
  compareTallies compareTallies_run
  tallyPair
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedOwnerMaskWords


private inductive Port
  | input | key | candidate | width | copied | scratch | guard | mismatch | error | output
  deriving DecidableEq

private instance : Fintype Port :=
  ⟨{.input, .key, .candidate, .width, .copied, .scratch, .guard, .mismatch, .error, .output},
    by intro k; cases k <;> decide⟩

private def stock (key : Nat) (input output : Word) : Store Port
  | .input => input
  | .key => List.replicate key true
  | .output => output
  | _ => []

private def profileBytes (profile : SpaceHeader) : Word :=
  profile.flatMap fun (p, n) => unary p ++ unary n

private def matchWidth (profile : SpaceHeader) (key : Nat) : Option Nat :=
  (profile.find? fun entry => entry.1 == key).map Prod.snd

private def widthReply : Option Nat → Word
  | none => []
  | some d => true :: unary d

private def emitWidth : Code Port :=
  Code.seq (Code.action (Action.push .output false))
    (Code.seq (moveStack .width .output) (Code.action (Action.push .output true)))

private def compareEntry : Code Port :=
  Code.seq (copyStack .key .copied .scratch)
    (Code.seq (compareTallies .candidate .copied .guard .mismatch)
      (Code.test .mismatch Option.isSome
        (Code.seq (clearStack .mismatch) (clearStack .width))
        (Code.seq emitWidth (clearStack .input))))

private def step : Code Port :=
  readPairWith .input .candidate .width .error compareEntry

private def scan : Code Port :=
  Code.loop .input Option.isSome step

private def storeCandidate (key p d : Nat) (rest : Word) : Store Port :=
  pairFields (stock key rest []) .input .candidate .width p d rest

private def storeCompared (key p d : Nat) (rest : Word) : Store Port :=
  update (update (stock key rest []) Port.width (List.replicate d true))
    Port.mismatch (if p = key then [] else [true])

private theorem emitWidth_runs (key d : Nat) (rest : Word) :
    Code.Runs (Code.seq emitWidth (clearStack .input))
      (update (stock key rest []) Port.width (List.replicate d true))
      (stock key [] (widthReply (some d))) (2 * d + 2 * rest.length + 4) := by
  let s := update (stock key rest []) Port.width (List.replicate d true)
  let t := update s Port.output [false]
  let u := update (stock key rest []) Port.output (unary d)
  have hf := Code.Runs.action (Action.push Port.output false) s
  change Code.Runs _ s t 1 at hf
  have hm := moveStack_run Port.width Port.output (by decide) t
  have hm' : Code.Runs (moveStack Port.width Port.output) t u (2 * d + 1) := by
    have he : update (update t Port.width []) Port.output
        ((t Port.width).reverse ++ t Port.output) = u := by
      funext j
      cases j <;> simp [t, s, u, stock, unary]
    rw [he] at hm
    simpa [t, s] using hm
  have ht := Code.Runs.action (Action.push Port.output true) u
  have ht' : Code.Runs (Code.action (Action.push Port.output true)) u
      (stock key rest (widthReply (some d))) 1 := by
    convert ht using 1
    funext j
    cases j <;> simp [Action.perform, u, stock, widthReply]
  have hc := clearStack_run Port.input (stock key rest (widthReply (some d)))
  have hc' : Code.Runs (clearStack Port.input) (stock key rest (widthReply (some d)))
      (stock key [] (widthReply (some d))) (2 * rest.length + 1) := by
    have he : update (stock key rest (widthReply (some d))) Port.input [] =
        stock key [] (widthReply (some d)) := by
      funext j
      cases j <;> rfl
    simpa [he, stock] using hc
  have h := Code.Runs.seq (Code.Runs.seq hf (Code.Runs.seq hm' ht')) hc'
  have hcost : 1 + ((2 * d + 1) + 1) + (2 * rest.length + 1) =
      2 * d + 2 * rest.length + 4 := by omega
  rw [hcost] at h
  exact h

private theorem compareEntry_runs (key p d : Nat) (rest : Word) :
    ∃ t ≤ 14 * key + 7 * p + 2 * d + 2 * rest.length + 22,
      Code.Runs compareEntry (storeCandidate key p d rest)
        (if p = key then stock key [] (widthReply (some d)) else stock key rest []) t := by
  let s := storeCandidate key p d rest
  let t := update s Port.copied (List.replicate key true)
  let u := storeCompared key p d rest
  have hcopy := copyStack_run Port.key Port.copied Port.scratch (by decide)
      (by decide) (by decide) s (by rfl)
  have hc : Code.Runs (copyStack Port.key Port.copied Port.scratch) s t (6 * key + 2) := by
    simpa [s, t, storeCandidate, pairFields, stock] using hcopy
  let base := update (stock key rest []) Port.width (List.replicate d true)
  obtain ⟨n, hn, hcmp⟩ := compareTallies_run Port.candidate Port.copied Port.guard Port.mismatch
      (by decide) (by decide) (by decide) (by decide) (by decide) base (by simp [base, stock]) p key
  have hin : tallyPair base Port.candidate Port.copied p key = t := by
    funext j
    cases j <;> simp [t, s, base, tallyPair, storeCandidate, pairFields, stock]
  have hout : tallyPair (if p = key then base else update base Port.mismatch (true :: base Port.mismatch))
      Port.candidate Port.copied 0 0 = u := by
    by_cases hp : p = key <;> funext j <;> cases j <;>
      simp [hp, u, base, storeCompared, stock, tallyPair]
  rw [hin, hout] at hcmp
  by_cases h : p = key
  · have hu : u = base := by
      funext j
      cases j <;> simp [u, base, storeCompared, h, stock]
    have htest := Code.Runs.no (k := Port.mismatch) (f := Option.isSome)
      (a := Code.seq (clearStack Port.mismatch) (clearStack Port.width))
      (show (u Port.mismatch).head?.isSome = false by simp [u, storeCompared, h])
      (show Code.Runs (Code.seq emitWidth (clearStack .input)) u _ _ by
        rw [hu]
        exact emitWidth_runs key d rest)
    exact ⟨(6 * key + 2) + (n + (1 + (2 * d + 2 * rest.length + 4))), by omega, by
      simpa [compareEntry, h, s] using Code.Runs.seq hc (Code.Runs.seq hcmp htest)⟩
  · have hclear₁ := clearStack_run Port.mismatch u
    have he : update u Port.mismatch [] = base := by
      funext j
      cases j <;> simp [u, base, storeCompared, stock]
    have hlen : (u Port.mismatch).length = 1 := by simp [u, storeCompared, h]
    rw [he, hlen] at hclear₁
    have hclear₂ := clearStack_run Port.width base
    have he' : update base Port.width [] = stock key rest [] := by
      funext j
      cases j <;> simp [base, stock]
    have hlen' : (base Port.width).length = d := by simp [base]
    rw [he', hlen'] at hclear₂
    have htest := Code.Runs.yes (k := Port.mismatch) (f := Option.isSome)
      (b := Code.seq emitWidth (clearStack Port.input))
      (show (u Port.mismatch).head?.isSome = true by simp [u, storeCompared, h])
      (Code.Runs.seq hclear₁ hclear₂)
    exact ⟨(6 * key + 2) + (n + (1 + ((2 * 1 + 1) + (2 * d + 1)))), by omega, by
      simpa [compareEntry, h, s] using Code.Runs.seq hc (Code.Runs.seq hcmp htest)⟩

private theorem step_runs (key p d : Nat) (rest : Word) :
    ∃ t ≤ 14 * key + 11 * (unary p ++ unary d ++ rest).length + 30,
      Code.Runs step (stock key (unary p ++ unary d ++ rest) [])
        (if p = key then stock key [] (widthReply (some d)) else stock key rest []) t := by
  obtain ⟨t, ht, hr⟩ := compareEntry_runs key p d rest
  have hh := readPairWith_some Port.input Port.candidate Port.width Port.error compareEntry
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (stock key rest []) _ rfl rfl rfl p d rest t hr
  have hs : update (stock key rest []) Port.input (unary p ++ unary d ++ rest) =
      stock key (unary p ++ unary d ++ rest) [] := by
    funext j
    cases j <;> rfl
  refine ⟨2 * (p + d) + 8 + t, ?_, ?_⟩
  · simp [unary]
    omega
  · rw [List.append_assoc] at hs
    simpa only [step, List.append_assoc, hs] using hh

private theorem scan_runs (profile : SpaceHeader) (key N : Nat)
    (hN : (profileBytes profile).length ≤ N) :
    ∃ t ≤ (14 * key + 11 * N + 31) * profile.length + 1,
      Code.Runs scan (stock key (profileBytes profile) [])
        (stock key [] (widthReply (matchWidth profile key))) t := by
  induction profile with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    exact Code.Runs.stop (k := Port.input) (f := Option.isSome) (body := step) (by rfl)
  | cons entry profile ih =>
    obtain ⟨p, d⟩ := entry
    let rest := profileBytes profile
    have hp : profileBytes ((p,d) :: profile) = unary p ++ unary d ++ rest := by
      simp [profileBytes, rest, List.append_assoc]
    have hN' : rest.length ≤ N := by
      rw [hp] at hN
      simp only [List.length_append] at hN
      omega
    have hnonempty : (stock key (profileBytes ((p,d) :: profile)) [] Port.input).head?.isSome =
        true := by
      rw [hp]
      cases p <;> rfl
    obtain ⟨s, hs, hstep⟩ := step_runs key p d rest
    rw [← hp] at hstep hs
    have hs' : s ≤ 14 * key + 11 * N + 30 :=
      hs.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 11 hN) _) _)
    by_cases hh : p = key
    · rw [ite_eq_left hh] at hstep
      have hstop : Code.Runs scan (stock key [] (widthReply (some d)))
          (stock key [] (widthReply (some d))) 1 :=
        Code.Runs.stop (k := Port.input) (f := Option.isSome) (body := step) (by rfl)
      refine ⟨1 + s + 1, ?_, ?_⟩
      · simp only [List.length_cons, Nat.mul_succ]
        omega
      · simpa [matchWidth, hh, scan] using Code.Runs.again hnonempty hstep hstop
    · rw [ite_eq_right hh] at hstep
      obtain ⟨t, ht, hscan⟩ := ih hN'
      refine ⟨1 + s + t, ?_, ?_⟩
      · simp only [List.length_cons, Nat.mul_succ]
        omega
      · simpa [matchWidth, hh, scan, rest] using Code.Runs.again hnonempty hstep hscan

private def fullScan : Code Port :=
  Code.seq (readUnaryInto .input .key .error)
    (Code.seq (readUnaryInto .input .width .error)
      (Code.seq (clearStack .width) (Code.seq scan (clearStack .key))))

private theorem profileWire (profile : SpaceHeader) :
    writeSpaceHeader profile = unary profile.length ++ profileBytes profile := rfl

private theorem dimensionTime :
    polyTime (fun q : Nat × SpaceHeader => unary q.1 ++ writeSpaceHeader q.2)
      widthReply (fun q => matchWidth q.2 q.1) := by
  apply Code.polyTime fullScan .input .output _ _ _ (C 60 * X * X + C 60 * X + C 60)
  rintro ⟨key, profile⟩
  simp only [profileWire, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  let words := profileBytes profile
  let m := (unary key ++ (unary profile.length ++ words)).length
  have hm : m = key + 1 + (profile.length + 1 + words.length) := by
    simp [m, unary]
    omega
  let s := only Port.input ([] : Word)
  have hk := readUnaryInto_some Port.input Port.key Port.error (by decide) s
    key (unary profile.length ++ words)
  let t := stock key (unary profile.length ++ words) []
  have hk' : Code.Runs (readUnaryInto Port.input Port.key Port.error)
      (only Port.input (unary key ++ (unary profile.length ++ words))) t (2 * key + 3) := by
    have hin : update s Port.input (unary key ++ (unary profile.length ++ words)) =
        only Port.input (unary key ++ (unary profile.length ++ words)) := by
      funext j
      cases j <;> rfl
    have hout : update (update s Port.input (unary profile.length ++ words)) Port.key
        (List.replicate key true ++ s Port.key) = t := by
      funext j
      cases j <;> simp [s, t, stock, only]
    simpa [hin, hout] using hk
  let u := update (stock key words []) Port.width (List.replicate profile.length true)
  have hcount := readUnaryInto_some Port.input Port.width Port.error (by decide)
    (stock key words []) profile.length words
  have hcount' : Code.Runs (readUnaryInto Port.input Port.width Port.error) t u
      (2 * profile.length + 3) := by
    have hin : update (stock key words []) Port.input (unary profile.length ++ words) = t := by
      funext j
      cases j <;> rfl
    have hout : update (update (stock key words []) Port.input words) Port.width
        (List.replicate profile.length true ++ stock key words [] Port.width) = u := by
      funext j
      cases j <;> simp [u, stock]
    simpa only [hin, hout] using hcount
  have hclear := clearStack_run Port.width u
  have hclear' : Code.Runs (clearStack Port.width) u (stock key words [])
      (2 * profile.length + 1) := by
    have he : update u Port.width [] = stock key words [] := by
      funext j
      cases j <;> rfl
    simpa [he, u] using hclear
  obtain ⟨n, hn, hr⟩ := scan_runs profile key words.length le_rfl
  let v := stock key [] (widthReply (matchWidth profile key))
  have hdone := clearStack_run Port.key v
  have hdone' : Code.Runs (clearStack Port.key) v (only Port.output (widthReply (matchWidth profile key)))
      (2 * key + 1) := by
    have he : update v Port.key [] = only Port.output (widthReply (matchWidth profile key)) := by
      funext j
      cases j <;> rfl
    simpa [he, v, stock] using hdone
  have hc : (14 * key + 11 * words.length + 31) * profile.length ≤
      (25 * m + 31) * m := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨(2 * key + 3) + ((2 * profile.length + 3) + ((2 * profile.length + 1) + (n + (2 * key + 1)))),
    ?_, ?_⟩
  · change _ ≤ 60 * m * m + 60 * m + 60
    have hq : 25 * (m * m) ≤ 60 * (m * m) := Nat.mul_le_mul_right _ (by decide)
    conv_rhs at hc => rw [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_assoc]
    omega
  · simpa [fullScan] using Code.Runs.seq hk' (Code.Runs.seq hcount' (Code.Runs.seq hclear'
      (Code.Runs.seq hr hdone')))

end EquationDimension

namespace EquationTiming

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open ScopeMask (pairFirst pairSecond)
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def productWire {A B : Type} (ea : A → Word) (eb : B → Word) (p : A × B) : Word :=
  separatePair (ea p.1, eb p.2)

private def optionWire {A : Type} (ea : A → Word) (r : Option A) : Word :=
  (r.map fun a => true :: ea a).getD []

private theorem productTime {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : A → C} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (productWire eb ec) (fun a => (f a, g a)) :=
  RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

private theorem bindTime {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → Option B} {g : B → Option C}
    (hf : polyTime ea (optionWire eb) f) (hg : polyTime eb (optionWire ec) g) :
    polyTime ea (optionWire ec) (fun a => (f a).bind g) := by
  apply RetainedPair.reencode id (fun _ => rfl) ?_
    (polyTime_comp hf (RetainedPair.runOptional hg))
  intro a
  cases he : f a <;> simp [he, optionWire, Function.comp_def]

private theorem keepTime {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : A → Option C}
    (hf : polyTime ea eb f) (hg : polyTime ea (optionWire ec) g) :
    polyTime ea (optionWire (productWire eb ec)) (fun a => (g a).map fun x => (f a, x)) := by
  have hp := RetainedPair.promoteEncodedTime ec
  have hfan : polyTime ea (fun p : Word × Option C =>
      separatePair (p.1, FrameEncodingSpec.frameReply (p.2.map ec)))
      (fun a => (eb (f a), g a)) := by
    refine RetainedPair.reencode id (fun _ => rfl) ?_ (RetainedPair.fanout hf hg)
    intro a
    cases he : g a <;> simp [he, optionWire, FrameEncodingSpec.frameReply]
  have h := polyTime_comp hfan hp
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro a
  cases he : g a <;> simp [he, productWire, optionWire, TimeModelSpec.optionalPair]

private theorem pairSwap {A B : Type} (ea : A → Word) (eb : B → Word) :
    polyTime (productWire ea eb) (productWire eb ea) (fun p : A × B => (p.2, p.1)) :=
  RetainedPair.reencode (fun p : A × B => (ea p.1, eb p.2)) (fun _ => rfl) (fun _ => rfl)
    RetainedPair.swapTime

private theorem mapTime {A B : Type} {ea : A → Word} {eb : B → Word}
    {f : A → B} (hf : polyTime ea eb f) :
    polyTime (optionWire ea) (optionWire eb) (Option.map f) :=
  RetainedPair.mapOptionalTime hf

private theorem tailUnaryTime :
    polyTime id id (fun input : Word => ((readUnary input).map Prod.snd).getD []) := by
  have h := polyTime_comp (FrameEncoding.TableReplyParts.prependTime [false]) DomainHeader.dropCountsTime
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro w
  simp [DomainHeader.dropCounts, readUnary]

private theorem tagNonemptyTime :
    polyTime id id (fun w : Word => if w.isEmpty then [] else true :: w) := by
  let lookup : Word → Option Word
    | [b] => some [b]
    | _ => none
  have h := BoundedPrefix.time 1 1 lookup (by
    intro seen answer _ he
    rcases seen with _ | ⟨b, _ | ⟨c, rest⟩⟩ <;> simp [lookup] at he
    subst answer
    rfl)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro (_ | ⟨b, rest⟩) <;> rfl

private def readLinearHead (p : SpaceHeader × Word) : Option (SpaceHeader × Nat × Word) :=
  (readUnary p.2).map fun (key, tail) => (p.1, key, tail)

private theorem readLinearHead_time :
    polyTime (productWire writeSpaceHeader id)
      (optionWire (productWire writeSpaceHeader (productWire unary id))) readLinearHead := by
  have hkey : polyTime id (optionWire unary) (fun w : Word => (readUnary w).map Prod.fst) := by
    have h := polyTime_comp DomainHeader.unaryPrefixTime tagNonemptyTime
    apply RetainedPair.reencode id (fun _ => rfl) ?_ h
    intro w
    rcases hr : readUnary w with _ | ⟨n, tail⟩
    · simp [hr, optionWire, DomainHeader.unaryPrefix, Function.comp_def]
    · cases n <;> simp [hr, optionWire, DomainHeader.unaryPrefix, Function.comp_def, unary]
  have hread := polyTime_comp (keepTime tailUnaryTime hkey) (mapTime (pairSwap id unary))
  have hread' : polyTime id (optionWire (productWire unary id)) readUnary := by
    apply RetainedPair.reencode id (fun _ => rfl) ?_ hread
    intro w
    cases hr : readUnary w with
    | none => simp [hr, Function.comp_def]
    | some out => cases out; simp [hr, Function.comp_def]
  exact keepTime (pairFirst writeSpaceHeader id)
    (polyTime_comp (pairSecond writeSpaceHeader id) hread')

private abbrev Head := SpaceHeader × Nat × Word
private abbrev Sized := (Nat × Word) × Nat
private abbrev WithRhs := (Nat × Nat) × (Word × Word)

private def headWire : Head → Word := productWire writeSpaceHeader (productWire unary id)
private def sizeWire : Sized → Word := productWire (productWire unary id) unary
private def rhsWire : WithRhs → Word := productWire (productWire unary unary) separatePair

private def sizeLinear (x : Head) : Option Sized :=
  (EquationDimension.matchWidth x.1 x.2.1).map fun n => (x.2, n)

private theorem sizeLinear_time : polyTime headWire (optionWire sizeWire) sizeLinear := by
  have hp := polyTime_comp (pairSecond writeSpaceHeader (productWire unary id)) (pairFirst unary id)
  have ha := pairFirst writeSpaceHeader (productWire unary id)
  have hinput := polyTime_comp (RetainedPair.fanout hp ha) RetainedPair.concatTime
  have hinput' : polyTime headWire (fun q : Nat × SpaceHeader => unary q.1 ++ writeSpaceHeader q.2)
      (fun h => (h.2.1, h.1)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hinput
  have h := polyTime_comp hinput' EquationDimension.dimensionTime
  have h' : polyTime headWire (optionWire unary)
      (fun h => EquationDimension.matchWidth h.1 h.2.1) :=
    RetainedPair.reencode id (fun _ => rfl) (fun h => by
      change optionWire unary (EquationDimension.matchWidth h.1 h.2.1) =
        EquationDimension.widthReply (EquationDimension.matchWidth h.1 h.2.1)
      cases EquationDimension.matchWidth h.1 h.2.1 <;> rfl) h
  exact keepTime (pairSecond writeSpaceHeader (productWire unary id)) h'

private def takeRhs (x : Sized) : Option WithRhs :=
  (AffineArrayScansSpec.readResidueWord x.1).map fun r => ((x.1.1, x.2), r)

private theorem takeRhs_time
    (hre : AffineArrayScansSpec.ReadResidueTime) :
    polyTime sizeWire (optionWire rhsWire) takeRhs := by
  have ha := pairFirst (productWire unary id) unary
  have hb := pairSecond (productWire unary id) unary
  have hp := polyTime_comp ha (pairFirst unary id)
  have hbody : polyTime sizeWire (optionWire separatePair)
      (fun x => AffineArrayScansSpec.readResidueWord x.1) :=
    RetainedPair.reencode id (fun _ => rfl) (fun x => by
      change optionWire separatePair (AffineArrayScansSpec.readResidueWord x.1) =
        optionalPair (AffineArrayScansSpec.readResidueWord x.1)
      cases AffineArrayScansSpec.readResidueWord x.1 <;> rfl)
      (polyTime_comp ha hre)
  exact keepTime (productTime hp hb) hbody

private def rhsPayload (q : (Nat × Word) × (Word × Word)) : Word × Word :=
  (true :: (unary q.1.1 ++ q.1.2 ++ q.2.1), q.2.2)

private theorem rhsPayload_time :
    polyTime (productWire (productWire unary id) separatePair) separatePair rhsPayload := by
  have ha := pairFirst (productWire unary id) separatePair
  have hb := pairSecond (productWire unary id) separatePair
  have hk := polyTime_comp ha (pairFirst unary id)
  have hr := polyTime_comp ha (pairSecond unary id)
  have hc := polyTime_comp hb (pairFirst (id : Word → Word) (id : Word → Word))
  have ht := polyTime_comp hb (pairSecond (id : Word → Word) (id : Word → Word))
  have hkr := polyTime_comp (RetainedPair.fanout hk hr) RetainedPair.concatTime
  have hrow := polyTime_comp (RetainedPair.fanout hkr hc) RetainedPair.concatTime
  have hp := polyTime_comp hrow (FrameEncoding.TableReplyParts.prependTime [true])
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hp ht
  exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h

private def checkedCoeffs (q : WithRhs) : Option (Word × Word) :=
  (AffineArrayScansSpec.readResiduesWord (q.1, q.2.2)).filter fun r => r.1.any id

private def takeCoeffs (q : WithRhs) : Option (Word × Word) :=
  (checkedCoeffs q).map fun r => rhsPayload ((q.1.1, q.2.1), r)

private theorem takeCoeffs_time
    (hre : AffineArrayScansSpec.ReadResiduesTime)
    (hfilter : polyTime optionalPair optionalPair
      (fun r : Option (Word × Word) => r.filter fun row => row.1.any id)) :
    polyTime rhsWire (optionWire separatePair) takeCoeffs := by
  have ha := pairFirst (productWire unary unary) separatePair
  have hb := pairSecond (productWire unary unary) separatePair
  have hk := polyTime_comp ha (pairFirst unary unary)
  have hl := polyTime_comp ha (pairSecond unary unary)
  have hs := polyTime_comp hb (pairFirst (id : Word → Word) (id : Word → Word))
  have ht := polyTime_comp hb (pairSecond (id : Word → Word) (id : Word → Word))
  have hkl := polyTime_comp (RetainedPair.fanout hk hl) RetainedPair.concatTime
  have hview : polyTime rhsWire
      (fun q : (Nat × Nat) × Word => separatePair (unary q.1.1 ++ unary q.1.2, q.2))
      (fun x => (x.1, x.2.2)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hkl ht)
  have hread := polyTime_comp hview (polyTime_comp hre hfilter)
  have hchecked : polyTime rhsWire (optionWire separatePair) checkedCoeffs :=
    RetainedPair.reencode id (fun _ => rfl) (fun x => by
      change optionWire separatePair (checkedCoeffs x) = optionalPair (checkedCoeffs x)
      cases checkedCoeffs x <;> rfl) hread
  have h := polyTime_comp (keepTime (productTime hk hs) hchecked) (mapTime rhsPayload_time)
  refine RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro x
  simp [takeCoeffs, Function.comp_def]

private def readLinear (x : SpaceHeader × Word) : Option (Word × Word) :=
  ((readLinearHead x).bind sizeLinear).bind fun sized => (takeRhs sized).bind takeCoeffs

private theorem readLinear_time
    (hresidue : AffineArrayScansSpec.ReadResidueTime)
    (hresidues : AffineArrayScansSpec.ReadResiduesTime)
    (hfilter : polyTime optionalPair optionalPair
      (fun r : Option (Word × Word) => r.filter fun row => row.1.any id)) :
    polyTime (productWire writeSpaceHeader id) (optionWire separatePair) readLinear :=
  bindTime (bindTime readLinearHead_time sizeLinear_time)
    (bindTime (takeRhs_time hresidue) (takeCoeffs_time hresidues hfilter))

private theorem coeffsAny (cs : List Nat) :
    (cs.flatMap unary).any id = cs.any (· != 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.any_append, ih]
    cases c <;> simp [unary, List.replicate_succ]

private theorem readLinear_agrees (a : SpaceHeader) (input : Word) :
    readLinear (a, input) = readEquationWord a (true :: input) := by
  cases h : readUnary input with
  | none => simp [readLinear, readLinearHead, readEquationWord,
      AffineArrayScansSpec.readEquationWord, h, bind]
  | some p =>
    obtain ⟨key, rest⟩ := p
    cases hf : a.find? (fun pn => pn.1 == key) with
    | none => simp [readLinear, readLinearHead, readEquationWord,
        AffineArrayScansSpec.readEquationWord, h, hf, bind, sizeLinear, EquationDimension.matchWidth]
    | some t =>
      obtain ⟨prime, n⟩ := t
      cases hb : AffineArrayScansSpec.readResidue key rest with
      | none => simp [readLinear, readLinearHead, readEquationWord,
          AffineArrayScansSpec.readEquationWord, h, hf, hb, bind, sizeLinear,
          EquationDimension.matchWidth, takeRhs, AffineArrayScansSpec.readResidueWord]
      | some out =>
        obtain ⟨b, coeff⟩ := out
        cases hc : readList (AffineArrayScansSpec.readResidue key) n coeff with
        | none =>
          simp [readLinear, readLinearHead, readEquationWord, AffineArrayScansSpec.readEquationWord,
            h, hf, hb, hc, bind, sizeLinear, EquationDimension.matchWidth, takeRhs,
            AffineArrayScansSpec.readResidueWord, takeCoeffs, checkedCoeffs,
            AffineArrayScansSpec.readResiduesWord, AffineArrayScansSpec.readResidues]
        | some result =>
          obtain ⟨cs, tail⟩ := result
          have ha := coeffsAny cs
          unfold readLinear readLinearHead sizeLinear EquationDimension.matchWidth
          simp only [h, Option.map_some, Option.bind_some, hf,
            takeRhs, AffineArrayScansSpec.readResidueWord, hb, takeCoeffs, checkedCoeffs,
            AffineArrayScansSpec.readResiduesWord, AffineArrayScansSpec.readResidues, hc,
            Option.filter_some, ha, readEquationWord, AffineArrayScansSpec.readEquationWord,
            bind, rhsPayload]
          by_cases hcs : cs.any (· != 0) <;> simp [hcs, pure]

private def cutLinearTag : Word → Option Word
  | true :: rest => some rest
  | _ => none

private theorem cutLinearTag_time : polyTime id (optionWire id) cutLinearTag := by
  let lookup : Word → Option Word
    | [true] => some []
    | _ => none
  have h := BoundedPrefix.time 1 0 lookup (by
    intro seen answer _ he
    rcases seen with _ | ⟨b, _ | ⟨c, rest⟩⟩ <;> simp [lookup] at he
    cases b <;> simp at he
    subst answer
    rfl)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro (_ | ⟨b, rest⟩)
  · rfl
  cases b <;> rfl

private def readConstant : Word → Option (Word × Word)
  | false :: b :: rest => some ([false, b], rest)
  | _ => none

private theorem readConstant_time : polyTime id (optionWire separatePair) readConstant := by
  let lookup : Word → Option Word
    | [false,b] => some [true,false,true,b,false]
    | _ => none
  have h := BoundedPrefix.time 2 5 lookup (by
    intro seen answer _ he
    rcases seen with _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩ <;> simp [lookup] at he
    cases b <;> simp at he
    subst answer
    rfl)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro (_ | ⟨b, _ | ⟨c, rest⟩⟩)
  · rfl
  · cases b <;> rfl
  · cases b <;> rfl

private theorem equationTime
    (hresidue : AffineArrayScansSpec.ReadResidueTime)
    (hresidues : AffineArrayScansSpec.ReadResiduesTime)
    (hfilter : polyTime optionalPair optionalPair
      (fun r : Option (Word × Word) => r.filter fun row => row.1.any id)) :
    polyTime (fun q : SpaceHeader × Word => separatePair (writeSpaceHeader q.1, q.2))
      optionalPair (fun q => readEquationWord q.1 q.2) := by
  have hhead := pairFirst writeSpaceHeader (id : Word → Word)
  have htail := pairSecond writeSpaceHeader (id : Word → Word)
  have hconst := polyTime_comp htail readConstant_time
  have hlin := bindTime (keepTime hhead (polyTime_comp htail cutLinearTag_time))
    (readLinear_time hresidue hresidues hfilter)
  have h := polyTime_comp (RetainedPair.fanout hconst hlin) RetainedPair.concatTime
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  cases b
  · cases rest <;> simp [readConstant, cutLinearTag, optionWire,
      readEquationWord, AffineArrayScansSpec.readEquationWord, TimeModelSpec.optionalPair]
  · have hr := readLinear_agrees a rest
    change optionalPair (readEquationWord a (true :: rest)) =
      [] ++ optionWire separatePair (readLinear (a, rest))
    rw [← hr]
    cases readLinear (a, rest) <;> rfl

end EquationTiming

/-- Time the two constant tags and the complete normalized linear equation reader,
uniformly in the supplied numeric prime profile and the input bytes. -/
theorem readEquationWord_time : AffineArrayScansSpec.EquationWordTimeType :=
  EquationTiming.equationTime readResidue_time readResidues_time
    EquationNonzero.filterCoefficientTime


section EquationLists

open TimeModelSpec (Word polyTime optionalPair separatePair pairWords readList readUnary unary)
open FrameEncoding
open FrameEncoding.RetainedPair
open FrameWordScans (recordStream polyTime_comp)
open Polynomial (C X)
open private FrameEncoding.TableScan.reportStage FrameEncoding.TableScan.stagedTime
  FrameEncoding.TableScan.storeAfter FrameEncoding.TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private abbrev ProfileState := Option (SpaceHeader × Word × Word)

private def rowsInput (p : SpaceHeader × Word) : Word :=
  separatePair (writeSpaceHeader p.1, p.2)

private def eraseProfile (s : ProfileState) : TableScan.ScanState :=
  s.map fun p => (writeSpaceHeader p.1, p.2)

private def encodeProfileState (s : ProfileState) : Word :=
  TableScan.encodeState (eraseProfile s)

private def profileStep (readOne : SpaceHeader → Word → Option (Word × Word))
    (s : ProfileState) : ProfileState := do
  let (profile, written, unread) ← s
  let (row, tail) ← readOne profile unread
  pure (profile, written ++ pairWords row [], tail)

private theorem profileStep_time
    (readOne : SpaceHeader → Word → Option (Word × Word))
    (hOne : polyTime rowsInput optionalPair (fun p : SpaceHeader × Word => readOne p.1 p.2)) :
    polyTime encodeProfileState encodeProfileState (profileStep readOne) := by
  let domain (p : SpaceHeader × Word × Word) :=
    separatePair (writeSpaceHeader p.1, separatePair p.2)
  have left : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      polyTime_comp swapTime secondTime
  have keep : polyTime domain separatePair
      (fun p : SpaceHeader × Word × Word => (writeSpaceHeader p.1, p.2.1)) :=
    reencode (fun p : SpaceHeader × Word × Word => (writeSpaceHeader p.1, p.2))
      (fun _ => rfl) (fun _ => rfl)
      (mapRightEncoded false separatePair some (fun _ => rfl) left)
  have submit : polyTime domain rowsInput (fun p : SpaceHeader × Word × Word => (p.1, p.2.2)) :=
    reencode (fun p : SpaceHeader × Word × Word => (writeSpaceHeader p.1, p.2))
      (fun _ => rfl) (fun _ => rfl)
      (mapRightEncoded false separatePair some (fun _ => rfl) secondTime)
  let view (p : SpaceHeader × Word × Word) :=
    ((writeSpaceHeader p.1, p.2.1), readOne p.1 p.2.2)
  have hsubmit : polyTime domain optionalPair (fun p : SpaceHeader × Word × Word => readOne p.1 p.2.2) :=
    polyTime_comp submit hOne
  have hview : polyTime domain FrameEncoding.TableScan.reportStage view :=
    reencode (id : SpaceHeader × Word × Word → SpaceHeader × Word × Word) (eb := separatePair)
      (f := fun p => (separatePair (writeSpaceHeader p.1, p.2.1),
        optionalPair (readOne p.1 p.2.2))) (fun _ => rfl) (fun _ => rfl)
      (fanout (eb := separatePair) (ec := optionalPair) keep hsubmit)
  refine reencode (id : ProfileState → ProfileState) (eb := (id : Word → Word)) ?_ ?_
    (runOptional (polyTime_comp hview FrameEncoding.TableScan.stagedTime))
  · intro p
    cases p with
    | none => rfl
    | some p => obtain ⟨profile, written, remaining⟩ := p; rfl
  · intro p
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨profile, written, remaining⟩ := p
      cases hp : readOne profile remaining with
      | none => simp [profileStep, view, FrameEncoding.TableScan.storeAfter, hp, encodeProfileState, eraseProfile]
      | some contents =>
        obtain ⟨record, rest⟩ := contents
        simp [profileStep, view, FrameEncoding.TableScan.storeAfter, hp, encodeProfileState, eraseProfile,
          Function.comp_def]

private theorem profileIterate
    (readOne : SpaceHeader → Word → Option (Word × Word))
    (n : Nat) (s : ProfileState) :
    (profileStep readOne)^[n] s =
      s.bind fun (profile, written, unread) =>
        (readList (readOne profile) n unread).map fun (rows, tail) =>
          (profile, written ++ recordStream rows, tail) := by
  induction n generalizing s with
  | zero => cases s with
    | none => rfl
    | some p => obtain ⟨profile, written, unread⟩ := p; simp [readList, recordStream]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    cases s with
    | none => rfl
    | some p =>
      obtain ⟨profile, written, unread⟩ := p
      cases hr : readOne profile unread with
      | none => simp [profileStep, readList, hr]
      | some p =>
        obtain ⟨row, suffix⟩ := p
        simp only [profileStep, readList, hr, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def]
        cases hs : readList (readOne profile) n suffix with
        | none => rfl
        | some p =>
          obtain ⟨rows, tail⟩ := p
          simp [recordStream, List.append_assoc]

private theorem profileReports_bound
    (readOne : SpaceHeader → Word → Option (Word × Word))
    (hbound : ∀ profile input record tail, readOne profile input = some (record, tail) →
      record.length ≤ input.length ∧ tail.length ≤ input.length)
    (profile : SpaceHeader) (n : Nat) (input : Word) {records : List Word} {tail : Word}
    (hr : readList (readOne profile) n input = some (records, tail)) :
    (recordStream records).length ≤ n * (2 * input.length + 1) ∧ tail.length ≤ input.length := by
  induction n generalizing input records tail with
  | zero =>
    change some ([], input) = some (records, tail) at hr
    cases Option.some.inj hr
    simp [recordStream]
  | succ n ih =>
    simp only [readList, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨record, suffix⟩, hs, ⟨rows, ending⟩, ht, he⟩ := hr
    change some (record :: rows, ending) = some (records, tail) at he
    cases Option.some.inj he
    change readOne profile input = some (record, suffix) at hs
    change readList (readOne profile) n suffix = some (rows, tail) at ht
    obtain ⟨hrec, htail⟩ := hbound _ _ _ _ hs
    obtain ⟨hrows, hend⟩ := ih _ ht
    have hmono := Nat.mul_le_mul_left n
      (show 2 * suffix.length + 1 ≤ 2 * input.length + 1 by omega)
    constructor
    · change (pairWords record [] ++ recordStream rows).length ≤ _
      rw [List.length_append, TopicsUA.CSP.pairWords_length, List.length_nil, Nat.add_mul, Nat.one_mul]
      omega
    · exact hend.trans htail

private def initProfile (p : SpaceHeader × Word) : Nat × ProfileState :=
  match TimeModelSpec.readUnary p.2 with
  | none => (0, none)
  | some (n, rest) => (n, some (p.1, [], rest))

private theorem initProfile_time :
    polyTime rowsInput (CountedWordLoop.encodeWith encodeProfileState) initProfile := by
  have htag : polyTime rowsInput optionalPair
      (fun p : SpaceHeader × Word => some (writeSpaceHeader p.1, p.2)) :=
    reencode rowsInput (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  refine reencode (id : SpaceHeader × Word → SpaceHeader × Word) (fun _ => rfl) ?_
    (polyTime_comp htag TableScan.prepareTime)
  rintro ⟨profile, input⟩
  simp only [Function.comp_apply, id_eq, initProfile, TableScan.prepare, Option.bind_eq_bind,
    Option.bind_some]
  cases hu : TimeModelSpec.readUnary input with
  | none => rfl
  | some val => cases val; rfl

private def scanProfile (readOne : SpaceHeader → Word → Option (Word × Word))
    (p : SpaceHeader × Word) : ProfileState :=
  (profileStep readOne)^[(initProfile p).1] (initProfile p).2

private theorem scanProfile_time
    (readOne : SpaceHeader → Word → Option (Word × Word))
    (hbound : ∀ profile input record tail, readOne profile input = some (record, tail) →
      record.length ≤ input.length ∧ tail.length ≤ input.length)
    (hOne : polyTime rowsInput optionalPair (fun p : SpaceHeader × Word => readOne p.1 p.2)) :
    polyTime rowsInput encodeProfileState (scanProfile readOne) := by
  let size : Polynomial Nat := X + C 2 * X * (C 2 * X + C 1)
  change polyTime rowsInput encodeProfileState
    ((fun p => (profileStep readOne)^[p.1] p.2) ∘ initProfile)
  apply polyTime_comp initProfile_time
  apply CountedWordLoop.iterateEncodedTime (profileStep_time readOne hOne) size
  intro n s i hi
  rw [profileIterate]
  cases s with
  | none => simp [encodeProfileState, eraseProfile, TableScan.encodeState]
  | some p =>
    obtain ⟨profile, written, unread⟩ := p
    cases hr : readList (readOne profile) i unread with
    | none => simp [hr, encodeProfileState, eraseProfile, TableScan.encodeState]
    | some r =>
      obtain ⟨records, tail⟩ := r
      have hb := profileReports_bound readOne hbound profile i unread hr
      let N := (CountedWordLoop.encodeWith encodeProfileState
        (n, some (profile, written, unread))).length
      have hbase : 2 * (writeSpaceHeader profile).length + 2 * written.length +
          unread.length + 3 ≤ N := by
        simp [N, CountedWordLoop.encodeWith, encodeProfileState, eraseProfile,
          TableScan.encodeState, TableScan.state_length, List.length_append]
      have hcount : n ≤ N := by
        simp [N, CountedWordLoop.encodeWith, unary]
      have hrec : (recordStream records).length ≤ N * (2 * N + 1) :=
        hb.1.trans ((Nat.mul_le_mul_left i (by omega :
          2 * unread.length + 1 ≤ 2 * N + 1)).trans
          (Nat.mul_le_mul_right (2 * N + 1) (hi.trans hcount)))
      have hsz : size.eval N = N + 2 * (N * (2 * N + 1)) := by
        simp [size, Nat.mul_assoc]
      change _ ≤ size.eval N
      rw [hsz]
      simp only [Option.bind_some, hr, Option.map_some, encodeProfileState, eraseProfile,
        TableScan.encodeState, TableScan.state_length, List.length_append]
      omega

private def plainReports (stream : Word) : Word :=
  FrameEncoding.QueryDispatch.strip (flattenPayloads (some ([], stream)))

private theorem plainReports_time : polyTime id id plainReports := by
  have hstart : polyTime (id : Word → Word) optionalPair (fun w : Word => some (([] : Word), w)) :=
    reencode id (eb := id) (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime [true, false])
  have h := polyTime_comp hstart flattenPayloads_time
  exact polyTime_comp h FrameEncoding.QueryDispatch.stripTime

private theorem plainReports_recordStream (rows : List Word) :
    plainReports (recordStream rows) = AffineArrayScansSpec.encodeEquationList rows := by
  change FrameEncoding.QueryDispatch.strip
    (CountedRecords.flatten ((FrameWordScansSpec.emit (recordStream rows)).drop 1)) = _
  rw [emit_recordStream]
  change FrameEncoding.QueryDispatch.strip (CountedRecords.flatten (FrameWordScansSpec.writeCounted rows)) = _
  rw [CountedRecords.flatten_writeCounted]
  rfl

private def finishProfile (s : ProfileState) : Option (Word × Word) :=
  s.map fun p => (plainReports p.2.1, p.2.2)

private theorem finishProfile_time :
    polyTime encodeProfileState optionalPair finishProfile := by
  have htail : polyTime encodeProfileState optionalPair
      (fun s : ProfileState => s.map fun p => p.2) :=
    reencode (fun s : ProfileState => s.map fun p => (writeSpaceHeader p.1, p.2))
      (fun s => by cases s with | none => rfl | some p => cases p; rfl)
      (fun s => by cases s <;> rfl)
      (mapOptionalTime (ea := fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))
        (eb := separatePair) (f := Prod.snd)
        (reencode (fun p : Word × Word × Word => (p.1, separatePair p.2))
          (fun _ => rfl) (fun _ => rfl) secondTime))
  have hflat : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (plainReports p.1, p.2))) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (mapOptionalTime (mapLeft plainReports_time))
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp htail hflat)
  intro s
  cases s with
  | none => rfl
  | some p => cases p; rfl

private theorem countedEquation_time
    (hEquation : AffineArrayScansSpec.EquationWordTimeType) :
    AffineArrayScansSpec.EquationListTimeType := by
  have bound : ∀ profile input row tail, readEquationWord profile input = some (row, tail) →
      row.length ≤ input.length ∧ tail.length ≤ input.length := by
    intro profile input row tail hr
    rw [readEquationWord_splits hr, List.length_append]
    omega
  have h := polyTime_comp (scanProfile_time readEquationWord bound hEquation) finishProfile_time
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨profile, input⟩
  simp only [Function.comp_apply, id_eq, scanProfile, initProfile,
    AffineArrayScansSpec.readEquationList]
  cases hn : TimeModelSpec.readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨n, suffix⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [profileIterate]
    change optionalPair ((readList (readEquationWord profile) n suffix).map
      fun p => (AffineArrayScansSpec.encodeEquationList p.1, p.2)) =
      optionalPair (finishProfile ((readList (readEquationWord profile) n suffix).map
        fun p => (profile, recordStream p.1, p.2)))
    cases hrows : readList (readEquationWord profile) n suffix with
    | none => rfl
    | some r =>
      obtain ⟨records, tail⟩ := r
      simp [finishProfile, plainReports_recordStream]


private def completeEquation (profile : SpaceHeader) (input : Word) : Option Word := do
  let (row, []) ← readEquationWord profile input | none
  pure row

private theorem completeEquation_time (hEquation : AffineArrayScansSpec.EquationWordTimeType) :
    polyTime rowsInput FrameWordScansSpec.reply
      (fun p : SpaceHeader × Word => completeEquation p.1 p.2) := by
  let reshape (p : Option (Word × Word)) :=
    (p.map fun q => TableScan.state q.1 [] q.2).getD []
  have hp := mapOptionalTime (mapRight false (FrameEncoding.TableReplyParts.prependTime [false]))
  have hs : polyTime optionalPair id reshape :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (by
        intro p
        cases p with
        | none => rfl
        | some p => cases p; rfl)
      hp
  have hl : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      polyTime_comp swapTime secondTime
  have ht : polyTime optionalPair FrameWordScansSpec.reply
      (Option.map (Prod.fst : Word × Word → Word)) :=
    reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (mapOptionalTime hl)
  have h := polyTime_comp (polyTime_comp hEquation hs) (polyTime_comp TableScan.finishTime ht)
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨profile, input⟩
  cases r : readEquationWord profile input with
  | none =>
    change _ = FrameWordScansSpec.reply ((TableScan.finish
      (reshape (readEquationWord profile input))).map Prod.fst)
    simp [completeEquation, r, reshape, TableScan.finish_empty]
  | some parts =>
    obtain ⟨row, tail⟩ := parts
    change _ = FrameWordScansSpec.reply ((TableScan.finish
      (reshape (readEquationWord profile input))).map Prod.fst)
    cases tail <;> simp [completeEquation, r, reshape, TableScan.finish_state]

private def framedEquation (profile : SpaceHeader) (input : Word) : Option (Word × Word) := do
  let (payload, tail) ← readFramedPayload input
  let row ← completeEquation profile payload
  pure (row, tail)

private theorem framedEquation_time (hEquation : AffineArrayScansSpec.EquationWordTimeType) :
    polyTime rowsInput optionalPair (fun p : SpaceHeader × Word => framedEquation p.1 p.2) := by
  let domain (p : SpaceHeader × Word × Word) := separatePair (writeSpaceHeader p.1, separatePair p.2)
  let stage (p : SpaceHeader × Word) := (readFramedPayload p.2).map (fun fields => (p.1, fields))
  have hframe : polyTime rowsInput spliceEncoding
      (fun p : SpaceHeader × Word => (writeSpaceHeader p.1, readFramedPayload p.2)) :=
    reencode (fun p : SpaceHeader × Word => (writeSpaceHeader p.1, p.2)) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl)
      (mapRightEncoded false id some (fun _ => rfl) readFramedPayload_time)
  have hstage : polyTime rowsInput (fun p : Option (SpaceHeader × Word × Word) =>
      (p.map fun payload => true :: domain payload).getD []) stage := by
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp hframe promoteOptionalTime)
    rintro ⟨profile, input⟩
    simp only [stage, Function.comp_apply, id_eq]
    cases readFramedPayload input <;> rfl
  have hright : polyTime domain separatePair (fun p : SpaceHeader × Word × Word => p.2) :=
    reencode (fun p : SpaceHeader × Word × Word => (writeSpaceHeader p.1, separatePair p.2))
      (fun _ => rfl) (fun _ => rfl) secondTime
  have hsuffix : polyTime domain id (fun p : SpaceHeader × Word × Word => p.2.2) :=
    polyTime_comp hright secondTime
  let submit (p : SpaceHeader × Word × Word) := (p.1, p.2.1)
  have hp : polyTime domain rowsInput submit := by
    have hl : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
      show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
        polyTime_comp swapTime secondTime
    exact reencode (fun p : SpaceHeader × Word × Word => (writeSpaceHeader p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) (mapRightEncoded false separatePair some (fun _ => rfl) hl)
  let attachInput (p : Word × (SpaceHeader × Word)) := separatePair (p.1, rowsInput p.2)
  have hattach : polyTime domain attachInput
      (fun p : SpaceHeader × Word × Word => (p.2.2, submit p)) :=
    reencode id (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (fanout (eb := (id : Word → Word)) (ec := rowsInput) hsuffix hp)
  let answered (p : SpaceHeader × Word × Word) := (p.2.2, completeEquation p.1 p.2.1)
  let answeredInput (p : Word × Option Word) := separatePair (p.1, FrameWordScansSpec.reply p.2)
  have hans : polyTime domain answeredInput answered := by
    have hcall := mapRightEncoded false rowsInput some (fun _ => rfl)
      (completeEquation_time hEquation)
    exact reencode id (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp hattach hcall)
  have hfinish : polyTime answeredInput optionalPair
      (fun p => p.2.map (fun row => (p.1, row))) :=
    reencode (id : Word × Option Word → Word × Option Word)
      (by intro p; rcases p with ⟨_, p⟩; cases p <;> rfl)
      (fun _ => rfl) (promoteEncodedTime (id : Word → Word))
  have hprom : polyTime domain optionalPair
      (fun p : SpaceHeader × Word × Word =>
        (completeEquation p.1 p.2.1).map fun row => (p.2.2, row)) :=
    polyTime_comp hans hfinish
  have hswap : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (p.2, p.1))) :=
    reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (mapOptionalTime swapTime)
  have hall := polyTime_comp hstage
    (runOptional (polyTime_comp hprom hswap))
  refine reencode id (eb := (id : Word → Word)) (fun _ => rfl) ?_ hall
  rintro ⟨profile, input⟩
  cases hr : readFramedPayload input with
  | none => simp [framedEquation, stage, hr, Function.comp_def]; rfl
  | some p =>
    obtain ⟨payload, tail⟩ := p
    cases he : completeEquation profile payload <;>
      simp [framedEquation, stage, hr, he, Function.comp_def]

private def checkRecord (profile : SpaceHeader) (record : Word) : Option Word :=
  (successfulPayload record).bind (completeEquation profile)

private theorem readFramedEquations (profile : SpaceHeader) (n : Nat) (input : Word) :
    readList (framedEquation profile) n input =
      (readList TimeModelSpec.unpairWords n input).bind fun (records, tail) =>
        (records.mapM (checkRecord profile)).map fun rows => (rows, tail) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases hp : TimeModelSpec.unpairWords input with
    | none => simp [framedEquation, readFramedPayload_eq, readList, hp]
    | some p =>
      obtain ⟨record, suffix⟩ := p
      cases ht : readList TimeModelSpec.unpairWords n suffix with
      | none =>
        cases hg : successfulPayload record <;>
          simp [framedEquation, readFramedPayload_eq, readList, hp, ih, ht,
            acceptFramedPayload, hg, Option.bind_assoc]
      | some p =>
        obtain ⟨records, tail⟩ := p
        cases hg : successfulPayload record <;>
          cases hs : records.mapM (checkRecord profile) <;>
          simp [framedEquation, readFramedPayload_eq, readList, hp, ih, ht, acceptFramedPayload,
            checkRecord, hg, hs, List.mapM_cons, Option.bind_assoc]

private theorem learnedEquation_time
    (hEquation : AffineArrayScansSpec.EquationWordTimeType) :
    AffineArrayScansSpec.LearnedRepliesTimeType := by
  have bound : ∀ profile input row tail, framedEquation profile input = some (row, tail) →
      row.length ≤ input.length ∧ tail.length ≤ input.length := by
    intro profile input row tail h
    unfold framedEquation at h
    obtain ⟨⟨payload, suffix⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    change readFramedPayload input = some (payload, suffix) at hp
    obtain ⟨hTail, hPayload⟩ := readFramedPayload_bounds hp
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    change some (r, suffix) = some (row, tail) at h
    cases Option.some.inj h
    unfold completeEquation at hr
    obtain ⟨⟨r', rest⟩, hread, hr⟩ := Option.bind_eq_some_iff.mp hr
    cases rest with
    | cons => contradiction
    | nil =>
      change some r' = some row at hr
      cases Option.some.inj hr
      rw [readEquationWord_splits hread, List.append_nil] at hPayload
      exact ⟨hPayload, hTail⟩
  have hscan := scanProfile_time framedEquation bound (framedEquation_time hEquation)
  have hfinish : polyTime encodeProfileState optionalPair (TableScan.finish ∘ encodeProfileState) :=
    reencode encodeProfileState (fun _ => rfl) (fun _ => rfl) TableScan.finishTime
  have h := polyTime_comp hscan (polyTime_comp hfinish flattenPayloads_time)
  refine reencode id (eb := (id : Word → Word)) (fun _ => rfl) ?_ h
  rintro ⟨profile, input⟩
  change FrameWordScansSpec.reply (AffineArrayScansSpec.readLearnedReplies profile input) =
    flattenPayloads (TableScan.finish (encodeProfileState (scanProfile framedEquation (profile, input))))
  unfold AffineArrayScansSpec.readLearnedReplies FrameWordScansSpec.readWhole
    FrameWordScansSpec.readCounted FrameWordScansSpec.readCountedWith
  simp only [scanProfile, initProfile]
  cases hn : TimeModelSpec.readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [profileIterate]
    simp only [Option.bind_some, List.nil_append]
    rw [readFramedEquations]
    cases hs : readList TimeModelSpec.unpairWords n rest with
    | none => rfl
    | some p =>
      obtain ⟨records, suffix⟩ := p
      cases suffix with
      | cons bit tail =>
        cases hrows : records.mapM (checkRecord profile) <;>
          simp [hrows, flattenPayloads, encodeProfileState, eraseProfile,
            TableScan.encodeState, TableScan.finish_state, FrameWordScansSpec.reply]
      | nil =>
        have hcheck : (fun record : Word => match record with
            | true :: bits => (AffineArrayScansSpec.readEquationWord profile bits).bind fun
                | (row, []) => some row
                | _ => none
            | _ => none) = checkRecord profile := by
          funext record
          cases record with
          | nil => rfl
          | cons tag payload => cases tag <;> rfl
        simp only [Option.pure_def, Option.bind_some]
        have hm := congrArg (fun f : Word → Option Word => records.mapM f) hcheck
        erw [hm]
        cases hrows : records.mapM (checkRecord profile) with
        | none => rfl
        | some rows =>
          simp [flattenPayloads, encodeProfileState, eraseProfile, TableScan.encodeState,
            TableScan.finish_state, emit_recordStream, CountedRecords.flatten_writeCounted,
            AffineArrayScansSpec.encodeEquationList, FrameWordScansSpec.reply]


private theorem readMappedRows {α : Type} (reader : Word → Option (α × Word))
    (encode : α → Word) (n : Nat) (input : Word) :
    readList (fun w => (reader w).map (fun p => (encode p.1, p.2))) n input =
      (readList reader n input).map (fun p => (p.1.map encode, p.2)) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases hr : reader input with
    | none => simp [readList, hr]
    | some p =>
      obtain ⟨x, suffix⟩ := p
      cases ht : readList reader n suffix with
      | none => simp [readList, hr, ih, ht]
      | some p =>
        cases p
        simp [readList, hr, ih, ht]

private theorem countedVectors_time
    (hVector : AffineArrayScansSpec.ReadVectorBlocksTime) :
    AffineArrayScansSpec.ReadCountedVectorsTime := by
  let readOne (profile : SpaceHeader) (input : Word) :=
    AffineArrayScansSpec.readVectorBlocksWord (profile, input)
  have bound : ∀ profile input row tail, readOne profile input = some (row, tail) →
      row.length ≤ input.length ∧ tail.length ≤ input.length := by
    intro profile input row tail h
    obtain ⟨⟨blocks, rest⟩, hParse, hPack⟩ := Option.map_eq_some_iff.mp h
    change (writeVectorBlocks blocks, rest) = (row, tail) at hPack
    cases hPack
    change readVectorBlocks profile input = some (blocks, tail) at hParse
    have hs : input = writeVectorBlocks blocks ++ tail := readVectorBlocks_splits hParse
    rw [hs, List.length_append]
    omega
  have ht := polyTime_comp (scanProfile_time readOne bound hVector) finishProfile_time
  refine reencode id (fun _ => rfl) ?_ ht
  rintro ⟨profile, input⟩
  change optionalPair (AffineArrayScansSpec.readCountedVectorsWord (profile, input)) =
    optionalPair (finishProfile (scanProfile readOne (profile, input)))
  simp only [AffineArrayScansSpec.readCountedVectorsWord, AffineArrayScansSpec.readCountedVectors,
    FrameEncodingSpec.readCounted, scanProfile, initProfile]
  cases hn : TimeModelSpec.readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [profileIterate]
    simp only [Option.bind_some, List.nil_append]
    have hr := readMappedRows (readVectorBlocks profile) writeVectorBlocks n rest
    change readList (readOne profile) n rest =
      (readList (readVectorBlocks profile) n rest).map
        (fun p => (p.1.map writeVectorBlocks, p.2)) at hr
    rw [hr]
    cases hs : readList (readVectorBlocks profile) n rest with
    | none => rfl
    | some p =>
      obtain ⟨vectors, tail⟩ := p
      simp [finishProfile, plainReports_recordStream, AffineArrayScansSpec.encodeEquationList,
        List.flatMap_def]

end EquationLists


/-- Scan the counted equations in order, retaining the unread suffix. -/
theorem readEquationList_time : AffineArrayScansSpec.EquationListTimeType :=
  countedEquation_time readEquationWord_time

/-- Validate each individual learned reply and assemble the complete row list. -/
theorem readLearnedReplies_time : AffineArrayScansSpec.LearnedRepliesTimeType :=
  learnedEquation_time readEquationWord_time

/-- Scan a counted list of vectors over the supplied numeric profile. -/
theorem readCountedVectors_time : AffineArrayScansSpec.ReadCountedVectorsTime :=
  countedVectors_time readVectorBlocks_time

end TopicsUA.CSP.Runtime.AffineArrayScans
