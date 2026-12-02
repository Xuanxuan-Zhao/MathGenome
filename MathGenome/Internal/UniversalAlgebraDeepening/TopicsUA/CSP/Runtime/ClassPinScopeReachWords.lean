import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ClassPinScopeReachWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

namespace TopicsUA.CSP.ClassPinPreparationWords

namespace UnaryField

open TimeModelSpec (Word unary readUnary optionalPair separatePair polyTime)
open FrameWordScansSpec
open Turing
open Function (update)
open Polynomial (C X)
set_option backward.isDefEq.respectTransparency false

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Read one unary field, keeping both its original encoding and the unread suffix. -/
def split (input : Word) : Option (Word × Word) :=
  (readUnary input).map fun (n, rest) => (unary n, rest)

theorem split_exact (n : Nat) (rest : Word) :
    split (unary n ++ rest) = some (unary n, rest) := by
  rw [split, readUnary_exact.mpr rfl]
  rfl

theorem split_sound {input head tail : Word} (h : split input = some (head, tail)) :
    input = head ++ tail := by
  obtain ⟨⟨n, rest⟩, hread, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact readUnary_exact.mp hread

private inductive Port
  | input | count | buffer | output
  deriving DecidableEq, Fintype

private inductive Phase
  | start | read | increment | reverse | transfer | separator | reverseCount | prefix | accept | reject | finish
  deriving Fintype

private def code : Phase → Instruction Port Phase
  | .start => .push .count false .read
  | .read => .pop .input (unaryNext .increment .reverse .reject)
  | .increment => .push .count true .read
  | .reverse => .transfer .input .buffer (by decide) .transfer
  | .transfer => .transfer .buffer .output (by decide) .separator
  | .separator => .push .output false .reverseCount
  | .reverseCount => .transfer .count .buffer (by decide) .prefix
  | .prefix => .tagTransfer .buffer .output (by decide) .accept
  | .accept => .push .output true .finish
  | .reject => .discard .count .finish
  | .finish => .stop

private def tapes (input count buffer output : Word) : Port → Word
  | .input => input
  | .count => count
  | .buffer => buffer
  | .output => output

@[simp] private theorem update_input (i c b o w : Word) :
    update (tapes i c b o) Port.input w = tapes w c b o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_count (i c b o w : Word) :
    update (tapes i c b o) Port.count w = tapes i w b o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_buffer (i c b o w : Word) :
    update (tapes i c b o) Port.buffer w = tapes i c w o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_output (i c b o w : Word) :
    update (tapes i c b o) Port.output w = tapes i c b w := by
  funext p
  cases p <;> rfl

private def stopped (out : Word) : Config Port Phase :=
  ⟨none, none, tapes [] [] [] out⟩

private theorem accept_runs (count tail : Word) :
    Runs code ⟨some .reverse, some false, tapes tail count [] []⟩
      (stopped (true :: separatePair (count, tail))) (2 * tail.length + 2 * count.length + 7) := by
  have reverse : ExactRuns code ⟨some .reverse, some false, tapes tail count [] []⟩
      ⟨some .transfer, none, tapes [] count tail.reverse []⟩ (tail.length + 1) := by
    simpa only [tapes, List.append_nil, update_input, update_buffer] using
      transfer_runs code Phase.reverse Phase.transfer Port.input Port.buffer
        (by decide) rfl (tapes tail count [] []) (some false)
  have transfer : ExactRuns code ⟨some .transfer, none, tapes [] count tail.reverse []⟩
      ⟨some .separator, none, tapes [] count [] tail⟩ (tail.length + 1) := by
    simpa only [tapes, List.reverse_reverse, List.length_reverse, List.append_nil,
      update_buffer, update_output] using
      transfer_runs code Phase.transfer Phase.separator Port.buffer Port.output
        (by decide) rfl (tapes [] count tail.reverse []) none
  have separator : ExactRuns code ⟨some .separator, none, tapes [] count [] tail⟩
      ⟨some .reverseCount, none, tapes [] count [] (false :: tail)⟩ 1 := by
    apply ExactRuns.one
    simp [compile, code, tapes]
  have reverseCount : ExactRuns code ⟨some .reverseCount, none, tapes [] count [] (false :: tail)⟩
      ⟨some .prefix, none, tapes [] [] count.reverse (false :: tail)⟩ (count.length + 1) := by
    simpa only [tapes, List.append_nil, update_count, update_buffer] using
      transfer_runs code Phase.reverseCount Phase.prefix Port.count Port.buffer
        (by decide) rfl (tapes [] count [] (false :: tail)) none
  have tagged : ExactRuns code ⟨some .prefix, none, tapes [] [] count.reverse (false :: tail)⟩
      ⟨some .accept, none, tapes [] [] [] (separatePair (count, tail))⟩
      (count.length + 1) := by
    change ExactRuns code _ ⟨some .accept, none,
      tapes [] [] [] (count.flatMap (fun b => [true, b]) ++ false :: tail)⟩ _
    simpa only [tapes, update_buffer, update_output, List.reverse_reverse, List.length_reverse] using
      tagTransfer_runs code Phase.prefix Phase.accept Port.buffer Port.output
        (by decide) rfl (tapes [] [] count.reverse (false :: tail)) none
  have accept : ExactRuns code ⟨some .accept, none, tapes [] [] [] (separatePair (count, tail))⟩
      ⟨some .finish, none, tapes [] [] [] (true :: separatePair (count, tail))⟩ 1 := by
    apply ExactRuns.one
    simp [compile, code, tapes]
  have halt : ExactRuns code
      ⟨some .finish, none, tapes [] [] [] (true :: separatePair (count, tail))⟩
      (stopped (true :: separatePair (count, tail))) 1 := ExactRuns.one rfl
  exact ((((((reverse.append transfer).append separator).append reverseCount).append tagged).append accept).append halt).bounded
    (by omega)

private theorem reject_runs (count : Word) :
    Runs code ⟨some .reject, none, tapes [] count [] []⟩ (stopped []) (count.length + 2) := by
  have clear : ExactRuns code ⟨some .reject, none, tapes [] count [] []⟩
      ⟨some .finish, none, tapes [] [] [] []⟩ (count.length + 1) := by
    simpa only [tapes, update_count] using
      discard_runs code Phase.reject Phase.finish Port.count rfl (tapes [] count [] []) none
  have halt : ExactRuns code ⟨some .finish, none, tapes [] [] [] []⟩
      (stopped []) 1 := ExactRuns.one rfl
  exact (clear.append halt).bounded le_rfl

theorem splitTime : polyTime id optionalPair split := by
  let tm := machine code Port.input Port.output Phase.start
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 6 * X + C 10)
  intro input
  change Runs code (initList tm (input.map id)) (haltList tm ((optionalPair (split input)).map id)) _
  simp only [List.map_id_fun, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, id_eq]
  have ini : initList tm input = ⟨some .start, none, tapes input [] [] []⟩ := by
    unfold initList
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  have fin (w : Word) : haltList tm w = stopped w := by
    unfold haltList stopped
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  have start : Runs code ⟨some .start, none, tapes input [] [] []⟩
      ⟨some .read, none, tapes input [false] [] []⟩ 1 := by
    apply Runs.one
    simp [compile, code, tapes]
  have scan := readUnary_runs code Port.input Port.count (by decide)
    Phase.read Phase.increment Phase.reverse Phase.reject rfl rfl
    (tapes [] [false] [] []) none input
  change Runs code (initList tm input) (haltList tm (optionalPair (split input))) _
  rw [ini, fin]
  cases h : readUnary input with
  | none =>
    simp only [h, update_input, update_count, tapes] at scan
    simp only [split, h, Option.map_none, optionalPair]
    exact ((start.append scan).append (reject_runs (unary input.length))).mono
      (by simp [unary]; omega)
  | some p =>
    obtain ⟨n, tail⟩ := p
    simp only [h, update_input, update_count, tapes] at scan
    have sizes : input.length = n + 1 + tail.length := by
      rw [readUnary_exact.mp h]
      simp only [unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    have move := accept_runs (unary n) tail
    simp only [split, h, Option.map_some, optionalPair]
    exact ((start.append scan).append move).mono (by simp [unary]; omega)

end UnaryField

namespace OrdinalRange

open TimeModelSpec (Word unary polyTime)
open FrameEncodingSpec (writeList)
open FrameWordScansSpec
open Turing
open Function (update)
open Polynomial (C X)
open private duplicate_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

private inductive Port
  | input | count | index | reversed | buffer | output
  deriving DecidableEq, Fintype

private inductive Phase
  | save | restoreInput | zero | next | emit | restoreIndex | increment
  | clearIndex | transferBody | transferCount | done
  deriving Fintype

private def code : Phase → Instruction Port Phase
  | .save => .duplicate .input .count .buffer (by decide) (by decide) (by decide) .restoreInput
  | .restoreInput => .transfer .buffer .input (by decide) .zero
  | .zero => .push .index false .next
  | .next => .pop .input (unaryNext .emit .clearIndex .clearIndex)
  | .emit => .duplicate .index .reversed .buffer (by decide) (by decide) (by decide) .restoreIndex
  | .restoreIndex => .transfer .buffer .index (by decide) .increment
  | .increment => .push .index true .next
  | .clearIndex => .discard .index .transferBody
  | .transferBody => .transfer .reversed .output (by decide) .transferCount
  | .transferCount => .transfer .count .output (by decide) .done
  | .done => .stop

private def stock (input count index body buffer output : Word) : Port → Word
  | .input => input
  | .count => count
  | .index => index
  | .reversed => body
  | .buffer => buffer
  | .output => output

@[simp] private theorem upd_input (i c j b t o w : Word) :
    update (stock i c j b t o) Port.input w = stock w c j b t o := by
  funext p
  cases p <;> rfl

@[simp] private theorem upd_count (i c j b t o w : Word) :
    update (stock i c j b t o) Port.count w = stock i w j b t o := by
  funext p
  cases p <;> rfl

@[simp] private theorem upd_index (i c j b t o w : Word) :
    update (stock i c j b t o) Port.index w = stock i c w b t o := by
  funext p
  cases p <;> rfl

@[simp] private theorem upd_reversed (i c j b t o w : Word) :
    update (stock i c j b t o) Port.reversed w = stock i c j w t o := by
  funext p
  cases p <;> rfl

@[simp] private theorem upd_buffer (i c j b t o w : Word) :
    update (stock i c j b t o) Port.buffer w = stock i c j b w o := by
  funext p
  cases p <;> rfl

@[simp] private theorem upd_output (i c j b t o w : Word) :
    update (stock i c j b t o) Port.output w = stock i c j b t w := by
  funext p
  cases p <;> rfl

private theorem makeOne (n j : Nat) (count body : Word) :
    ExactRuns code ⟨some .next, none, stock (unary (n + 1)) count (unary j) body [] []⟩
      ⟨some .next, none, stock (unary n) count (unary (j + 1)) ((unary j).reverse ++ body) [] []⟩
      (2 * j + 6) := by
  have first : ExactRuns code ⟨some .next, none, stock (unary (n + 1)) count (unary j) body [] []⟩
      ⟨some .emit, some true, stock (unary n) count (unary j) body [] []⟩ 1 :=
    ExactRuns.one (by simp [compile, code, stock, unary, List.replicate_succ, unaryNext])
  have emit : ExactRuns code ⟨some .emit, some true, stock (unary n) count (unary j) body [] []⟩
      ⟨some .restoreIndex, none, stock (unary n) count [] ((unary j).reverse ++ body)
        (unary j).reverse []⟩ ((unary j).length + 1) := by
    simpa only [stock, List.append_nil, upd_index, upd_reversed, upd_buffer] using
      duplicate_runs code Phase.emit Phase.restoreIndex Port.index Port.reversed Port.buffer
        (by decide) (by decide) (by decide) rfl (stock (unary n) count (unary j) body [] []) (some true)
  have restore : ExactRuns code
      ⟨some .restoreIndex, none, stock (unary n) count [] ((unary j).reverse ++ body)
        (unary j).reverse []⟩
      ⟨some .increment, none, stock (unary n) count (unary j) ((unary j).reverse ++ body) [] []⟩
      ((unary j).length + 1) := by
    simpa only [stock, List.append_nil, List.reverse_reverse, List.length_reverse, upd_buffer, upd_index]
      using transfer_runs code Phase.restoreIndex Phase.increment Port.buffer Port.index
        (by decide) rfl (stock (unary n) count [] ((unary j).reverse ++ body) (unary j).reverse []) none
  have inc : ExactRuns code
      ⟨some .increment, none, stock (unary n) count (unary j) ((unary j).reverse ++ body) [] []⟩
      ⟨some .next, none, stock (unary n) count (unary (j + 1)) ((unary j).reverse ++ body) [] []⟩
      1 := ExactRuns.one (by simp [compile, code, stock, unary, List.replicate_succ])
  have h := ((first.append emit).append restore).append inc
  have htime : 1 + ((unary j).length + 1) + ((unary j).length + 1) + 1 = 2 * j + 6 := by
    simp [unary]
    omega
  rwa [htime] at h

private theorem loop (n j : Nat) (count body : Word) :
    Runs code ⟨some .next, none, stock (unary n) count (unary j) body [] []⟩
      ⟨some .clearIndex, some false, stock [] count (unary (j + n))
        (((List.range' j n).flatMap unary).reverse ++ body) [] []⟩
      (n * (2 * (j + n) + 6) + 1) := by
  induction n generalizing j body with
  | zero => simpa using (Runs.one (by simp [compile, code, stock, unary, unaryNext]) : Runs code
      ⟨some .next, none, stock (unary 0) count (unary j) body [] []⟩
      ⟨some .clearIndex, some false, stock [] count (unary j) body [] []⟩ 1)
  | succ n ih =>
    have start := (makeOne n j count body).bounded le_rfl
    have rest := ih (j + 1) ((unary j).reverse ++ body)
    rw [show j + 1 + n = j + (n + 1) by omega] at rest
    have bound : 2 * j + 6 + (n * (2 * (j + (n + 1)) + 6) + 1) ≤
        (n + 1) * (2 * (j + (n + 1)) + 6) + 1 := by rw [Nat.add_mul]; omega
    apply Runs.mono _ bound
    simpa [List.range'_succ, List.flatMap_cons, List.reverse_append, List.append_assoc] using
      start.append rest

private theorem finalize (index count body : Word) :
    Runs code ⟨some .clearIndex, some false, stock [] count index body [] []⟩
      ⟨none, none, stock [] [] [] [] [] (count.reverse ++ body.reverse)⟩
      (index.length + body.length + count.length + 4) := by
  have hclear : ExactRuns code ⟨some .clearIndex, some false, stock [] count index body [] []⟩
      ⟨some .transferBody, none, stock [] count [] body [] []⟩ (index.length + 1) := by
    simpa only [stock, upd_index] using
      discard_runs code Phase.clearIndex Phase.transferBody Port.index rfl
        (stock [] count index body [] []) (some false)
  have hout : ExactRuns code ⟨some .transferBody, none, stock [] count [] body [] []⟩
      ⟨some .transferCount, none, stock [] count [] [] [] body.reverse⟩ (body.length + 1) := by
    simpa only [stock, upd_reversed, upd_output, List.append_nil] using
      transfer_runs code Phase.transferBody Phase.transferCount Port.reversed Port.output
        (by decide) rfl (stock [] count [] body [] []) none
  have hcount : ExactRuns code ⟨some .transferCount, none, stock [] count [] [] [] body.reverse⟩
      ⟨some .done, none, stock [] [] [] [] [] (count.reverse ++ body.reverse)⟩ (count.length + 1) := by
    simpa only [stock, upd_count, upd_output] using
      transfer_runs code Phase.transferCount Phase.done Port.count Port.output (by decide) rfl
        (stock [] count [] [] [] body.reverse) none
  have hend : ExactRuns code ⟨some .done, none, stock [] [] [] [] [] (count.reverse ++ body.reverse)⟩
      ⟨none, none, stock [] [] [] [] [] (count.reverse ++ body.reverse)⟩ 1 := ExactRuns.one rfl
  exact (((hclear.append hout).append hcount).append hend).bounded (by omega)

private theorem range_length (i n : Nat) :
    ((List.range' i n).flatMap unary).length ≤ n * (i + n + 1) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append]
    have h := ih (i + 1)
    have hn : i + 1 + n + 1 = i + (n + 1) + 1 := by omega
    rw [hn] at h
    simp only [unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    rw [Nat.add_mul]
    omega

/-- In native time, build the length-delimited ordinal sequence for the
positions of a counted word beginning with the indicated length. -/
theorem time : polyTime unary (writeList unary) List.range := by
  let tm := machine code Port.input Port.output Phase.save
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 4 * X * X + C 15 * X + C 12)
  intro n
  change Runs code (initList tm ((unary n).map id))
    (haltList tm ((writeList unary (List.range n)).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  have ini : initList tm (unary n) = ⟨some .save, none, stock (unary n) [] [] [] [] []⟩ := by
    unfold initList
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  have fin (output : Word) : haltList tm output = ⟨none, none, stock [] [] [] [] [] output⟩ := by
    unfold haltList
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  have hsave : ExactRuns code ⟨some .save, none, stock (unary n) [] [] [] [] []⟩
      ⟨some .restoreInput, none, stock [] (unary n).reverse [] [] (unary n).reverse []⟩
      ((unary n).length + 1) := by
    simpa only [stock, List.append_nil, upd_buffer, upd_input, upd_count] using duplicate_runs
      code Phase.save Phase.restoreInput Port.input Port.count Port.buffer
      (by decide) (by decide) (by decide) rfl (stock (unary n) [] [] [] [] []) none
  have hrestore : ExactRuns code
      ⟨some .restoreInput, none, stock [] (unary n).reverse [] [] (unary n).reverse []⟩
      ⟨some .zero, none, stock (unary n) (unary n).reverse [] [] [] []⟩ ((unary n).length + 1) := by
    simpa only [stock, List.append_nil, List.reverse_reverse, List.length_reverse, upd_buffer, upd_input]
      using transfer_runs code Phase.restoreInput Phase.zero Port.buffer Port.input (by decide) rfl
        (stock [] (unary n).reverse [] [] (unary n).reverse []) none
  have hzero : ExactRuns code ⟨some .zero, none, stock (unary n) (unary n).reverse [] [] [] []⟩
      ⟨some .next, none, stock (unary n) (unary n).reverse (unary 0) [] [] []⟩ 1 := ExactRuns.one (by simp [compile, code, stock, unary])
  have hloop := loop n 0 (unary n).reverse []
  simp only [Nat.zero_add, List.append_nil, ← List.range_eq_range'] at hloop
  have hfin := finalize (unary n) (unary n).reverse ((List.range n).flatMap unary).reverse
  simp only [List.reverse_reverse, List.length_reverse] at hfin
  rw [ini, fin, writeList, List.length_range]
  apply Runs.mono ((((hsave.append hrestore).append hzero).bounded le_rfl |>.append hloop).append hfin)
  have hb := range_length 0 n
  rw [← List.range_eq_range', Nat.zero_add] at hb
  simp only [unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  nlinarith

end OrdinalRange

namespace OrdinalSearch

open TimeModelSpec (Word unary readUnary polyTime)
open private readUnary_exact readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open FrameEncodingSpec (writeList frameReply)
open OracleDriver (ExactRun)
open Turing TM2.Stmt

/-- The search argument consists of a unary key followed by a counted list. -/
def argument (p : Nat × List Nat) : Word := unary p.1 ++ writeList unary p.2

/-- The first matching ordinal in input order, on a separate success-tagged wire. -/
def result (o : Option Nat) : Word := frameReply (o.map unary)

private inductive Stack
  | input | key | seen | index | output
  deriving DecidableEq

private inductive Phase
  | key | count | compare | skip | restore
  | hitInput | hitSeen | hitIndex | missSeen | missKey | missIndex
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .key, .seen, .index, .output}, fun x => by cases x <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.key, .count, .compare, .skip, .restore, .hitInput, .hitSeen, .hitIndex, .missSeen, .missKey, .missIndex},
    fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false
private def put (k : Stack) (b : Bool) (next : Stmt) : Stmt := push k (fun _ => b) next
private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)
private def peekBit (k : Stack) (present absent : Stmt) : Stmt :=
  peek k (fun _ b => b) (branch Option.isSome present absent)

private def program : Phase → Stmt
  | .key => popBit .input (branch bit (put .key true (jump .key)) (jump .count)) (jump .missKey)
  | .count => popBit .input (branch bit (jump .count) (jump .compare)) (jump .missKey)
  | .compare => popBit .input
    (branch bit (popBit .key (put .seen true (jump .compare)) (jump .skip))
      (peekBit .key (jump .restore) (jump .hitInput))) (jump .missSeen)
  | .skip => popBit .input (branch bit (jump .skip) (jump .restore)) (jump .missSeen)
  | .restore => popBit .seen (put .key true (jump .restore)) (put .index true (jump .compare))
  | .hitInput => popBit .input (jump .hitInput) (jump .hitSeen)
  | .hitSeen => popBit .seen (jump .hitSeen) (put .output false (jump .hitIndex))
  | .hitIndex => popBit .index (put .output true (jump .hitIndex)) (put .output true finish)
  | .missSeen => popBit .seen (jump .missSeen) (jump .missKey)
  | .missKey => popBit .key (jump .missKey) (jump .missIndex)
  | .missIndex => popBit .index (jump .missIndex) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .key
  σ := Option Bool
  initialState := none
  m := program

private def words (input key seen index output : Word) : Stack → Word
  | .input => input
  | .key => key
  | .seen => seen
  | .index => index
  | .output => output

@[simp] private theorem update_input (i k s n o x : Word) :
    Function.update (words i k s n o) Stack.input x = words x k s n o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_key (i k s n o x : Word) :
    Function.update (words i k s n o) Stack.key x = words i x s n o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_seen (i k s n o x : Word) :
    Function.update (words i k s n o) Stack.seen x = words i k x n o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_index (i k s n o x : Word) :
    Function.update (words i k s n o) Stack.index x = words i k s x o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_output (i k s n o x : Word) :
    Function.update (words i k s n o) Stack.output x = words i k s n x := by
  funext j
  cases j <;> rfl

private def atPhase (p : Phase) (input : Word) (key seen index : Nat) (output : Word := []) :
    machine.Cfg :=
  ⟨some p, none, words input (List.replicate key true) (List.replicate seen true)
    (List.replicate index true) output⟩

private def stopped (out : Word) : machine.Cfg := ⟨none, none, words [] [] [] [] out⟩

private def Runs (a b : machine.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun machine.step a b ticks

private theorem single {a b : machine.Cfg} (step : machine.step a = some b) : Runs a b 1 :=
  ⟨1, le_rfl, ExactRun.one step⟩

private theorem merge {a b c : machine.Cfg} {m n k : Nat}
    (first : Runs a b m) (rest : Runs b c n) (bound : m + n ≤ k) : Runs a c k := by
  obtain ⟨i, hi, hfirst⟩ := first
  obtain ⟨j, hj, hrest⟩ := rest
  exact ⟨i + j, by omega, hfirst.append hrest⟩

private theorem advance {a b c : machine.Cfg} {n k : Nat}
    (step : machine.step a = some b) (rest : Runs b c n) (bound : 1 + n ≤ k) : Runs a c k :=
  merge (single step) rest bound

local macro "ordinal_step" : tactic => `(tactic|
  simp [machine, FinTM2.step, TM2.step, TM2.stepAux, atPhase, stopped, program, jump, finish,
    bit, put, popBit, peekBit, words, List.replicate_succ] <;> rfl)

private theorem clearIndex (n : Nat) :
    Runs (atPhase .missIndex [] 0 0 n) (stopped []) (n + 1) := by
  induction n with
  | zero => exact single (by ordinal_step)
  | succ n ih => exact advance (by ordinal_step) ih (by omega)

private theorem clearKey (k n : Nat) :
    Runs (atPhase .missKey [] k 0 n) (stopped []) (k + n + 2) := by
  induction k with
  | zero => exact advance (by ordinal_step) (clearIndex n) (by omega)
  | succ k ih => exact advance (by ordinal_step) ih (by omega)

private theorem clearMiss (k s n : Nat) :
    Runs (atPhase .missSeen [] k s n) (stopped []) (k + s + n + 3) := by
  induction s with
  | zero => exact advance (by ordinal_step) (clearKey k n) (by omega)
  | succ n ih => exact advance (by ordinal_step) ih (by omega)

private theorem emitIndex (n : Nat) (out : Word) :
    Runs (atPhase .hitIndex [] 0 0 n out) (stopped (true :: (List.replicate n true ++ out)))
      (n + 1) := by
  induction n generalizing out with
  | zero => exact single (by ordinal_step)
  | succ n ih =>
    have h := advance (a := atPhase .hitIndex [] 0 0 (n + 1) out)
      (by ordinal_step) (ih (true :: out)) (k := n + 1 + 1) (by omega)
    rw [List.replicate_succ', List.append_assoc]
    exact h

private theorem clearSeen (s n : Nat) :
    Runs (atPhase .hitSeen [] 0 s n) (stopped (true :: unary n)) (s + n + 2) := by
  induction s with
  | zero => exact advance (by ordinal_step) (emitIndex n [false]) (by omega)
  | succ s ih => exact advance (by ordinal_step) ih (by omega)

private theorem clearInput (input : Word) (s n : Nat) :
    Runs (atPhase .hitInput input 0 s n) (stopped (true :: unary n))
      (input.length + s + n + 3) := by
  induction input with
  | nil => exact advance (by ordinal_step) (clearSeen s n) (by simp; omega)
  | cons b input ih => exact advance (by ordinal_step) ih (by simp; omega)

private theorem restore (input : Word) (k s n : Nat) :
    Runs (atPhase .restore input k s n) (atPhase .compare input (k + s) 0 (n + 1)) (s + 1) := by
  induction s generalizing k with
  | zero => exact single (by ordinal_step)
  | succ s ih =>
    have h := ih (k + 1)
    rw [show k + 1 + s = k + (s + 1) by omega] at h
    exact advance (by ordinal_step) h (by omega)

private theorem skip (a : Nat) (input : Word) (s n : Nat) :
    Runs (atPhase .skip (unary a ++ input) 0 s n) (atPhase .restore input 0 s n) (a + 1) := by
  induction a with
  | zero => exact single (by ordinal_step)
  | succ a ih =>
    have h : unary (a + 1) ++ input = true :: (unary a ++ input) := rfl
    rw [h]
    exact advance (by ordinal_step) ih (by omega)

private theorem compareField (a k s n : Nat) (input : Word) :
    Runs (atPhase .compare (unary a ++ input) k s n)
      (atPhase (if a = k then .hitInput else .restore) input (k - a) (s + min k a) n)
      (a + 1) := by
  induction a generalizing k s with
  | zero =>
    cases k with
    | zero => exact single (by ordinal_step)
    | succ k => exact single (by ordinal_step)
  | succ a ih =>
    have h : unary (a + 1) ++ input = true :: (unary a ++ input) := rfl
    rw [h]
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.zero_sub, Nat.zero_min, Nat.add_zero]
      exact advance (by ordinal_step) (skip a input s n) (by omega)
    | succ k =>
      have h := ih k (s + 1)
      have he : s + 1 + min k a = s + min (k + 1) (a + 1) := by omega
      rw [he] at h
      simpa only [Nat.add_right_cancel_iff, Nat.succ_sub_succ_eq_sub] using
        (advance (a := atPhase .compare (true :: (unary a ++ input)) (k + 1) s n)
          (by ordinal_step) h (k := a + 1 + 1) (by omega))

private theorem readKey (a k : Nat) (input : Word) :
    Runs (atPhase .key (unary a ++ input) k 0 0) (atPhase .count input (a + k) 0 0) (a + 1) := by
  induction a generalizing k with
  | zero => exact single (by ordinal_step)
  | succ a ih =>
    have h : unary (a + 1) ++ input = true :: (unary a ++ input) := rfl
    rw [h, show a + 1 + k = a + (k + 1) by omega]
    exact advance (by ordinal_step) (ih (k + 1)) (by omega)

private theorem readCount (length k : Nat) (input : Word) :
    Runs (atPhase .count (unary length ++ input) k 0 0) (atPhase .compare input k 0 0)
      (length + 1) := by
  induction length with
  | zero => exact single (by ordinal_step)
  | succ length ih =>
    have h : unary (length + 1) ++ input = true :: (unary length ++ input) := rfl
    rw [h]
    exact advance (by ordinal_step) ih (by omega)

private theorem init_eq (input : Word) : initList machine input = atPhase .key input 0 0 0 := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (out : Word) : haltList machine out = stopped out := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private def searchRaw : Nat → Nat → Nat → Word → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, key, index, input => do
    let (a, tail) ← readUnary input
    if a = key then some index else searchRaw fuel key (index + 1) tail

/-- Search a raw argument for its first matching token. The first two
delimiters bound the key and the list header. Every canonical counted
list is read in the declared order. -/
def find (input : Word) : Option Nat := do
  let (key, rest) ← readUnary input
  let (_, list) ← readUnary rest
  searchRaw list.length key 0 list

private theorem noDelimiter {input : Word} (h : readUnary input = none) :
    input = List.replicate input.length true := by
  induction input with
  | nil => rfl
  | cons bit rest ih =>
    cases bit with
    | false => simp [TimeModelSpec.readUnary] at h
    | true =>
      have hn : readUnary rest = none := by
        cases r : readUnary rest with
        | none => rfl
        | some p => simp [TimeModelSpec.readUnary, r] at h
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons true) (ih hn)

private theorem skipUndelimited (a s n : Nat) :
    Runs (atPhase .skip (List.replicate a true) 0 s n) (atPhase .missSeen [] 0 s n) (a + 1) := by
  induction a with
  | zero => exact single (by ordinal_step)
  | succ a ih => exact advance (by ordinal_step) ih (by omega)

private theorem compareUndelimited (a k s n : Nat) :
    Runs (atPhase .compare (List.replicate a true) k s n)
      (atPhase .missSeen [] (k - a) (s + min k a) n) (a + 1) := by
  induction a generalizing k s with
  | zero => exact single (by ordinal_step)
  | succ a ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_sub, Nat.zero_min, Nat.add_zero]
      exact advance (by ordinal_step) (skipUndelimited a s n) (by omega)
    | succ k =>
      have h := ih k (s + 1)
      have he : s + 1 + min k a = s + min (k + 1) (a + 1) := by omega
      rw [he] at h
      simpa only [Nat.succ_sub_succ_eq_sub] using
        (advance (a := atPhase .compare (List.replicate (a + 1) true) (k + 1) s n)
          (by ordinal_step) h (k := a + 1 + 1) (by omega))

private theorem searchRawRun (fuel key n : Nat) (input : Word) (limit : input.length ≤ fuel) :
    Runs (atPhase .compare input key 0 n) (stopped (result (searchRaw fuel key n input)))
      ((3 * key + 7) * (fuel + 1) + 3 * input.length + n) := by
  induction fuel generalizing input n with
  | zero =>
    have e : input = [] := List.length_eq_zero_iff.mp (by omega)
    subst input
    simp only [searchRaw, result, Option.map_none, frameReply, List.length_nil,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    exact advance (by ordinal_step) (clearMiss key 0 n) (by omega)
  | succ fuel ih =>
    cases h : readUnary input with
    | none =>
      have first := compareUndelimited input.length key 0 n
      rw [← noDelimiter h, Nat.zero_add] at first
      have last := clearMiss (key - input.length) (min key input.length) n
      have budget : 3 * key + 7 ≤ (3 * key + 7) * (fuel + 1 + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      simp only [searchRaw, h, result, frameReply]
      exact merge first last (by omega)
    | some p =>
      obtain ⟨a, tail⟩ := p
      have e := readUnary_exact.mp h
      have hlen : input.length = a + 1 + tail.length := by
        rw [e]
        simp [unary]
        omega
      have first := compareField a key 0 n tail
      rw [← e, Nat.zero_add] at first
      simp only [searchRaw, h, Option.bind_eq_bind, Option.bind_some]
      by_cases eq : a = key
      · subst a
        simp only [Nat.sub_self, min_self, ite_true] at first
        have last := clearInput tail key n
        have budget : 3 * key + 7 ≤ (3 * key + 7) * (fuel + 1 + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        simp only [ite_true, result, Option.map_some, frameReply]
        exact merge first last (by omega)
      · simp only [ite_eq_right eq] at first ⊢
        have second := restore tail (key - a) (min key a) n
        have sum : key - a + min key a = key := by omega
        rw [sum] at second
        have last := ih (n + 1) tail (by omega)
        refine merge (merge (k := a + 1 + (min key a + 1)) first second (by omega)) last ?_
        simp only [Nat.mul_add, Nat.mul_one]
        omega

private theorem readMissingKey (a k : Nat) :
    Runs (atPhase .key (List.replicate a true) k 0 0) (atPhase .missKey [] (a + k) 0 0) (a + 1) := by
  induction a generalizing k with
  | zero => exact single (by ordinal_step)
  | succ a ih =>
    rw [show a + 1 + k = a + (k + 1) by omega]
    exact advance (by ordinal_step) (ih (k + 1)) (by omega)

private theorem readMissingCount (a k : Nat) :
    Runs (atPhase .count (List.replicate a true) k 0 0) (atPhase .missKey [] k 0 0) (a + 1) := by
  induction a with
  | zero => exact single (by ordinal_step)
  | succ a ih => exact advance (by ordinal_step) ih (by omega)

private theorem rawRuns (input : Word) :
    Runs (initList machine input) (haltList machine (result (find input)))
      ((input.length + 1) * (3 * input.length + 11) + 9) := by
  rw [init_eq, halt_eq]
  cases h : readUnary input with
  | none =>
    have hr := readMissingKey input.length 0
    rw [← noDelimiter h, Nat.add_zero] at hr
    simp only [find, h, result, frameReply]
    have budget : 3 * input.length + 11 ≤ (input.length + 1) * (3 * input.length + 11) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact merge hr (clearKey input.length 0) (by omega)
  | some p =>
    obtain ⟨key, rest⟩ := p
    have eq := readUnary_exact.mp h
    have hk : input.length = key + 1 + rest.length := by
      rw [eq]
      simp [unary]
      omega
    have first := readKey key 0 rest
    rw [← eq, Nat.add_zero] at first
    simp only [find, h, Option.bind_eq_bind, Option.bind_some]
    cases hc : readUnary rest with
    | none =>
      have hr := readMissingCount rest.length key
      rw [← noDelimiter hc] at hr
      have budget : 3 * input.length + 11 ≤ (input.length + 1) * (3 * input.length + 11) :=
        Nat.le_mul_of_pos_left _ (by omega)
      simp only [result, frameReply]
      exact merge (merge (k := key + 1 + (rest.length + 1)) first hr (by omega))
        (clearKey key 0) (by omega)
    | some p =>
      obtain ⟨count, tail⟩ := p
      have eq := readUnary_exact.mp hc
      have hl : rest.length = count + 1 + tail.length := by
        rw [eq]
        simp [unary]
        omega
      have middle := readCount count key tail
      rw [← eq] at middle
      have last := searchRawRun tail.length key 0 tail le_rfl
      simp only [Option.bind_some]
      refine merge (merge (k := key + 1 + (count + 1)) first middle (by omega)) last ?_
      have bound := Nat.mul_le_mul
        (show 3 * key + 7 ≤ 3 * input.length + 7 by omega)
        (show tail.length + 1 ≤ input.length + 1 by omega)
      rw [Nat.mul_comm (3 * input.length + 7)] at bound
      calc
        _ ≤ (input.length + 1) * (3 * input.length + 7) + (input.length + 1) * 4 + 9 := by omega
        _ = _ := by rw [← Nat.mul_add, Nat.add_assoc]

/-- Install the raw search machine with polynomial actual work, including
arbitrary words with unterminated count or identifier fields. -/
noncomputable def rawRoutine : OracleDriver.WordRoutine id result find where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := (Polynomial.X + 1) * (3 * Polynomial.X + 11) + 9
    outputsFun := fun input => {
      steps := Classical.choose (rawRuns input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (rawRuns input)).2
      steps_le_m := by
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
          using (Classical.choose_spec (rawRuns input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem rawTime : polyTime id result find := ⟨rawRoutine.code, ⟨rawRoutine.finiteAlphabet⟩⟩

private theorem searchRaw_written (xs : List Nat) (fuel key n : Nat)
    (h : xs.length ≤ fuel) :
    searchRaw fuel key n (xs.flatMap unary) = (xs.idxOf? key).map (fun j => n + j) := by
  induction xs generalizing fuel n with
  | nil => cases fuel <;> rfl
  | cons a xs ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      simp only [List.flatMap_cons, searchRaw, readUnary_encode, Option.bind_eq_bind, Option.bind_some,
        List.idxOf?_cons, beq_iff_eq]
      by_cases eq : a = key
      · simp [eq]
      · rw [ite_eq_right eq, ite_eq_right eq, ih fuel (n + 1) (by simpa using h)]
        cases xs.idxOf? key with
        | none => rfl
        | some j =>
          change some (n + 1 + j) = some (n + (j + 1))
          rw [show n + 1 + j = n + (j + 1) by omega]

theorem find_written (key : Nat) (xs : List Nat) :
    find (unary key ++ writeList unary xs) = xs.idxOf? key := by
  unfold find
  simp only [writeList, readUnary_encode, Option.bind_eq_bind, Option.bind_some]
  have hl : xs.length ≤ (xs.flatMap unary).length := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, unary,
        List.length_replicate, List.length_nil]
      omega
  rw [searchRaw_written xs _ key 0 hl]
  simp

/-- The typed entry uses the same machine and its complete word bound. -/
noncomputable def routine :
    OracleDriver.WordRoutine argument result (fun p : Nat × List Nat => p.2.idxOf? p.1) where
  code := {
    tm := rawRoutine.code.tm
    inputAlphabet := rawRoutine.code.inputAlphabet
    outputAlphabet := rawRoutine.code.outputAlphabet
    time := rawRoutine.code.time
    outputsFun := fun p => by
      have h := rawRoutine.code.outputsFun (argument p)
      have exactSearch : find (argument p) = p.2.idxOf? p.1 := find_written p.1 p.2
      change Turing.TM2OutputsInTime rawRoutine.code.tm
        ((argument p).map rawRoutine.code.inputAlphabet.symm)
        (some ((result (find (argument p))).map rawRoutine.code.outputAlphabet.symm))
        (rawRoutine.code.time.eval (argument p).length) at h
      rw [exactSearch] at h
      exact h
  }
  finiteAlphabet := rawRoutine.finiteAlphabet

theorem time : polyTime argument result (fun p : Nat × List Nat => p.2.idxOf? p.1) :=
  ⟨routine.code, ⟨routine.finiteAlphabet⟩⟩

private theorem searchRaw_length (fuel key n : Nat) (input : Word) {found : Nat}
    (h : searchRaw fuel key n input = some found) :
    found < n + input.length := by
  induction fuel generalizing input n with
  | zero => contradiction
  | succ fuel ih =>
    cases read : readUnary input with
    | none => simp [searchRaw, read] at h
    | some p =>
      obtain ⟨candidate, tail⟩ := p
      have e := congrArg List.length (readUnary_exact.mp read)
      simp [unary] at e
      simp only [searchRaw, read, Option.bind_eq_bind, Option.bind_some] at h
      by_cases hit : candidate = key
      · simp only [hit, ite_true, Option.some.injEq] at h
        omega
      · rw [ite_eq_right hit] at h
        have z := ih (n + 1) tail h
        omega

theorem result_find_length (input : Word) :
    (result (find input)).length ≤ input.length + 1 := by
  unfold find
  cases r : readUnary input with
  | none => simp [result, FrameEncodingSpec.frameReply]
  | some p =>
    obtain ⟨key, rest⟩ := p
    have e := congrArg List.length (readUnary_exact.mp r)
    simp [unary] at e
    cases count : readUnary rest with
    | none => simp [count, result, FrameEncodingSpec.frameReply]
    | some p =>
      obtain ⟨k, tail⟩ := p
      have e' := congrArg List.length (readUnary_exact.mp count)
      simp [unary] at e'
      cases h : searchRaw tail.length key 0 tail with
      | none => simp [count, h, result, FrameEncodingSpec.frameReply]
      | some found =>
        have hl := searchRaw_length tail.length key 0 tail h
        simp [count, h, result, FrameEncodingSpec.frameReply, unary]
        omega

end OrdinalSearch

namespace PolynomialScan

open TimeModelSpec (Word unary optionalPair pairWords separatePair polyTime readList)
open FrameEncoding
open FrameEncoding.TableScan
open Polynomial (C X)
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

private theorem streamLength (readOne : Word → Word → Option (Word × Word))
    (store input : Word) (n limit : Nat) (reports : List Word) (tail : Word)
    (hbound : ∀ input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ (input.length ≤ limit → report.length ≤ n))
    (count : Nat) (hlen : input.length ≤ limit)
    (h : readList (readOne store) count input = some (reports, tail)) :
    tail.length ≤ input.length ∧
      (reports.flatMap (fun report => pairWords report [])).length ≤ count * (2 * n + 1) := by
  induction count generalizing input reports tail with
  | zero =>
    change some ([], input) = some (reports, tail) at h
    cases h
    simp
  | succ count ih =>
    change ((readOne store input).bind fun p =>
      (readList (readOne store) count p.2).bind fun q => some (p.1 :: q.1, q.2)) =
      some (reports, tail) at h
    obtain ⟨⟨report, rest⟩, hfirst, hmore⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out, ending⟩, hn, he⟩ := Option.bind_eq_some_iff.mp hmore
    have he := Option.some.inj he
    change (report :: out, ending) = (reports, tail) at he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    obtain ⟨hrest, hreport⟩ := hbound input report rest hfirst
    obtain ⟨htail, hout⟩ := ih rest out ending (hrest.trans hlen) hn
    specialize hreport hlen
    refine ⟨htail.trans hrest, ?_⟩
    simp only [List.flatMap_cons, List.length_append, TopicsUA.CSP.pairWords_length,
      List.length_nil, Nat.add_zero]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem stateSize (readOne : Word → Word → Option (Word × Word))
    (q : Polynomial Nat)
    (htail : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length)
    (hreport : ∀ store input report tail, readOne store input = some (report, tail) →
      report.length ≤ q.eval (separatePair (store, input)).length)
    (n : Nat) (value : ScanState) (i : Nat) (hi : i ≤ n) :
    (encodeState ((stepState readOne)^[i] value)).length ≤
      (X + C 2 * X * (C 2 * q + 1)).eval (CountedWordLoop.encodeWith encodeState (n, value)).length := by
  rw [iteratedState_agrees]
  cases value with
  | none =>
    change ((step readOne)^[i] []).length ≤ _
    rw [Function.iterate_fixed (step_empty readOne)]
    exact Nat.zero_le _
  | some v =>
    obtain ⟨store, written, remaining⟩ := v
    let s := (CountedWordLoop.encodeWith encodeState (n, some (store, written, remaining))).length
    change ((step readOne)^[i] (state store written remaining)).length ≤
      (X + C 2 * X * (C 2 * q + 1)).eval s
    rw [iterate_state]
    have hraw : 2 * store.length + 2 * written.length + remaining.length + 3 ≤ s := by
      simp only [s, CountedWordLoop.encodeWith, encodeState, List.length_append, state_length]
      omega
    have hn : n ≤ s := by
      simp [s, CountedWordLoop.encodeWith, unary]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    cases h : readList (readOne store) i remaining with
    | none => exact Nat.zero_le _
    | some p =>
      obtain ⟨reports, tail⟩ := p
      simp only [Option.map_some, Option.getD_some, state_length, List.length_append]
      have hb (input report tail : Word) (hread : readOne store input = some (report, tail)) :
          tail.length ≤ input.length ∧ (input.length ≤ remaining.length → report.length ≤ q.eval s) := by
        refine ⟨htail store input report tail hread, ?_⟩
        intro hsmall
        refine (hreport store input report tail hread).trans
          (FrameWordScans.polynomial_eval_mono _ ?_)
        rw [TopicsUA.CSP.separatePair_length]
        omega
      obtain ⟨ht, hout⟩ := streamLength readOne store remaining (q.eval s) remaining.length
        reports tail hb i le_rfl h
      have hacc := hout.trans (Nat.mul_le_mul_right (2 * q.eval s + 1) (hi.trans hn))
      rw [Nat.mul_assoc 2 s]
      omega

/-- Iterate a checked one-record transducer whose suffix does not grow.
The report may have any polynomially bounded size, as witnessed by the
actual finite-alphabet routine's output. -/
theorem collectTime (readOne : Word → Word → Option (Word × Word))
    (htail : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length)
    (hOne : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2)) :
    polyTime optionalPair optionalPair (collect readOne) := by
  obtain ⟨q, hq⟩ := FrameWordScans.encodedOutputSize hOne
  have hreport (store input report tail : Word) (h : readOne store input = some (report, tail)) :
      report.length ≤ q.eval (separatePair (store, input)).length := by
    have hu := hq (store, input)
    change (optionalPair (readOne store input)).length ≤ _ at hu
    rw [h] at hu
    simp only [TimeModelSpec.optionalPair, TopicsUA.CSP.separatePair_length, List.length_cons] at hu ⊢
    omega
  have hprepare : polyTime optionalPair (CountedWordLoop.encodeWith encodeState) prepareState :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun _ => rfl) (fun input => by
        unfold CountedWordLoop.encodeWith CountedWordLoop.encode
        change unary (prepare input).1 ++ encodeState (prepareState input).2 =
          unary (prepare input).1 ++ (prepare input).2
        rw [prepareState_enc]) prepareTime
  have hfinish : polyTime encodeState optionalPair (finish ∘ encodeState) :=
    RetainedPair.reencode encodeState (fun _ => rfl) (fun _ => rfl) finishTime
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprepare
    (CountedWordLoop.iterateEncodedTime (stepStateTime readOne hOne) _
      (stateSize readOne q htail hreport))) hfinish
  convert h using 1
  funext input
  simp only [Function.comp_apply, iteratedState_agrees, prepareState_enc]
  exact (collect_agrees readOne input).symm

end PolynomialScan

namespace MappedPrefix

open FrameEncoding
open FrameWordScans (polyTime_comp)
open TimeModelSpec (Word polyTime optionalPair separatePair)

/-- Apply a report function to a context and one parsed prefix without
passing the unexamined suffix to the report function. -/
def readMapped (readPrefix : Word → Option (Word × Word)) (produce : Word × Word → Word)
    (store input : Word) : Option (Word × Word) :=
  (readPrefix input).map fun (field, tail) => (produce (store, field), tail)

private def tripleWord (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

private def optTriple (p : Option (Word × Word × Word)) : Word :=
  (p.map fun q => true :: tripleWord q).getD []

private theorem splitWithContextTime (split : Word → Option (Word × Word))
    (hsplit : polyTime id optionalPair split) :
    polyTime separatePair optTriple
      (fun p : Word × Word => (split p.2).map fun (field, tail) => (p.1, field, tail)) := by
  have hfan := RetainedPair.fanout (eb := (id : Word → Word)) (ec := optionalPair)
    (ScopeMask.pairFirst id id) (polyTime_comp RetainedPair.secondTime hsplit)
  have hpair : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, split p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl)
      (fun p => by
        change RetainedPair.spliceEncoding (p.1, split p.2) =
          separatePair (p.1, optionalPair (split p.2))
        cases split p.2 <;> rfl) hfan
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp hpair RetainedPair.promoteOptionalTime)
  rintro ⟨store, input⟩
  change optTriple ((split input).map fun (field, tail) => (store, field, tail)) =
    optionalPair ((split input).map fun q => (store, separatePair q))
  cases split input <;> rfl

private theorem produceWithTailTime (produce : Word × Word → Word)
    (hproduce : polyTime separatePair id produce) :
    polyTime tripleWord separatePair
      (fun p : Word × Word × Word => (produce (p.1, p.2.1), p.2.2)) := by
  have harg : polyTime tripleWord separatePair (fun p : Word × Word × Word => (p.1, p.2.1)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) (ScopeMask.pairFirst id id)
  have htail : polyTime tripleWord id (fun p : Word × Word × Word => p.2.2) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime
  exact RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    (polyTime_comp harg hproduce) htail

theorem time (readPrefix : Word → Option (Word × Word)) (produce : Word × Word → Word)
    (hread : polyTime id optionalPair readPrefix) (hproduce : polyTime separatePair id produce) :
    polyTime separatePair optionalPair (fun p : Word × Word => readMapped readPrefix produce p.1 p.2) := by
  have hmap : polyTime optTriple optionalPair
      (Option.map (fun p : Word × Word × Word => (produce (p.1, p.2.1), p.2.2))) := by
    apply RetainedPair.reencode (id : Option (Word × Word × Word) → Option (Word × Word × Word))
      ?_ ?_ (RetainedPair.mapOptionalTime (produceWithTailTime produce hproduce))
    · intro p
      rfl
    · intro p
      cases p <;> rfl
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp (splitWithContextTime readPrefix hread) hmap)
  rintro ⟨store, input⟩
  simp [readMapped, Option.map_map, Function.comp_def]

end MappedPrefix

namespace RepinHeader

open FrameEncoding
open FrameEncodingSpec (frameReply)
open TimeModelSpec (Word polyTime optionalPair separatePair)

private def tagged {α : Type} (e : α → Word) (a : Option α) : Word :=
  frameReply (a.map e)

private theorem mapTime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (hf : polyTime ea eb f) : polyTime (tagged ea) (tagged eb) (Option.map f) := by
  apply RetainedPair.reencode id ?_ ?_ (RetainedPair.mapOptionalTime hf)
  · intro p
    cases p <;> rfl
  · intro p
    cases p <;> rfl

private theorem taggedPair : tagged separatePair = optionalPair := by
  funext p
  cases p <;> rfl

private def triple (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

private theorem taggedState : tagged triple = TableScan.encodeState := by
  funext p
  cases p with
  | none => rfl
  | some q => rcases q with ⟨store, field, tail⟩; rfl

/-- Read the next field with the saved dictionary on a separate tape. -/
def readTail (reader : Word → Option (Word × Word)) (p : Word × Word) :
    TableScan.ScanState :=
  (reader p.2).map fun (field, tail) => (p.1, field, tail)

theorem readTailTime {reader : Word → Option (Word × Word)}
    (hreader : polyTime id optionalPair reader) :
    polyTime separatePair TableScan.encodeState (readTail reader) := by
  have hmap := RetainedPair.mapRightEncoded false (id : Word → Word) some
    (fun _ => rfl) hreader
  have hview : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, reader p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) hmap
  have h := FrameWordScans.polyTime_comp hview RetainedPair.promoteOptionalTime
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro p
  cases hr : reader p.2 with
  | none => simp [readTail, hr, TableScan.encodeState, TimeModelSpec.optionalPair]
  | some q =>
    rcases q with ⟨field, tail⟩
    simp [readTail, hr, TableScan.encodeState, TableScan.state, TimeModelSpec.optionalPair]

/-- Consume the field, leaving the saved dictionary unchanged. -/
def dropField (reader : Word → Option (Word × Word)) (p : Word × Word) :
    Option (Word × Word) :=
  (reader p.2).map fun (_, tail) => (p.1, tail)

theorem dropFieldTime {reader : Word → Option (Word × Word)}
    (hreader : polyTime id optionalPair reader) :
    polyTime separatePair optionalPair (dropField reader) := by
  have hproject : polyTime triple separatePair (fun p => (p.1, p.2.2)) := by
    exact RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl)
      RetainedPair.secondTime
  have hm := mapTime hproject
  rw [taggedState, taggedPair] at hm
  have h := FrameWordScans.polyTime_comp (readTailTime hreader) hm
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro p
  cases hr : reader p.2 with
  | none => simp [dropField, readTail, hr]
  | some q => cases q; simp [dropField, readTail, hr]

end RepinHeader

namespace RecordStream

open FrameEncoding
open TimeModelSpec (Word polyTime unary separatePair pairWords)
open FrameWordScansSpec (reply emit)
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

open private stream_roundTrip from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

theorem length_le (records : List Word) :
    records.length ≤ (FrameWordScans.recordStream records).length :=
  recordStream_length_ge records

theorem emit_exact (records : List Word) :
    emit (FrameWordScans.recordStream records) = reply (some (FrameWordScansSpec.writeCounted records)) := by
  simp [emit, stream_roundTrip records _ (length_le records)]

/-- Look up one original ordinal in a stream already holding one record per
ordinal. The stream can be fed directly from the suffix-preserving scanner. -/
def lookup (p : Word × Word) : Word :=
  ((IndexedDomains.readReply (emit p.2)).map
    (fun counted => IndexedDomains.lookup (p.1, counted))).getD []

theorem lookupTime : polyTime separatePair id lookup := by
  have hemit := RetainedPair.mapRight false (RetainedPair.forget FrameWordScans.emitTime)
  have hdecoded : polyTime separatePair
      (fun p : Word × Option Word => separatePair (p.1, FrameEncodingSpec.frameReply (p.2.map id)))
      (fun p => (p.1, IndexedDomains.readReply (emit p.2))) := by
    apply RetainedPair.reencode id (fun _ => rfl) ?_ hemit
    intro p
    change separatePair (p.1, FrameEncodingSpec.frameReply ((IndexedDomains.readReply (emit p.2)).map id)) =
      separatePair (p.1, emit p.2)
    unfold emit
    cases readStream (List.length p.2) p.2 <;> rfl
  have hpromote := FrameWordScans.polyTime_comp hdecoded (RetainedPair.promoteEncodedTime id)
  have hpromote' : polyTime separatePair TimeModelSpec.optionalPair
      (fun p : Word × Word => (IndexedDomains.readReply (emit p.2)).map fun counted => (p.1, counted)) :=
    hpromote
  have hrun := RetainedPair.runOptional IndexedDomains.lookupTime
  have hrun' : polyTime TimeModelSpec.optionalPair id
      (fun p : Option (Word × Word) => (p.map IndexedDomains.lookup).getD []) := by
    apply RetainedPair.reencode id ?_ (fun _ => rfl) hrun
    intro p
    cases p <;> rfl
  have htime := FrameWordScans.polyTime_comp hpromote' hrun'
  apply RetainedPair.reencode id (fun _ => rfl) ?_ htime
  intro p
  simp [lookup, Option.map_map, Function.comp_def]

theorem lookup_exact (records : List Word) (i : Nat) :
    lookup (unary i, FrameWordScans.recordStream records) = reply records[i]? := by
  simp [lookup, emit_exact, IndexedDomains.lookup_exact]

end RecordStream


namespace ScopeProjection

open FrameEncoding
open TimeModelSpec (Word polyTime)
open FrameEncodingSpec (writeList)
open FrameWordScans (polyTime_comp recordStream)

/-- Keep nonempty reports and recover the counted list of their payloads. -/
def flattenSelected (stream : Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (QueryDispatch.strip (CountedRecords.dropEmpty stream)))

theorem flattenSelected_time : polyTime id id flattenSelected := by
  have drop := polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime
  have flat := polyTime_comp drop CountedRecords.flattenTime
  have joined := polyTime_comp flat QueryDispatch.stripTime
  exact joined

theorem flattenSelected_recordStream (reports : List Word) :
    flattenSelected (recordStream reports) =
      writeList id (reports.filter fun field => !field.isEmpty) := by
  unfold flattenSelected
  have strip (w : Word) : QueryDispatch.strip (true :: w) = w := rfl
  rw [CountedRecords.dropEmpty_recordStream, strip, CountedRecords.flatten_writeCounted]
  simp only [List.cons_append, strip, writeList, List.flatMap_def, List.map_id_fun, id_eq]

end ScopeProjection

end TopicsUA.CSP.ClassPinPreparationWords

namespace TopicsUA.CSP.ClassPinPreparationWords.ReportBits

open FrameEncoding.CountedRecords (dropEmpty)
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec
open TimeModelSpec (Word polyTime decisionBit unary)
open Turing
open Function (update)
open Polynomial (C X)

set_option backward.isDefEq.respectTransparency false

private inductive Port where
  | input | output
  deriving DecidableEq, Fintype

private inductive Phase where
  | test | write (b : Bool) | clear | stop
  deriving DecidableEq, Fintype

private def code : Phase → Instruction Port Phase
  | .test => .pop .input (fun b => .write (b.getD false))
  | .write b => .push .output b .clear
  | .clear => .discard .input .stop
  | .stop => .stop

private def stock (input output : Word) : Port → Word
  | .input => input
  | .output => output

@[simp] private theorem setInput (i o w : Word) :
    update (stock i o) Port.input w = stock w o := by
  funext p
  cases p <;> rfl

@[simp] private theorem setOutput (i o w : Word) :
    update (stock i o) Port.output w = stock i w := by
  funext p
  cases p <;> rfl

theorem headTime : polyTime id decisionBit (fun w : Word => w.headD false) := by
  refine FrameEncoding.RetainedPair.reencode (ed := decisionBit) (id : Word → Word)
    (fun _ => rfl) (fun _ => rfl)
    (words_polyTime_of_runs code .input .output .test (X + C 4)
      (fun w => decisionBit (w.headD false)) ?_)
  intro w
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  let tm := machine code Port.input Port.output Phase.test
  have hinit : initList tm w = ⟨some .test, none, stock w []⟩ := by
    unfold initList
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  have hhalt (b : Bool) : haltList tm [b] = ⟨none, none, stock [] [b]⟩ := by
    unfold haltList
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  let b := w.headD false
  change Runs code (initList tm w) (haltList tm [b]) _
  rw [hinit, hhalt]
  have htest : Runs code ⟨some .test, none, stock w []⟩
      ⟨some (.write b), w.head?, stock w.tail []⟩ 1 := by
    apply Runs.one
    cases w <;> simp [TM2.step, TM2.stepAux, compile, code, stock, b]
  have hwrite : Runs code ⟨some (.write b), w.head?, stock w.tail []⟩
      ⟨some .clear, w.head?, stock w.tail [b]⟩ 1 := by
    apply Runs.one
    simp [TM2.step, TM2.stepAux, compile, code, stock]
  have hclear : Runs code ⟨some .clear, w.head?, stock w.tail [b]⟩
      ⟨some .stop, none, stock [] [b]⟩ (w.tail.length + 1) := by
    simpa only [setInput, stock] using (discard_runs code .clear .stop .input rfl (stock w.tail [b]) w.head?).bounded le_rfl
  have hstop : Runs code ⟨some .stop, none, stock [] [b]⟩
      ⟨none, none, stock [] [b]⟩ 1 := Runs.one rfl
  have hlen : w.tail.length ≤ w.length := by cases w <;> simp
  exact (((htest.append hwrite).append hclear).append hstop).mono (by omega)

/-- A stream of length-delimited reports certifies a positive test just
when at least one report has a nonempty payload. -/
def reportAny (input : Word) : Bool :=
  (FrameEncoding.QueryDispatch.strip (dropEmpty input)).headD false

theorem reportAnyTime : polyTime id decisionBit reportAny :=
  polyTime_comp (polyTime_comp FrameEncoding.CountedRecords.dropEmptyTime
    FrameEncoding.QueryDispatch.stripTime) headTime

theorem reportAny_recordStream (reports : List Word) :
    reportAny (recordStream reports) = reports.any (! ·.isEmpty) := by
  rw [reportAny, FrameEncoding.CountedRecords.dropEmpty_recordStream]
  let kept := reports.filter (! ·.isEmpty)
  have hstrip : FrameEncoding.QueryDispatch.strip (true :: writeCounted kept) =
      writeCounted kept := rfl
  change (FrameEncoding.QueryDispatch.strip (true :: writeCounted kept)).headD false = _
  rw [hstrip]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  cases hk : kept with
  | nil =>
    have he : ¬ ∃ r ∈ reports, (!r.isEmpty) = true := by
      rintro ⟨r, hr, hn⟩
      have hmem : r ∈ kept := List.mem_filter.mpr ⟨hr, hn⟩
      simp [hk] at hmem
    change (false = true) ↔ _
    exact ⟨Bool.noConfusion, fun h => (he h).elim⟩
  | cons r rs =>
    have hmem : r ∈ kept := by simp [hk]
    have hex : ∃ r ∈ reports, (!r.isEmpty) = true := ⟨r, List.mem_filter.mp hmem⟩
    change (true = true) ↔ _
    exact ⟨fun _ => hex, fun _ => rfl⟩

end TopicsUA.CSP.ClassPinPreparationWords.ReportBits

namespace TopicsUA.CSP.ClassPinPreparationWords

universe u

namespace ComponentKernel

open FrameEncodingSpec FiniteDecisionSpec Affine
open LinkedComponentsSpec (reachRound reachRounds)


def recordUses (R : FrameRecord) (x : Nat) : Bool :=
  R.tables.any fun T => T.scope.contains x

def recordScopeEdge (R : FrameRecord) (x y : Nat) : Bool :=
  (x != y) && R.tables.any (fun T => T.scope.contains x && T.scope.contains y)

def recordComponentPositions (R : FrameRecord) (x : Nat) : List Nat :=
  let ns := List.range R.domains.length
  let seen := reachRounds ns.toFinset (recordScopeEdge R) x R.domains.length
  ns.filter fun y => decide (y ∈ seen)

def recordComponentRoots (R : FrameRecord) : List Nat :=
  (List.range R.domains.length).filter fun x =>
    recordUses R x && (recordComponentPositions R x).head? == some x

section RecordComponent
variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] [LinearOrder A] in
private theorem pinVars_mem (S : Frame.{u,0} w) (x : S.Variable) : x ∈ S.vars :=
  Finset.mem_sort _ |>.mpr (Finset.mem_univ x)

omit [Fintype A] [LinearOrder A] in
private theorem pinIndex_injective (S : Frame.{u,0} w) : Function.Injective S.vars.idxOf := by
  intro x y eq
  exact (List.idxOf_inj (pinVars_mem S x)).mp eq

omit [Fintype A] [LinearOrder A] in
private theorem pinRange_eq (S : Frame.{u,0} w) :
    List.range S.vars.length = S.vars.map S.vars.idxOf := by
  apply List.ext_get (by simp)
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_range, List.getElem_map]
  have hi : i < S.vars.length := by simpa only [List.length_map] using h₂
  exact ((Finset.sort_nodup _ _).idxOf_getElem i hi).symm

private theorem recordUses_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) :
    recordUses (recordOf number S) (S.vars.idxOf x) = LearningSpec.uses S.tables x := by
  simp [recordUses, recordOf, LearningSpec.uses, List.any_map, Function.comp_def,
    List.mem_map, (pinIndex_injective S).eq_iff]

private theorem recordScopeEdge_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x y : S.Variable) :
    recordScopeEdge (recordOf number S) (S.vars.idxOf x) (S.vars.idxOf y) =
      LearningSpec.scopeEdge S.tables x y := by
  simp [recordScopeEdge, recordOf, LearningSpec.scopeEdge, List.any_map,
    Function.comp_def, List.mem_map, (pinIndex_injective S).eq_iff,
    ]
  congr 1
  exact congrArg (! ·) (Bool.eq_iff_iff.mpr (by simp [(pinIndex_injective S).eq_iff]))

private theorem recordReached_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x y : S.Variable) (fuel : Nat) :
    S.vars.idxOf y ∈ reachRounds (List.range S.vars.length).toFinset
        (recordScopeEdge (recordOf number S)) (S.vars.idxOf x) fuel ↔
      y ∈ reachRounds Finset.univ (LearningSpec.scopeEdge S.tables) x fuel := by
  induction fuel generalizing y with
  | zero => simp [reachRounds, (pinIndex_injective S).eq_iff]
  | succ n ih =>
    simp only [reachRounds, reachRound, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h | ⟨z, hz, hzy, hz'⟩⟩
      · exact Or.inl (ih y |>.mp h)
      · rw [pinRange_eq] at hz
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact Or.inr ⟨v, (recordScopeEdge_eq number S y v) ▸ hzy, ih v |>.mp hz'⟩
    · intro p
      have idxMem (v : S.Variable) : S.vars.idxOf v ∈ (List.range S.vars.length).toFinset := by
        rw [pinRange_eq]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem (pinVars_mem S v))
      refine ⟨idxMem y, ?_⟩
      rcases p with h | ⟨z, hyz, hz⟩
      · exact Or.inl (ih y |>.mpr h)
      · exact Or.inr ⟨S.vars.idxOf z, idxMem z, (recordScopeEdge_eq number S y z).symm ▸ hyz,
          ih z |>.mpr hz⟩

omit [Fintype A] [LinearOrder A] in
private theorem filter_pinVars_eq (S : Frame.{u,0} w) (U : Finset S.Variable) :
    S.vars.filter (fun x => decide (x ∈ U)) = U.sort := by
  have perm : List.Perm (S.vars.filter fun x => decide (x ∈ U)) U.sort := by
    apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).mpr
    intro x
    simp
  exact perm.eq_of_pairwise' ((Finset.pairwise_sort _ _).filter _) (Finset.pairwise_sort _ _)

theorem recordComponentPositions_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) :
    recordComponentPositions (recordOf number S) (S.vars.idxOf x) =
      (LearningSpec.reachedScope S.tables x).sort.map S.vars.idxOf := by
  simp only [recordComponentPositions, recordOf, List.length_map]
  rw [pinRange_eq, List.filter_map]
  congr 1
  rw [← filter_pinVars_eq]
  apply List.filter_congr
  intro y _
  simp only [Function.comp_def, LearningSpec.reachedScope]
  have hf : S.vars.length = Fintype.card S.Variable := by simp [Frame.vars]
  have e := recordReached_eq number S x y S.vars.length
  rw [← pinRange_eq]
  apply Bool.decide_congr
  change S.vars.idxOf y ∈ reachRounds (List.range S.vars.length).toFinset
      (recordScopeEdge (recordOf number S)) (S.vars.idxOf x) S.vars.length ↔
    y ∈ reachRounds Finset.univ (LearningSpec.scopeEdge S.tables) x (Fintype.card S.Variable)
  exact e.trans (by rw [hf])

theorem recordComponentRoots_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordComponentRoots (recordOf number S) = (componentRoots S).map S.vars.idxOf := by
  simp only [recordComponentRoots, show (recordOf number S).domains.length = S.vars.length by
    simp [recordOf], componentRoots]
  rw [pinRange_eq, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_def, recordUses_eq, recordComponentPositions_eq, List.head?_map]
  congr 1
  cases ((LearningSpec.reachedScope S.tables x).sort).head? with
  | none => rfl
  | some y => simp [(pinIndex_injective S).eq_iff]

end RecordComponent

end ComponentKernel

end TopicsUA.CSP.ClassPinPreparationWords

namespace TopicsUA.CSP.ClassPinPreparationWords.OrdinalRange

open FrameEncoding
open FrameEncodingSpec (writeList)
open FrameWordScans (polyTime_comp)
open TimeModelSpec (Word readUnary unary polyTime separatePair optionalPair)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Read the leading variable count and render its full ordered ordinal range. -/
def ordinalWord (input : Word) : Word :=
  ((readUnary input).map (fun p => writeList unary (List.range p.1))).getD []

theorem ordinalWord_time : polyTime id id ordinalWord := by
  let encodeArg (p : Nat × Word) := separatePair (unary p.1, p.2)
  let encodeOpt (p : Option (Nat × Word)) := (p.map (fun a => true :: encodeArg a)).getD []
  have hsplit : polyTime id encodeOpt readUnary := by
    refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ UnaryField.splitTime
    intro input
    change encodeOpt (readUnary input) = optionalPair (UnaryField.split input)
    cases h : readUnary input <;> simp [UnaryField.split, h, encodeOpt, encodeArg, TimeModelSpec.optionalPair]
  have hfirst : polyTime encodeArg unary (Prod.fst : Nat × Word → Nat) :=
    ScopeMask.pairFirst unary id
  exact polyTime_comp hsplit (RetainedPair.runOptional (polyTime_comp hfirst time))

@[simp] theorem ordinalWord_prefix (n : Nat) (tail : Word) :
    ordinalWord (unary n ++ tail) = writeList unary (List.range n) := by
  simp [ordinalWord, readUnary_encode]

@[simp] theorem ordinalWord_written (n : Nat) :
    ordinalWord (unary n) = writeList unary (List.range n) := by
  simpa only [List.append_nil] using ordinalWord_prefix n []

end TopicsUA.CSP.ClassPinPreparationWords.OrdinalRange

namespace TopicsUA.CSP.ClassPinPreparationWords.ScopeGraph

open FrameEncoding FrameWordScansSpec
open FrameWordScans (polyTime_comp recordStream)
open FrameEncodingSpec (FrameRecord TableRecord readCounted readTable writeList writeTable)
open TimeModelSpec (Word polyTime optionalPair separatePair decisionBit unary readUnary readList
  pairWords unpairWords)
open Polynomial (X)
open private readUnary_exact readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private truePrefixTime readValues_exact readValueLists_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

universe u
set_option backward.isDefEq.respectTransparency false


/-- Read one complete occurrence and report its scope, preserving the
unread suffix. An empty scope is still reported as an occurrence. -/
def readScopeReport (_store input : Word) : Option (Word × Word) := do
  let (T, tail) ← readTable input
  some (writeList unary T.scope, tail)

theorem readScopeReport_time :
    polyTime separatePair optionalPair (fun p : Word × Word => readScopeReport p.1 p.2) := by
  let takeScope (input : Word) := (TablePrefix.splitScope input).map Prod.fst |>.getD []
  have hFirst : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map Prod.fst).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.runOptional (FrameEncoding.ScopeMask.pairFirst id id))
    · intro p
      cases p <;> rfl
    · intro p; rfl
  have hTake : polyTime id id takeScope := polyTime_comp TablePrefix.splitScopeTime hFirst
  have hMap : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (takeScope p.1, p.2))) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.mapOptionalTime (RetainedPair.mapLeft hTake))
    · intro p
      cases p <;> rfl
    · intro p
      cases p <;> rfl
  have h := polyTime_comp (polyTime_comp RetainedPair.secondTime TablePrefix.splitTime) hMap
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  change optionalPair (readScopeReport store input) =
    optionalPair ((TablePrefix.split input).map (fun p => (takeScope p.1, p.2)))
  cases hp : readTable input with
  | none => simp [readScopeReport, TablePrefix.split, hp]
  | some pair =>
    rcases pair with ⟨T, tail⟩
    have hs : readCounted readUnary
        (writeList unary T.scope ++ writeList (writeList unary) T.rows) =
        some (T.scope, writeList (writeList unary) T.rows) :=
      (readValues_exact _ _ _).mpr rfl
    simp [readScopeReport, TablePrefix.split, hp, takeScope, TablePrefix.splitScope,
      FrameEncodingSpec.writeTable, hs]

open private readTable_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

theorem readScopeReport_bound (store input report tail : Word)
    (h : readScopeReport store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
  obtain ⟨⟨T, rest⟩, ht, hresult⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Option.some.inj hresult |> Prod.mk.inj
  rw [readTable_exact.mp ht]
  simp only [FrameEncodingSpec.writeTable, List.length_append, Nat.one_mul]
  omega


/-- The initial frame count is separated from the unchanged suffix. -/
private def countTail (p : Nat × Word) : Word :=
  separatePair (unary p.1, p.2)

private def optionalCountTail (p : Option (Nat × Word)) : Word :=
  optionalPair (p.map fun (n, tail) => (unary n, tail))

private theorem readCountTail_time : polyTime id optionalCountTail readUnary := by
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ UnaryField.splitTime
  intro input
  cases h : readUnary input with
  | none => simp [optionalCountTail, UnaryField.split, h]
  | some p => obtain ⟨n, tail⟩ := p; simp [optionalCountTail, UnaryField.split, h]

private def skipDomain (input : Word) : Word :=
  ((TablePrefix.splitScope input).map Prod.snd).getD []

private theorem skipDomain_time : polyTime id id skipDomain := by
  have ht : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional RetainedPair.secondTime)
  exact polyTime_comp TablePrefix.splitScopeTime ht

private theorem skipDomain_length (input : Word) : (skipDomain input).length ≤ input.length := by
  unfold skipDomain TablePrefix.splitScope
  cases hp : readCounted readUnary input with
  | none => simp
  | some p =>
    obtain ⟨xs, tail⟩ := p
    have he := (readValues_exact xs input tail).mp hp
    simp only [Option.map_some, Option.getD_some]
    rw [he, List.length_append]
    omega

private theorem skipDomain_iterate_length (n : Nat) (tail : Word) :
    ((skipDomain)^[n] tail).length ≤ tail.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (skipDomain_length _).trans ih

private def skipWithCount (p : Nat × Word) : Word × Word :=
  (unary p.1, (skipDomain)^[p.1] p.2)

private theorem skipWithCount_time : polyTime countTail separatePair skipWithCount := by
  have hPrep : polyTime countTail CountedWordLoop.encode (id : Nat × Word → Nat × Word) :=
    RetainedPair.reencode (fun p : Nat × Word => (unary p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) RetainedPair.concatTime
  have hLoop := CountedWordLoop.iterateTime skipDomain_time X
    (fun (n : Nat) (tail : Word) (i : Nat) _ => by
      have h := skipDomain_iterate_length i tail
      simp only [Polynomial.eval_X, CountedWordLoop.encode, CountedWordLoop.encodeWith,
        List.length_append, id_eq]
      omega)
  exact RetainedPair.fanout
    (polyTime_comp (ScopeMask.pairFirst unary id)
      (RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl)
        (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)))
    (polyTime_comp hPrep hLoop)

private def domainTail (input : Word) : Option (Word × Word) :=
  (readUnary input).map skipWithCount

private theorem domainTail_time : polyTime id optionalPair domainTail := by
  have hMap : polyTime optionalCountTail optionalPair (Option.map skipWithCount) := by
    apply RetainedPair.reencode id (fun p => by cases p <;> rfl) ?_
      (RetainedPair.mapOptionalTime skipWithCount_time)
    intro p
    cases p <;> rfl
  exact polyTime_comp readCountTail_time hMap

private theorem skipDomain_iterate_written (ds : List (List Nat)) (tail : Word) :
    (skipDomain)^[ds.length] (ds.flatMap (writeList unary) ++ tail) = tail := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, Function.iterate_succ_apply]
    have h : skipDomain (writeList unary d ++ (ds.flatMap (writeList unary) ++ tail)) =
        ds.flatMap (writeList unary) ++ tail := by
      simp [skipDomain, TablePrefix.splitScope, (readValues_exact _ _ _).mpr rfl]
    rw [h, ih]

private theorem domainTail_written (ds : List (List Nat)) (tail : Word) :
    domainTail (writeList (writeList unary) ds ++ tail) = some (unary ds.length, tail) := by
  simp [domainTail, writeList, List.append_assoc, readUnary_encode, skipWithCount,
    skipDomain_iterate_written]

/-- Read the declared variable count and every occurrence scope.  This
syntactic scan works independently of the fixed domain's closure test. -/
def scopeStore (input : Word) : Option (Word × Word) :=
  TableScan.collect readScopeReport (domainTail input)

theorem scopeStore_time : polyTime id optionalPair scopeStore :=
  polyTime_comp domainTail_time (TableScan.collectTypedTime readScopeReport 1 readScopeReport_bound
    (TableScan.stepStateTime readScopeReport readScopeReport_time))

private theorem readScopeList_written (store : Word) (ts : List TableRecord) (tail : Word) :
    readList (readScopeReport store) ts.length (ts.flatMap writeTable ++ tail) =
      some (ts.map (fun T => writeList unary T.scope), tail) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList, List.map_cons]
    have h : readScopeReport store (writeTable t ++ (ts.flatMap writeTable ++ tail)) =
        some (writeList unary t.scope, ts.flatMap writeTable ++ tail) := by
      simp [readScopeReport, readTable_exact.mpr rfl]
    rw [h]
    simp [ih]

theorem scopeStore_exact (R : FrameRecord) :
    scopeStore (FrameEncodingSpec.writeRecord R) =
      some (unary R.domains.length, recordStream (R.tables.map (fun T => writeList unary T.scope))) := by
  rcases R with ⟨ds, ts⟩
  have h := readScopeList_written (unary ds.length) ts []
  simp only [List.append_nil] at h
  unfold scopeStore FrameEncodingSpec.writeRecord
  rw [domainTail_written]
  simp [TableScan.collect, writeList, readUnary_encode, h]


/-- Expand the reached set by scanning scopes that contain a reached
vertex. Filter to the declared variable range even if the record contains
out-of-range ordinals. The scan uses the old reached set for every occurrence. -/
def incidenceRound (R : FrameRecord) (seen : Finset Nat) : Finset Nat :=
  let vertices := (List.range R.domains.length).toFinset
  let active := R.tables.filter fun T => T.scope.any fun x => decide (x ∈ vertices ∧ x ∈ seen)
  vertices.filter fun x => x ∈ seen ∨ active.any (fun T => T.scope.contains x)

theorem incidenceRound_eq (R : FrameRecord) (seen : Finset Nat) :
    incidenceRound R seen = LinkedComponentsSpec.reachRound
      (List.range R.domains.length).toFinset (ComponentKernel.recordScopeEdge R) seen := by
  ext x
  simp only [incidenceRound, LinkedComponentsSpec.reachRound, Finset.mem_filter,
    List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
    ComponentKernel.recordScopeEdge, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hSeen | ⟨T, ⟨hTable, y, hScopeY, hy, hSeen⟩, hScopeX⟩⟩
    · exact ⟨hx, Or.inl hSeen⟩
    · by_cases eq : x = y
      · exact ⟨hx, Or.inl (eq ▸ hSeen)⟩
      · exact ⟨hx, Or.inr ⟨y, hy, ⟨by simp [eq], T, hTable, hScopeX, hScopeY⟩, hSeen⟩⟩
  · rintro ⟨hx, hSeen | ⟨y, hy, ⟨_, T, hTable, hScopeX, hScopeY⟩, hSeen⟩⟩
    · exact ⟨hx, Or.inl hSeen⟩
    · exact ⟨hx, Or.inr ⟨T, ⟨hTable, y, hScopeY, hy, hSeen⟩, hScopeX⟩⟩

/-- Iterating the incidence scan computes the same ordered component as
the reference quadratic test over pairs in each round. -/
theorem componentPositions_incidence (R : FrameRecord) (root : Nat) :
    ComponentKernel.recordComponentPositions R root =
      (List.range R.domains.length).filter (fun x =>
        decide (x ∈ (incidenceRound R)^[R.domains.length] {root})) := by
  have h (n : Nat) : (incidenceRound R)^[n] {root} =
      LinkedComponentsSpec.reachRounds (List.range R.domains.length).toFinset
        (ComponentKernel.recordScopeEdge R) root n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, incidenceRound_eq, LinkedComponentsSpec.reachRounds]
  simp only [ComponentKernel.recordComponentPositions, h]

def memberReport (p : Word × Word) : Word :=
  (OrdinalSearch.find (p.1 ++ p.2)).toList.map (fun _ => true)

theorem memberReport_time : polyTime separatePair id memberReport := by
  let f (w : Word) : Word := if w = [true] then [true] else []
  have hf : polyTime id id f :=
    polyTime_comp (FrameLocalTables.finiteLookupTime 1 f (fun w h => by
      have hn : w ≠ [true] := fun he => by simp [he] at h
      simp [f, hn])) RetainedPair.secondTime
  have hHead : polyTime OrdinalSearch.result decisionBit
      (fun o => (OrdinalSearch.result o).headD false) :=
    RetainedPair.reencode OrdinalSearch.result (fun _ => rfl) (fun _ => rfl) ReportBits.headTime
  have h := polyTime_comp
    (polyTime_comp (polyTime_comp RetainedPair.concatTime OrdinalSearch.rawTime) hHead)
    (RetainedPair.reencode decisionBit (fun _ => rfl) (fun _ => rfl) hf)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨query, field⟩
  change memberReport (query, field) =
    f (decisionBit ((OrdinalSearch.result (OrdinalSearch.find (query ++ field))).headD false))
  simp only [memberReport]
  cases OrdinalSearch.find (query ++ field) <;>
    simp [f, OrdinalSearch.result, FrameEncodingSpec.frameReply, TimeModelSpec.decisionBit]

theorem memberReport_exact (query : Nat) (scope : List Nat) :
    memberReport (unary query, writeList unary scope) = if query ∈ scope then [true] else [] := by
  simp only [memberReport, OrdinalSearch.find_written]
  cases h : scope.idxOf? query with
  | none => simp [List.idxOf?_eq_none_iff.mp h]
  | some i =>
    have hh := List.isSome_idxOf? (l := scope) (a := query)
    rw [h] at hh
    have mem := hh.mp rfl
    simp [mem]

private def countedReports (reader : Word → Word → Option (Word × Word))
    (input : Option (Word × Word)) : Word :=
  ((TableScan.collect reader input).map Prod.snd).getD []

private theorem countedReports_time (reader : Word → Word → Option (Word × Word))
    (hTail : ∀ store input report tail, reader store input = some (report, tail) →
      tail.length ≤ input.length)
    (hr : polyTime separatePair optionalPair (fun p : Word × Word => reader p.1 p.2)) :
    polyTime optionalPair id (countedReports reader) := by
  have takeSecond : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
  exact polyTime_comp (PolynomialScan.collectTime reader hTail hr) takeSecond

/-- Test whether any of the reports from one complete record scan has a
nonempty payload. A malformed stream has no positive result. -/
def anyCounted (reader : Word → Word → Option (Word × Word))
    (input : Option (Word × Word)) : Bool :=
  ReportBits.reportAny (countedReports reader input)

theorem anyCounted_time (reader : Word → Word → Option (Word × Word))
    (hTail : ∀ store input report tail, reader store input = some (report, tail) →
      tail.length ≤ input.length)
    (hr : polyTime separatePair optionalPair (fun p : Word × Word => reader p.1 p.2)) :
    polyTime optionalPair decisionBit (anyCounted reader) :=
  polyTime_comp (countedReports_time reader hTail hr) ReportBits.reportAnyTime

private theorem mapTail_bound (split : Word → Option (Word × Word)) (f : Word × Word → Word)
    (hs : ∀ input head tail, split input = some (head, tail) → tail.length ≤ input.length)
    (store input report tail : Word)
    (h : MappedPrefix.readMapped split f store input = some (report, tail)) :
    tail.length ≤ input.length := by
  obtain ⟨⟨head, rest⟩, hp, hout⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj hout
  exact hs input head rest hp

private theorem unpairedTail_bound (input head tail : Word)
    (h : unpairWords input = some (head, tail)) : tail.length ≤ input.length := by
  rw [← (TopicsUA.CSP.unpairWords_exact _ _ _).mp h, TopicsUA.CSP.pairWords_length]
  omega

private theorem unaryTail_bound (input head tail : Word)
    (h : UnaryField.split input = some (head, tail)) : tail.length ≤ input.length := by
  rw [UnaryField.split_sound h, List.length_append]
  omega

/-- Accumulate reports on one complete length-delimited scope list. -/
def usesCounted (input : Option (Word × Word)) : Bool :=
  anyCounted (MappedPrefix.readMapped unpairWords memberReport) input

theorem usesCounted_time : polyTime optionalPair decisionBit usesCounted :=
  anyCounted_time _ (mapTail_bound _ _ unpairedTail_bound)
    (MappedPrefix.time unpairWords memberReport TopicsUA.CSP.unpairWords_polyTime memberReport_time)

private theorem readMapped_scopes (produce : Word × Word → Word) (query : Word) (xs : List (List Nat)) (tail : Word) :
    readList (MappedPrefix.readMapped unpairWords produce query) xs.length
      (recordStream (xs.map (writeList unary)) ++ tail) =
      some (xs.map (fun scope => produce (query, writeList unary scope)), tail) := by
  induction xs with
  | nil => rfl
  | cons scope xs ih =>
    have h : recordStream ((scope :: xs).map (writeList unary)) ++ tail =
        pairWords (writeList unary scope) (recordStream (xs.map (writeList unary)) ++ tail) := by
      simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]
    rw [h]
    simp [readList, MappedPrefix.readMapped, TopicsUA.CSP.unpairWords_pair, ih]

theorem usesCounted_exact (q : Nat) (scopes : List (List Nat)) :
    usesCounted (some (unary q, writeCounted (scopes.map (writeList unary)))) =
      scopes.any (fun scope => scope.contains q) := by
  unfold usesCounted anyCounted countedReports TableScan.collect writeCounted
  simp only [List.length_map, readUnary_encode, Option.bind_eq_bind, Option.bind_some]
  have hs := readMapped_scopes memberReport (unary q) scopes []
  simp only [List.append_nil] at hs
  change ReportBits.reportAny
    (((do
      let (reports, []) ← readList (MappedPrefix.readMapped unpairWords memberReport (unary q))
        scopes.length (recordStream (scopes.map (writeList unary))) | none
      some (unary q, recordStream reports)).map Prod.snd).getD []) = _
  rw [hs]
  dsimp
  rw [ReportBits.reportAny_recordStream, List.any_map]
  apply List.any_congr rfl
  intro scope
  simp only [Function.comp_apply, memberReport_exact]
  by_cases he : q ∈ scope <;> simp [he]

private def reversedReport (p : Word × Word) : Word := memberReport (p.2, p.1)

private def intersectionReader : Word → Word → Option (Word × Word) :=
  MappedPrefix.readMapped UnaryField.split reversedReport

/-- Test the intersection of two counted unary lists. -/
def intersects (p : Word × Word) : Bool := anyCounted intersectionReader (some p)

open private truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

theorem intersects_time : polyTime separatePair decisionBit intersects := by
  have hTag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have hReader := MappedPrefix.time UnaryField.split reversedReport UnaryField.splitTime
    (polyTime_comp RetainedPair.swapTime memberReport_time)
  exact polyTime_comp hTag
    (anyCounted_time _ (mapTail_bound _ _ unaryTail_bound) hReader)

private theorem readIntersection_written (left right : List Nat) (tail : Word) :
    readList (intersectionReader (writeList unary left)) right.length
      (right.flatMap unary ++ tail) =
      some (right.map (fun key => memberReport (unary key, writeList unary left)), tail) := by
  induction right with
  | nil => rfl
  | cons key right ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, readList]
    have split : intersectionReader (writeList unary left)
          (unary key ++ (right.flatMap unary ++ tail)) =
        some (memberReport (unary key, writeList unary left), right.flatMap unary ++ tail) := by
      simp [MappedPrefix.readMapped, intersectionReader, reversedReport, UnaryField.split_exact]
    rw [split]
    simp [ih]

theorem intersects_written (left right : List Nat) :
    intersects (writeList unary left, writeList unary right) =
      right.any (fun x => left.contains x) := by
  have h := readIntersection_written left right []
  simp only [List.append_nil] at h
  unfold intersects anyCounted countedReports TableScan.collect
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show readUnary (writeList unary right) =
    some (right.length, right.flatMap unary) from readUnary_encode _ _]
  change ReportBits.reportAny (((do
    let (reports, []) ←
      readList (intersectionReader (writeList unary left)) right.length (right.flatMap unary) | none
    some (writeList unary left, recordStream reports)).map Prod.snd).getD []) = _
  rw [h]
  dsimp
  rw [ReportBits.reportAny_recordStream, List.any_map]
  apply List.any_congr rfl
  intro key
  simp only [Function.comp_apply, memberReport_exact]
  by_cases hk : key ∈ left <;> simp [hk]

private def activeScopeReport (p : Word × Word) : Word :=
  if intersects p then p.2 else []

private theorem activeScopeReport_time : polyTime separatePair id activeScopeReport := by
  have hFramed : polyTime separatePair id (fun p : Word × Word => true :: p.2) :=
    polyTime_comp RetainedPair.secondTime truePrefixTime
  have hFan := RetainedPair.fanout (eb := (id : Word → Word)) (ec := decisionBit)
    hFramed intersects_time
  have h := polyTime_comp (polyTime_comp hFan RetainedPair.selectPayloadTime)
    QueryDispatch.stripTime
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases hb : intersects p <;>
    simp [activeScopeReport, hb, Function.comp_def, RetainedPair.selectPayload,
      TimeModelSpec.decisionBit, QueryDispatch.strip, RetainedPair.nextArgument]

/-- Keep the scopes that meet the old reached set and preserve their order. -/
def activeScopes (p : Word × Word) : Word :=
  QueryDispatch.strip (CountedRecords.dropEmpty
    (countedReports (MappedPrefix.readMapped unpairWords activeScopeReport) (some p)))

theorem activeScopes_time : polyTime separatePair id activeScopes := by
  have hTag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have hRead := MappedPrefix.time unpairWords activeScopeReport
    TopicsUA.CSP.unpairWords_polyTime activeScopeReport_time
  have hCollect := countedReports_time _ (mapTail_bound _ _ unpairedTail_bound) hRead
  have h := polyTime_comp (polyTime_comp hTag hCollect)
    (polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime)
  exact h

theorem activeScopes_written (seen : List Nat) (scopes : List (List Nat)) :
    activeScopes (writeList unary seen, writeCounted (scopes.map (writeList unary))) =
      writeCounted ((scopes.filter (fun scope => scope.any (fun x => seen.contains x))).map
        (writeList unary)) := by
  have hs := readMapped_scopes activeScopeReport (writeList unary seen) scopes []
  simp only [List.append_nil] at hs
  unfold activeScopes countedReports TableScan.collect
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hcount : readUnary (writeCounted (scopes.map (writeList unary))) =
      some (scopes.length, recordStream (scopes.map (writeList unary))) := by
    simpa [writeCounted, recordStream] using
      (readUnary_encode (scopes.length) (recordStream (scopes.map (writeList unary))))
  rw [hcount]
  change QueryDispatch.strip (CountedRecords.dropEmpty ((((do
    let (reports, []) ← readList (MappedPrefix.readMapped unpairWords activeScopeReport (writeList unary seen))
      scopes.length (recordStream (scopes.map (writeList unary))) | none
    some (writeList unary seen, recordStream reports))).map Prod.snd).getD [])) = _
  rw [hs]
  dsimp
  rw [CountedRecords.dropEmpty_recordStream]
  change writeCounted _ = _
  congr 1
  clear hs hcount
  induction scopes with
  | nil => rfl
  | cons scope scopes ih =>
    have hne : (writeList unary scope).isEmpty = false := by simp [writeList, unary]
    have he : activeScopeReport (writeList unary seen, writeList unary scope) =
        if scope.any (fun x => seen.contains x) then writeList unary scope else [] := by
      simp only [activeScopeReport, intersects_written]
    rw [List.map_cons, he]
    cases hKeep : scope.any (fun x => seen.contains x) <;>
      simp only [hKeep, Bool.false_eq_true, ite_false, ite_true, List.filter_cons, hne,
        List.isEmpty_nil, Bool.not_true, Bool.not_false, List.map_cons, ih]

/-- Test whether any recorded scope contains the requested original ordinal. -/
def usedWord (input : Word) : Bool :=
  usesCounted <| do
    let (entry, query) ← unpairWords input
    let (_, stream) ← scopeStore entry
    pure (query, QueryDispatch.strip (emit stream))

theorem usedWord_time : polyTime id decisionBit usedWord := by
  let swap := fun p : Word × Word => (p.2, p.1)
  let drop := RepinHeader.dropField scopeStore
  let counted := fun p : Word × Word => (p.1, QueryDispatch.strip (emit p.2))
  have hSwap : polyTime optionalPair optionalPair (Option.map swap) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.mapOptionalTime RetainedPair.swapTime)
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
  have hDrop : polyTime optionalPair optionalPair (fun p : Option (Word × Word) => p.bind drop) := by
    let aux := RetainedPair.runOptional (RepinHeader.dropFieldTime scopeStore_time)
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ aux
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
  have hCounted : polyTime separatePair separatePair counted :=
    RetainedPair.mapRightEncoded false id some (fun _ => rfl)
      (polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime)
  have hMap : polyTime optionalPair optionalPair (Option.map counted) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.mapOptionalTime hCounted)
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
  have h := polyTime_comp
    (polyTime_comp (polyTime_comp (polyTime_comp TopicsUA.CSP.unpairWords_polyTime hSwap) hDrop) hMap)
    usesCounted_time
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  have e : ((unpairWords input).map swap >>= drop).map counted =
      (do
        let (entry, query) ← unpairWords input
        let (_, stream) ← scopeStore entry
        pure (query, QueryDispatch.strip (emit stream))) := by
    cases hPair : unpairWords input with
    | none => rfl
    | some p =>
      rcases p with ⟨entry, query⟩
      simp only [swap, drop, RepinHeader.dropField, Option.map_some, Option.bind_eq_bind,
        Option.bind_some]
      cases scopeStore entry <;> rfl
  exact congrArg (decisionBit ∘ usesCounted) e.symm

theorem usedWord_exact (R : FrameRecord) (q : Nat) :
    usedWord (pairWords (FrameEncodingSpec.writeRecord R) (unary q)) = ComponentKernel.recordUses R q := by
  simp only [usedWord, TopicsUA.CSP.unpairWords_pair, Option.bind_eq_bind, Option.bind_some,
    scopeStore_exact, Option.pure_def, RecordStream.emit_exact]
  change usesCounted (some (unary q, writeCounted
    (R.tables.map (fun T => writeList unary T.scope)))) = _
  rw [show (R.tables.map (fun T => writeList unary T.scope)) =
    ((R.tables.map TableRecord.scope).map (writeList unary)) by simp [List.map_map, Function.comp_def],
    usesCounted_exact]
  simp [ComponentKernel.recordUses, List.any_map, Function.comp_def]

/-- The synchronous incidence step, in the original ordinal order. -/
def advancePositions (vertices : List Nat) (scopes : List (List Nat)) (seen : List Nat) :
    List Nat :=
  vertices.filter fun x =>
    seen.contains x || (scopes.filter (fun scope => scope.any (fun z => seen.contains z))).any
      (fun scope => scope.contains x)

private def keptOrdinal (test : Word × Word → Bool) (p : Word × Word) : Word :=
  if test p then p.2 else []

private theorem keptOrdinal_time {test : Word × Word → Bool}
    (ht : polyTime separatePair decisionBit test) :
    polyTime separatePair id (keptOrdinal test) := by
  have hPayload : polyTime separatePair id (fun p : Word × Word => true :: p.2) :=
    polyTime_comp RetainedPair.secondTime truePrefixTime
  have hFan := RetainedPair.fanout (eb := (id : Word → Word)) (ec := decisionBit) hPayload ht
  have h := polyTime_comp (polyTime_comp hFan RetainedPair.selectPayloadTime)
    QueryDispatch.stripTime
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases hb : test p <;>
    simp [keptOrdinal, hb, RetainedPair.selectPayload,
      TimeModelSpec.decisionBit, QueryDispatch.strip, RetainedPair.nextArgument]

/-- Filter a counted ordinal list, preserving the original encodings and order. -/
def filterOrdinals (test : Word × Word → Bool) (p : Word × Word) : Word :=
  match readCounted readUnary p.2 with
  | some (xs, []) => writeList unary (xs.filter (fun x => test (p.1, unary x)))
  | _ => writeList unary []

private theorem readFiltered (test : Word × Word → Bool) (store : Word) (n : Nat)
    (input : Word) :
    readList (MappedPrefix.readMapped UnaryField.split (keptOrdinal test) store) n input =
      (readList readUnary n input).map
        (fun (xs, tail) => (xs.map (fun x => keptOrdinal test (store, unary x)), tail)) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    simp only [readList]
    cases hp : readUnary input with
    | none => simp [hp, MappedPrefix.readMapped, UnaryField.split]
    | some p =>
      obtain ⟨x, tail⟩ := p
      simp only [MappedPrefix.readMapped, UnaryField.split, hp, Option.map_some,
        Option.bind_eq_bind, Option.bind_some]
      rw [ih]
      cases hl : readList readUnary n tail with
      | none => rfl
      | some z => obtain ⟨xs, rem⟩ := z; rfl

private theorem retainedRecords_eq (test : Word × Word → Bool) (store : Word) (xs : List Nat) :
    ((xs.map (fun x => keptOrdinal test (store, unary x))).filter (fun w => !w.isEmpty)) =
      (xs.filter (fun x => test (store, unary x))).map unary := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, show keptOrdinal test (store, unary x) =
      (if test (store, unary x) then unary x else []) from rfl]
    have hne : (unary x).isEmpty = false := by simp [unary]
    cases ht : test (store, unary x) <;>
      simp only [ht, Bool.false_eq_true, ite_false, ite_true, List.filter_cons,
        hne, List.isEmpty_nil, Bool.not_true, Bool.not_false, List.map_cons, ih]

theorem filterOrdinals_time {test : Word × Word → Bool}
    (ht : polyTime separatePair decisionBit test) :
    polyTime separatePair id (filterOrdinals test) := by
  let read := MappedPrefix.readMapped UnaryField.split (keptOrdinal test)
  have hTag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have hRead := MappedPrefix.time UnaryField.split (keptOrdinal test)
    UnaryField.splitTime (keptOrdinal_time ht)
  have hCollect := countedReports_time read (mapTail_bound _ _ unaryTail_bound) hRead
  have h := polyTime_comp (polyTime_comp hTag hCollect) ScopeProjection.flattenSelected_time
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨store, vertices⟩
  change filterOrdinals test (store, vertices) =
    ScopeProjection.flattenSelected (countedReports read (some (store, vertices)))
  unfold filterOrdinals countedReports TableScan.collect FrameEncodingSpec.readCounted
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases hp : readUnary vertices with
  | none =>
    simpa [hp, recordStream, writeList] using (ScopeProjection.flattenSelected_recordStream []).symm
  | some pair =>
    obtain ⟨n, input⟩ := pair
    simp only [Option.bind_some]
    rw [show readList (read store) n input =
      (readList readUnary n input).map
        (fun (xs, tail) => (xs.map (fun x => keptOrdinal test (store, unary x)), tail)) from
      readFiltered test store n input]
    cases hl : readList readUnary n input with
    | none => simpa [hl, recordStream, writeList] using (ScopeProjection.flattenSelected_recordStream []).symm
    | some p =>
      obtain ⟨xs, tail⟩ := p
      cases tail with
      | nil =>
        simp only [Option.map_some, Option.bind_some, Option.getD_some]
        rw [ScopeProjection.flattenSelected_recordStream, retainedRecords_eq]
        simp [writeList, List.flatMap_def]
      | cons a tail => simpa [recordStream, writeList] using (ScopeProjection.flattenSelected_recordStream []).symm

theorem filterOrdinals_written (test : Word × Word → Bool) (store : Word) (xs : List Nat) :
    filterOrdinals test (store, writeList unary xs) =
      writeList unary (xs.filter (fun x => test (store, unary x))) := by
  simp [filterOrdinals, (readValues_exact xs (writeList unary xs) []).mpr (by simp)]

private theorem writeList_filter_length (test : Nat → Bool) (xs : List Nat) :
    (writeList unary (xs.filter test)).length ≤ (writeList unary xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hs : (unary x).length = x + 1 := by simp [unary]
    simp only [writeList, List.length_append, unary, List.length_replicate,
      List.length_singleton] at ih
    cases ht : test x <;>
      simp only [List.filter_cons, ht, Bool.false_eq_true, ite_false, ite_true, writeList,
        List.flatMap_cons, List.length_append, List.length_cons, hs] <;>
      simp only [unary, List.length_append, List.length_replicate, List.length_singleton] <;>
      omega

private theorem filterOrdinals_bound (test : Word × Word → Bool) (store vertices : Word) :
    (filterOrdinals test (store, vertices)).length ≤ vertices.length + 1 := by
  unfold filterOrdinals
  cases hp : readCounted readUnary vertices with
  | none => simp [writeList, unary]
  | some pair =>
    obtain ⟨xs, tail⟩ := pair
    cases tail with
    | nil =>
      have he : vertices = writeList unary xs := by simpa using (readValues_exact _ _ _).mp hp
      change (writeList unary (xs.filter (fun x => test (store, unary x)))).length ≤ _
      rw [he]
      exact (writeList_filter_length _ _).trans (Nat.le_succ _)
    | cons b tail => simp [writeList, unary]

abbrev ReachState := Word × Word × Word

/-- The current list of reached positions shares a state with the immutable
ordinal range and occurrence scope list. -/
def tripleWord (p : ReachState) : Word :=
  separatePair (p.1, separatePair p.2)

private theorem tripleFirst : polyTime tripleWord id (fun p : ReachState => p.1) :=
  ScopeMask.pairFirst id separatePair

private theorem tripleRest : polyTime tripleWord separatePair (Prod.snd : ReachState → Word × Word) :=
  ScopeMask.pairSecond id separatePair

private theorem tripleMiddle : polyTime tripleWord id (fun p : ReachState => p.2.1) :=
  polyTime_comp tripleRest (ScopeMask.pairFirst id id)

private theorem tripleLast : polyTime tripleWord id (fun p : ReachState => p.2.2) :=
  polyTime_comp tripleRest RetainedPair.secondTime

private theorem fanoutTriple {α : Type} {e : α → Word} {f g h : α → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) (hh : polyTime e id h) :
    polyTime e tripleWord (fun p => (f p, g p, h p)) :=
  RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout hf (RetainedPair.fanout hg hh))

private theorem tagPair_time :
    polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
  RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime

private def inActive (p : ReachState) : Bool :=
  (memberReport (p.2.2, p.1)).headD false || usesCounted (some (p.2.2, p.2.1))

private def disjoinBits (input : Word) : Bool :=
  if input.length ≤ 2 then input.any id else false

private theorem disjoinBits_time : polyTime id decisionBit disjoinBits :=
  RetainedPair.reencode (id : Word → Word) (eb := id) (fun _ => rfl) (fun _ => rfl)
    (RankSummary.finiteBitPolyTime 2 disjoinBits false (fun w hw =>
      by simp [disjoinBits, Nat.not_le_of_lt hw]))

private theorem inActive_time : polyTime tripleWord decisionBit inActive := by
  have hPrefix : polyTime tripleWord separatePair (fun p : ReachState => (p.2.2, p.1)) :=
    RetainedPair.fanout (eb := id) (ec := id) tripleLast tripleFirst
  have hSeen := polyTime_comp (polyTime_comp hPrefix memberReport_time) ReportBits.headTime
  have hScopes : polyTime tripleWord separatePair (fun p : ReachState => (p.2.2, p.2.1)) :=
    RetainedPair.fanout (eb := id) (ec := id) tripleLast tripleMiddle
  have hActive := polyTime_comp (polyTime_comp hScopes tagPair_time) usesCounted_time
  have h := polyTime_comp (polyTime_comp (RetainedPair.fanout hSeen hActive)
    RetainedPair.concatTime) disjoinBits_time
  apply RetainedPair.reencode (id : ReachState → ReachState) (fun _ => rfl) ?_ h
  intro p
  simp [inActive, disjoinBits, TimeModelSpec.decisionBit]

private def testPosition (p : Word × Word) : Bool :=
  ((unpairWords p.1).map (fun (seen, active) => inActive (seen, active, p.2))).getD false

private theorem testPosition_time : polyTime separatePair decisionBit testPosition := by
  let rotate (p : ReachState) : ReachState := (p.2.1, p.2.2, p.1)
  have hRotate : polyTime tripleWord tripleWord rotate :=
    fanoutTriple tripleMiddle tripleLast tripleFirst
  have hTest := polyTime_comp hRotate inActive_time
  have hTagged : polyTime TableScan.encodeState id
      (fun p : TableScan.ScanState => (p.map (decisionBit ∘ (inActive ∘ rotate))).getD []) := by
    apply RetainedPair.reencode (id : TableScan.ScanState → TableScan.ScanState)
      ?_ (fun _ => rfl) (RetainedPair.runOptional hTest)
    intro p
    cases p <;> rfl
  have hRead := polyTime_comp RetainedPair.swapTime
    (RepinHeader.readTailTime TopicsUA.CSP.unpairWords_polyTime)
  have h := polyTime_comp (polyTime_comp hRead hTagged)
    (ControlSummary.replyOr_polyTime [false])
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases hp : unpairWords p.1 with
  | none => simp [testPosition, RepinHeader.readTail, hp, ControlSummary.replyOr,
      TimeModelSpec.decisionBit]
  | some q =>
    obtain ⟨seen, active⟩ := q
    cases ht : inActive (seen, active, p.2) <;>
      simp [testPosition, RepinHeader.readTail, hp, rotate, ht, ControlSummary.replyOr,
        TimeModelSpec.decisionBit]

private def nextReach (p : ReachState) : Word :=
  filterOrdinals testPosition
    (pairWords p.2.2 (activeScopes (p.2.2, p.2.1)), p.1)

private theorem nextReach_time : polyTime tripleWord id nextReach := by
  have hargs : polyTime tripleWord separatePair (fun p : ReachState => (p.2.2, p.2.1)) :=
    RetainedPair.fanout (eb := id) (ec := id) tripleLast tripleMiddle
  have hActive := polyTime_comp hargs activeScopes_time
  have hStore := polyTime_comp (RetainedPair.fanout tripleLast hActive)
    TopicsUA.CSP.pairWords_polyTime
  exact polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) hStore tripleFirst)
    (filterOrdinals_time testPosition_time)

private def advanceReach (p : ReachState) : ReachState :=
  (p.1, p.2.1, nextReach p)

private theorem advanceReach_time : polyTime tripleWord tripleWord advanceReach :=
  fanoutTriple tripleFirst tripleMiddle nextReach_time

private theorem advanceReach_written (vertices : List Nat) (scopes : List (List Nat)) (seen : List Nat) :
    advanceReach (writeList unary vertices, writeCounted (scopes.map (writeList unary)),
      writeList unary seen) =
    (writeList unary vertices, writeCounted (scopes.map (writeList unary)),
      writeList unary (advancePositions vertices scopes seen)) := by
  simp only [advanceReach, nextReach, activeScopes_written, filterOrdinals_written]
  congr 1
  congr 1
  congr 1
  apply List.filter_congr
  intro x _
  rw [show testPosition (pairWords (writeList unary seen)
    (writeCounted ((scopes.filter (fun scope => scope.any (fun x => seen.contains x))).map
      (writeList unary))), unary x) =
    inActive (writeList unary seen, writeCounted
      ((scopes.filter (fun scope => scope.any (fun x => seen.contains x))).map (writeList unary)),
      unary x) by simp [testPosition, TopicsUA.CSP.unpairWords_pair]]
  simp only [inActive, usesCounted_exact, memberReport_exact]
  by_cases hm : x ∈ seen <;> simp [hm]

private theorem iterateReach_written (n : Nat) (vertices : List Nat)
    (scopes : List (List Nat)) (seen : List Nat) :
    advanceReach^[n] (writeList unary vertices, writeCounted (scopes.map (writeList unary)),
      writeList unary seen) =
    (writeList unary vertices, writeCounted (scopes.map (writeList unary)),
      writeList unary (((advancePositions vertices scopes)^[n]) seen)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, advanceReach_written,
      Function.iterate_succ_apply']

private theorem tripleWord_length (p : ReachState) :
    (tripleWord p).length = 2 * p.1.length + 2 * p.2.1.length + p.2.2.length + 2 := by
  rcases p with ⟨a, b, c⟩
  simp [tripleWord, TopicsUA.CSP.separatePair_length]
  omega

private theorem iterateReach_bound (n : Nat) (p : ReachState) (i : Nat) (_hi : i ≤ n) :
    (tripleWord (advanceReach^[i] p)).length ≤
      (2 * X + 1 : Polynomial Nat).eval (CountedWordLoop.encodeWith tripleWord (n, p)).length := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one, CountedWordLoop.encodeWith, List.length_append]
  have hfixed (i : Nat) : (advanceReach^[i] p).1 = p.1 ∧ (advanceReach^[i] p).2.1 = p.2.1 := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih => simpa only [Function.iterate_succ_apply', advanceReach] using ih
  cases i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ i =>
    obtain ⟨h1, h2⟩ := hfixed i
    let prev := advanceReach^[i] p
    have hb : (nextReach prev).length ≤ prev.1.length + 1 := filterOrdinals_bound _ _ _
    simp only [Function.iterate_succ_apply', tripleWord_length, advanceReach, h1, h2]
    change (nextReach (advanceReach^[i] p)).length ≤ (advanceReach^[i] p).1.length + 1 at hb
    rw [h1] at hb
    omega

private def fuel (input : Word) : Nat :=
  ((readUnary input).map Prod.fst).getD 0

private theorem fuel_time : polyTime id unary fuel := by
  have h := polyTime_comp DomainHeader.unaryPrefixTime
    (ControlSummary.replyOr_polyTime (unary 0))
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases hp : readUnary input with
  | none => simp [fuel, DomainHeader.unaryPrefix, ControlSummary.replyOr, hp]
  | some p =>
    obtain ⟨n, tail⟩ := p
    have hn : unary n ≠ [] := by simp [unary]
    simp [fuel, DomainHeader.unaryPrefix, ControlSummary.replyOr, hp, hn]

private def startReach (p : ReachState) : Nat × ReachState :=
  (fuel p.1, OrdinalRange.ordinalWord p.1, p.2.1, unary 1 ++ p.2.2)

open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding in
private theorem startReach_time : polyTime tripleWord (CountedWordLoop.encodeWith tripleWord)
    startReach := by
  have hCount := polyTime_comp tripleFirst fuel_time
  have hRange := polyTime_comp tripleFirst OrdinalRange.ordinalWord_time
  have hSeed := polyTime_comp tripleLast (TableReplyParts.prependTime (unary 1))
  have hPair := RetainedPair.fanout hCount (fanoutTriple hRange tripleMiddle hSeed)
  apply RetainedPair.reencode (id : ReachState → ReachState) (fun _ => rfl) ?_
    (polyTime_comp hPair RetainedPair.concatTime)
  intro p
  rfl

/-- Run one synchronous round for each declared variable and return the
retained original ordinals. The initial list contains just the selected vertex. -/
def reachPrepared (p : ReachState) : Word :=
  ((advanceReach^[(startReach p).1]) (startReach p).2).2.2

theorem reachPrepared_time : polyTime tripleWord id reachPrepared := by
  have hLoop := CountedWordLoop.iterateEncodedTime advanceReach_time (2 * X + 1) iterateReach_bound
  have hIter : polyTime tripleWord tripleWord (fun p =>
      (advanceReach^[(startReach p).1]) (startReach p).2) :=
    polyTime_comp startReach_time hLoop
  exact polyTime_comp (g := fun p : ReachState => p.2.2) (f := fun p : ReachState =>
    (advanceReach^[(startReach p).1]) (startReach p).2) hIter tripleLast

theorem reachPrepared_written (n : Nat) (scopes : List (List Nat)) (q : Nat) :
    reachPrepared (unary n, writeCounted (scopes.map (writeList unary)), unary q) =
      writeList unary ((advancePositions (List.range n) scopes)^[n] [q]) := by
  have h : readUnary (unary n) = some (n, []) := by
    simpa using (readUnary_encode n [])
  simp only [reachPrepared, startReach, fuel, h, Option.map_some, Option.getD_some,
    OrdinalRange.ordinalWord_written]
  rw [show unary 1 ++ unary q = writeList unary [q] from by simp [writeList]]
  rw [iterateReach_written]

end TopicsUA.CSP.ClassPinPreparationWords.ScopeGraph

namespace TopicsUA.CSP.ClassPinPreparationWords

namespace ScopeGraph

open FrameEncodingSpec (FrameRecord TableRecord)

private theorem advancePositions_filter (R : FrameRecord) (seen : List Nat)
    (hseen : ∀ y ∈ seen, y ∈ List.range R.domains.length) :
    advancePositions (List.range R.domains.length) (R.tables.map TableRecord.scope) seen =
      (List.range R.domains.length).filter (fun x =>
        decide (x ∈ incidenceRound R seen.toFinset)) := by
  unfold advancePositions
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_map,
    List.contains_iff_mem, decide_eq_true_eq, incidenceRound, Finset.mem_filter,
    List.mem_toFinset, hx, true_and, List.mem_filter]
  constructor
  · rintro (hs | ⟨scope, ⟨⟨T, hT, rfl⟩, y, hyT, hys⟩, hxT⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨T, ⟨hT, y, hyT, hseen y hys, hys⟩, hxT⟩
  · rintro (hs | ⟨T, ⟨hT, y, hyT, _, hys⟩, hxT⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨T.scope, ⟨⟨T, hT, rfl⟩, y, hyT, hys⟩, hxT⟩

theorem advancePositions_iterate_eq (R : FrameRecord) (root : Nat)
    (hroot : root < R.domains.length) :
    (advancePositions (List.range R.domains.length) (R.tables.map TableRecord.scope))^[
        R.domains.length] [root] =
      ComponentKernel.recordComponentPositions R root := by
  let vs := List.range R.domains.length
  let step := advancePositions vs (R.tables.map TableRecord.scope)
  let run (i : Nat) := step^[i] [root]
  let reached (i : Nat) := (incidenceRound R)^[i] {root}
  have step_filter (i : Nat) (hfinite : ∀ y ∈ run i, y ∈ vs)
      (hset : (run i).toFinset = reached i) :
      run (i + 1) = vs.filter (fun x => decide (x ∈ reached (i + 1))) := by
    change step^[i + 1] [root] = vs.filter (fun x =>
      decide (x ∈ (incidenceRound R)^[i + 1] {root}))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (advancePositions_filter R (run i) hfinite).trans
      (by rw [hset])
  have invariant (i : Nat) : (∀ y ∈ run i, y ∈ vs) ∧ (run i).toFinset = reached i := by
    induction i with
    | zero =>
      constructor
      · simp [run, vs, hroot]
      · rfl
    | succ i ih =>
      rw [step_filter i ih.1 ih.2]
      constructor
      · intro x hx
        exact (List.mem_filter.mp hx).1
      · ext x
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨And.right, fun hx => ⟨by
          change x ∈ (incidenceRound R)^[i + 1] {root} at hx
          rw [Function.iterate_succ_apply'] at hx
          exact List.mem_toFinset.mp (Finset.mem_filter.mp hx).1, hx⟩⟩
  change run R.domains.length = _
  rw [componentPositions_incidence]
  change run R.domains.length = vs.filter (fun x => decide (x ∈ reached R.domains.length))
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R.domains.length ≠ 0)
  have h := step_filter i (invariant i).1 (invariant i).2
  rw [hi]
  exact h

end ScopeGraph

end TopicsUA.CSP.ClassPinPreparationWords

namespace TopicsUA.CSP.ClassPinPreparationWords.ScopeGraph

open FrameEncoding
open FrameEncodingSpec (FrameRecord TableRecord writeList)
open FrameWordScans (polyTime_comp)
open FrameWordScansSpec (writeCounted emit)
open TimeModelSpec (Word unary polyTime pairWords unpairWords optionalPair separatePair)

private def finishReach (p : ReachState) : Word :=
  reachPrepared (p.2.1, QueryDispatch.strip (emit p.2.2), p.1)

private theorem finishReach_time : polyTime tripleWord id finishReach := by
  have hroot : polyTime tripleWord id (Prod.fst : ReachState → Word) :=
    ScopeMask.pairFirst id separatePair
  have hlast : polyTime tripleWord separatePair (Prod.snd : ReachState → Word × Word) :=
    ScopeMask.pairSecond id separatePair
  have hcount := polyTime_comp hlast (ScopeMask.pairFirst id id)
  have hstream := polyTime_comp hlast RetainedPair.secondTime
  have hscopes := polyTime_comp hstream
    (polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime)
  have harg : polyTime tripleWord tripleWord
      (fun p : ReachState => (p.2.1, QueryDispatch.strip (emit p.2.2), p.1)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (eb := id) (ec := separatePair) hcount
        (RetainedPair.fanout (eb := id) (ec := id) hscopes hroot))
  exact polyTime_comp harg reachPrepared_time

private def reachArgument (input : Word) : TableScan.ScanState :=
  (unpairWords input).bind fun (entry, root) => RepinHeader.readTail scopeStore (root, entry)

private theorem reachArgument_time : polyTime id TableScan.encodeState reachArgument := by
  have hsource := polyTime_comp RetainedPair.swapTime (RepinHeader.readTailTime scopeStore_time)
  have hoptional : polyTime optionalPair TableScan.encodeState
      (fun p : Option (Word × Word) => p.bind (fun (entry, root) =>
        RepinHeader.readTail scopeStore (root, entry))) := by
    refine RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) ?_ (RetainedPair.runOptional hsource)
    intro p
    cases p <;> rfl
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime hoptional

/-- Reachability on a paired frame word and original unary variable ordinal. -/
def reachWord (input : Word) : Word :=
  ((reachArgument input).map finishReach).getD []

theorem reachWord_time : polyTime id id reachWord := by
  have hfinish : polyTime TableScan.encodeState id
      (fun p : TableScan.ScanState => (p.map finishReach).getD []) := by
    refine RetainedPair.reencode (id : TableScan.ScanState → TableScan.ScanState)
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional finishReach_time)
  exact polyTime_comp reachArgument_time hfinish

theorem reachWord_written (R : FrameRecord) (root : Nat) (hr : root < R.domains.length) :
    reachWord (pairWords (FrameEncodingSpec.writeRecord R) (unary root)) =
      writeList unary (ComponentKernel.recordComponentPositions R root) := by
  have hformat : R.tables.map (fun T => writeList unary T.scope) =
      (R.tables.map TableRecord.scope).map (writeList unary) := by
    simp [List.map_map, Function.comp_def]
  simp only [reachWord, reachArgument, TopicsUA.CSP.unpairWords_pair, Option.bind_some,
    RepinHeader.readTail, scopeStore_exact, Option.map_some, Option.getD_some, finishReach,
    hformat, RecordStream.emit_exact]
  change reachPrepared (unary R.domains.length,
    writeCounted ((R.tables.map TableRecord.scope).map (writeList unary)), unary root) = _
  rw [reachPrepared_written, advancePositions_iterate_eq R root hr]

end TopicsUA.CSP.ClassPinPreparationWords.ScopeGraph

namespace TopicsUA.CSP.ClassPinPreparationWords.RootScan

open FrameEncoding
open FrameEncodingSpec (FrameRecord writeList)
open FrameWordScans (polyTime_comp)
open TimeModelSpec (Word polyTime pairWords separatePair decisionBit unary)

private def firstPosition (arg : Word) : Bool :=
  OrdinalSearch.find arg == some 0

private theorem firstPosition_time : polyTime id decisionBit firstPosition := by
  let test (word : Word) : Word := [word == [true, false]]
  have htest := ControlSummary.boundedLookup 2 test [false] (fun w h => by
    have hn : w ≠ [true, false] := by
      intro he
      simp [he] at h
    simp [test, hn]) (fun w => Or.inl (by simp [test]))
  have hin : polyTime OrdinalSearch.result decisionBit
      (fun p : Option Nat => p == some 0) := by
    refine RetainedPair.reencode OrdinalSearch.result (fun _ => rfl) ?_ htest
    intro p
    cases p with
    | none => rfl
    | some n =>
      cases n <;> simp [test, OrdinalSearch.result, FrameEncodingSpec.frameReply,
        TimeModelSpec.decisionBit, unary, List.replicate_succ]
  exact polyTime_comp OrdinalSearch.rawTime hin

private def rootTest (reach : Word → Word) (used : Word → Bool) (p : Word × Word) : Bool :=
  let input := pairWords p.1 p.2
  used input && firstPosition (p.2 ++ reach input)

private theorem rootTest_time {reach : Word → Word} {used : Word → Bool}
    (hr : polyTime id id reach) (hu : polyTime id decisionBit used) :
    polyTime separatePair decisionBit (rootTest reach used) := by
  have hp := TopicsUA.CSP.pairWords_polyTime
  have hcombined := polyTime_comp
    (RetainedPair.fanout RetainedPair.secondTime (polyTime_comp hp hr)) RetainedPair.concatTime
  have hfirst := polyTime_comp hcombined firstPosition_time
  let both (w : Word) : Word := [w == [true, true]]
  have hboth := ControlSummary.boundedLookup 2 both [false] (fun w h => by
    have hn : w ≠ [true, true] := by
      intro he
      simp [he] at h
    simp [both, hn]) (fun w => Or.inl (by simp [both]))
  have hbits := RetainedPair.fanout (polyTime_comp hp hu) hfirst
  have h := polyTime_comp (polyTime_comp hbits RetainedPair.concatTime) hboth
  refine RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro ⟨entry, query⟩
  change decisionBit (used (pairWords entry query) &&
    firstPosition (query ++ reach (pairWords entry query))) =
      both (decisionBit (used (pairWords entry query)) ++
        decisionBit (firstPosition (query ++ reach (pairWords entry query))))
  cases used (pairWords entry query) <;>
    cases firstPosition (query ++ reach (pairWords entry query)) <;> rfl

private theorem searchFirst_written (xs : List Nat) (x : Nat) :
    firstPosition (unary x ++ writeList unary xs) = (xs.head? == some x) := by
  rw [firstPosition, OrdinalSearch.find_written]
  cases xs with
  | nil => rfl
  | cons y ys =>
    by_cases h : y = x
    · subst y
      simp [List.idxOf?_cons]
    · cases hy : ys.idxOf? x <;> simp [List.idxOf?_cons, h, hy]

/-- Enumerate the used variables that are first in their reached scope component. -/
def rootsWord (reach : Word → Word) (used : Word → Bool) (input : Word) : Word :=
  ScopeGraph.filterOrdinals (rootTest reach used) (input, OrdinalRange.ordinalWord input)

theorem rootsWord_time {reach : Word → Word} {used : Word → Bool}
    (hr : polyTime id id reach) (hu : polyTime id decisionBit used) :
    polyTime id id (rootsWord reach used) := by
  have hid : polyTime (id : Word → Word) id id :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  exact polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) hid OrdinalRange.ordinalWord_time)
    (ScopeGraph.filterOrdinals_time (rootTest_time hr hu))

theorem rootsWord_written {reach : Word → Word} {used : Word → Bool} (R : FrameRecord)
    (hr : ∀ x, x < R.domains.length → reach (pairWords (FrameEncodingSpec.writeRecord R) (unary x)) =
      writeList unary (ComponentKernel.recordComponentPositions R x))
    (hu : ∀ x, used (pairWords (FrameEncodingSpec.writeRecord R) (unary x)) = ComponentKernel.recordUses R x) :
    rootsWord reach used (FrameEncodingSpec.writeRecord R) = writeList unary (ComponentKernel.recordComponentRoots R) := by
  have hvertices : OrdinalRange.ordinalWord (FrameEncodingSpec.writeRecord R) =
      writeList unary (List.range R.domains.length) := by
    simpa only [FrameEncodingSpec.writeRecord, writeList, List.append_assoc] using
      OrdinalRange.ordinalWord_prefix R.domains.length
        (R.domains.flatMap (writeList unary) ++ writeList FrameEncodingSpec.writeTable R.tables)
  rw [rootsWord, hvertices, ScopeGraph.filterOrdinals_written]
  unfold ComponentKernel.recordComponentRoots
  congr 1
  apply List.filter_congr
  intro x hx
  unfold rootTest
  dsimp only
  rw [hu x, hr x (List.mem_range.mp hx), searchFirst_written]

end TopicsUA.CSP.ClassPinPreparationWords.RootScan

namespace TopicsUA.CSP.ClassPinScopeReachWords

open ClassPinPreparationWords
open FiniteDecisionSpec (Frame componentRoots)
open FrameEncodingSpec (frameWord recordOf writeList)
open TimeModelSpec (Word unary pairWords polyTime)

universe u

/-- The root-enumeration word routine, ready for calls from the CSP driver. -/
def componentRootsWord : Word → Word :=
  RootScan.rootsWord ScopeGraph.reachWord ScopeGraph.usedWord

theorem componentRootsWord_time : polyTime id id componentRootsWord :=
  RootScan.rootsWord_time ScopeGraph.reachWord_time ScopeGraph.usedWord_time

theorem componentRootsWord_exact {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) :
    componentRootsWord (frameWord number S) =
      writeList unary ((componentRoots S).map S.vars.idxOf) := by
  change RootScan.rootsWord ScopeGraph.reachWord ScopeGraph.usedWord
    (FrameEncodingSpec.writeRecord (recordOf number S)) = _
  rw [RootScan.rootsWord_written, ComponentKernel.recordComponentRoots_eq]
  · exact ScopeGraph.reachWord_written _
  · exact ScopeGraph.usedWord_exact _

theorem reachWord_exact {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) :
    ScopeGraph.reachWord (pairWords (frameWord number S) (unary (S.vars.idxOf x))) =
      writeList unary (((Affine.LearningSpec.reachedScope S.tables x).sort (· ≤ ·)).map S.vars.idxOf) := by
  have hx : x ∈ S.vars := Finset.mem_sort _ |>.mpr (Finset.mem_univ x)
  have hi : S.vars.idxOf x < (recordOf number S).domains.length := by
    simpa only [FrameEncodingSpec.recordOf, List.length_map] using List.idxOf_lt_length_of_mem hx
  unfold frameWord
  rw [ScopeGraph.reachWord_written _ _ hi, ComponentKernel.recordComponentPositions_eq]

theorem componentRootsWords : ClassPinScopeReachWordsSpec.ComponentRootsWords.{u} :=
  ⟨componentRootsWord, componentRootsWord_time, componentRootsWord_exact⟩

theorem reachedScopeWords : ClassPinScopeReachWordsSpec.ReachedScopeWords.{u} :=
  ⟨ScopeGraph.reachWord, ScopeGraph.reachWord_time, reachWord_exact⟩

end TopicsUA.CSP.ClassPinScopeReachWords
