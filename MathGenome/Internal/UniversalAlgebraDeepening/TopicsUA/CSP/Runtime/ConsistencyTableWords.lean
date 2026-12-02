import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyTableWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec (Word unary readUnary readList polyTime)
open FrameEncodingSpec (writeList writeRecord recordOf frameWord)
open FiniteDecisionSpec
open Turing TM2.Stmt
open OracleDriver (ExactRun WordRoutine)

universe u

namespace NonlinearScan

private abbrev Buffer (limit : Nat) := {xs : Word // xs.length ≤ limit}

private def bufferCode {limit : Nat} (w : Buffer limit) :
    Σ n : Fin (limit + 1), Fin n.val → Bool :=
  ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, w.val.get⟩

private theorem bufferCode_injective (limit : Nat) :
    Function.Injective (bufferCode (limit := limit)) := by
  intro a b hab
  apply Subtype.ext
  have eq := congrArg (fun z : Σ n : Fin (limit + 1), Fin n.val → Bool => List.ofFn z.2) hab
  simpa only [bufferCode, List.ofFn_get] using eq

private noncomputable instance (limit : Nat) : Fintype (Buffer limit) :=
  Fintype.ofInjective bufferCode (bufferCode_injective limit)

private def blank (limit : Nat) : Buffer limit := ⟨[], Nat.zero_le _⟩

private def appendBit {limit : Nat} (prior : Buffer limit) (bit : Bool) :
    Option (Buffer limit) :=
  if h : (prior.val ++ [bit]).length ≤ limit then some ⟨prior.val ++ [bit], h⟩ else none

/-- A completed domain field carries either a selected mask or a no-match result. -/
private abbrev Lookup (limit : Nat) := Buffer limit → Option (Option (Buffer limit))

private inductive Status (limit : Nat) where
  | prefix
  | scan (buffer : Buffer limit)
  | selected (mask : Buffer limit)
  | rejected

private def statusCode {limit : Nat} : Status limit → Bool ⊕ (Bool × Buffer limit)
  | .prefix => .inl false
  | .rejected => .inl true
  | .scan word => .inr (false, word)
  | .selected mask => .inr (true, mask)

private noncomputable instance (limit : Nat) : Fintype (Status limit) :=
  Fintype.ofInjective statusCode (by intro x y h; cases x <;> cases y <;> simp_all [statusCode])

private def Status.success {limit : Nat} : Status limit → Bool
  | .selected _ => true
  | _ => false

private def Status.word {limit : Nat} : Status limit → Word
  | .selected mask => mask.val
  | _ => []

private theorem Status.word_length {limit : Nat} (s : Status limit) :
    s.word.length ≤ limit := by
  cases s with
  | selected mask => exact mask.property
  | _ => simp [Status.word]

private inductive Change
  | same
  | add
  | drop

private structure Action (limit : Nat) where
  status : Status limit
  count : Change := .same
  advance : Bool := false

private def action {limit : Nat} (lookup : Lookup limit)
    (s : Status limit) (bit hasRemaining : Bool) : Action limit :=
  match s with
  | .prefix => if bit then ⟨.prefix, .add, false⟩ else ⟨.scan (blank limit), .same, false⟩
  | .scan buffer =>
    if hasRemaining then
      match appendBit buffer bit with
      | none => ⟨.rejected, .same, false⟩
      | some domain =>
        match lookup domain with
        | none => ⟨.scan domain, .same, false⟩
        | some none => ⟨.scan (blank limit), .drop, true⟩
        | some (some mask) => ⟨.selected mask, .same, false⟩
    else ⟨.rejected, .same, false⟩
  | .selected mask => ⟨.selected mask, .same, false⟩
  | .rejected => ⟨.rejected, .same, false⟩

private structure State (limit : Nat) where
  status : Status limit
  remaining : Nat
  ordinal : Nat

private def State.initial (limit : Nat) : State limit := ⟨.prefix, 0, 0⟩

private def State.reply {limit : Nat} (s : State limit) : Word :=
  if s.status.success then true :: unary s.ordinal ++ s.status.word else []

private def consume {limit : Nat} (lookup : Lookup limit) (s : State limit) (bit : Bool) :
    State limit :=
  let a := action lookup s.status bit (s.remaining != 0)
  ⟨a.status, (match a.count with
    | .same => s.remaining
    | .add => s.remaining + 1
    | .drop => s.remaining - 1),
    if a.advance then s.ordinal + 1 else s.ordinal⟩

private def evaluate {limit : Nat} (lookup : Lookup limit) (input : Word) : Word :=
  (input.foldl (consume lookup) (State.initial limit)).reply

private theorem fold_counts {limit : Nat} (lookup : Lookup limit) (s : State limit) (input : Word) :
    (input.foldl (consume lookup) s).remaining ≤ s.remaining + input.length ∧
    (input.foldl (consume lookup) s).ordinal ≤ s.ordinal + input.length := by
  induction input generalizing s with
  | nil => simp
  | cons bit bits ih =>
    have rem : (consume lookup s bit).remaining ≤ s.remaining + 1 := by
      unfold consume
      dsimp
      cases (action lookup s.status bit (s.remaining != 0)).count <;> dsimp <;> omega
    have ord : (consume lookup s bit).ordinal ≤ s.ordinal + 1 := by
      unfold consume
      dsimp
      split <;> omega
    have h := ih (consume lookup s bit)
    simp only [List.foldl_cons, List.length_cons]
    omega

private inductive Key
  | input
  | output
  | remaining
  | ordinal
  deriving DecidableEq

private inductive Phase
  | scan
  | writeOrdinal
  | clearRemaining

private noncomputable instance : Fintype Key :=
  Fintype.ofInjective (fun k : Key =>
    ((match k with | .input => 0 | .output => 1 | .remaining => 2 | .ordinal => 3) : Fin 4))
    (by intro a b h; cases a <;> cases b <;> simp_all)

private noncomputable instance : Fintype Phase :=
  Fintype.ofInjective (fun l : Phase =>
    ((match l with | .scan => 0 | .writeOrdinal => 1 | .clearRemaining => 2) : Fin 3))
    (by intro a b h; cases a <;> cases b <;> simp_all)

private abbrev Register (limit : Nat) := Status limit × Option Bool × Option Bool
private abbrev Stmt (limit : Nat) := TM2.Stmt (fun _ : Key => Bool) Phase (Register limit)
private abbrev Cfg (limit : Nat) := TM2.Cfg (fun _ : Key => Bool) Phase (Register limit)

private def words (input output : Word) (remaining ordinal : Nat) : Key → Word
  | .input => input
  | .output => output
  | .remaining => List.replicate remaining true
  | .ordinal => List.replicate ordinal true

private def config {limit : Nat} (label : Option Phase) (status : Status limit)
    (input output : Word) (remaining ordinal : Nat) : Cfg limit :=
  ⟨label, (status, none, none), words input output remaining ordinal⟩

private def scanCfg {limit : Nat} (s : State limit) (input : Word) : Cfg limit :=
  config (some .scan) s.status input [] s.remaining s.ordinal

private def setRemaining {limit : Nat} (f : Register limit → Change) (rest : Stmt limit) : Stmt limit :=
  branch (fun r => match f r with | .add => true | _ => false)
    (push .remaining (fun _ => true) rest)
    (branch (fun r => match f r with | .drop => true | _ => false)
      (pop .remaining (fun r _ => r) rest) rest)

private def writeBounded {limit : Nat} (f : Register limit → Word) :
    Nat → Stmt limit → Stmt limit
  | 0, rest => rest
  | n + 1, rest =>
    let next := writeBounded f n rest
    branch (fun s => ((f s)[n]?).isSome)
      (push .output (fun s => ((f s)[n]?).getD false) next) next

private def program {limit : Nat} (lookup : Lookup limit) : Phase → Stmt limit
  | .scan =>
    pop .input (fun r b => (r.1, b, none))
      (branch (fun r => r.2.1.isSome)
        (peek .remaining (fun r b => (r.1, r.2.1, b))
          (let f := fun r : Register limit => action lookup r.1 (r.2.1.getD false) r.2.2.isSome
           let step := load (fun r => ((f r).status, none, none)) (goto fun _ => .scan)
           setRemaining (fun r => (f r).count)
             (branch (fun r => (f r).advance) (push .ordinal (fun _ => true) step) step)))
        (branch (fun r => r.1.success)
          (writeBounded (fun r => r.1.word) limit
            (push .output (fun _ => false) (goto fun _ => .writeOrdinal)))
          (goto fun _ => .writeOrdinal)))
  | .writeOrdinal =>
    pop .ordinal (fun r b => (r.1, b, none))
      (branch (fun r => r.2.1.isSome)
        (branch (fun r => r.1.success)
          (push .output (fun _ => true)
            (load (fun r => (r.1, none, none)) (goto fun _ => .writeOrdinal)))
          (load (fun r => (r.1, none, none)) (goto fun _ => .writeOrdinal)))
        (branch (fun r => r.1.success)
          (push .output (fun _ => true) (goto fun _ => .clearRemaining))
          (goto fun _ => .clearRemaining)))
  | .clearRemaining =>
    pop .remaining (fun r b => (r.1, b, none))
      (branch (fun r => r.2.1.isSome)
        (load (fun r => (r.1, none, none)) (goto fun _ => .clearRemaining))
        (load (fun _ => (.prefix, none, none)) halt))

private theorem words_input (input output : Word) (remaining ordinal : Nat) (next : Word) :
    Function.update (words input output remaining ordinal) Key.input next =
      words next output remaining ordinal := by
  funext k
  cases k <;> rfl

private theorem words_output (input output : Word) (remaining ordinal : Nat) (next : Word) :
    Function.update (words input output remaining ordinal) Key.output next =
      words input next remaining ordinal := by
  funext k
  cases k <;> rfl

private theorem words_remaining (input output : Word) (remaining ordinal next : Nat) :
    Function.update (words input output remaining ordinal) Key.remaining (List.replicate next true) =
      words input output next ordinal := by
  funext k
  cases k <;> rfl

private theorem words_ordinal (input output : Word) (remaining ordinal next : Nat) :
    Function.update (words input output remaining ordinal) Key.ordinal (List.replicate next true) =
      words input output remaining next := by
  funext k
  cases k <;> rfl

private theorem setRemaining_step {limit : Nat} (f : Register limit → Change) (rest : Stmt limit)
    (r : Register limit) (input output : Word) (remaining ordinal : Nat) :
    TM2.stepAux (setRemaining f rest) r (words input output remaining ordinal) =
      TM2.stepAux rest r (words input output
        (match f r with | .same => remaining | .add => remaining + 1 | .drop => remaining - 1) ordinal) := by
  cases h : f r with
  | same => simp [setRemaining, TM2.stepAux, h]
  | add =>
    simp only [setRemaining, TM2.stepAux, h, Bool.cond_true]
    change TM2.stepAux rest r (Function.update _ Key.remaining (List.replicate (remaining + 1) true)) = _
    rw [words_remaining]
  | drop =>
    simp only [setRemaining, TM2.stepAux, h, Bool.cond_false, Bool.cond_true]
    cases remaining with
    | zero => exact congrArg (TM2.stepAux rest r) (words_remaining input output 0 ordinal 0)
    | succ n => exact congrArg (TM2.stepAux rest r) (words_remaining input output (n + 1) ordinal n)

private theorem writeBounded_step {limit : Nat} (f : Register limit → Word) (n : Nat)
    (rest : Stmt limit) (r : Register limit) (input output : Word) (remaining ordinal : Nat) :
    TM2.stepAux (writeBounded f n rest) r (words input output remaining ordinal) =
      TM2.stepAux rest r (words input ((f r).take n ++ output) remaining ordinal) := by
  induction n generalizing output with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < (f r).length
    · simp only [writeBounded, TM2.stepAux, List.getElem?_eq_getElem h, Option.isSome_some,
        Bool.cond_true, Option.getD_some, words, words_output, ih, List.take_succ_eq_append_getElem h,
        List.append_assoc, List.singleton_append]
    · have eq : (f r).take n = f r := List.take_of_length_le (Nat.le_of_not_gt h)
      have eq' : (f r).take (n + 1) = f r := List.take_of_length_le (by omega)
      simp only [writeBounded, TM2.stepAux, List.getElem?_eq_none (Nat.le_of_not_gt h),
        Option.isSome_none, Bool.cond_false, ih, eq, eq']

private theorem replicate_head_isSome (n : Nat) :
    (List.replicate n true).head?.isSome = (n != 0) := by
  cases n <;> rfl

private theorem scan_step {limit : Nat} (lookup : Lookup limit) (s : State limit)
    (bit : Bool) (input : Word) :
    TM2.step (program lookup) (scanCfg s (bit :: input)) =
      some (scanCfg (consume lookup s bit) input) := by
  change some (TM2.stepAux (program lookup .scan) (s.status, none, none)
    (words (bit :: input) [] s.remaining s.ordinal)) = _
  simp only [program, TM2.stepAux]
  change some (TM2.stepAux
    (setRemaining
      (fun r => (action lookup r.1 (r.2.1.getD false) r.2.2.isSome).count) _)
    (s.status, some bit, (List.replicate s.remaining true).head?)
    (Function.update (words (bit :: input) [] s.remaining s.ordinal) Key.input input)) = _
  rw [words_input, setRemaining_step]
  simp only [TM2.stepAux, Option.getD_some, replicate_head_isSome, consume, scanCfg]
  generalize (action lookup s.status bit (s.remaining != 0)) = a
  cases h : a.advance with
  | false => simp [config]
  | true =>
    simp only [Bool.cond_true, config, ite_true]
    congr 2
    exact words_ordinal input [] (match a.count with
      | .same => s.remaining | .add => s.remaining + 1 | .drop => s.remaining - 1)
      s.ordinal (s.ordinal + 1)

private theorem scan_empty_step {limit : Nat} (lookup : Lookup limit) (s : State limit) :
    TM2.step (program lookup) (scanCfg s []) =
      some (config (some .writeOrdinal) s.status []
        (if s.status.success then false :: s.status.word else []) s.remaining s.ordinal) := by
  change some (TM2.stepAux (program lookup .scan) (s.status, none, none)
    (words [] [] s.remaining s.ordinal)) = _
  simp only [program, TM2.stepAux, words, List.head?_nil, List.tail_nil, Option.isSome_none,
    Bool.cond_false, words_input]
  cases h : s.status.success with
  | false => simp [config]
  | true =>
    simp only [Bool.cond_true, config]
    rw [writeBounded_step, List.take_of_length_le (Status.word_length s.status), List.append_nil]
    simp only [TM2.stepAux]
    change some (TM2.Cfg.mk _ _ (Function.update (words _ _ _ _) Key.output
      (false :: s.status.word))) = _
    rw [words_output]
    rfl

private theorem run_one {C : Type} {step : C → Option C} {a b : C} (h : step a = some b) :
    ExactRun step a b 1 := h

private theorem run_append {C : Type} {step : C → Option C} {a b c : C} {n m : Nat}
    (first : ExactRun step a b n) (rest : ExactRun step b c m) :
    ExactRun step a c (n + m) := by
  unfold ExactRun at *
  rw [Nat.add_comm, Function.iterate_add_apply, first, rest]

private theorem read_run {limit : Nat} (lookup : Lookup limit) (s : State limit) (input : Word) :
    ExactRun (TM2.step (program lookup)) (scanCfg s input)
      (scanCfg (input.foldl (consume lookup) s) []) input.length := by
  induction input generalizing s with
  | nil => rfl
  | cons bit input ih =>
    simpa only [List.length_cons, List.foldl_cons, Nat.add_comm] using
      run_append (run_one (scan_step lookup s bit input)) (ih (consume lookup s bit))

private theorem ordinal_step {limit : Nat} (lookup : Lookup limit) (s : Status limit)
    (output : Word) (remaining ordinal : Nat) :
    TM2.step (program lookup) (config (some .writeOrdinal) s [] output remaining (ordinal + 1)) =
      some (config (some .writeOrdinal) s []
        (if s.success then true :: output else output) remaining ordinal) := by
  change some (TM2.stepAux (program lookup .writeOrdinal) (s, none, none)
    (words [] output remaining (ordinal + 1))) = _
  simp only [program, TM2.stepAux, words, List.replicate_succ, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, words_ordinal]
  cases h : s.success <;> simp [config, words_output]

private theorem ordinal_empty {limit : Nat} (lookup : Lookup limit) (s : Status limit)
    (output : Word) (remaining : Nat) :
    TM2.step (program lookup) (config (some .writeOrdinal) s [] output remaining 0) =
      some (config (some .clearRemaining) s [] (if s.success then true :: output else output) remaining 0) := by
  change some (TM2.stepAux (program lookup .writeOrdinal) (s, none, none)
    (words [] output remaining 0)) = _
  simp only [program, TM2.stepAux, words, List.replicate_zero, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false]
  have hzero := words_ordinal ([] : Word) output remaining 0 0
  simp only [List.replicate_zero] at hzero
  rw [hzero]
  cases h : s.success <;> simp [config, words, words_output]

private theorem ordinal_run {limit : Nat} (lookup : Lookup limit) (s : Status limit)
    (output : Word) (remaining ordinal : Nat) :
    ExactRun (TM2.step (program lookup)) (config (some .writeOrdinal) s [] output remaining ordinal)
      (config (some .clearRemaining) s []
        (if s.success then true :: (List.replicate ordinal true ++ output) else output) remaining 0)
      (ordinal + 1) := by
  induction ordinal generalizing output with
  | zero => simpa using run_one (ordinal_empty lookup s output remaining)
  | succ n ih =>
    have h := run_append (run_one (ordinal_step lookup s output remaining n))
      (ih (if s.success then true :: output else output))
    cases hs : s.success <;>
      (simp only [hs, ite_true, ite_false, Bool.false_eq_true] at h ⊢
       first | simpa [Nat.add_comm, Nat.add_left_comm] using h
             | rw [List.replicate_succ', List.append_assoc, List.singleton_append]
               simpa [Nat.add_comm, Nat.add_left_comm] using h)

private theorem clear_step {limit : Nat} (lookup : Lookup limit) (s : Status limit)
    (output : Word) (remaining : Nat) :
    TM2.step (program lookup) (config (some .clearRemaining) s [] output (remaining + 1) 0) =
      some (config (some .clearRemaining) s [] output remaining 0) := by
  change some (TM2.stepAux (program lookup .clearRemaining) (s, none, none)
    (words [] output (remaining + 1) 0)) = _
  simp [program, TM2.stepAux, config, words, List.replicate_succ, words_remaining]

private theorem clear_empty {limit : Nat} (lookup : Lookup limit) (s : Status limit) (output : Word) :
    TM2.step (program lookup) (config (some .clearRemaining) s [] output 0 0) =
      some (config none .prefix [] output 0 0) := by
  change some (TM2.stepAux (program lookup .clearRemaining) (s, none, none)
    (words [] output 0 0)) = _
  simp [program, TM2.stepAux, config, words]

private theorem clear_run {limit : Nat} (lookup : Lookup limit) (s : Status limit)
    (output : Word) (remaining : Nat) :
    ExactRun (TM2.step (program lookup)) (config (some .clearRemaining) s [] output remaining 0)
      (config none .prefix [] output 0 0) (remaining + 1) := by
  induction remaining with
  | zero => exact run_one (clear_empty lookup s output)
  | succ n ih =>
    simpa [Nat.add_comm, Nat.add_left_comm] using run_append (run_one (clear_step lookup s output n)) ih

private noncomputable def machine {limit : Nat} (lookup : Lookup limit) : FinTM2 where
  K := Key
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .scan
  σ := Register limit
  initialState := (.prefix, none, none)
  m := program lookup

private theorem init_eq {limit : Nat} (lookup : Lookup limit) (input : Word) :
    Turing.initList (machine lookup) input = scanCfg (State.initial limit) input := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq {limit : Nat} (lookup : Lookup limit) (output : Word) :
    Turing.haltList (machine lookup) output = config none .prefix [] output 0 0 := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private noncomputable def routine {limit : Nat} (lookup : Lookup limit) :
    WordRoutine id id (evaluate lookup) where
  code := {
    tm := machine lookup
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 4
    outputsFun := fun input => {
      steps := let s := input.foldl (consume lookup) (State.initial limit)
        input.length + 1 + (s.ordinal + 1) + (s.remaining + 1)
      evals_in_steps := by
        let s := input.foldl (consume lookup) (State.initial limit)
        let payload := if s.status.success then false :: s.status.word else []
        let output := if s.status.success then true :: (List.replicate s.ordinal true ++ payload) else payload
        have exec := run_append (run_append (run_append (read_run lookup (State.initial limit) input)
          (run_one (scan_empty_step lookup s))) (ordinal_run lookup s.status payload s.remaining s.ordinal))
          (clear_run lookup s.status output s.remaining)
        have eq : output = evaluate lookup input := by
          change output = s.reply
          unfold output payload State.reply unary
          cases s.status.success <;> simp
        change ExactRun (TM2.step (program lookup)) (Turing.initList (machine lookup) (input.map id))
          (Turing.haltList (machine lookup) ((evaluate lookup input).map id)) _
        simp only [List.map_id_fun, id, init_eq, halt_eq, ← eq]
        exact exec
      steps_le_m := by
        norm_num [Polynomial.eval_add, Polynomial.eval_mul]
        have h := fold_counts lookup (State.initial limit) input
        simp only [State.initial, Nat.zero_add] at h ⊢
        omega
    }
  }
  finiteAlphabet _ := by
    change Fintype Bool
    infer_instance

private theorem consume_replicate {limit : Nat} (lookup : Lookup limit) (n remaining : Nat) :
    (List.replicate n true).foldl (consume lookup) (⟨.prefix, remaining, 0⟩ : State limit) =
      ⟨.prefix, remaining + n, 0⟩ := by
  induction n generalizing remaining with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    change (List.replicate n true).foldl (consume lookup) (⟨.prefix, remaining + 1, 0⟩ : State limit) = _
    rw [ih]
    congr 1
    omega

private theorem consume_list_header {limit : Nat} (lookup : Lookup limit) (n : Nat) :
    (unary n).foldl (consume lookup) (State.initial limit) = ⟨.scan (blank limit), n, 0⟩ := by
  rw [unary, List.foldl_append, State.initial, consume_replicate, Nat.zero_add]
  rfl

private theorem consume_selected {limit : Nat} (lookup : Lookup limit) (mask : Buffer limit)
    (remaining ordinal : Nat) (tail : Word) :
    tail.foldl (consume lookup) (⟨.selected mask, remaining, ordinal⟩ : State limit) =
      ⟨.selected mask, remaining, ordinal⟩ := by
  induction tail with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem consume_no_remaining {limit : Nat} (lookup : Lookup limit) (b : Buffer limit)
    (ordinal : Nat) (tail : Word) :
    (tail.foldl (consume lookup) (⟨.scan b, 0, ordinal⟩ : State limit)).reply = [] := by
  cases tail with
  | nil => rfl
  | cons x xs =>
    change (xs.foldl (consume lookup) (⟨.rejected, 0, ordinal⟩ : State limit)).reply = []
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih

private def afterField {limit : Nat} (remaining ordinal : Nat) :
    Option (Buffer limit) → State limit
  | none => ⟨.scan (blank limit), remaining, ordinal + 1⟩
  | some mask => ⟨.selected mask, remaining + 1, ordinal⟩

private theorem consume_field {limit : Nat} (lookup : Lookup limit)
    (field : Buffer limit) (result : Option (Buffer limit))
    (complete : lookup field = some result)
    (partialField : ∀ (b : Buffer limit) (rest : Word), b.val ++ rest = field.val →
      rest ≠ [] → lookup b = none)
    (remaining ordinal : Nat) (b : Buffer limit) (tail : Word) (ht : tail ≠ [])
    (encodes : b.val ++ tail = field.val) :
    tail.foldl (consume lookup) (⟨.scan b, remaining + 1, ordinal⟩ : State limit) =
      afterField remaining ordinal result := by
  induction tail generalizing b with
  | nil => contradiction
  | cons bit bits ih =>
    have eq : (b.val ++ [bit]) ++ bits = field.val := by simpa using encodes
    have hb : (b.val ++ [bit]).length ≤ limit := by
      have h := field.property
      rw [← eq, List.length_append] at h
      omega
    let next : Buffer limit := ⟨b.val ++ [bit], hb⟩
    have append : appendBit b bit = some next := dite_eq_left hb
    have hf : ((remaining + 1) != 0) = true := by simp
    simp only [List.foldl_cons]
    have step :
        consume lookup (⟨.scan b, remaining + 1, ordinal⟩ : State limit) bit =
          let a := match lookup next with
            | none => ⟨.scan next, remaining + 1, ordinal⟩
            | some none => ⟨.scan (blank limit), remaining, ordinal + 1⟩
            | some (some mask) => ⟨.selected mask, remaining + 1, ordinal⟩
          a := by
      simp only [consume, action, hf, ite_true, append]
      cases h : lookup next with
      | none => rfl
      | some out => cases out <;> rfl
    rw [step]
    by_cases nonempty : bits ≠ []
    · change (next.val ++ bits = field.val) at eq
      rw [partialField next bits eq nonempty]
      exact ih next nonempty eq
    · have hn : bits = [] := not_not.mp nonempty
      subst bits
      have heq : next = field := Subtype.ext (by simpa using eq)
      rw [heq, complete]
      cases result <;> rfl

private theorem readUnary_append (n : Nat) (tail : Word) :
    readUnary (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [unary, List.replicate_succ, readUnary] at ih ⊢
    rw [ih]

private theorem readList_unary (xs : List Nat) (tail : Word) :
    readList readUnary xs.length (xs.flatMap unary ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, readList, readUnary_append]
    change (readList readUnary xs.length (xs.flatMap unary ++ tail)).bind _ = _
    rw [ih]
    rfl

private theorem readCounted_unary (xs : List Nat) (tail : Word) :
    FrameEncodingSpec.readCounted readUnary (writeList unary xs ++ tail) = some (xs, tail) := by
  rw [FrameEncodingSpec.readCounted, writeList, List.append_assoc, readUnary_append]
  exact readList_unary xs tail

private theorem counted_nonempty (xs : List Nat) : writeList unary xs ≠ [] := by
  simp [writeList, unary]

private theorem length_flatMap_le {X Y : Type*} (xs : List X) (f : X → List Y) (bound : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ bound) :
    (xs.flatMap f).length ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have first := h x (by simp)
    have more := ih (fun y hy => h y (by simp [hy]))
    omega

section Carrier

open ConsistencyTableWordsSpec (maskTokens nonlinearPinResult NonlinearPinTime)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private abbrev limit (A : Type u) [Fintype A] : Nat :=
  Fintype.card A + 1 + Fintype.card A * Fintype.card A

private def domainTokens (number : A ≃ Fin (Fintype.card A)) (U : Finset A) : List Nat :=
  U.sort.map fun a => (number a).val

private def choiceSet : ExplicitCSPTablesSpec.Choice A → Finset A
  | .ba C | .center C | .pc _ C => C

private def choiceTokens (number : A ≃ Fin (Fintype.card A)) (U : Finset A)
    (c : ExplicitCSPTablesSpec.Choice A) : List Nat :=
  (U.sort.filter (· ∈ choiceSet c)).map fun a => (number a).val

omit [LinearOrder A] in
private theorem bounded_tokens (xs : List Nat) (len : xs.length ≤ Fintype.card A)
    (tok : ∀ j ∈ xs, j < Fintype.card A) : (writeList unary xs).length ≤ limit A := by
  have tail := length_flatMap_le xs unary (Fintype.card A) (fun j hj => by
    simpa [unary] using Nat.succ_le_of_lt (tok j hj))
  have prod := Nat.mul_le_mul_right (Fintype.card A) len
  simp only [writeList, unary, List.length_append, List.length_replicate, List.length_singleton]
  change xs.length + 1 + (xs.flatMap unary).length ≤ _
  change _ ≤ Fintype.card A + 1 + Fintype.card A * Fintype.card A
  omega

private def domainBuffer (number : A ≃ Fin (Fintype.card A)) (U : Finset A) :
    Buffer (limit A) :=
  ⟨writeList unary (domainTokens number U), bounded_tokens _ (by
    simpa [domainTokens] using Finset.card_le_univ U) (by
      intro j hj
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
      exact (number a).isLt)⟩

private def choiceBuffer (number : A ≃ Fin (Fintype.card A)) (U : Finset A)
    (c : ExplicitCSPTablesSpec.Choice A) : Buffer (limit A) :=
  ⟨writeList unary (choiceTokens number U c), bounded_tokens _ (by
    simp only [choiceTokens, List.length_map]
    exact (List.length_filter_le _ _).trans (by simpa using Finset.card_le_univ U)) (by
      intro j hj
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
      exact (number a).isLt)⟩

private theorem domainBuffer_injective (number : A ≃ Fin (Fintype.card A)) :
    Function.Injective (domainBuffer number) := by
  intro U V same
  have eq := congrArg (fun b : Buffer (limit A) => FrameEncodingSpec.readCounted readUnary (b.val ++ [])) same
  simp only [domainBuffer, readCounted_unary, Option.some.injEq, Prod.mk.injEq, and_true] at eq
  have sorted := List.map_injective_iff.mpr (Fin.val_injective.comp number.injective) eq
  simpa using congrArg List.toFinset sorted

private noncomputable def lookupMask (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (pc : Bool) (b : Buffer (limit A)) : Option (Option (Buffer (limit A))) := by
  classical
  exact if h : ∃ U : Finset A, domainBuffer number U = b then
    let U := Classical.choose h
    some ((data.lookupChoice U pc).map (choiceBuffer number U))
  else none

private theorem lookupMask_complete (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (pc : Bool) (U : Finset A) :
    lookupMask data number pc (domainBuffer number U) =
      some ((data.lookupChoice U pc).map (choiceBuffer number U)) := by
  unfold lookupMask
  have h : ∃ V : Finset A, domainBuffer number V = domainBuffer number U := ⟨U, rfl⟩
  rw [dite_eq_left h, domainBuffer_injective number (Classical.choose_spec h)]

private theorem lookupMask_partial (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (pc : Bool) (U : Finset A) (b : Buffer (limit A)) (tail : Word)
    (same : b.val ++ tail = (domainBuffer number U).val) (ht : tail ≠ []) :
    lookupMask data number pc b = none := by
  unfold lookupMask
  apply dite_eq_right
  intro h
  obtain ⟨V, rfl⟩ := h
  have eq := congrArg (FrameEncodingSpec.readCounted readUnary) same
  have eq' : FrameEncodingSpec.readCounted readUnary (writeList unary (domainTokens number V) ++ tail) =
      FrameEncodingSpec.readCounted readUnary (writeList unary (domainTokens number U) ++ []) := by
    simpa only [domainBuffer, List.append_nil] using eq
  simp only [readCounted_unary, Option.some.injEq, Prod.mk.injEq] at eq'
  exact ht eq'.2

private theorem consume_domain (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (pc : Bool) (U : Finset A) (remaining ordinal : Nat) :
    ((domainBuffer number U).val).foldl (consume (lookupMask data number pc))
      (⟨.scan (blank (limit A)), remaining + 1, ordinal⟩ : State (limit A)) =
        match data.lookupChoice U pc with
        | none => ⟨.scan (blank (limit A)), remaining, ordinal + 1⟩
        | some c => ⟨.selected (choiceBuffer number U c), remaining + 1, ordinal⟩ := by
  have run := consume_field (lookupMask data number pc) (domainBuffer number U)
    ((data.lookupChoice U pc).map (choiceBuffer number U)) (lookupMask_complete data number pc U)
    (lookupMask_partial data number pc U) remaining ordinal (blank (limit A)) (domainBuffer number U).val
    (counted_nonempty _) rfl
  cases h : data.lookupChoice U pc <;> simpa [h, afterField] using run

private def scanResult {X : Type} (pick : X → Option Word) : Nat → List X → Word
  | _, [] => []
  | n, x :: xs => match pick x with
    | some mask => true :: unary n ++ mask
    | none => scanResult pick (n + 1) xs

private theorem scan_domains {X : Type} (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (pc : Bool) (dom : X → Finset A)
    (xs : List X) (ordinal : Nat) (tail : Word) :
    (((xs.flatMap fun x => (domainBuffer number (dom x)).val) ++ tail).foldl
      (consume (lookupMask data number pc))
      (⟨.scan (blank (limit A)), xs.length, ordinal⟩ : State (limit A))).reply =
      scanResult (fun x => (data.lookupChoice (dom x) pc).map fun c =>
        (choiceBuffer number (dom x) c).val) ordinal xs := by
  induction xs generalizing ordinal with
  | nil => exact consume_no_remaining _ _ _ _
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.foldl_append, List.length_cons, consume_domain, scanResult]
    cases h : data.lookupChoice (dom x) pc with
    | none =>
      simp only [Option.map_none]
      simpa only [List.foldl_append] using ih (ordinal + 1)
    | some c =>
      simp only [Option.map_some, consume_selected, State.reply, Status.success,
        Status.word, ite_true]

omit [Fintype A] in
private theorem value_sort (S : Frame.{u,0} w) (x : S.Variable) :
    (S.values x).map Subtype.val = (S.domains x).sort := by
  let val : S.D x ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : (Finset.univ : Finset (S.D x)).map val = S.domains x := by
    ext a
    constructor
    · intro h
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h
      exact b.property
    · intro h
      exact Finset.mem_map.mpr ⟨⟨a, h⟩, Finset.mem_univ _, rfl⟩
  have hsort := Finset.map_sort (f := val)
    Finset.univ (· ≤ ·) (· ≤ ·) (fun a _ b _ => by rfl)
  rw [hmap] at hsort
  exact hsort

private theorem choiceTokens_eq (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) (c : ExplicitCSPTablesSpec.Choice A) :
    choiceTokens number (S.domains x) c =
      maskTokens number S (Finset.univ.filter fun a : S.D x => a.val ∈ choiceSet c) := by
  simp only [choiceTokens, maskTokens, ← value_sort S x, List.filter_map, List.map_map,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private def encodePin (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (i : Nat) (xs : List S.Variable) (p : Σ x : S.Variable, Finset (S.D x)) : Word :=
  unary (i + xs.idxOf p.1) ++ writeList unary (maskTokens number S p.2)

private def selectedPin (data : FixedData w) (S : Frame.{u,0} w) (pc : Bool)
    (x : S.Variable) : Option (Σ y : S.Variable, Finset (S.D y)) :=
  (data.lookupChoice (S.domains x) pc).map fun c =>
    ⟨x, Finset.univ.filter (fun a : S.D x => a.val ∈ choiceSet c)⟩

private theorem selectedPin_eq (data : FixedData w) (S : Frame.{u,0} w) (pc : Bool) :
    S.vars.findSome? (selectedPin data S pc) = nonlinearPin data S pc := rfl

private theorem findPin_mem (data : FixedData w) (S : Frame.{u,0} w) (pc : Bool)
    (xs : List S.Variable) (p : Σ x : S.Variable, Finset (S.D x))
    (h : xs.findSome? (selectedPin data S pc) = some p) : p.1 ∈ xs := by
  obtain ⟨a, y, b, rfl, hy, _⟩ := List.findSome?_eq_some_iff.mp h
  unfold selectedPin at hy
  cases hq : data.lookupChoice (S.domains y) pc with
  | none => simp [hq] at hy
  | some c =>
    simp only [hq, Option.map_some, Option.some.injEq] at hy
    subst p
    simp

private theorem scan_result_eq (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (pc : Bool) (xs : List S.Variable) (nd : xs.Nodup) (i : Nat) :
    scanResult (fun x => (data.lookupChoice (S.domains x) pc).map fun c =>
      (choiceBuffer number (S.domains x) c).val) i xs =
      FrameEncodingSpec.frameReply ((xs.findSome? (selectedPin data S pc)).map (encodePin number S i xs)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have nds := List.nodup_cons.mp nd
    rw [scanResult, List.findSome?_cons]
    cases h : data.lookupChoice (S.domains x) pc with
    | none =>
      simp only [Option.map_none, selectedPin, h]
      change scanResult _ (i + 1) xs =
        FrameEncodingSpec.frameReply ((xs.findSome? (selectedPin data S pc)).map (encodePin number S i (x :: xs)))
      rw [ih nds.2]
      cases hp : xs.findSome? (selectedPin data S pc) with
      | none => rfl
      | some p =>
        have hpx : x ≠ p.1 := fun eq => nds.1 (eq ▸ findPin_mem data S pc xs p hp)
        simp only [Option.map_some, FrameEncodingSpec.frameReply, encodePin, List.idxOf_cons_ne xs hpx]
        have e : i + 1 + xs.idxOf p.1 = i + (xs.idxOf p.1).succ := by omega
        rw [e]
    | some c =>
      simp only [selectedPin, h, Option.map_some, FrameEncodingSpec.frameReply, encodePin, List.idxOf_cons_eq _ rfl,
        Nat.add_zero, choiceBuffer, choiceTokens_eq, List.cons_append]

private theorem evaluate_frame (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (pc : Bool) (S : Frame.{u,0} w) :
    evaluate (lookupMask data number pc) (frameWord number S) = nonlinearPinResult data number S pc := by
  change evaluate (lookupMask data number pc) (writeRecord (recordOf number S)) = _
  unfold writeRecord writeList recordOf
  simp only [List.length_map]
  -- Regroup the counted domain prefix before scanning its bounded fields.
  change evaluate (lookupMask data number pc)
    ((unary S.vars.length ++ (S.vars.map fun x => (S.values x).map fun a => (number a.val).val).flatMap
      (fun xs => unary xs.length ++ xs.flatMap unary)) ++ _) = _
  have domains : ((S.vars.map fun x => (S.values x).map fun a => (number a.val).val).flatMap
      (fun xs => unary xs.length ++ xs.flatMap unary)) =
      S.vars.flatMap (fun x => (domainBuffer number (S.domains x)).val) := by
    rw [List.flatMap_map]
    simp only [domainBuffer, domainTokens, ← value_sort S, List.map_map, writeList]
    rfl
  rw [domains]
  unfold evaluate
  rw [List.append_assoc, List.foldl_append, consume_list_header, scan_domains, scan_result_eq data number S pc
      S.vars (Finset.sort_nodup _ _) 0, selectedPin_eq]
  cases h : nonlinearPin data S pc <;> simp [nonlinearPinResult, h, encodePin]

end Carrier

end NonlinearScan

/-- Scan the counted domain prefix in the original variable order. The fixed
lookup reads one priority, so the caller can search binary absorbers and
centers before trying PC choices. -/
theorem nonlinearPinTime : ConsistencyTableWordsSpec.NonlinearPinTime.{u} := by
  intro A finite order m w data number _ pc
  let lookup := NonlinearScan.lookupMask data number pc
  let native := NonlinearScan.routine lookup
  exact ⟨NonlinearScan.evaluate lookup, ⟨native.code, ⟨native.finiteAlphabet⟩⟩,
    fun S _ => NonlinearScan.evaluate_frame data number pc S⟩

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

/-- The nonlinear lookup is native independently of frame parsing and normalization. -/
theorem nonlinearPinTime_conditional.{u}
    (_capShape : FrameEncodingSpec.CapShapeStatement.{u})
    (_componentShape : FrameEncodingSpec.ComponentShapeStatement.{u})
    (_controlCorrespondence : FrameEncodingSpec.ControlCorrespondenceStatement.{u})
    (_externalSizeBound : FrameEncodingSpec.ExternalSizeBound.{u,u})
    (_externalTime : FrameEncodingSpec.ExternalTime.{u,u})
    (_frameRoundTrip : FrameEncodingSpec.FrameRoundTripStatement.{u})
    (_internalTime : FrameEncodingSpec.InternalTime.{u})
    (_normalizeCorrespondence : FrameEncodingSpec.NormalizeCorrespondenceStatement.{u})
    (_normalizeShape : FrameEncodingSpec.NormalizeShapeStatement.{u})
    (_normalizedSizeBound : FrameEncodingSpec.NormalizedSizeBoundStatement.{u})
    (_parseExact : FrameEncodingSpec.ParseExactStatement.{u})
    (_rawSizeBound : FrameEncodingSpec.RawSizeBoundStatement.{u})
    (_recordRoundTrip : FrameEncodingSpec.RecordRoundTrip)
    (_weakeningShape : FrameEncodingSpec.WeakeningShapeStatement.{u}) :
    ConsistencyTableWordsSpec.NonlinearPinTime.{u} :=
  nonlinearPinTime

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec (Word)
open OracleDriver
open Turing TM2.Stmt

namespace BoundedWordTest

open Turing TM2.Stmt

private abbrev Buffer (limit : Nat) := {word : Word // word.length ≤ limit}

private def bufferCode {limit : Nat} (w : Buffer limit) :
    Σ n : Fin (limit + 1), Fin n.val → Bool :=
  ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, w.val.get⟩

private theorem bufferCode_injective (limit : Nat) :
    Function.Injective (bufferCode (limit := limit)) := by
  intro a b hab
  apply Subtype.ext
  have eq := congrArg (fun z : Σ n : Fin (limit + 1), Fin n.val → Bool => List.ofFn z.2) hab
  simpa only [bufferCode, List.ofFn_get] using eq

private noncomputable instance (limit : Nat) : Fintype (Buffer limit) :=
  Fintype.ofInjective bufferCode (bufferCode_injective limit)

private abbrev Register (limit : Nat) := Option (Buffer limit) × Option Bool

private def initial (limit : Nat) : Register limit := (some ⟨[], Nat.zero_le _⟩, none)

private def appendBit {limit : Nat} (buffer : Option (Buffer limit)) (bit : Bool) :
    Option (Buffer limit) :=
  buffer.bind fun prior =>
    if h : (prior.val ++ [bit]).length ≤ limit then some ⟨prior.val ++ [bit], h⟩
    else none

private def stackContents (input output : Word) : Bool → Word
  | false => input
  | true => output

@[simp] private theorem stacks_input (input output : Word) : stackContents input output false = input := rfl
@[simp] private theorem stacks_output (input output : Word) : stackContents input output true = output := rfl

@[simp] private theorem update_input (input output next : Word) :
    Function.update (stackContents input output) false next = stackContents next output := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (input output next : Word) :
    Function.update (stackContents input output) true next = stackContents input next := by
  funext k
  cases k <;> rfl

private abbrev Cfg (limit : Nat) := Turing.TM2.Cfg (fun _ : Bool => Bool) Unit (Register limit)

private def ready {limit : Nat} (buffer : Option (Buffer limit)) (input : Word) : Cfg limit :=
  ⟨some (), (buffer, none), stackContents input []⟩

end BoundedWordTest

def boundedWordMap (limit : Nat) (f : Word → Word) (input : Word) : Word :=
  if input.length ≤ limit then f input else []

namespace BoundedWordMap

private abbrev Register (limit : Nat) := Option (BoundedWordTest.Buffer limit) × Option Bool

private abbrev Stmt (limit : Nat) := Turing.TM2.Stmt (fun _ : Bool => Bool) Unit (Register limit)

private def answer {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (input : Word) : Word :=
  match buffer with
  | none => []
  | some prior => boundedWordMap limit f (prior.val ++ input)

private theorem answer_cons {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (b : Bool) (input : Word) :
    answer f buffer (b :: input) = answer f (BoundedWordTest.appendBit buffer b) input := by
  cases buffer with
  | none => rfl
  | some prior =>
    unfold BoundedWordTest.appendBit
    simp only [Option.bind_some]
    split
    · simp [answer, List.append_assoc]
    · next h =>
      have hlong : ¬ (prior.val ++ b :: input).length ≤ limit := by
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega
      change boundedWordMap limit f (prior.val ++ b :: input) = []
      exact ite_eq_right hlong

private def writeOutput {limit : Nat} (f : Register limit → Word) :
    Nat → Stmt limit → Stmt limit
  | 0, rest => rest
  | n + 1, rest =>
    let tail := writeOutput f n rest
    branch (fun s => ((f s)[n]?).isSome)
      (push true (fun s => ((f s)[n]?).getD false) tail) tail

private theorem replace_output (input output next : Word) :
    Function.update (BoundedWordTest.stackContents input output) true next =
      BoundedWordTest.stackContents input next := by
  funext i
  cases i <;> rfl

private theorem writeOutput_runs {limit : Nat} (f : Register limit → Word) (n : Nat)
    (rest : Stmt limit) (value : Register limit) (input output : Word) :
    Turing.TM2.stepAux (writeOutput f n rest) value (BoundedWordTest.stackContents input output) =
      Turing.TM2.stepAux rest value (BoundedWordTest.stackContents input ((f value).take n ++ output)) := by
  induction n generalizing output with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < (f value).length
    · simp only [writeOutput, Turing.TM2.stepAux, List.getElem?_eq_getElem h, Option.isSome_some,
        Bool.cond_true, Option.getD_some, replace_output, ih, List.take_succ_eq_append_getElem h,
        List.append_assoc, List.singleton_append]
      rfl
    · have eq : (f value).take n = f value := List.take_of_length_le (Nat.le_of_not_gt h)
      have eq' : (f value).take (n + 1) = f value :=
        List.take_of_length_le (by omega)
      simp only [writeOutput, Turing.TM2.stepAux, List.getElem?_eq_none (Nat.le_of_not_gt h),
        Option.isSome_none, Bool.cond_false, ih, eq, eq']

private noncomputable def maxOutput (limit : Nat) (f : Word → Word) : Nat :=
  Finset.univ.sup fun input : BoundedWordTest.Buffer limit => (f input.val).length

private theorem answer_length {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit)) :
    (answer f buffer []).length ≤ maxOutput limit f := by
  cases buffer with
  | none => exact Nat.zero_le _
  | some word =>
    simp only [answer, List.append_nil, boundedWordMap, ite_eq_left word.property]
    exact Finset.le_sup (f := fun input : BoundedWordTest.Buffer limit => (f input.val).length)
      (Finset.mem_univ word)

private noncomputable def program (limit : Nat) (f : Word → Word) : Unit → Stmt limit := fun _ =>
  pop false (fun s bit => (s.1, bit))
    (branch (fun s => s.2.isSome)
      (load (fun s => (BoundedWordTest.appendBit s.1 (s.2.getD false), none)) (goto fun _ => ()))
      (writeOutput (fun s => answer f s.1 []) (maxOutput limit f)
        (load (fun _ => BoundedWordTest.initial limit) halt)))

private noncomputable abbrev machine (limit : Nat) (f : Word → Word) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Register limit
  initialState := BoundedWordTest.initial limit
  m := program limit f

private def finished (limit : Nat) (output : Word) :
    Turing.TM2.Cfg (fun _ : Bool => Bool) Unit (Register limit) :=
  ⟨none, BoundedWordTest.initial limit, BoundedWordTest.stackContents [] output⟩

private theorem replace_input (input output next : Word) :
    Function.update (BoundedWordTest.stackContents input output) false next =
      BoundedWordTest.stackContents next output := by
  funext i
  cases i <;> rfl

private theorem step_nil {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit)) :
    Turing.TM2.step (program limit f) (BoundedWordTest.ready buffer []) =
      some (finished limit (answer f buffer [])) := by
  simp only [BoundedWordTest.ready, program, Turing.TM2.step, Turing.TM2.stepAux]
  change some (Turing.TM2.stepAux _ (buffer, none)
    (Function.update (BoundedWordTest.stackContents [] []) false [])) = _
  rw [replace_input, writeOutput_runs, List.take_of_length_le (answer_length f buffer), List.append_nil]
  rfl

private theorem step_cons {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (b : Bool) (tail : Word) :
    Turing.TM2.step (program limit f) (BoundedWordTest.ready buffer (b :: tail)) =
      some (BoundedWordTest.ready (BoundedWordTest.appendBit buffer b) tail) := by
  simp only [BoundedWordTest.ready, program, Turing.TM2.step, Turing.TM2.stepAux]
  change some (Turing.TM2.Cfg.mk (some ()) (BoundedWordTest.appendBit buffer b, none)
    (Function.update (BoundedWordTest.stackContents (b :: tail) []) false tail)) = _
  rw [replace_input]

private theorem runs {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (input : Word) :
    OracleDriver.ExactRun (Turing.TM2.step (program limit f))
      (BoundedWordTest.ready buffer input) (finished limit (answer f buffer input)) (input.length + 1) := by
  induction input generalizing buffer with
  | nil => exact step_nil f buffer
  | cons b input ih =>
    unfold OracleDriver.ExactRun
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip Option.bind (Turing.TM2.step (program limit f)))^[input.length + 1]
      (Turing.TM2.step (program limit f) (BoundedWordTest.ready buffer (b :: input))) = _
    rw [step_cons, answer_cons]
    exact ih _

private theorem init_eq (limit : Nat) (f : Word → Word) (w : Word) :
    Turing.initList (machine limit f) w = BoundedWordTest.ready (BoundedWordTest.initial limit).1 w := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (limit : Nat) (f : Word → Word) (output : Word) :
    Turing.haltList (machine limit f) output = finished limit output := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

end BoundedWordMap

/-- A map on words of constant bounded input length uses a finite lookup table,
consuming one transition per bit and one transition to write the bounded result. -/
noncomputable def boundedWordMapRoutine (limit : Nat) (f : Word → Word) :
    OracleDriver.WordRoutine id id (boundedWordMap limit f) where
  code := {
    tm := BoundedWordMap.machine limit f
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun input => {
      steps := input.length + 1
      evals_in_steps := by
        change OracleDriver.ExactRun (Turing.TM2.step (BoundedWordMap.program limit f))
          (Turing.initList (BoundedWordMap.machine limit f) (input.map id))
          (Turing.haltList (BoundedWordMap.machine limit f) ((boundedWordMap limit f input).map id))
          (input.length + 1)
        simp only [List.map_id_fun, id, BoundedWordMap.init_eq, BoundedWordMap.halt_eq]
        exact BoundedWordMap.runs f (BoundedWordTest.initial limit).1 input
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

@[simp] theorem boundedWordMapRoutine_work (limit : Nat) (f : Word → Word) (input : Word) :
    (boundedWordMapRoutine limit f).work input = input.length + 1 := rfl

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open FrameEncodingSpec FiniteDecisionSpec TimeModelSpec
open scoped BigOperators

universe u

set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def carrierTokens (number : A ≃ Fin (Fintype.card A)) (U : Finset A) : List Nat :=
  U.sort |>.map fun a => (number a).val

def capTokens (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) : List (List Nat) :=
  S.vars.map fun x => carrierTokens number (Frame.eraseSubtype (C x))

def tokensCarrier (number : A ≃ Fin (Fintype.card A)) (xs : List Nat) : Finset A :=
  xs.toFinset.biUnion fun i => if h : i < Fintype.card A then {number.symm ⟨i, h⟩} else ∅

def rowFits (C : List (List Nat)) : List Nat → List Nat → Bool
  | [], [] => true
  | i :: is, a :: as => ((C[i]?).getD []).contains a && rowFits C is as
  | _, _ => false

def capRecord (R : FrameRecord) (C : List (List Nat)) : FrameRecord :=
  ⟨C, R.tables.map fun T => ⟨T.scope, T.rows.filter (rowFits C T.scope)⟩⟩

private theorem token_eq_iff (number : A ≃ Fin (Fintype.card A)) (a b : A) :
    (number a).val = (number b).val ↔ a = b :=
  (Fin.val_injective.comp number.injective).eq_iff

private theorem token_mem (number : A ≃ Fin (Fintype.card A)) (U : Finset A) (a : A) :
    (number a).val ∈ carrierTokens number U ↔ a ∈ U := by
  simp [carrierTokens, token_eq_iff number]

private theorem carrierTokens_length (number : A ≃ Fin (Fintype.card A)) (U : Finset A) :
    (carrierTokens number U).length = U.card := by
  simp [carrierTokens]

private theorem tokensCarrier_carrierTokens (number : A ≃ Fin (Fintype.card A)) (U : Finset A) :
    tokensCarrier number (carrierTokens number U) = U := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp ha
    by_cases h : i < Fintype.card A
    · have hs' : a = number.symm ⟨i, h⟩ := by simpa [h] using hs
      subst a
      exact (token_mem number U _).mp (by simpa using hi)
    · simp [h] at hs
  · intro ha
    apply Finset.mem_biUnion.mpr
    refine ⟨(number a).val, by simpa using (token_mem number U a).mpr ha, ?_⟩
    simp [(number a).isLt]

private theorem mem_eraseSubtype {U : Finset A} (C : Finset ↥U) (a : ↥U) :
    a.val ∈ Frame.eraseSubtype C ↔ a ∈ C := by
  simp [Frame.eraseSubtype, Finset.mem_image]

private theorem card_eraseSubtype {U : Finset A} (C : Finset ↥U) :
    (Frame.eraseSubtype C).card = C.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

private theorem capTokens_at (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) (x : S.Variable) :
    (capTokens number S C)[S.vars.idxOf x]? =
      some (carrierTokens number (Frame.eraseSubtype (C x))) := by
  have hx : x ∈ S.vars := Finset.mem_sort _ |>.mpr (Finset.mem_univ _)
  simp [capTokens, List.getElem?_map, List.getElem?_idxOf hx]

private theorem sorted_subtype_values {V : Type*} [LinearOrder V] (U : Finset V) :
    ((Finset.univ : Finset ↥U).sort (· ≤ ·)).map Subtype.val = U.sort := by
  have ordered : List.Pairwise (· ≤ ·) (((Finset.univ : Finset ↥U).sort (· ≤ ·)).map Subtype.val) :=
    List.pairwise_map.mpr (Finset.pairwise_sort ..)
  have hn : (((Finset.univ : Finset ↥U).sort (· ≤ ·)).map Subtype.val).Nodup :=
    (Finset.sort_nodup _ _).map Subtype.val_injective
  rw [← (List.toFinset_sort (· ≤ ·) hn).mpr ordered]
  congr 1
  ext x
  simp

private theorem rowFits_key (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) {U : Finset S.Variable} (r : ScopeTuple S.D U) :
    rowFits (capTokens number S C) (U.sort.map S.vars.idxOf)
      ((rowKey r).map fun a => (number a).val) = true ↔ ∀ i, r i ∈ C i.val := by
  rw [← sorted_subtype_values U, List.map_map]
  unfold rowKey
  rw [List.map_map]
  let I := (Finset.univ : Finset ↥U).sort (· ≤ ·)
  change rowFits _ (I.map _) (I.map _) = true ↔ _
  have h (xs : List ↥U) : rowFits (capTokens number S C)
      (xs.map fun i => S.vars.idxOf i.val) (xs.map fun i => (number (r i).val).val) = true ↔
      ∀ i ∈ xs, r i ∈ C i.val := by
    induction xs with
    | nil => simp [rowFits]
    | cons i xs ih =>
      simp only [List.map_cons, rowFits, Bool.and_eq_true, capTokens_at, Option.getD_some,
        List.contains_iff_mem, token_mem, mem_eraseSubtype, ih, List.mem_cons, forall_eq_or_imp]
  change rowFits _ (I.map fun i => S.vars.idxOf i.val)
    (I.map fun i => (number (r i).val).val) = true ↔ _
  rw [h]
  simp [I]

omit [Fintype A] in
private theorem mem_cappedKeys (S : Frame.{u,0} w) (P : ExplicitTable S.D)
    (C : ∀ x, Finset (S.D x)) (key : List A) :
    key ∈ ((S.cappedTable C P).rows.image rowKey).sort ↔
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

private theorem cappedKeys_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) (P : ExplicitTable S.D) :
    ((S.cappedTable C P).rows.image rowKey).sort =
      (P.rows.image rowKey).sort.filter (fun key =>
        rowFits (capTokens number S C) (P.scope.sort.map S.vars.idxOf)
          (key.map fun a => (number a).val)) := by
  let source := (P.rows.image rowKey).sort
  let p := fun key : List A => rowFits (capTokens number S C) (P.scope.sort.map S.vars.idxOf)
      (key.map fun a => (number a).val)
  change _ = source.filter p
  have ordered : List.Pairwise (· ≤ ·) (source.filter p) := (Finset.pairwise_sort ..).filter p
  have hn : (source.filter p).Nodup := (Finset.sort_nodup _ _).filter _
  rw [← (List.toFinset_sort (· ≤ ·) hn).mpr ordered]
  congr 1
  ext key
  rw [← Finset.mem_sort (s := (S.cappedTable C P).rows.image rowKey) (r := (· ≤ ·)),
    mem_cappedKeys]
  simp only [List.mem_toFinset, List.mem_filter, source, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl, hcap⟩
    exact ⟨⟨r, hr, rfl⟩, (rowFits_key number S C r).mpr hcap⟩
  · rintro ⟨⟨r, hr, rfl⟩, hcap⟩
    exact ⟨r, hr, rfl, (rowFits_key number S C r).mp hcap⟩

private theorem recordOf_cap (number : A ≃ Fin (Fintype.card A)) (S T : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) (hr : S.cap C = some T) :
    recordOf number T = capRecord (recordOf number S) (capTokens number S C) := by
  unfold Frame.cap at hr
  split at hr <;> rename_i hc
  · injection hr with heq
    subst T
    simp only [recordOf, capRecord, capTokens]
    congr 1
    · apply List.map_congr_left
      intro x _
      change ((Finset.univ : Finset ↥(Frame.eraseSubtype (C x))).sort (· ≤ ·)).map
          (fun a => (number a.val).val) = _
      rw [carrierTokens, ← sorted_subtype_values (Frame.eraseSubtype (C x)), List.map_map]
      rfl
    · rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro P _
      simp only [Function.comp_apply]
      apply congrArg (TableRecord.mk ((P.scope.sort (· ≤ ·)).map S.vars.idxOf))
      change (((S.cappedTable C P).rows.image rowKey).sort.map fun a =>
        a.map fun b => (number b).val) = _
      rw [cappedKeys_eq number S C P, List.filter_map]
      rfl
  · contradiction


open ConsistencyTableWordsSpec

private theorem submaskValues (S : Frame.{u,0} w) {x : S.Variable} (C : Finset (S.D x)) :
    ((S.values x).filter (· ∈ C)).map Subtype.val =
      (Frame.eraseSubtype C).sort := by
  let L := (S.values x).filter (· ∈ C)
  have hp : List.Pairwise (· ≤ ·) (L.map Subtype.val) :=
    List.pairwise_map.mpr ((Finset.pairwise_sort ..).filter _)
  have hn : (L.map Subtype.val).Nodup := ((Finset.sort_nodup ..).filter _).map Subtype.val_injective
  rw [← (List.toFinset_sort (· ≤ ·) hn).mpr hp]
  congr 1
  ext a
  simp [L, Frame.values, Frame.eraseSubtype]

theorem maskTokens_eq_carrierTokens (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {x : S.Variable} (C : Finset (S.D x)) :
    maskTokens number S C = carrierTokens number (Frame.eraseSubtype C) := by
  unfold maskTokens carrierTokens
  rw [← submaskValues S C, List.map_map]
  rfl

theorem capsWord_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    capsWord number S C = writeList (writeList unary) (capTokens number S C) := by
  simp only [capsWord, capTokens, maskTokens_eq_carrierTokens]

/-- The operation's fixed tuple table determines closure of a recorded mask. -/
def tokensClosed (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (xs : List Nat) : Bool :=
  decide (Frame.operationClosed (w := w) (tokensCarrier number xs))

private theorem tokensClosed_carrierTokens (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (U : Finset A) :
    tokensClosed number w (carrierTokens number U) = decide (Frame.operationClosed (w := w) U) := by
  rw [tokensClosed, tokensCarrier_carrierTokens]

private theorem capsClosed_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    (capTokens number S C).all (tokensClosed number w) =
      decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))) := by
  apply Bool.eq_iff_iff.mpr
  simp [capTokens, tokensClosed_carrierTokens, Frame.vars]

private theorem capsCount_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    ((capTokens number S C).map fun xs => xs.length ^ m).sum = ∑ x, (C x).card ^ m := by
  calc
    _ = (S.vars.map fun x => (C x).card ^ m).sum := by
      rw [capTokens, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, carrierTokens_length, card_eraseSubtype]
    _ = ∑ x, (C x).card ^ m := by
      change Multiset.sum (Multiset.map (fun x => (C x).card ^ m)
        (((Finset.univ : Finset S.Variable).sort (· ≤ ·) : List S.Variable) : Multiset S.Variable)) = _
      rw [Finset.sort_eq]
      rfl

/-- Filter row records using the selected masks if the closure bit allows the cap. -/
def capRawWord (R : FrameRecord) (C : List (List Nat)) (closed : Bool) : Option Word :=
  if closed then some (writeRecord (capRecord R C)) else none

private theorem capRawWord_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    capRawWord (recordOf number S) (capTokens number S C)
      (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x)))) =
      (S.cap C).map (frameWord number) := by
  cases h : S.cap C with
  | none =>
    have hn : ¬ ∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x)) := by
      intro hc
      simp [Frame.cap, hc] at h
    simp [capRawWord, hn]
  | some T =>
    have hc : ∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x)) := by
      by_contra hn
      simp [Frame.cap, hn] at h
    simp [capRawWord, frameWord, hc, recordOf_cap number S T C h]

def capRecordOutput (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (R : FrameRecord) (C : List (List Nat)) : Word :=
  let closed := C.all (tokensClosed number w)
  capOutput (writeList (writeList unary) C) closed ((C.map fun xs => xs.length ^ m).sum)
    (capRawWord R C closed)

theorem capRecordOutput_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    capRecordOutput number w (recordOf number S) (capTokens number S C) = capResult number S C := by
  rw [capRecordOutput, capResult, capsWord_eq, capsClosed_eq, capsCount_eq, capRawWord_eq]

private theorem eraseSubtype_univ (S : Frame.{u,0} w) (x : S.Variable) :
    Frame.eraseSubtype (Finset.univ : Finset (S.D x)) = S.domains x := by
  ext a
  simp only [Frame.eraseSubtype, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

private theorem recordDomains_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    (recordOf number S).domains = capTokens number S (fun _ => Finset.univ) := by
  simp only [recordOf, capTokens, ← maskTokens_eq_carrierTokens, maskTokens, Finset.mem_univ,
    decide_true, List.filter_true]

private theorem pointedTokens_set (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    (recordOf number S).domains.set (S.vars.idxOf x)
      (carrierTokens number (Frame.eraseSubtype C)) =
      capTokens number S (fun y => if e : x = y then e ▸ C else Finset.univ) := by
  rw [recordDomains_eq]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < S.vars.length
  · let y := S.vars[i]
    have hy : S.vars.idxOf y = i := (Finset.sort_nodup ..).idxOf_getElem _ _
    rw [← hy]
    have hinj : Function.Injective (fun x : S.Variable => S.vars.idxOf x) := by
      intro a b h
      have ha : a ∈ S.vars := by simp [Frame.vars]
      have hb : b ∈ S.vars := by simp [Frame.vars]
      have ea := List.getElem?_idxOf ha
      change S.vars.idxOf a = S.vars.idxOf b at h
      rw [h, List.getElem?_idxOf hb] at ea
      exact (Option.some.inj ea).symm
    by_cases h : x = y
    · subst x
      rw [List.getElem?_set_self (by simpa [capTokens, hy] using hi), capTokens_at]
      simp
    · rw [List.getElem?_set_ne (fun he => h (hinj he)), capTokens_at, capTokens_at, dite_eq_right h]
  · simp [capTokens, List.getElem?_set', List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt hi)]

private theorem pointClosed_iff (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype
      (if e : x = y then e ▸ C else Finset.univ))) ↔
      Frame.operationClosed (w := w) (Frame.eraseSubtype C) := by
  constructor
  · intro h
    simpa using h x
  · intro h y
    by_cases eq : x = y
    · subst y
      simpa using h
    · rw [dite_eq_right eq, eraseSubtype_univ]
      intro input
      exact S.closed y () (fun i => (input i).val) (fun i => (input i).property)

def capAtRecordOutput (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (R : FrameRecord) (i : Nat) (C : List Nat) : Word :=
  match R.domains[i]? with
  | none => []
  | some old =>
    if C.isEmpty || C == old then []
    else
      let masks := R.domains.set i C
      let closed := tokensClosed number w C
      true :: capOutput (writeList (writeList unary) masks) closed (C.length ^ m)
        (capRawWord R masks closed)

private theorem maskedProper_iff (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {x : S.Variable} (C : Finset (S.D x)) :
    ((carrierTokens number (Frame.eraseSubtype C)).isEmpty ||
      (carrierTokens number (Frame.eraseSubtype C) ==
        carrierTokens number (S.domains x))) = true ↔ ¬ (C.Nonempty ∧ C ⊂ Finset.univ) := by
  have cel :
      (carrierTokens number (Frame.eraseSubtype C)).isEmpty = true ↔ ¬ C.Nonempty := by
    rw [List.isEmpty_iff_length_eq_zero, carrierTokens_length, card_eraseSubtype,
      Finset.card_eq_zero, Finset.not_nonempty_iff_eq_empty]
  have eqU : carrierTokens number (Frame.eraseSubtype C) =
      carrierTokens number (S.domains x) ↔ C = Finset.univ := by
    constructor
    · intro h
      have ha := congrArg (tokensCarrier number) h
      simp only [tokensCarrier_carrierTokens] at ha
      ext a
      rw [← mem_eraseSubtype, ha]
      exact iff_of_true a.property (Finset.mem_univ a)
    · rintro rfl
      rw [eraseSubtype_univ]
  rw [Bool.or_eq_true, cel, beq_iff_eq, eqU, Finset.ssubset_iff_subset_ne]
  constructor
  · rintro (empty | all) ⟨hne, _, notAll⟩
    · exact empty hne
    · exact notAll all
  · intro invalid
    by_cases hne : C.Nonempty
    · exact Or.inr (by by_contra notAll; exact invalid ⟨hne, Finset.subset_univ _, notAll⟩)
    · exact Or.inl hne

theorem capAtRecordOutput_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    capAtRecordOutput number w (recordOf number S) (S.vars.idxOf x) (maskTokens number S C) =
      capAtResult number S x C := by
  have hget : (recordOf number S).domains[S.vars.idxOf x]? =
      some (carrierTokens number (S.domains x)) := by
    rw [recordDomains_eq, capTokens_at, eraseSubtype_univ]
  simp only [capAtRecordOutput, hget, maskTokens_eq_carrierTokens, capAtResult]
  by_cases h : C.Nonempty ∧ C ⊂ Finset.univ
  · have hok := (maskedProper_iff number S C).not.mpr (not_not_intro h)
    have hcheck := Bool.eq_false_iff.mpr hok
    simp only [hcheck, Bool.false_eq_true, ite_false, ite_eq_left h, pointedTokens_set,
      tokensClosed_carrierTokens, carrierTokens_length, card_eraseSubtype, capsWord_eq, capAt]
    rw [← capRawWord_eq, Bool.decide_congr (pointClosed_iff S x C)]
  · rw [(maskedProper_iff number S C).mpr h, ite_eq_right h]
    rfl

def pinAtRecordOutput (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (R : FrameRecord) (i a : Nat) : Word :=
  capRecordOutput number w R (R.domains.set i [a])

theorem pinAtRecordOutput_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (a : S.D x) :
    pinAtRecordOutput number w (recordOf number S) (S.vars.idxOf x) (number a.val).val =
      pinAtResult number S x a := by
  have singleton : carrierTokens number (Frame.eraseSubtype ({a} : Finset (S.D x))) =
      [(number a.val).val] := by simp [carrierTokens, Frame.eraseSubtype]
  rw [pinAtRecordOutput, ← singleton, pointedTokens_set, capRecordOutput_exact]
  have eq : (fun y => if e : x = y then e ▸ ({a} : Finset (S.D x)) else Finset.univ) =
      (fun y => if e : x = y then ({e ▸ a} : Finset (S.D y)) else Finset.univ) := by
    funext y
    by_cases e : x = y
    · subst y
      simp
    · simp [e]
  rw [eq]
  rfl

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec FrameEncodingSpec FiniteDecisionSpec OracleDriver
universe u

theorem readUnary_prefix (n : Nat) (tail : Word) :
    readUnary (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unary, List.replicate_succ, List.cons_append, List.cons_append]
    change (readUnary (unary n ++ tail)).map (fun (v, t) => (v + 1, t)) = _
    rw [ih]
    rfl

theorem readCounted_prefix {X : Type} {read : Word → Option (X × Word)} {write : X → Word}
    (codec : ∀ a tail, read (write a ++ tail) = some (a, tail))
    (as : List X) (rest : Word) :
    readCounted read (writeList write as ++ rest) = some (as, rest) := by
  simp only [readCounted, writeList, List.append_assoc, readUnary_prefix,
    Option.bind_eq_bind, Option.bind_some]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList,
      codec, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ih]

/-- All masks supplied to this stage have already been gathered in scope order. -/
def rowFitsMasks : List (List Nat) → List Nat → Bool
  | [], [] => true
  | xs :: rest, a :: row => xs.contains a && rowFitsMasks rest row
  | _, _ => false

theorem rowFitsMasks_exact (C : List (List Nat)) (scope row : List Nat) :
    rowFitsMasks (scope.map fun i => (C[i]?).getD []) row = rowFits C scope row := by
  induction scope generalizing row with
  | nil => cases row <;> rfl
  | cons i scope ih =>
    cases row with
    | nil => rfl
    | cons a row => simp [rowFits, rowFitsMasks, ih]

def rowsMaskInput (masks rows : List (List Nat)) : Word :=
  writeList (writeList unary) masks ++ writeList (writeList unary) rows

private def filterRowsPayload (input : Word) : Word :=
  let parsed : Option Word := do
    let (masks, tail) ← readCounted (readCounted readUnary) input
    let (rows, []) ← readCounted (readCounted readUnary) tail | none
    pure (writeList (writeList unary) (rows.filter (rowFitsMasks masks)))
  parsed.getD []

/-- A row payload contains only bounded carrier tokens after scope lookup. -/
def filterRowsPayloadBound (d k : Nat) : Nat :=
  let maskBits := d + 1 + d * d
  let maxRows := (max d 1) ^ k
  let rowBits := k + 1 + k * d
  (k + 1 + k * maskBits) + (maxRows + 1 + maxRows * rowBits)

def filterRowsWord (d k : Nat) : Word → Word :=
  boundedWordMap (filterRowsPayloadBound d k) filterRowsPayload

theorem filterRowsWord_exact {d k : Nat} (C : List (List Nat)) (scope : List Nat)
    (rows : List (List Nat))
    (bounded : (rowsMaskInput (scope.map fun i => (C[i]?).getD []) rows).length ≤
      filterRowsPayloadBound d k) :
    filterRowsWord d k (rowsMaskInput (scope.map fun i => (C[i]?).getD []) rows) =
      writeList (writeList unary) (rows.filter (rowFits C scope)) := by
  rw [filterRowsWord, boundedWordMap, ite_eq_left bounded, rowsMaskInput]
  unfold filterRowsPayload
  have h := readCounted_prefix (readCounted_prefix readUnary_prefix) rows []
  rw [List.append_nil] at h
  simp only [readCounted_prefix (readCounted_prefix readUnary_prefix), h,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
  rw [show rowFitsMasks (scope.map fun i => (C[i]?).getD []) = rowFits C scope from
    funext (rowFitsMasks_exact C scope)]

noncomputable def filterRowsRoutine (d k : Nat) :
    WordRoutine id id (filterRowsWord d k) :=
  boundedWordMapRoutine _ _

theorem filterRowsRoutine_work (d k : Nat) (input : Word) :
    (filterRowsRoutine d k).work input = input.length + 1 := rfl

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def closureChargeWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    Word → Word :=
  boundedWordMap (Fintype.card A + 1 + Fintype.card A ^ 2) fun input =>
    match readCounted readUnary input with
    | some (C, []) => tokensClosed number w C :: unary (C.length ^ m)
    | _ => []

noncomputable def closureChargeRoutine (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    WordRoutine id id (closureChargeWord number w) :=
  boundedWordMapRoutine _ _

theorem closureChargeRoutine_work (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (input : Word) :
    (closureChargeRoutine number w).work input = input.length + 1 := rfl

private theorem flatMap_length_limit {X : Type*} (write : X → Word) (xs : List X) (n : Nat)
    (h : ∀ x ∈ xs, (write x).length ≤ n) :
    (xs.flatMap write).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem writeList_length_limit {X : Type*} (write : X → Word) (xs : List X) (n : Nat)
    (h : ∀ x ∈ xs, (write x).length ≤ n) :
    (writeList write xs).length ≤ xs.length + 1 + xs.length * n := by
  simp only [writeList, unary, List.length_append, List.length_replicate, List.length_singleton]
  exact Nat.add_le_add_left (flatMap_length_limit write xs n h) _

theorem carrierTokens_bits_le (number : A ≃ Fin (Fintype.card A)) (U : Finset A) :
    (writeList unary (carrierTokens number U)).length ≤
      Fintype.card A + 1 + Fintype.card A ^ 2 := by
  have hlen : (carrierTokens number U).length ≤ Fintype.card A := by
    simpa [carrierTokens] using Finset.card_le_univ U
  have htok : ∀ a ∈ carrierTokens number U, (unary a).length ≤ Fintype.card A := by
    intro n hn
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hn
    simp [unary, (number a).isLt]
  apply (writeList_length_limit unary _ _ htok).trans
  rw [pow_two]
  exact Nat.add_le_add (Nat.add_le_add_right hlen 1) (Nat.mul_le_mul_right _ hlen)

theorem closureChargeWord_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (U : Finset A) :
    closureChargeWord number w (writeList unary (carrierTokens number U)) =
      tokensClosed number w (carrierTokens number U) :: unary (U.card ^ m) := by
  simp only [closureChargeWord, boundedWordMap, carrierTokens_bits_le, ite_true]
  have h := readCounted_prefix readUnary_prefix (carrierTokens number U) []
  rw [List.append_nil] at h
  rw [h]
  simp [carrierTokens]


open ConsistencyTableWordsSpec

/-- The raw cap input has a counted list of masks followed by the original
frame record. Syntactically invalid words have an empty reply. -/
def capWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (input : Word) : Word :=
  (do
    let (C, tail) ← readCounted (readCounted readUnary) input
    let R ← readRecord tail
    pure (capRecordOutput number w R C) : Option Word).getD []

theorem capWord_exact (recordRoundTrip : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    capWord number w (capInput number S C) = capResult number S C := by
  simp only [capWord, capInput, capsWord_eq, readCounted_prefix (readCounted_prefix readUnary_prefix),
    frameWord, recordRoundTrip.1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.getD_some, capRecordOutput_exact]

def capAtWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (input : Word) : Word :=
  (do
    let (i, tail) ← readUnary input
    let (C, tail) ← readCounted readUnary tail
    let R ← readRecord tail
    pure (capAtRecordOutput number w R i C) : Option Word).getD []

theorem capAtWord_exact (recordRoundTrip : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable)
    (C : Finset (S.D x)) :
    capAtWord number w (capAtInput number S x C) = capAtResult number S x C := by
  simp only [capAtWord, capAtInput, List.append_assoc, readUnary_prefix, readCounted_prefix readUnary_prefix,
    frameWord, recordRoundTrip.1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.getD_some, capAtRecordOutput_exact]

def pinAtWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (input : Word) : Word :=
  (do
    let (i, tail) ← readUnary input
    let (a, tail) ← readUnary tail
    let R ← readRecord tail
    pure (pinAtRecordOutput number w R i a) : Option Word).getD []

theorem pinAtWord_exact (recordRoundTrip : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable)
    (a : S.D x) :
    pinAtWord number w (pinAtInput number S x a) = pinAtResult number S x a := by
  simp only [pinAtWord, pinAtInput, List.append_assoc, readUnary_prefix, frameWord, recordRoundTrip.1,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some, pinAtRecordOutput_exact]

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open FiniteDecisionSpec FrameEncodingSpec TimeModelSpec ExplicitCSPTablesSpec
open UniversalAlgebra

universe u v v'

noncomputable section ReindexTable

variable {X : Type v} {Y : Type v'} [LinearOrder X] [LinearOrder Y]
variable {D : Y → Type u} [∀ y, Fintype (D y)] [∀ y, DecidableEq (D y)]
variable (f : X ↪o Y)

private abbrev mapScope (p : Finset X) : Finset Y := p.map f.toEmbedding

private def scopeEquiv (p : Finset X) : p ≃o mapScope f p where
  toEquiv := Finset.equivMap f.toEmbedding p
  map_rel_iff' := f.le_iff_le

private def rowEquiv (p : Finset X) : ScopeTuple (D ∘ f) p ≃ ScopeTuple D (mapScope f p) :=
  Equiv.piCongrLeft (fun i : mapScope f p => D i.val) (scopeEquiv f p).toEquiv

local instance : ∀ x, Fintype ((D ∘ f) x) := fun x => inferInstanceAs (Fintype (D (f x)))
local instance : ∀ x, DecidableEq ((D ∘ f) x) := fun x => inferInstanceAs (DecidableEq (D (f x)))

private abbrev mapTable (T : ExplicitTable (D ∘ f)) : ExplicitTable D :=
  ⟨mapScope f T.scope, T.rows.map (rowEquiv f T.scope).toEmbedding⟩

omit [∀ y, Fintype (D y)] [∀ y, DecidableEq (D y)] in
private theorem mapTable_injective : Function.Injective (mapTable (D := D) f) := by
  rintro ⟨p, P⟩ ⟨q, Q⟩ h
  have hs : p = q := Finset.map_injective _ (congrArg ExplicitTable.scope h)
  subst q
  have hr := (ExplicitTable.mk.injEq _ _ _ _ |>.mp h).2.eq
  exact congrArg (ExplicitTable.mk p) (Finset.map_injective _ hr)

private theorem mapScope_subset {p q : Finset X} (h : p ⊆ q) :
    mapScope f p ⊆ mapScope f q := Finset.map_subset_map.mpr h

private theorem mapScope_erase (p : Finset X) (x : X) :
    mapScope f (p.erase x) = (mapScope f p).erase (f x) := by
  exact Finset.map_erase f.toEmbedding p x

omit [∀ y, Fintype (D y)] [∀ y, DecidableEq (D y)] in
private theorem restrict_rowEquiv {p q : Finset X} (h : p ⊆ q)
    (r : ScopeTuple (D ∘ f) q) :
    rowEquiv f p (Table.restrictTupleSpec h r) =
      Table.restrictTupleSpec (mapScope_subset f h) (rowEquiv f q r) := by
  funext j
  obtain ⟨i, rfl⟩ := (scopeEquiv f p).surjective j
  have eval (s : Finset X) (a : s) (t : ScopeTuple (D ∘ f) s) :
      rowEquiv f s t (scopeEquiv f s a) = t a := by
    change (rowEquiv f s).symm (rowEquiv f s t) a = t a
    simp
  rw [eval]
  exact (eval q ⟨i.val, h i.property⟩ r).symm

omit [∀ y, Fintype (D y)] in
private theorem mapTable_project (T : ExplicitTable (D ∘ f)) (p : Finset X) (h : p ⊆ T.scope) :
    mapTable f (project T p h) = project (mapTable f T) (mapScope f p) (mapScope_subset f h) := by
  unfold mapTable project
  congr 1
  ext r
  obtain ⟨r, rfl⟩ := (rowEquiv f p).surjective r
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rowEquiv f T.scope s, by simpa using hs, (restrict_rowEquiv f h s).symm⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨s, rfl⟩ := (rowEquiv f T.scope).surjective s
    rw [← restrict_rowEquiv f h s] at he
    exact ⟨s, by simpa using hs, (rowEquiv f p).injective he⟩

private theorem mapTable_cylinder (T : ExplicitTable (D ∘ f)) (q : Finset X) (h : T.scope ⊆ q) :
    mapTable f (cylinder T q h) = cylinder (mapTable f T) (mapScope f q) (mapScope_subset f h) := by
  unfold mapTable cylinder
  congr 1
  ext r
  obtain ⟨r, rfl⟩ := (rowEquiv f q).surjective r
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
    Finset.mem_univ, true_and, ← restrict_rowEquiv f h r]

private theorem mapTable_supportTest (T : ExplicitTable (D ∘ f)) (p : Finset X) (h : p ⊆ T.scope) :
    supportTest (mapTable f T) (mapScope f p) (mapScope_subset f h) ↔ supportTest T p h := by
  unfold supportTest
  have scope : (project T p h).scope ⊆ T.scope := h
  have mapCylinder := mapTable_cylinder f (project T p h) T.scope scope
  have mapProject := mapTable_project f T p h
  have extend {R Q : ExplicitTable D} {q : Finset Y}
      (eq : R = Q) (hR : R.scope ⊆ q) (hQ : Q.scope ⊆ q) :
      cylinder R q hR = cylinder Q q hQ := by subst Q; rfl
  have eq := mapCylinder.trans (extend mapProject _ (mapScope_subset f h))
  have rows : (mapTable f (cylinder (project T p h) T.scope h)).rows =
      (cylinder (project (mapTable f T) (mapScope f p) (mapScope_subset f h))
        (mapScope f T.scope) (mapScope_subset f h)).rows :=
    (ExplicitTable.mk.injEq _ _ _ _ |>.mp eq).2.eq
  rw [← rows]
  exact (Finset.map_injective _).eq_iff

private theorem mapScope_essential (T : ExplicitTable (D ∘ f)) :
    mapScope f (essentialScope T) = essentialScope (mapTable f T) := by
  ext y
  simp only [essentialScope, Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, htest⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    have test := mapTable_supportTest f T _ (Finset.erase_subset x T.scope)
    have scope := mapScope_erase f T.scope x
    have changeScope {p q : Finset Y} (eq : p = q)
        (hp : p ⊆ (mapTable f T).scope) (hq : q ⊆ (mapTable f T).scope) :
        supportTest (mapTable f T) p hp ↔ supportTest (mapTable f T) q hq := by
      subst q
      rfl
    exact fun hs => htest <| test.mp <| (changeScope scope _ _).mpr hs
  · rintro ⟨hy, htest⟩
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have test := mapTable_supportTest f T _ (Finset.erase_subset x T.scope)
    have scope := mapScope_erase f T.scope x
    have changeScope {p q : Finset Y} (eq : p = q)
        (hp : p ⊆ (mapTable f T).scope) (hq : q ⊆ (mapTable f T).scope) :
        supportTest (mapTable f T) p hp ↔ supportTest (mapTable f T) q hq := by
      subst q
      rfl
    exact fun hs => htest <| (changeScope scope _ _).mp <| test.mpr hs

private theorem mapTable_normalize (T : ExplicitTable (D ∘ f)) :
    mapTable f (ExplicitCSPTablesSpec.normalize T) = ExplicitCSPTablesSpec.normalize (mapTable f T) := by
  unfold ExplicitCSPTablesSpec.normalize
  have changeScope {p q : Finset Y} (eq : p = q)
      (hp : p ⊆ (mapTable f T).scope) (hq : q ⊆ (mapTable f T).scope) :
      project (mapTable f T) p hp = project (mapTable f T) q hq := by subst q; rfl
  exact (mapTable_project f T _ (Finset.filter_subset _ _)).trans
    (changeScope (mapScope_essential f T) _ _)

omit [∀ y, DecidableEq (D y)] in
private theorem mapTable_isFull (T : ExplicitTable (D ∘ f)) : isFull (mapTable f T) ↔ isFull T := by
  unfold isFull mapTable
  constructor
  · intro h
    ext r
    have hr : rowEquiv f T.scope r ∈ (Finset.univ : Finset (ScopeTuple D (mapScope f T.scope))) :=
      Finset.mem_univ _
    rw [← h] at hr
    simpa using hr
  · intro h
    simp [h]

omit [∀ y, Fintype (D y)] [∀ y, DecidableEq (D y)] in
private theorem rowEquiv_coordinate (p : Finset X) (r : ScopeTuple (D ∘ f) p) (i : p) :
    rowEquiv f p r (scopeEquiv f p i) = r i := by
  change (rowEquiv f p).symm (rowEquiv f p r) i = r i
  simp

omit [∀ y, Fintype (D y)] [∀ y, DecidableEq (D y)] in
private theorem rowEquiv_operations {m : Nat} (op : DomainOperations D m) (p : Finset X)
    (as : Fin m → ScopeTuple (D ∘ f) p) :
    rowEquiv f p (fun i => op (f i.val) (fun j => as j i)) =
      fun i => op i.val (fun j => rowEquiv f p (as j) i) := by
  funext i
  obtain ⟨i, rfl⟩ := (scopeEquiv f p).surjective i
  rw [rowEquiv_coordinate]
  congr 1
  funext j
  exact (rowEquiv_coordinate f p (as j) i).symm

omit [∀ y, Fintype (D y)] [∀ y, DecidableEq (D y)] in
private theorem mapTable_closedRows {m : Nat} (op : DomainOperations D m) (P : ExplicitTable (D ∘ f)) :
    closedRows op (mapTable f P) ↔ closedRows (fun x => op (f x)) P := by
  let g := rowEquiv (D := D) f P.scope
  have mem (r : ScopeTuple (D ∘ f) P.scope) : g r ∈ (mapTable f P).rows ↔ r ∈ P.rows :=
    by simp only [mapTable, Finset.mem_map_equiv, ← show rowEquiv f P.scope = g from rfl,
      Equiv.symm_apply_apply]
  constructor
  · intro h a ha
    exact (mem _).mp (by
      change rowEquiv f P.scope _ ∈ _
      rw [rowEquiv_operations f op]
      exact h (fun j => g (a j)) (fun j => (mem _).mpr (ha j)))
  · intro h a ha
    let b := fun j => g.symm (a j)
    have eq (j : Fin m) : g (b j) = a j := g.apply_symm_apply _
    have hb (j : Fin m) : b j ∈ P.rows := (mem _).mp (eq j ▸ ha j)
    have hout := (mem _).mpr (h b hb)
    change rowEquiv f P.scope _ ∈ _ at hout
    rw [rowEquiv_operations f op] at hout
    simpa only [show rowEquiv f P.scope = g from rfl, eq] using hout

/-- Reindexing the columns of a table along an increasing embedding commutes with
strict weakening, dummy-coordinate normalization and omission of full tables. -/
private theorem mapTable_weakenings {m : Nat} (op : DomainOperations D m) (P : ExplicitTable (D ∘ f)) :
    weakenings op (mapTable f P) = (weakenings (fun x => op (f x)) P).map ⟨mapTable f, mapTable_injective f⟩ := by
  have strict (R : Finset (ScopeTuple (D ∘ f) P.scope)) :
      R.map (rowEquiv f P.scope).toEmbedding ∈ strictRows op (mapTable f P) ↔
        R ∈ strictRows (fun x => op (f x)) P := by
    change (_ ∈ strictRows op (mapTable f P)) ↔ _
    rw [strictRows, strictRows, Finset.mem_filter, Finset.mem_filter]
    rw [compatibleRows, compatibleRows, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_powerset, Finset.subset_univ, true_and]
    exact and_congr (mapTable_closedRows f op ⟨P.scope, R⟩) (Finset.map_ssubset_map)
  ext Q
  simp only [weakenings, Finset.mem_map, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨R, hR, rfl⟩, full⟩
    let g := rowEquiv (D := D) f P.scope
    obtain ⟨R, rfl⟩ : ∃ R' : Finset (ScopeTuple (D ∘ f) P.scope), R'.map g.toEmbedding = R := by
      refine ⟨R.map g.symm.toEmbedding, ?_⟩
      ext a
      change a ∈ (R.map g.symm.toEmbedding).map g.toEmbedding ↔ a ∈ R
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    have norm := mapTable_normalize f (⟨P.scope, R⟩ : ExplicitTable (D ∘ f))
    exact ⟨_, ⟨⟨R, (strict R).mp hR, rfl⟩,
      fun h => full (norm ▸ (mapTable_isFull f _).mpr h)⟩, norm⟩
  · rintro ⟨_, ⟨⟨R, hR, rfl⟩, full⟩, rfl⟩
    exact ⟨⟨R.map (rowEquiv f P.scope).toEmbedding, (strict R).mpr hR,
      (mapTable_normalize f (⟨P.scope, R⟩ : ExplicitTable (D ∘ f))).symm⟩,
      fun h => full ((mapTable_isFull f _).mp h)⟩

end ReindexTable

noncomputable section CompactTable

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Canonical table data on exactly its own columns. This remains a finite type
for fixed arity and carrier, including nullary and empty tables. -/
private structure CompactTable (w : (Fin m → A) → A) (n : Nat) where
  domains : Fin n → Finset A
  closed : ∀ x, Frame.operationClosed (w := w) (domains x)
  rows : Finset (ScopeTuple (Domains domains) Finset.univ)

private abbrev CompactTable.toFrame {n : Nat} (P : CompactTable w n) : Frame.{u,0} w :=
  ⟨Fin n, inferInstance, inferInstance, P.domains, fun x => (P.closed x).subuniverse,
    [⟨Finset.univ, P.rows⟩]⟩

private abbrev compactify (S : Frame.{u,0} w) (T : ExplicitTable S.D) : CompactTable w T.scope.card :=
  let f := T.scope.orderEmbOfFin rfl
  have scope : mapScope f Finset.univ = T.scope := Finset.map_orderEmbOfFin_univ _ _
  ⟨fun x => S.domains (f x), fun x input => (S.operations (f x) input).property,
    (scope.symm ▸ T.rows : Finset (ScopeTuple S.D (mapScope f Finset.univ))).map (rowEquiv (D := S.D) f Finset.univ).symm.toEmbedding⟩

private abbrev liftEmbedding (S : Frame.{u,0} w) (T : ExplicitTable S.D) :
    ExplicitTable (compactify S T).toFrame.D ↪ ExplicitTable S.D :=
  ⟨mapTable (D := S.D) (T.scope.orderEmbOfFin rfl), mapTable_injective _⟩

private theorem lift_compact (S : Frame.{u,0} w) (T : ExplicitTable S.D) :
    liftEmbedding S T ⟨Finset.univ, (compactify S T).rows⟩ = T := by
  obtain ⟨p, P⟩ := T
  change ExplicitTable.mk _ _ = ExplicitTable.mk p P
  have hs : mapScope (p.orderEmbOfFin rfl) Finset.univ = p :=
    Finset.map_orderEmbOfFin_univ _ _
  apply (ExplicitTable.mk.injEq _ _ _ _).mpr
  refine ⟨hs, ?_⟩
  let D := S.D
  let f := p.orderEmbOfFin rfl
  let g := rowEquiv (D := D) f Finset.univ
  let p' := mapScope f Finset.univ
  let P' : Finset (ScopeTuple D p') :=
    Eq.ndrec (motive := fun q => Finset (ScopeTuple D q)) P hs.symm
  have eq : P' = (P'.map g.symm.toEmbedding).map g.toEmbedding := by
    ext r
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  change HEq ((P'.map g.symm.toEmbedding).map g.toEmbedding) P
  rw [← eq]
  exact (eqRec_heq (φ := fun q => Finset (ScopeTuple D q)) hs.symm P)

private theorem compact_weakenings (S : Frame.{u,0} w) (T : ExplicitTable S.D) :
    weakenings S.operations T =
      (weakenings (compactify S T).toFrame.operations ⟨Finset.univ, (compactify S T).rows⟩).map
        (liftEmbedding S T) := by
  calc
    weakenings S.operations T = weakenings S.operations
        (liftEmbedding S T ⟨Finset.univ, (compactify S T).rows⟩) :=
      congrArg (weakenings S.operations) (lift_compact S T).symm
    _ = _ := by
      exact mapTable_weakenings (T.scope.orderEmbOfFin rfl) S.operations
        ⟨Finset.univ, (compactify S T).rows⟩

private theorem mapped_rowKey (S : Frame.{u,0} w) (T : ExplicitTable S.D)
    (P : ExplicitTable (compactify S T).toFrame.D) (r : ScopeTuple (compactify S T).toFrame.D P.scope) :
    rowKey (rowEquiv (D := S.D) (T.scope.orderEmbOfFin rfl) P.scope r) = rowKey r := by
  let f := T.scope.orderEmbOfFin rfl
  let e := scopeEquiv f P.scope
  have sorted : (Finset.univ.sort (· ≤ ·)).map e = Finset.univ.sort (· ≤ ·) := by
    have eq := Finset.map_sort e.toEquiv.toEmbedding Finset.univ (· ≤ ·) (· ≤ ·)
      (fun a _ b _ => e.le_iff_le.symm)
    rw [Finset.map_univ_equiv] at eq
    exact eq
  unfold rowKey
  rw [← sorted, List.map_map]
  apply List.map_congr_left
  intro i _
  exact congrArg Subtype.val (rowEquiv_coordinate (D := S.D) f P.scope r i)

private theorem lifted_keys (S : Frame.{u,0} w) (T : ExplicitTable S.D)
    (P : ExplicitTable (compactify S T).toFrame.D) :
    (ofLex (tableKey (liftEmbedding S T P))).2 = (ofLex (tableKey P)).2 := by
  unfold tableKey
  simp only [ofLex_toLex]
  congr 1
  ext row
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, hr'⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
    exact ⟨q, hq, (mapped_rowKey S T P q).symm.trans hr'⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, Finset.mem_map.mpr ⟨r, hr, rfl⟩, mapped_rowKey S T P r⟩

private def encodeTable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨T.scope.sort.map S.vars.idxOf, (ofLex (tableKey T)).2.map (List.map fun a => (number a).val)⟩

private def encodeDomain (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) : List Nat := (S.values x).map fun a => (number a.val).val

private theorem frame_vars_fin (n : Nat) : (Finset.univ : Finset (Fin n)).sort = List.finRange n := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Finset.pairwise_sort _ _
  · exact List.pairwise_le_finRange n
  · apply List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange n) |>.mpr
    intro i
    simp

private theorem compact_vars {n : Nat} (P : CompactTable w n) :
    P.toFrame.vars = List.finRange n := frame_vars_fin n

private theorem compact_idx {n : Nat} (P : CompactTable w n) (i : Fin n) :
    P.toFrame.vars.idxOf i = i.val := by rw [compact_vars, List.idxOf_finRange]

private def compactRecord (R : FrameRecord) (T : TableRecord) : FrameRecord :=
  ⟨T.scope.map (fun i => R.domains[i]?.getD []), [⟨List.range T.scope.length, T.rows⟩]⟩

private theorem compactRecord_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) :
    compactRecord (recordOf number S) (encodeTable number S T) = recordOf number (compactify S T).toFrame := by
  let f := T.scope.orderEmbOfFin rfl
  let C := compactify S T
  have columns : (List.finRange T.scope.card).map f = T.scope.sort :=
    Finset.listMap_orderEmbOfFin_finRange _ _
  apply (FrameRecord.mk.injEq _ _ _ _).mpr
  constructor
  · change (T.scope.sort.map S.vars.idxOf).map (fun i =>
        ((S.vars.map (encodeDomain number S))[i]?).getD []) = C.toFrame.vars.map (encodeDomain number C.toFrame)
    rw [← columns, compact_vars, List.map_map, List.map_map]
    apply List.map_congr_left
    intro x _
    have mem : f x ∈ S.vars := by simp [Frame.vars]
    change ((S.vars.map (encodeDomain number S))[S.vars.idxOf (f x)]?).getD [] = _
    rw [List.getElem?_map, List.getElem?_idxOf mem]
    rfl
  · change [⟨List.range (T.scope.sort.map S.vars.idxOf).length,
      (ofLex (tableKey T)).2.map (List.map fun a => (number a).val)⟩] =
      [encodeTable number C.toFrame ⟨Finset.univ, C.rows⟩]
    simp only [List.length_map, Finset.length_sort, List.cons.injEq, and_true]
    apply (TableRecord.mk.injEq _ _ _ _).mpr
    constructor
    · change List.range _ = (Finset.univ : Finset (Fin T.scope.card)).sort.map C.toFrame.vars.idxOf
      rw [frame_vars_fin]
      simp [compact_idx]
    · apply congrArg (List.map (List.map fun a => (number a).val))
      exact (congrArg (fun Q : ExplicitTable S.D => (ofLex (tableKey Q)).2)
        (lift_compact S T).symm).trans (lifted_keys S T _)

private instance compactTableFintype (n : Nat) : Fintype (CompactTable w n) := by
  classical
  let D := { d : Fin n → Finset A // ∀ x, Frame.operationClosed (w := w) (d x) }
  let V (d : D) := Finset (ScopeTuple (Domains d.val) Finset.univ)
  exact Fintype.ofEquiv (Σ d : D, V d) {
    toFun := fun ⟨d, rows⟩ => ⟨d.val, d.property, rows⟩
    invFun := fun ⟨d, h, rows⟩ => ⟨⟨d, h⟩, rows⟩
    left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
    right_inv := by rintro ⟨_, _, _⟩; rfl
  }

private abbrev CompactTables (w : (Fin m → A) → A) (k : Nat) :=
  Σ n : Fin (k + 1), CompactTable w n.val

private theorem encodeDomain_has (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) (a : A) :
    (number a).val ∈ encodeDomain number S x ↔ a ∈ S.domains x := by
  unfold encodeDomain Frame.values
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and, Fin.val_inj, number.injective.eq_iff]
  exact ⟨fun ⟨b, h⟩ => h ▸ b.property, fun h => ⟨⟨a, h⟩, rfl⟩⟩

private theorem compactRecord_injective (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    Function.Injective (fun P : CompactTables w k => recordOf number P.2.toFrame) := by
  rintro ⟨n, P⟩ ⟨l, Q⟩ h
  have domainKeys := congrArg FrameRecord.domains h
  have length := congrArg List.length domainKeys
  change (P.toFrame.vars.map (encodeDomain number P.toFrame)).length =
    (Q.toFrame.vars.map (encodeDomain number Q.toFrame)).length at length
  simp only [compact_vars, List.length_map, List.length_finRange] at length
  have e : n = l := Fin.ext length
  subst l
  obtain ⟨d, hd, rows⟩ := P
  obtain ⟨e, he, rows'⟩ := Q
  let P : CompactTable w n.val := ⟨d, hd, rows⟩
  let Q : CompactTable w n.val := ⟨e, he, rows'⟩
  change P.toFrame.vars.map (encodeDomain number P.toFrame) =
      Q.toFrame.vars.map (encodeDomain number Q.toFrame) at domainKeys
  rw [compact_vars, compact_vars] at domainKeys
  have domains : d = e := by
    funext i
    have hi := List.map_inj_left.mp domainKeys i (List.mem_finRange i)
    apply Finset.ext
    intro a
    exact (encodeDomain_has number P.toFrame i a).symm.trans
      ((congrArg (fun l : List Nat => (number a).val ∈ l) hi).to_iff.trans
        (encodeDomain_has number Q.toFrame i a))
  subst e
  have keys := congrArg FrameRecord.tables h
  change [encodeTable number P.toFrame ⟨Finset.univ, rows⟩] =
    [encodeTable number Q.toFrame ⟨Finset.univ, rows'⟩] at keys
  have vals := congrArg TableRecord.rows (List.cons.inj keys).1
  have tokenInj : Function.Injective (List.map fun a => (number a).val) :=
    List.map_injective_iff.mpr (Fin.val_injective.comp number.injective)
  have eq := (List.map_injective_iff.mpr tokenInj) vals
  have table : (⟨Finset.univ, rows⟩ : ExplicitTable (Domains d)) = ⟨Finset.univ, rows'⟩ := by
    apply tableKey_injective
    apply ofLex.injective
    exact Prod.ext rfl eq
  have rEq := (ExplicitTable.mk.injEq _ _ _ _ |>.mp table).2.eq
  subst rows'
  rfl

private def compactLimit (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) : Nat :=
  Finset.univ.sup (fun P : CompactTables w k => (frameWord number P.2.toFrame).length)

private def weakenSmall (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word := by
  classical
  exact if h : ∃ P : CompactTables w k, frameWord number P.2.toFrame = input then
    frameWord number (allWeakened (Classical.choose h).2.toFrame)
  else []

private theorem weakenSmall_exact (hrec : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) (P : CompactTables w k) :
    weakenSmall number w k (frameWord number P.2.toFrame) =
      frameWord number (allWeakened P.2.toFrame) := by
  unfold weakenSmall
  have h : ∃ Q : CompactTables w k, frameWord number Q.2.toFrame = frameWord number P.2.toFrame := ⟨P, rfl⟩
  rw [dite_eq_left h]
  have eq := congrArg readRecord (Classical.choose_spec h)
  simp only [frameWord, hrec.1, Option.some.injEq] at eq
  exact congrArg (fun Q : CompactTables w k => frameWord number (allWeakened Q.2.toFrame))
    (compactRecord_injective number k eq)

private theorem weakenSmall_oversize (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word)
    (oversize : compactLimit number w k < input.length) : weakenSmall number w k input = [] := by
  unfold weakenSmall
  apply dite_eq_right
  rintro ⟨P, rfl⟩
  exact (not_lt_of_ge (Finset.le_sup (f := fun Q : CompactTables w k =>
    (frameWord number Q.2.toFrame).length) (Finset.mem_univ P))) oversize

private def liftRecord (original P : TableRecord) : TableRecord :=
  ⟨P.scope.map (fun i => original.scope[i]?.getD 0), P.rows⟩

private theorem liftRecord_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (P : ExplicitTable (compactify S T).toFrame.D) :
    liftRecord (encodeTable number S T) (encodeTable number (compactify S T).toFrame P) =
      encodeTable number S (liftEmbedding S T P) := by
  let f := T.scope.orderEmbOfFin rfl
  let C := compactify S T
  have sorted : P.scope.sort.map f = (mapScope f P.scope).sort :=
    Finset.map_sort f.toEmbedding P.scope (· ≤ ·) (· ≤ ·) (fun x _ y _ => f.le_iff_le.symm)
  apply (TableRecord.mk.injEq _ _ _ _).mpr
  constructor
  · change (P.scope.sort.map C.toFrame.vars.idxOf).map
      (fun i => ((T.scope.sort.map S.vars.idxOf)[i]?).getD 0) =
      (mapScope f P.scope).sort.map S.vars.idxOf
    rw [← sorted, List.map_map, List.map_map]
    apply List.map_congr_left
    intro x _
    change ((T.scope.sort.map S.vars.idxOf)[C.toFrame.vars.idxOf x]?).getD 0 = S.vars.idxOf (f x)
    have position : x.val < T.scope.sort.length := by simp
    rw [compact_idx, List.getElem?_map, List.getElem?_eq_getElem position]
    rw [Finset.orderEmbOfFin_apply]
    rfl
  · exact congrArg (List.map (List.map fun a => (number a).val)) (lifted_keys S T P).symm

private def weakenRecordTable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (R : FrameRecord) (T : TableRecord) : List TableRecord :=
  ((readRecord (weakenSmall number w k (writeRecord (compactRecord R T)))).map
    (fun answer => answer.tables.map (liftRecord T))).getD []

private theorem weakenRecordTable_exact (hrec : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) (S : Frame.{u,0} w) (T : ExplicitTable S.D)
    (hT : T.scope.card ≤ k) :
    (weakenRecordTable number w k (recordOf number S) (encodeTable number S T)).toFinset =
      (weakenings S.operations T).image (encodeTable number S) := by
  let compact : CompactTables w k := ⟨⟨T.scope.card, Nat.lt_succ_of_le hT⟩, compactify S T⟩
  unfold weakenRecordTable
  rw [compactRecord_exact]
  change (((readRecord (weakenSmall number w k (frameWord number compact.2.toFrame))).map
    (fun result => result.tables.map (liftRecord (encodeTable number S T)))).getD []).toFinset = _
  rw [weakenSmall_exact hrec, frameWord, hrec.1]
  simp only [Option.map_some, Option.getD_some]
  let C := (compactify S T).toFrame
  let source : ExplicitTable C.D := ⟨Finset.univ, (compactify S T).rows⟩
  let nextTables := (occurrenceOrder (U := C.domains)).list (replaceAll C.operations [source])
  change ((nextTables.map (encodeTable number C)).map
    (liftRecord (encodeTable number S T))).toFinset = _
  have aligned : nextTables.map (liftRecord (encodeTable number S T) ∘ encodeTable number C) =
      nextTables.map (fun P => encodeTable number S (liftEmbedding S T P)) :=
    List.map_congr_left (fun P _ => liftRecord_exact number S T P)
  rw [List.map_map, aligned]
  have member (P : ExplicitTable C.D) : P ∈ nextTables ↔ P ∈ weakenings C.operations source := by
    unfold nextTables occurrenceOrder
    rw [mem_orderedBy]
    simp [replaceAll]
  rw [compact_weakenings S T]
  ext R
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, member, Finset.mem_map]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨liftEmbedding S T P, ⟨P, hP, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P, hP, rfl⟩

omit [Fintype A] [LinearOrder A] in
private theorem ordinal_strictMono (S : Frame.{u,0} w) : StrictMono S.vars.idxOf := by
  intro x y hxy
  let e := (Finset.univ : Finset S.Variable).orderIsoOfFin rfl
  have less := e.symm.strictMono (show (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset S.Variable)) <
      ⟨y, Finset.mem_univ y⟩ from hxy)
  change ((e.symm ⟨x, _⟩).val : Nat) < (e.symm ⟨y, _⟩).val at less
  simpa only [e, Finset.orderIsoOfFin_symm_apply, Frame.vars] using less

private def carrierRank : A ↪o Nat :=
  (Fintype.orderIsoFinOfCardEq A rfl).symm.toOrderEmbedding.trans
    ⟨⟨Fin.val, Fin.val_injective⟩, Iff.rfl⟩

private def tokenRank (number : A ≃ Fin (Fintype.card A)) (i : Nat) : Nat :=
  if hi : i < Fintype.card A then carrierRank (number.symm ⟨i, hi⟩) else i

private theorem tokenRank_exact (number : A ≃ Fin (Fintype.card A)) (a : A) :
    tokenRank number (number a).val = carrierRank a := by
  unfold tokenRank
  rw [dite_eq_left (number a).isLt]
  exact congrArg carrierRank (number.symm_apply_apply a)

private theorem tokenRank_injective (number : A ≃ Fin (Fintype.card A)) :
    Function.Injective (tokenRank number) := by
  intro i j eq
  by_cases hi : i < Fintype.card A <;> by_cases hj : j < Fintype.card A
  · simp only [tokenRank, dite_eq_left hi, dite_eq_left hj] at eq
    exact congrArg Fin.val (number.symm.injective (carrierRank.injective eq))
  · have bound : carrierRank (number.symm ⟨i, hi⟩) < Fintype.card A :=
      ((Fintype.orderIsoFinOfCardEq A rfl).symm (number.symm ⟨i, hi⟩)).isLt
    simp only [tokenRank, dite_eq_left hi, dite_eq_right hj] at eq
    rw [eq] at bound
    exact (hj bound).elim
  · have bound : carrierRank (number.symm ⟨j, hj⟩) < Fintype.card A :=
      ((Fintype.orderIsoFinOfCardEq A rfl).symm (number.symm ⟨j, hj⟩)).isLt
    simp only [tokenRank, dite_eq_left hj, dite_eq_right hi] at eq
    rw [← eq] at bound
    exact (hi bound).elim
  · simpa only [tokenRank, dite_eq_right hi, dite_eq_right hj] using eq

private def recordOrderKey (number : A ≃ Fin (Fintype.card A)) (T : TableRecord) :
    List Nat ×ₗ List (List Nat) :=
  toLex (T.scope, T.rows.map (List.map (tokenRank number)))

private theorem recordOrderKey_injective (number : A ≃ Fin (Fintype.card A)) :
    Function.Injective (recordOrderKey number) := by
  intro P Q eq
  apply (TableRecord.mk.injEq _ _ _ _).mpr
  refine ⟨congrArg (fun p => (ofLex p).1) eq, ?_⟩
  exact (List.map_injective_iff.mpr (List.map_injective_iff.mpr (tokenRank_injective number)))
    (congrArg (fun p => (ofLex p).2) eq)

private theorem map_lt_of_lt {X Y : Type*} [LinearOrder X] [LinearOrder Y] {f : X → Y}
    (monotone : StrictMono f) : StrictMono (List.map f) := by
  intro xs ys h
  change List.Lex (· < ·) xs ys at h
  induction h with
  | nil => exact List.Lex.nil
  | cons _ ih => exact List.Lex.cons ih
  | rel h => exact List.Lex.rel (monotone h)

private theorem encodeTable_order (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P Q : ExplicitTable S.D) :
    recordOrderKey number (encodeTable number S P) ≤ recordOrderKey number (encodeTable number S Q) ↔
      tableKey P ≤ tableKey Q := by
  have scope := map_lt_of_lt (ordinal_strictMono S)
  have rows := map_lt_of_lt (map_lt_of_lt (carrierRank (A := A)).strictMono)
  have rankRows (L : List (List A)) :
      (L.map (List.map fun a => (number a).val)).map (List.map (tokenRank number)) =
        L.map (List.map (carrierRank : A ↪o Nat)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row _
    change (row.map fun a => (number a).val).map (tokenRank number) = _
    rw [List.map_map]
    simp only [Function.comp_def, tokenRank_exact]
  simp only [Prod.Lex.le_iff, recordOrderKey, ofLex_toLex, encodeTable, rankRows]
  rw [scope.lt_iff_lt, scope.injective.eq_iff, rows.le_iff_le]
  rfl

private theorem encodeTable_injective (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    Function.Injective (encodeTable number S) := by
  intro P Q eq
  apply tableKey_injective
  exact le_antisymm ((encodeTable_order number S P Q).mp (le_of_eq (congrArg (recordOrderKey number) eq)))
    ((encodeTable_order number S Q P).mp (le_of_eq (congrArg (recordOrderKey number) eq.symm)))

private def sortRecords (number : A ≃ Fin (Fintype.card A)) (tables : List TableRecord) : List TableRecord :=
  orderedBy (recordOrderKey number) (recordOrderKey_injective number) tables.toFinset

private def weakenRecord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (R : FrameRecord) : FrameRecord :=
  ⟨R.domains, sortRecords number (R.tables.flatMap (weakenRecordTable number w k R))⟩

private theorem weakenRecord_exact (hrec : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) (S : Frame.{u,0} w)
    (bound : arityBounded k S) :
    weakenRecord number w k (recordOf number S) = recordOf number (allWeakened S) := by
  let pool := replaceAll S.operations S.tables
  let encode := encodeTable number S
  let expand := weakenRecordTable number w k (recordOf number S)
  let candidates := (S.tables.map encode).flatMap expand
  let emb : ExplicitTable S.D ↪ TableRecord := ⟨encode, encodeTable_injective number S⟩
  have hset : pool.map emb = candidates.toFinset := by
    ext R
    simp only [pool, replaceAll, Finset.mem_map, Finset.mem_biUnion, List.mem_toFinset,
      candidates, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨P, ⟨T, hT, hm⟩, rfl⟩
      refine ⟨encode T, ⟨T, hT, rfl⟩, List.mem_toFinset.mp ?_⟩
      have eq : (expand (encode T)).toFinset = (weakenings S.operations T).image encode :=
        weakenRecordTable_exact hrec number k S T (bound T hT)
      rw [eq]
      exact Finset.mem_image.mpr ⟨P, hm, rfl⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, hm⟩
      have eq : (expand (encode T)).toFinset = (weakenings S.operations T).image encode :=
        weakenRecordTable_exact hrec number k S T (bound T hT)
      have member : R ∈ (weakenings S.operations T).image encode := by
        rw [← eq]
        exact List.mem_toFinset.mpr hm
      obtain ⟨P, hP, eq⟩ := Finset.mem_image.mp member
      exact ⟨P, ⟨T, hT, hP⟩, eq⟩
  apply (FrameRecord.mk.injEq _ _ _ _).mpr
  refine ⟨rfl, ?_⟩
  let : LinearOrder (ExplicitTable S.D) := LinearOrder.lift' tableKey tableKey_injective
  let : LinearOrder TableRecord := LinearOrder.lift' (recordOrderKey number) (recordOrderKey_injective number)
  change candidates.toFinset.sort (· ≤ ·) = (pool.sort (· ≤ ·)).map encode
  rw [← hset]
  exact (Finset.map_sort emb pool (· ≤ ·) (· ≤ ·)
    (fun P _ Q _ => (encodeTable_order number S P Q).symm)).symm

/-- The record-level weakening passes emit precisely the normalized, deduplicated
occurrences in the reference order. The bounded lookup applies only after
selecting the table's domain fields and renumbering its scope locally. -/
def weakenWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  ((readRecord input).map fun R => writeRecord (weakenRecord number w k R)).getD []

theorem weakenWord_exact (hrec : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) (S : Frame.{u,0} w)
    (bound : arityBounded k S) :
    weakenWord number w k (frameWord number S) = frameWord number (allWeakened S) := by
  simp only [weakenWord, frameWord, hrec.1, Option.map_some, Option.getD_some,
    weakenRecord_exact hrec number k S bound]

/-- On the selected domains and compact row data of one occurrence, both the
input and its weakening list range over a fixed finite table. The lookup
machine consumes every supplied bit and has a total oversized-input fallback. -/
private def weakenSmallRoutine (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) : OracleDriver.WordRoutine id id (weakenSmall number w k) := by
  have eq : boundedWordMap (compactLimit number w k) (weakenSmall number w k) =
      weakenSmall number w k := by
    funext input
    by_cases h : input.length ≤ compactLimit number w k
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (weakenSmall_oversize number k input (Nat.lt_of_not_ge h)).symm
  exact eq ▸ boundedWordMapRoutine _ _

private theorem work_transport {f g : Word → Word} (h : f = g)
    (r : OracleDriver.WordRoutine id id f) (input : Word) :
    (h ▸ r : OracleDriver.WordRoutine id id g).work input = r.work input := by
  subst g
  rfl

private theorem weakenSmallRoutine_work (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) :
    (weakenSmallRoutine number w k).work input = input.length + 1 := by
  unfold weakenSmallRoutine
  rw [work_transport]
  exact boundedWordMapRoutine_work _ _ _

end CompactTable

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open FrameEncodingSpec (frameWord recordOf writeRecord writeList)
open FiniteDecisionSpec
open TimeModelSpec (Word unary)
open Turing TM2.Stmt OracleDriver

namespace DomainOrdinal

universe u

private inductive Stack | input | ordinal | count | buffer | output
  deriving DecidableEq

private inductive Phase
  | index | outer | select | count (keep : Bool) | next (keep : Bool) | token (keep : Bool)
  | reverse | discard | cleanInput | cleanOrdinal | cleanCount
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .ordinal, .count, .buffer, .output}, fun x => by cases x <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.index, .outer, .select, .count false, .count true, .next false, .next true,
    .token false, .token true, .reverse, .discard, .cleanInput, .cleanOrdinal, .cleanCount},
    by intro x; cases x <;> first | (rename_i b; cases b <;> simp) | simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false
private def get (k : Stack) (yes no : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome yes no)
private def stash (keep : Bool) (next : Stmt) : Stmt :=
  if keep then push .buffer bit next else next

private def program : Phase → Stmt
  | .index => get .input
    (branch bit (push .ordinal (fun _ => true) (jump .index)) (jump .outer)) (jump .discard)
  | .outer => get .input (branch bit (jump .outer) (jump .select)) (jump .discard)
  | .select => get .ordinal (jump (.count false)) (jump (.count true))
  | .count keep => get .input (stash keep
      (branch bit (push .count (fun _ => true) (jump (.count keep))) (jump (.next keep))))
      (jump .discard)
  | .next keep => get .count (jump (.token keep))
      (if keep then jump .reverse else jump .select)
  | .token keep => get .input (stash keep
      (branch bit (jump (.token keep)) (jump (.next keep)))) (jump .discard)
  | .reverse => get .buffer (push .output bit (jump .reverse))
      (push .output (fun _ => true) (jump .cleanInput))
  | .discard => get .buffer (jump .discard) (jump .cleanInput)
  | .cleanInput => get .input (jump .cleanInput) (jump .cleanOrdinal)
  | .cleanOrdinal => get .ordinal (jump .cleanOrdinal) (jump .cleanCount)
  | .cleanCount => get .count (jump .cleanCount) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .index
  σ := Option Bool
  initialState := none
  m := program

private def tapes (i n c b o : Word) : Stack → Word
  | .input => i
  | .ordinal => n
  | .count => c
  | .buffer => b
  | .output => o

@[simp] private theorem set_input (i n c b o x : Word) :
    Function.update (tapes i n c b o) Stack.input x = tapes x n c b o := by
  funext s; cases s <;> rfl
@[simp] private theorem set_ordinal (i n c b o x : Word) :
    Function.update (tapes i n c b o) Stack.ordinal x = tapes i x c b o := by
  funext s; cases s <;> rfl
@[simp] private theorem set_count (i n c b o x : Word) :
    Function.update (tapes i n c b o) Stack.count x = tapes i n x b o := by
  funext s; cases s <;> rfl
@[simp] private theorem set_buffer (i n c b o x : Word) :
    Function.update (tapes i n c b o) Stack.buffer x = tapes i n c x o := by
  funext s; cases s <;> rfl
@[simp] private theorem set_output (i n c b o x : Word) :
    Function.update (tapes i n c b o) Stack.output x = tapes i n c b x := by
  funext s; cases s <;> rfl

private def cfg (p : Option Phase) (i n c b o : Word) : machine.Cfg :=
  ⟨p, none, tapes i n c b o⟩
private abbrev atPhase (p : Phase) := cfg (some p)
private abbrev stopped := cfg none [] [] [] []

private theorem init_eq (input : Word) : initList machine input = atPhase .index input [] [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext s
  cases s <;> rfl

private theorem halt_eq (output : Word) : haltList machine output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext s
  cases s <;> rfl

local macro "ordinal_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, get,
    bit, stash, finish, tapes] <;> rfl)

private def offset : Phase → Nat
  | .index => 8
  | .outer => 7
  | .select => 6
  | .count false => 5
  | .count true => 5
  | .next false => 7
  | .next true => 7
  | .token _ => 8
  | .reverse | .discard => 4
  | .cleanInput => 3
  | .cleanOrdinal => 2
  | .cleanCount => 1

private def budget (p : Phase) (i n c b : Word) : Nat :=
  8 * i.length + 3 * n.length + 3 * c.length + b.length + offset p

private def Cleared (p : Phase) (i n b : Word) : Prop :=
  match p with
  | .cleanInput => b = []
  | .cleanOrdinal => i = [] ∧ b = []
  | .cleanCount => i = [] ∧ n = [] ∧ b = []
  | _ => True

private theorem progress (p : Phase) (i n c b o : Word) (clean : Cleared p i n b) :
    (∃ out, machine.step (atPhase p i n c b o) = some (stopped out)) ∨
    ∃ p' i' n' c' b' o',
      machine.step (atPhase p i n c b o) = some (atPhase p' i' n' c' b' o') ∧
      Cleared p' i' n' b' ∧ budget p' i' n' c' b' < budget p i n c b := by
  cases p with
  | index =>
    cases i with
    | nil => exact .inr ⟨.discard, [], n, c, b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
    | cons bit i =>
      cases bit
      · exact .inr ⟨.outer, i, n, c, b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
      · exact .inr ⟨.index, i, true :: n, c, b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
  | outer =>
    cases i with
    | nil => exact .inr ⟨.discard, [], n, c, b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
    | cons bit i =>
      cases bit
      · exact .inr ⟨.select, i, n, c, b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
      · exact .inr ⟨.outer, i, n, c, b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
  | select =>
    cases n with
    | nil => exact .inr ⟨.count true, i, [], c, b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
    | cons bit n => exact .inr ⟨.count false, i, n, c, b, o, by ordinal_step, trivial,
        by simp [budget, offset]⟩
  | count keep =>
    cases i with
    | nil => refine .inr ⟨.discard, [], n, c, b, o, by ordinal_step, trivial, ?_⟩
             cases keep <;> simp [budget, offset]
    | cons bit i =>
      cases keep <;> cases bit
      · exact .inr ⟨.next false, i, n, c, b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
      · exact .inr ⟨.count false, i, n, true :: c, b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
      · exact .inr ⟨.next true, i, n, c, false :: b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
      · exact .inr ⟨.count true, i, n, true :: c, true :: b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
  | next keep =>
    cases keep <;> cases c
    · exact .inr ⟨.select, i, n, [], b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
    · rename_i bit c
      exact .inr ⟨.token false, i, n, c, b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
    · exact .inr ⟨.reverse, i, n, [], b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
    · rename_i bit c
      exact .inr ⟨.token true, i, n, c, b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
  | token keep =>
    cases i with
    | nil => exact .inr ⟨.discard, [], n, c, b, o, by ordinal_step, trivial, by simp [budget, offset]⟩
    | cons bit i =>
      cases keep <;> cases bit
      · exact .inr ⟨.next false, i, n, c, b, o, by ordinal_step, trivial,
          by simp [budget, offset]⟩
      · exact .inr ⟨.token false, i, n, c, b, o, by ordinal_step, trivial,
          by simp [budget, offset]⟩
      · exact .inr ⟨.next true, i, n, c, false :: b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
      · exact .inr ⟨.token true, i, n, c, true :: b, o, by ordinal_step, trivial,
          by simp [budget, offset]; omega⟩
  | reverse =>
    cases b with
    | nil => exact .inr ⟨.cleanInput, i, n, c, [], true :: o, by ordinal_step, rfl,
        by simp [budget, offset]⟩
    | cons bit b => exact .inr ⟨.reverse, i, n, c, b, bit :: o, by ordinal_step, trivial,
        by simp [budget, offset]⟩
  | discard =>
    cases b with
    | nil => exact .inr ⟨.cleanInput, i, n, c, [], o, by ordinal_step, rfl, by simp [budget, offset]⟩
    | cons bit b => exact .inr ⟨.discard, i, n, c, b, o, by ordinal_step, trivial,
        by simp [budget, offset]⟩
  | cleanInput =>
    cases i with
    | nil => exact .inr ⟨.cleanOrdinal, [], n, c, b, o, by ordinal_step, ⟨rfl, clean⟩,
        by simp [budget, offset]⟩
    | cons bit i => exact .inr ⟨.cleanInput, i, n, c, b, o, by ordinal_step, clean,
        by simp [budget, offset]⟩
  | cleanOrdinal =>
    cases n with
    | nil => exact .inr ⟨.cleanCount, i, [], c, b, o, by ordinal_step, ⟨clean.1, rfl, clean.2⟩,
        by simp [budget, offset]⟩
    | cons bit n => exact .inr ⟨.cleanOrdinal, i, n, c, b, o, by ordinal_step, clean,
        by simp [budget, offset]⟩
  | cleanCount =>
    cases c with
    | nil => obtain ⟨rfl, rfl, rfl⟩ := clean; exact .inl ⟨o, by ordinal_step⟩
    | cons bit c => exact .inr ⟨.cleanCount, i, n, c, b, o, by ordinal_step, clean,
        by simp [budget, offset]⟩

private theorem runsAux (p : Phase) (i n c b o : Word) (clean : Cleared p i n b) :
    ∃ out t, t ≤ budget p i n c b ∧ ExactRun machine.step (atPhase p i n c b o) (stopped out) t := by
  obtain ⟨out, step⟩ | ⟨q, i', n', c', b', o', step, clean', decrease⟩ := progress p i n c b o clean
  · exact ⟨out, 1, by cases p <;> first | (rename_i keep; cases keep <;> simp [budget, offset]) |
        simp [budget, offset], ExactRun.one step⟩
  · obtain ⟨out, t, ht, run⟩ := runsAux q i' n' c' b' o' clean'
    exact ⟨out, 1 + t, by omega, (ExactRun.one step).append run⟩
termination_by budget p i n c b

private theorem runs (input : Word) :
    ∃ out t, t ≤ 8 * input.length + 8 ∧ ExactRun machine.step (initList machine input) (haltList machine out) t := by
  simpa [init_eq, halt_eq, budget, offset] using runsAux .index input [] [] [] [] trivial

/-- Select an ordinal domain record, returning a success bit followed by its
counted word. The caller supplies an in-range ordinal on a canonical frame. -/
noncomputable def evaluate (input : Word) : Word := Classical.choose (runs input)

noncomputable def routine : WordRoutine id id evaluate where
  code.tm := machine
  code.inputAlphabet := Equiv.refl Bool
  code.outputAlphabet := Equiv.refl Bool
  code.time := 8 * Polynomial.X + 8
  code.outputsFun input := {
    steps := Classical.choose (Classical.choose_spec (runs input))
    evals_in_steps := by
      simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
      change ExactRun machine.step (initList machine input) (haltList machine (evaluate input)) _
      exact (Classical.choose_spec (Classical.choose_spec (runs input))).2
    steps_le_m := by
      simpa using (Classical.choose_spec (Classical.choose_spec (runs input))).1 }
  finiteAlphabet _ := by change Fintype Bool; infer_instance

private abbrev Reach := StateTransition.Reaches machine.step

private theorem reachStep {a b : machine.Cfg} (h : machine.step a = some b) : Reach a b :=
  Relation.ReflTransGen.single h

private theorem reachOfRun {a b : machine.Cfg} {t : Nat}
    (h : ExactRun machine.step a b t) : Reach a b := by
  induction t generalizing b with
  | zero =>
    have e : a = b := Option.some.inj h
    subst b
    exact Relation.ReflTransGen.refl
  | succ t ih =>
    unfold ExactRun at h
    rw [Nat.add_comm t 1, Function.iterate_add_apply] at h
    cases run : (flip Option.bind machine.step)^[t] (some a) with
    | none =>
      rw [run] at h
      cases h
    | some c =>
      rw [run] at h
      exact (ih run).trans (reachStep h)

private theorem unary_succ (k : Nat) : unary (k + 1) = true :: unary k := by
  simp [unary, List.replicate_succ]

private theorem readIndex (k : Nat) (tail waiting : Word) :
    Reach (atPhase .index (unary k ++ tail) waiting [] [] [])
      (atPhase .outer tail (List.replicate k true ++ waiting) [] [] []) := by
  induction k generalizing waiting with
  | zero => exact reachStep (by ordinal_step)
  | succ k ih =>
    rw [unary_succ, List.cons_append, List.replicate_succ', List.append_assoc,
      List.singleton_append]
    exact (reachStep (by ordinal_step)).trans (ih (true :: waiting))

private theorem readOuter (k : Nat) (tail waiting : Word) :
    Reach (atPhase .outer (unary k ++ tail) waiting [] [] [])
      (atPhase .select tail waiting [] [] []) := by
  induction k with
  | zero => exact reachStep (by ordinal_step)
  | succ k ih =>
    rw [unary_succ, List.cons_append]
    exact (reachStep (by ordinal_step)).trans ih

private def capture (keep : Bool) (bits b : Word) : Word :=
  if keep then bits.reverse ++ b else b

private theorem capture_cons (keep bit : Bool) (bits b : Word) :
    capture keep (bit :: bits) b = capture keep bits (if keep then bit :: b else b) := by
  cases keep <;> simp [capture, List.reverse_cons, List.append_assoc]

private theorem capture_append (keep : Bool) (p q b : Word) :
    capture keep (p ++ q) b = capture keep q (capture keep p b) := by
  cases keep <;> simp [capture, List.reverse_append, List.append_assoc]

private theorem readCount (keep : Bool) (k : Nat) (tail waiting ticks b : Word) :
    Reach (atPhase (.count keep) (unary k ++ tail) waiting ticks b [])
      (atPhase (.next keep) tail waiting (List.replicate k true ++ ticks)
        (capture keep (unary k) b) []) := by
  induction k generalizing ticks b with
  | zero => cases keep <;> exact reachStep (by ordinal_step)
  | succ k ih =>
    rw [unary_succ, List.cons_append, capture_cons, List.replicate_succ', List.append_assoc,
      List.singleton_append]
    exact (reachStep (by cases keep <;> ordinal_step)).trans (ih _ _)

private theorem readToken (keep : Bool) (k : Nat) (tail waiting ticks b : Word) :
    Reach (atPhase (.token keep) (unary k ++ tail) waiting ticks b [])
      (atPhase (.next keep) tail waiting ticks (capture keep (unary k) b) []) := by
  induction k generalizing b with
  | zero => cases keep <;> exact reachStep (by ordinal_step)
  | succ k ih =>
    rw [unary_succ, List.cons_append, capture_cons]
    exact (reachStep (by cases keep <;> ordinal_step)).trans (ih _)

private theorem readValues (keep : Bool) (xs : List Nat) (tail waiting b : Word) :
    Reach (atPhase (.next keep) (xs.flatMap unary ++ tail) waiting
      (List.replicate xs.length true) b [])
      (atPhase (.next keep) tail waiting [] (capture keep (xs.flatMap unary) b) []) := by
  induction xs generalizing b with
  | nil => simp [capture]; exact Relation.ReflTransGen.refl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_cons, List.replicate_succ,
      capture_append, List.append_assoc]
    exact (reachStep (by ordinal_step)).trans
      ((readToken keep x (xs.flatMap unary ++ tail) waiting (List.replicate xs.length true) b).trans
        (ih _))

private theorem readDomain (keep : Bool) (xs : List Nat) (tail waiting b : Word) :
    Reach (atPhase (.count keep) (writeList unary xs ++ tail) waiting [] b [])
      (atPhase (.next keep) tail waiting [] (capture keep (writeList unary xs) b) []) := by
  simp only [writeList, capture_append, List.append_assoc]
  have initialized := readCount keep xs.length (xs.flatMap unary ++ tail) waiting [] b
  rw [List.append_nil] at initialized
  exact initialized.trans (readValues keep xs tail waiting _)

private theorem skipDomains (before : List (List Nat)) (tail : Word) :
    Reach (atPhase .select (before.flatMap (writeList unary) ++ tail)
      (List.replicate before.length true) [] [] []) (atPhase .select tail [] [] [] []) := by
  induction before with
  | nil => exact Relation.ReflTransGen.refl
  | cons xs before ih =>
    simp only [List.flatMap_cons, List.length_cons, List.replicate_succ, List.append_assoc]
    apply Relation.ReflTransGen.trans (reachStep (by ordinal_step))
    have read := readDomain false xs (before.flatMap (writeList unary) ++ tail)
      (List.replicate before.length true) []
    apply Relation.ReflTransGen.trans read
    exact (reachStep (by ordinal_step)).trans ih

private theorem cleanAfter (tail output : Word) :
    Reach (atPhase .cleanInput tail [] [] [] output) (stopped output) := by
  induction tail with
  | nil =>
    apply Relation.ReflTransGen.trans (reachStep (b := atPhase .cleanOrdinal [] [] [] [] output) (by ordinal_step))
    apply Relation.ReflTransGen.trans (reachStep (b := atPhase .cleanCount [] [] [] [] output) (by ordinal_step))
    exact reachStep (by ordinal_step)
  | cons bit tail ih => exact (reachStep (by ordinal_step)).trans ih

private theorem restoreDomain (tail b out : Word) :
    Reach (atPhase .reverse tail [] [] b out) (stopped (true :: (b.reverse ++ out))) := by
  induction b generalizing out with
  | nil => exact (reachStep (by ordinal_step)).trans (cleanAfter tail (true :: out))
  | cons bit b ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (reachStep (by ordinal_step)).trans (ih (bit :: out))

private theorem selectDomain (before : List (List Nat)) (xs : List Nat) (tail : Word) :
    Reach (atPhase .select ((before.flatMap (writeList unary) ++ writeList unary xs) ++ tail)
      (List.replicate before.length true) [] [] []) (stopped (true :: writeList unary xs)) := by
  rw [List.append_assoc]
  apply Relation.ReflTransGen.trans (skipDomains before (writeList unary xs ++ tail))
  apply Relation.ReflTransGen.trans (reachStep (by ordinal_step))
  apply Relation.ReflTransGen.trans (readDomain true xs tail [] [])
  have done : Reach (atPhase (.next true) tail [] [] (capture true (writeList unary xs) []) [])
      (atPhase .reverse tail [] [] (capture true (writeList unary xs) []) []) := reachStep (by ordinal_step)
  have rest := restoreDomain tail (writeList unary xs).reverse []
  simp only [capture, ite_true, List.append_nil] at done
  simp only [List.reverse_reverse, List.append_nil] at rest
  simp only [capture, ite_true, List.append_nil]
  exact done.trans rest

private theorem validRun (before : List (List Nat)) (xs : List Nat)
    (after : List (List Nat)) (tail : Word) :
    Reach (initList machine (unary before.length ++ writeList (writeList unary) (before ++ xs :: after) ++ tail))
      (haltList machine (true :: writeList unary xs)) := by
  rw [init_eq, halt_eq]
  simp only [List.append_assoc, writeList, List.flatMap_append, List.flatMap_cons]
  have readI := readIndex before.length
    (unary (before ++ xs :: after).length ++
      ((before.flatMap (writeList unary) ++ (writeList unary xs ++ after.flatMap (writeList unary))) ++ tail)) []
  have readO := readOuter (before ++ xs :: after).length
    ((before.flatMap (writeList unary) ++ (writeList unary xs ++ after.flatMap (writeList unary))) ++ tail)
    (List.replicate before.length true)
  simp only [List.append_nil] at readI
  have select := selectDomain before xs (after.flatMap (writeList unary) ++ tail)
  simp only [List.append_assoc] at readI readO select
  have complete := readI.trans (readO.trans select)
  simp only [writeList, List.append_assoc] at complete
  exact complete

/-- The selected domain is returned with its original unary tokens and length. -/
theorem evaluate_exact (before : List (List Nat)) (xs : List Nat) (after : List (List Nat))
    (tail : Word) :
    evaluate (unary before.length ++ writeList (writeList unary) (before ++ xs :: after) ++ tail) =
      true :: writeList unary xs := by
  let input := unary before.length ++ writeList (writeList unary) (before ++ xs :: after) ++ tail
  change evaluate input = _
  have chosen := (Classical.choose_spec (Classical.choose_spec (runs input))).2
  change ExactRun machine.step (initList machine input) (haltList machine (evaluate input)) _ at chosen
  have terminal (out : Word) : machine.step (haltList machine out) = none := by
    rw [halt_eq]
    rfl
  have selected := StateTransition.mem_eval.mpr ⟨reachOfRun chosen, terminal _⟩
  have expected := StateTransition.mem_eval.mpr ⟨validRun before xs after tail, terminal _⟩
  have h := Part.mem_unique selected expected
  rw [halt_eq, halt_eq] at h
  exact congrArg (fun c : machine.Cfg => c.stk Stack.output) h

/-- In a canonical frame the ordinal comes from the original variable list. -/
theorem evaluate_frame {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) :
    evaluate (unary (S.vars.idxOf x) ++ frameWord number S) =
      true :: writeList unary ((S.values x).map fun a => (number a.val).val) := by
  let f := fun y : S.Variable => (S.values y).map fun a => (number a.val).val
  let i := S.vars.idxOf x
  have hx : x ∈ S.vars := (Finset.mem_sort _).mpr (Finset.mem_univ x)
  have hi : i < S.vars.length := List.idxOf_lt_length_iff.mpr hx
  have hdrop := List.drop_eq_getElem_cons hi
  rw [List.getElem_idxOf hi] at hdrop
  let before := (S.vars.take i).map f
  let after := (S.vars.drop (i + 1)).map f
  have hbefore : before.length = i := by
    simp only [before, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have domainSplit : S.vars.map f = before ++ f x :: after := by
    change S.vars.map f = (S.vars.take i).map f ++ f x :: (S.vars.drop (i + 1)).map f
    rw [← List.map_cons, ← hdrop, ← List.map_append, List.take_append_drop]
  change evaluate (unary i ++ (writeList (writeList unary) (S.vars.map f) ++ _)) =
    true :: writeList unary (f x)
  rw [domainSplit, ← hbefore, ← List.append_assoc]
  exact evaluate_exact before (f x) after _

/-- The bound includes draining the input and restoring the selected record. -/
theorem work_le (input : Word) : routine.work input ≤ 8 * input.length + 8 :=
  (Classical.choose_spec (Classical.choose_spec (runs input))).1

end DomainOrdinal
end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords
namespace WordIteration

open TimeModelSpec (Word unary readUnary)
open OracleDriver OracleDriverSpec Turing TM2.Stmt
open Function (update)

private inductive Key | state | fuel
  deriving DecidableEq
private inductive Phase | read | next | call | discard | finish
  deriving DecidableEq

private instance : Fintype Key := ⟨{.state, .fuel}, fun k => by cases k <;> simp⟩
private instance : Fintype Phase :=
  ⟨{.read, .next, .call, .discard, .finish}, fun p => by cases p <;> simp⟩

variable {f : Word → Word} (body : WordRoutine id id f)

private def banks : Unit → Routine := fun _ => body.bank

private def driver : Phase → Stmt (K := Key) (L := Phase) (banks body)
  | .read => pop (wordStack (banks body) .state) (remember (banks body)) <|
    branch (fun s => s.1.isSome)
      (branch (fun s => s.1.getD false)
        (push (wordStack (banks body) .fuel) (fun _ => true)
          (load (fun s => remember (banks body) s none) (goto fun _ => .inl .read)))
        (load (fun s => remember (banks body) s none) (goto fun _ => .inl .next)))
      (goto fun _ => .inl .discard)
  | .next => pop (wordStack (banks body) .fuel) (remember (banks body)) <|
    branch (fun s => s.1.isSome)
      (load (fun s => remember (banks body) s none) (goto fun _ => .inl .call))
      (goto fun _ => .inl .finish)
  | .call => enterCall (banks body) .call () .state .state .next
  | .discard => pop (wordStack (banks body) .fuel) (remember (banks body)) <|
    branch (fun s => s.1.isSome)
      (load (fun s => remember (banks body) s none) (goto fun _ => .inl .discard))
      (goto fun _ => .inl .finish)
  | .finish => halt

private abbrev tm : FinTM2 := machine (banks body) (driver body) .state .state .read

private def words (state count : Word) : Option Key → Word
  | none => []
  | some .state => state
  | some .fuel => count

private abbrev atPhase (body : WordRoutine id id f) (p : Phase) (state count : Word) :=
  quiet (banks body) p (words state count)

private theorem update_state (state count new : Word) :
    update (words state count) (some Key.state) new = words new count := by
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem update_fuel (state count new : Word) :
    update (words state count) (some Key.fuel) new = words state new := by
  funext k
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

@[simp] private theorem set_state (state count new : Word) :
    update (joinedWords (banks body) (words state count)) (wordStack (banks body) Key.state) new =
      joinedWords (banks body) (words new count) := by
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k <;> rfl
  | inr k => rfl

@[simp] private theorem set_fuel (state count new : Word) :
    update (joinedWords (banks body) (words state count)) (wordStack (banks body) Key.fuel) new =
      joinedWords (banks body) (words state new) := by
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k <;> rfl
  | inr k => rfl

private theorem init_eq (state : Word) : initList (tm body) state = atPhase body .read state [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k <;> rfl
  | inr k => rfl

private theorem halt_eq (state : Word) :
    haltList (tm body) state = (⟨none, initialStore (banks body), joinedWords (banks body)
      (words state [])⟩ : (tm body).Cfg) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k <;> rfl
  | inr k => rfl

local macro "iterate_step" : tactic =>
  `(tactic| simp [tm, FinTM2.step, machine, TM2.step, quiet, driver, link, TM2.stepAux,
    joinedWords_word, words, remember, initialStore] <;> rfl)

private theorem read_yes (state count : Word) :
    (tm body).step (atPhase body .read (true :: state) count) =
      some (atPhase body .read state (true :: count)) := by iterate_step

private theorem read_no (state count : Word) :
    (tm body).step (atPhase body .read (false :: state) count) =
      some (atPhase body .next state count) := by iterate_step

private theorem read_empty (count : Word) :
    (tm body).step (atPhase body .read [] count) =
      some (atPhase body .discard [] count) := by iterate_step

private theorem next_yes (state count : Word) :
    (tm body).step (atPhase body .next state (true :: count)) =
      some (atPhase body .call state count) := by iterate_step

private theorem next_no (state : Word) :
    (tm body).step (atPhase body .next state []) = some (atPhase body .finish state []) := by
  iterate_step

private theorem discard_yes (b : Bool) (count : Word) :
    (tm body).step (atPhase body .discard [] (b :: count)) =
      some (atPhase body .discard [] count) := by iterate_step

private theorem discard_no :
    (tm body).step (atPhase body .discard [] []) = some (atPhase body .finish [] []) := by
  iterate_step

private theorem finish_run (state : Word) :
    ExactRun (tm body).step (atPhase body .finish state []) (haltList (tm body) state) 1 := by
  rw [halt_eq]
  rfl

private theorem readFuel (n : Nat) (state count : Word) :
    ExactRun (tm body).step (atPhase body .read (unary n ++ state) count)
      (atPhase body .next state (List.replicate n true ++ count)) (n + 1) := by
  induction n generalizing count with
  | zero => exact ExactRun.one (read_no body state count)
  | succ n ih =>
    rw [show unary (n + 1) = true :: unary n by simp [unary, List.replicate_succ],
      List.cons_append, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact (ExactRun.one (read_yes body _ _)).append (ih (true :: count))

private theorem readAllTrue (n : Nat) (count : Word) :
    ExactRun (tm body).step (atPhase body .read (List.replicate n true) count)
      (atPhase body .discard [] (List.replicate n true ++ count)) (n + 1) := by
  induction n generalizing count with
  | zero => exact ExactRun.one (read_empty body count)
  | succ n ih =>
    change ExactRun (tm body).step (atPhase body .read (true :: List.replicate n true) count)
      (atPhase body .discard [] (List.replicate (n + 1) true ++ count)) (n + 1 + 1)
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [show n + 1 + 1 = 1 + (n + 1) by omega]
    exact (ExactRun.one (read_yes body _ _)).append (ih (true :: count))

private theorem discardFuel (count : Word) :
    ExactRun (tm body).step (atPhase body .discard [] count) (haltList (tm body) [])
      (count.length + 2) := by
  induction count with
  | nil => exact (ExactRun.one (discard_no body)).append (finish_run body [])
  | cons b count ih =>
    rw [List.length_cons, show count.length + 1 + 2 = 1 + (count.length + 2) by omega]
    exact (ExactRun.one (discard_yes body b count)).append ih

private def stepWork (body : WordRoutine id id f) (state : Word) : Nat :=
  OracleDriverSpec.callCost state (f state) (body.work state) + 1

private theorem callBody (state count : Word) :
    ExactRun (tm body).step (atPhase body .next state (true :: count))
      (atPhase body .next (f state) count) (stepWork body state) := by
  have run := (body.code.outputsFun state).evals_in_steps
  change ExactRun (banks body ()).tm.step
    (initList (banks body ()).tm (state.map (banks body ()).inputAlphabet.symm))
    (haltList (banks body ()).tm ((f state).map (banks body ()).outputAlphabet.symm)) (body.work state) at run
  have called := call_exact (banks body) (driver body) () .state .state .call .next rfl
    (words state count) rfl (f state) run
  simp only [update_state, words, List.append_nil] at called
  have all := (ExactRun.one (next_yes body state count)).append called
  change ExactRun (tm body).step _ _
    (1 + (2 * (state.length + 1) + body.work state + 2 * ((f state).length + 1))) at all
  simpa only [stepWork, OracleDriverSpec.callCost, Nat.add_comm _ 1] using all

private def repeatWork (body : WordRoutine id id f) : Nat → Word → Nat
  | 0, _ => 2
  | n + 1, state => stepWork body state + repeatWork body n (f state)

private theorem repeatBody (n : Nat) (state : Word) :
    ExactRun (tm body).step (atPhase body .next state (List.replicate n true))
      (haltList (tm body) (f^[n] state)) (repeatWork body n state) := by
  induction n generalizing state with
  | zero => exact (ExactRun.one (next_no body state)).append (finish_run body state)
  | succ n ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply, repeatWork]
    exact (callBody body state _).append (ih (f state))

private theorem unary_or_all_true (input : Word) :
    (∃ n state, input = unary n ++ state) ∨ input = List.replicate input.length true := by
  induction input with
  | nil => exact .inr rfl
  | cons b xs ih =>
    cases b with
    | false => exact .inl ⟨0, xs, rfl⟩
    | true =>
      rcases ih with ⟨n, state, rfl⟩ | ht
      · exact .inl ⟨n + 1, state, rfl⟩
      · exact .inr (congrArg (true :: ·) ht)

private theorem readUnary_replicate (n : Nat) : readUnary (List.replicate n true) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, readUnary, ih, Option.map_none]

private theorem readUnary_unary (n : Nat) (state : Word) : readUnary (unary n ++ state) = some (n, state) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append, readUnary]
    exact congrArg (Option.map fun (k, rest) => (k + 1, rest)) ih

/-- A unary fuel scanned is followed by the mutable word. A word without a
fuel delimiter is rejected. -/
def evaluate (f : Word → Word) (input : Word) : Word :=
  match readUnary input with
  | none => []
  | some (n, state) => f^[n] state

@[simp] theorem evaluate_unary (f : Word → Word) (n : Nat) (state : Word) :
    evaluate f (unary n ++ state) = f^[n] state := by
  simp [evaluate, readUnary_unary]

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

private theorem bound_repeat (n : Nat) (state : Word) (limit : Nat)
    (bound : ∀ j, j < n → stepWork body (f^[j] state) ≤ limit) :
    repeatWork body n state ≤ n * limit + 2 := by
  induction n generalizing state with
  | zero => simp [repeatWork]
  | succ n ih =>
    have first := bound 0 (Nat.zero_lt_succ n)
    change stepWork body state ≤ limit at first
    have later := ih (f state) (fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact bound (j + 1) (by omega))
    simp only [repeatWork, Nat.succ_mul]
    omega

private noncomputable def stepTime (size : Polynomial Nat) : Polynomial Nat :=
  4 * (size + 1) + body.code.time.comp size + 1

private theorem stepBound (size : Polynomial Nat) (budget : Nat) (state : Word)
    (before : state.length ≤ size.eval budget) (after : (f state).length ≤ size.eval budget) :
    stepWork body state ≤ (stepTime body size).eval budget := by
  have work : body.work state ≤ body.code.time.eval (size.eval budget) :=
    (body.code.outputsFun state).steps_le_m.trans (eval_mono body.code.time before)
  simp only [stepTime, stepWork, OracleDriverSpec.callCost, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
  omega

private noncomputable def time (size : Polynomial Nat) : Polynomial Nat :=
  Polynomial.X * stepTime body size + 2 * Polynomial.X + 4

private theorem totalRun (size : Polynomial Nat)
    (bounded : ∀ n state j, j ≤ n → (f^[j] state).length ≤ size.eval (n + state.length + 1))
    (input : Word) :
    ∃ t ≤ (time body size).eval input.length,
      ExactRun (tm body).step (initList (tm body) input) (haltList (tm body) (evaluate f input)) t := by
  rcases unary_or_all_true input with ⟨n, state, rfl⟩ | allTrue
  · let len := n + state.length + 1
    have hlen : (unary n ++ state).length = len := by simp [len, unary]; omega
    have workBound := bound_repeat body n state ((stepTime body size).eval len) (fun j hj =>
      stepBound body size len (f^[j] state) (bounded n state j (by omega)) (by
        rw [← Function.iterate_succ_apply' f j state]
        exact bounded n state (j + 1) (by omega)))
    refine ⟨n + 1 + repeatWork body n state, ?_, ?_⟩
    · have product := Nat.mul_le_mul_right ((stepTime body size).eval len) (show n ≤ len by omega)
      simp only [hlen, time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
    · rw [init_eq, evaluate_unary]
      have scanned := readFuel body n state []
      rw [List.append_nil] at scanned
      exact scanned.append (repeatBody body n state)
  · let n := input.length
    have shape : input = List.replicate n true := allTrue
    have out : evaluate f input = [] := by rw [shape, evaluate, readUnary_replicate]
    refine ⟨2 * n + 3, ?_, ?_⟩
    · simp only [time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega
    · rw [out, init_eq, shape]
      have scanned := readAllTrue body n []
      rw [List.append_nil] at scanned
      have run := scanned.append (discardFuel body (List.replicate n true))
      simpa only [List.length_replicate, show n + 1 + (n + 2) = 2 * n + 3 by omega] using run

/-- Iterate an installed word routine, including the argument and result
transfers. A single polynomial bounds every intermediate word. -/
noncomputable def routine (size : Polynomial Nat)
    (bounded : ∀ n state j, j ≤ n → (f^[j] state).length ≤ size.eval (n + state.length + 1)) :
    WordRoutine id id (evaluate f) where
  code.tm := tm body
  code.inputAlphabet := Equiv.refl Bool
  code.outputAlphabet := Equiv.refl Bool
  code.time := time body size
  code.outputsFun input := {
    steps := Classical.choose (totalRun body size bounded input)
    evals_in_steps := by
      simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
      change ExactRun (tm body).step (initList (tm body) input)
        (haltList (tm body) (evaluate f input)) _
      exact (Classical.choose_spec (totalRun body size bounded input)).2
    steps_le_m := (Classical.choose_spec (totalRun body size bounded input)).1 }
  finiteAlphabet := Classical.choice (machine_finiteAlphabet (banks body) (driver body) .state .state .read)

end WordIteration
end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords.TableExtraction

open TimeModelSpec (Word unary optionalPair separatePair polyTime)
open FrameEncodingSpec (TableRecord writeTable writeList)
open Turing TM2.Stmt
open OracleDriver (ExactRun WordRoutine)

private inductive Mode (S : Type)
  | scanning (cursor : S)
  | suffix
  | failed

private def modeCode {S : Type} : Mode S → Option Bool ⊕ S
  | .scanning s => .inr s
  | .suffix => .inl (some true)
  | .failed => .inl none

private noncomputable instance {S : Type} [Fintype S] : Fintype (Mode S) :=
  Fintype.ofInjective modeCode (by intro a b h; cases a <;> cases b <;> simp_all [modeCode])

private def Mode.accepted {S : Type} : Mode S → Bool
  | .suffix => true
  | _ => false

/-- The outer option rejects a malformed field. The inner option distinguishes
the final delimiter from a bit that leaves a residual parser state. -/
private abbrev Reader (S : Type) := S → Bool → Option (Option S)

private def emit {S : Type} (read : Reader S) (mode : Mode S) (b : Bool) : Mode S × Word :=
  match mode with
  | .suffix => (.suffix, [b])
  | .failed => (.failed, [])
  | .scanning s =>
    match read s b with
    | none => (.failed, [])
    | some none => (.suffix, [true, b, false])
    | some (some next) => (.scanning next, [true, b])

private def accumulate {S : Type} (read : Reader S) (state : Mode S × Word) (b : Bool) :
    Mode S × Word :=
  let event := emit read state.1 b
  (event.1, event.2.reverse ++ state.2)

private def extract {S : Type} (read : Reader S) (start : S) (w : Word) : Word :=
  let out := w.foldl (accumulate read) (Mode.scanning start, [])
  if out.1.accepted then true :: out.2.reverse else []

private theorem emit_length {S : Type} (read : Reader S) (mode : Mode S) (b : Bool) :
    (emit read mode b).2.length ≤ 3 := by
  cases mode <;> simp only [emit]
  case scanning s =>
    cases read s b with
    | none => simp
    | some out => cases out <;> simp
  all_goals simp

private theorem accumulate_length {S : Type} (read : Reader S) (state : Mode S × Word) (w : Word) :
    (w.foldl (accumulate read) state).2.length ≤ 3 * w.length + state.2.length := by
  induction w generalizing state with
  | nil => simp
  | cons b w ih =>
    have step := emit_length read state.1 b
    have tail := ih (accumulate read state b)
    simp only [accumulate, List.length_append, List.length_reverse] at tail
    simp only [List.foldl_cons, List.length_cons, accumulate]
    omega

private inductive Key
  | input | output | buffer
  deriving DecidableEq

private noncomputable instance : Fintype Key :=
  Fintype.ofInjective (fun k : Key =>
    ((match k with | .input => 0 | .output => 1 | .buffer => 2) : Fin 3))
    (by intro a b h; cases a <;> cases b <;> simp_all)

private abbrev Register (S : Type) := Mode S × Option Bool
private abbrev Cfg (S : Type) := TM2.Cfg (fun _ : Key => Bool) Bool (Register S)
private abbrev Stmt (S : Type) := TM2.Stmt (fun _ : Key => Bool) Bool (Register S)

private def words (input buffer output : Word) : Key → Word
  | .input => input
  | .buffer => buffer
  | .output => output

private def config {S : Type} (label : Option Bool) (mode : Mode S)
    (input buffer output : Word) : Cfg S :=
  ⟨label, (mode, none), words input buffer output⟩

private def pushBuffer {S : Type} (f : Register S → Word) : Nat → Stmt S → Stmt S
  | 0, rest => rest
  | n + 1, rest =>
    let next := pushBuffer f n rest
    branch (fun r => ((f r)[n]?).isSome)
      (push .buffer (fun r => ((f r)[n]?).getD false) next) next

private def program {S : Type} (read : Reader S) (start : S) : Bool → Stmt S
  | false =>
    pop .input (fun r b => (r.1, b))
      (branch (fun r => r.2.isSome)
        (let event := fun r : Register S => emit read r.1 (r.2.getD false)
         pushBuffer (fun r => (event r).2.reverse) 3
           (load (fun r => ((event r).1, none)) (goto fun _ => false)))
        (goto fun _ => true))
  | true =>
    pop .buffer (fun r b => (r.1, b))
      (let reset := load (fun _ => (Mode.scanning start, none)) halt
       let again := load (fun r => (r.1, none)) (goto fun _ => true)
       branch (fun r => r.2.isSome)
         (branch (fun r => r.1.accepted) (push .output (fun r => r.2.getD false) again) again)
         (branch (fun r => r.1.accepted) (push .output (fun _ => true) reset) reset))

private theorem words_input (input buffer output next : Word) :
    Function.update (words input buffer output) Key.input next = words next buffer output := by
  funext k
  cases k <;> rfl

private theorem words_buffer (input buffer output next : Word) :
    Function.update (words input buffer output) Key.buffer next = words input next output := by
  funext k
  cases k <;> rfl

private theorem words_output (input buffer output next : Word) :
    Function.update (words input buffer output) Key.output next = words input buffer next := by
  funext k
  cases k <;> rfl

private theorem pushBuffer_step {S : Type} (f : Register S → Word) (n : Nat)
    (rest : Stmt S) (r : Register S) (input buffer output : Word) :
    TM2.stepAux (pushBuffer f n rest) r (words input buffer output) =
      TM2.stepAux rest r (words input ((f r).take n ++ buffer) output) := by
  induction n generalizing buffer with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < (f r).length
    · simp only [pushBuffer, TM2.stepAux, List.getElem?_eq_getElem h, Option.isSome_some,
        Bool.cond_true, Option.getD_some, words, words_buffer, ih, List.take_succ_eq_append_getElem h,
        List.append_assoc, List.singleton_append]
    · have eq : (f r).take n = f r := List.take_of_length_le (Nat.le_of_not_gt h)
      have eq' : (f r).take (n + 1) = f r := List.take_of_length_le (by omega)
      simp only [pushBuffer, TM2.stepAux, List.getElem?_eq_none (Nat.le_of_not_gt h),
        Option.isSome_none, Bool.cond_false, ih, eq, eq']

private theorem scan_step {S : Type} (read : Reader S) (start : S) (mode : Mode S) (b : Bool)
    (input buffer : Word) :
    TM2.step (program read start) (config (some false) mode (b :: input) buffer []) =
      some (config (some false) (emit read mode b).1 input
        ((emit read mode b).2.reverse ++ buffer) []) := by
  change some (TM2.stepAux (program read start false) (mode, none) (words (b :: input) buffer [])) = _
  simp only [program, TM2.stepAux, words, List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
    words_input, pushBuffer_step, Option.getD_some]
  have h : ((emit read mode b).2.reverse).length ≤ 3 := by simpa using emit_length read mode b
  rw [List.take_of_length_le h]
  rfl

private theorem scan_empty {S : Type} (read : Reader S) (start : S) (mode : Mode S) (buffer : Word) :
    TM2.step (program read start) (config (some false) mode [] buffer []) =
      some (config (some true) mode [] buffer []) := by
  change some (TM2.stepAux (program read start false) (mode, none) (words [] buffer [])) = _
  simp [program, TM2.stepAux, words, config]

private theorem release_step {S : Type} (read : Reader S) (start : S) (mode : Mode S)
    (b : Bool) (buffer output : Word) :
    TM2.step (program read start) (config (some true) mode [] (b :: buffer) output) =
      some (config (some true) mode [] buffer (if mode.accepted then b :: output else output)) := by
  change some (TM2.stepAux (program read start true) (mode, none) (words [] (b :: buffer) output)) = _
  cases h : mode.accepted <;> simp [program, TM2.stepAux, words, config, h, words_buffer, words_output]

private theorem release_empty {S : Type} (read : Reader S) (start : S) (mode : Mode S) (output : Word) :
    TM2.step (program read start) (config (some true) mode [] [] output) =
      some (config none (Mode.scanning start) [] [] (if mode.accepted then true :: output else output)) := by
  change some (TM2.stepAux (program read start true) (mode, none) (words [] [] output)) = _
  cases h : mode.accepted <;> simp [program, TM2.stepAux, words, config, h, words_buffer, words_output]

private theorem run_one {C : Type} {step : C → Option C} {a b : C} (h : step a = some b) :
    ExactRun step a b 1 := h

private theorem run_append {C : Type} {step : C → Option C} {a b c : C} {n m : Nat}
    (first : ExactRun step a b n) (rest : ExactRun step b c m) :
    ExactRun step a c (n + m) := by
  unfold ExactRun at *
  rw [Nat.add_comm, Function.iterate_add_apply, first, rest]

private theorem scan_run {S : Type} (read : Reader S) (start : S) (mode : Mode S) (input buffer : Word) :
    let out := input.foldl (accumulate read) (mode, buffer)
    ExactRun (TM2.step (program read start)) (config (some false) mode input buffer [])
      (config (some true) out.1 [] out.2 []) (input.length + 1) := by
  induction input generalizing mode buffer with
  | nil => exact run_one (scan_empty read start mode buffer)
  | cons b input ih =>
    have h := run_append (run_one (scan_step read start mode b input buffer))
      (ih (emit read mode b).1 ((emit read mode b).2.reverse ++ buffer))
    simpa [accumulate, Nat.add_comm, Nat.add_left_comm] using h

private theorem release_run {S : Type} (read : Reader S) (start : S) (mode : Mode S)
    (buffer output : Word) :
    ExactRun (TM2.step (program read start)) (config (some true) mode [] buffer output)
      (config none (Mode.scanning start) [] []
        (if mode.accepted then true :: (buffer.reverse ++ output) else output)) (buffer.length + 1) := by
  induction buffer generalizing output with
  | nil => exact run_one (release_empty read start mode output)
  | cons b buffer ih =>
    have h := run_append (run_one (release_step read start mode b buffer output))
      (ih (if mode.accepted then b :: output else output))
    cases hm : mode.accepted <;>
      simpa [hm, List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using h

private noncomputable def machine {S : Type} [Fintype S] (read : Reader S) (start : S) : FinTM2 where
  K := Key
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Register S
  initialState := (Mode.scanning start, none)
  m := program read start

private theorem init_eq {S : Type} [Fintype S] (read : Reader S) (start : S) (input : Word) :
    Turing.initList (machine read start) input = config (some false) (Mode.scanning start) input [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq {S : Type} [Fintype S] (read : Reader S) (start : S) (output : Word) :
    Turing.haltList (machine read start) output = config none (Mode.scanning start) [] [] output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private noncomputable def routine {S : Type} [Fintype S] (read : Reader S) (start : S) :
    WordRoutine id id (extract read start) where
  code := {
    tm := machine read start
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X + 2
    outputsFun := fun input => {
      steps := let out := input.foldl (accumulate read) (Mode.scanning start, [])
        input.length + 1 + (out.2.length + 1)
      evals_in_steps := by
        let out := input.foldl (accumulate read) (Mode.scanning start, [])
        have h := run_append (scan_run read start (Mode.scanning start) input [])
          (release_run read start out.1 out.2 [])
        change ExactRun (TM2.step (program read start)) (Turing.initList (machine read start) (input.map id))
          (Turing.haltList (machine read start) ((extract read start input).map id)) _
        simp only [List.map_id_fun, id, init_eq, halt_eq, extract]
        simpa only [List.append_nil] using h
      steps_le_m := by
        norm_num [Polynomial.eval_add, Polynomial.eval_mul]
        have h := accumulate_length read (Mode.scanning start, []) input
        simp only [List.length_nil, Nat.add_zero] at h
        omega
    }
  }
  finiteAlphabet _ := by
    change Fintype Bool
    infer_instance

private inductive Reads {S : Type} (read : Reader S) : S → Word → Option S → Prop
  | nil (s) : Reads read s [] (some s)
  | more {s next bit bits dst} :
    read s bit = some (some next) → Reads read next bits dst → Reads read s (bit :: bits) dst
  | final {s bit} : read s bit = some none → Reads read s [bit] none

private theorem Reads.appendAux {S : Type} {read : Reader S} {start : S} {before after : Word}
    {dst out : Option S} (h : Reads read start before dst) :
    ∀ next, dst = some next → Reads read next after out → Reads read start (before ++ after) out := by
  induction h with
  | nil s =>
    intro next eq rest
    cases eq
    exact rest
  | more hs _ ih =>
    intro next eq rest
    exact Reads.more hs (ih next eq rest)
  | final =>
    intro next eq
    cases eq

private theorem Reads.append {S : Type} {read : Reader S} {start next : S} {before after : Word}
    {out : Option S} (h : Reads read start before (some next)) (rest : Reads read next after out) :
    Reads read start (before ++ after) out :=
  h.appendAux next rfl rest

private theorem reads_single {S : Type} {read : Reader S} {s : S} {b : Bool} {dst : Option S}
    (h : read s b = some dst) : Reads read s [b] dst := by
  cases dst with
  | none => exact Reads.final h
  | some next => exact Reads.more h (Reads.nil next)

private theorem read_measured_unary {S : Type} (read : Reader S) (count : Nat → S)
    (i n : Nat) (dst : Option S)
    (step : ∀ j, i ≤ j → j < i + n → read (count j) true = some (some (count (j + 1))))
    (last : read (count (i + n)) false = some dst) :
    Reads read (count i) (unary n) dst := by
  induction n generalizing i with
  | zero => exact reads_single last
  | succ n ih =>
    rw [unary, List.replicate_succ, List.cons_append]
    apply Reads.more (step i (by omega) (by omega))
    apply ih (i + 1)
    · intro j hj hl
      exact step j (by omega) (by omega)
    · rw [show i + 1 + n = i + (n + 1) by omega]
      exact last

private theorem read_unary_token {S : Type} (read : Reader S) (s : S) (n : Nat) (dst : Option S)
    (step : read s true = some (some s)) (last : read s false = some dst) :
    Reads read s (unary n) dst :=
  read_measured_unary read (fun _ => s) 0 n dst (fun _ _ _ => step) last

private def tagged (bits : Word) : Word := bits.flatMap fun b => [true, b]

private def complete {S : Type} (dst : Option S) (bits buffer : Word) : Mode S × Word :=
  match dst with
  | some s => (.scanning s, (tagged bits).reverse ++ buffer)
  | none => (.suffix, false :: ((tagged bits).reverse ++ buffer))

private theorem Reads.fold {S : Type} {read : Reader S} {s : S} {bits : Word} {dst : Option S}
    (h : Reads read s bits dst) (buffer : Word) :
    bits.foldl (accumulate read) (Mode.scanning s, buffer) = complete dst bits buffer := by
  induction h generalizing buffer with
  | nil => rfl
  | more hs _ ih =>
    simp only [List.foldl_cons, accumulate, emit, hs]
    rw [ih]
    cases dst <;> simp [complete, tagged, List.append_assoc]
  | final hs => simp [accumulate, complete, emit, hs, tagged]

private theorem fold_suffix {S : Type} (read : Reader S) (tail buffer : Word) :
    tail.foldl (accumulate read) (Mode.suffix, buffer) = (Mode.suffix, tail.reverse ++ buffer) := by
  induction tail generalizing buffer with
  | nil => rfl
  | cons b tail ih =>
    simp [accumulate, emit, ih, List.reverse_cons, List.append_assoc]

private theorem extract_of_reads {S : Type} {read : Reader S} {start : S} {body : Word}
    (h : Reads read start body none) (tail : Word) :
    extract read start (body ++ tail) = optionalPair (some (body, tail)) := by
  simp [extract, List.foldl_append, h.fold, complete, fold_suffix, Mode.accepted, TimeModelSpec.optionalPair,
    TimeModelSpec.separatePair, tagged, List.reverse_append, List.reverse_cons, List.append_assoc]

private abbrev Cursor (scopeBound rowBound : Nat) :=
  Fin 5 × Fin (scopeBound + 1) × Fin (rowBound + 1)

private def counter (bound n : Nat) : Fin (bound + 1) :=
  ⟨min n bound, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem counter_val {bound n : Nat} (h : n ≤ bound) : (counter bound n).val = n := by
  simp [counter, Nat.min_eq_left h]

private def scopeCount {k q : Nat} (i : Nat) : Cursor k q := (0, counter k i, 0)
private def scopeValues {k q : Nat} (i : Nat) : Cursor k q := (1, counter k i, 0)
private def rowCount {k q : Nat} (i : Nat) : Cursor k q := (2, 0, counter q i)
private def rowSize {k q : Nat} (i rows : Nat) : Cursor k q := (3, counter k i, counter q rows)
private def rowValues {k q : Nat} (i rows : Nat) : Cursor k q := (4, counter k i, counter q rows)

private def afterRow {k q : Nat} (n : Nat) : Option (Cursor k q) :=
  if n ≤ 1 then none else some (rowSize 0 (n - 1))

private def readTableBit (k q : Nat) : Reader (Cursor k q) := fun (phase, length, rows) bit =>
  match phase.val with
  | 0 => if bit then
      if length.val < k then some (some (scopeCount (length.val + 1))) else none
    else some (some (if length.val = 0 then rowCount 0 else scopeValues length.val))
  | 1 => if bit then some (some (scopeValues length.val))
    else some (some (if length.val ≤ 1 then rowCount 0 else scopeValues (length.val - 1)))
  | 2 => if bit then
      if rows.val < q then some (some (rowCount (rows.val + 1))) else none
    else some (if rows.val = 0 then none else some (rowSize 0 rows.val))
  | 3 => if bit then
      if length.val < k then some (some (rowSize (length.val + 1) rows.val)) else none
    else some (if length.val = 0 then afterRow rows.val else some (rowValues length.val rows.val))
  | _ => if bit then some (some (rowValues length.val rows.val))
    else some (if length.val ≤ 1 then afterRow rows.val else some (rowValues (length.val - 1) rows.val))

private theorem read_scopeCount (k q n : Nat) (h : n ≤ k) :
    Reads (readTableBit k q) (scopeCount 0) (unary n)
      (some (if n = 0 then rowCount 0 else scopeValues n)) := by
  apply read_measured_unary (readTableBit k q) scopeCount 0 n
  · intro j _ hj
    have h₀ : j ≤ k := by omega
    have h₁ : j < k := by omega
    simp [readTableBit, scopeCount, counter_val h₀, h₁]
  · simp [readTableBit, scopeCount, counter_val h]

private theorem read_scopeValues (k q : Nat) (xs : List Nat) (hk : xs.length ≤ k) :
    Reads (readTableBit k q) (if xs.length = 0 then rowCount 0 else scopeValues xs.length)
      (xs.flatMap unary) (some (rowCount 0)) := by
  induction xs with
  | nil => exact Reads.nil _
  | cons x xs ih =>
    have full : xs.length + 1 ≤ k := hk
    have htail : xs.length ≤ k := by omega
    have hstep : Reads (readTableBit k q) (scopeValues (xs.length + 1)) (unary x)
        (some (if xs.length = 0 then rowCount 0 else scopeValues xs.length)) := by
      apply read_unary_token
      · simp [readTableBit, scopeValues, counter_val full]
      · have e : xs.length + 1 ≤ 1 ↔ xs.length = 0 := by omega
        simp [readTableBit, scopeValues, counter_val full, e]
    simpa only [List.length_cons, Nat.succ_ne_zero, ite_false, List.flatMap_cons] using
      hstep.append (ih htail)

private theorem read_rowCount (k q n : Nat) (h : n ≤ q) :
    Reads (readTableBit k q) (rowCount 0) (unary n)
      (if n = 0 then none else some (rowSize 0 n)) := by
  apply read_measured_unary (readTableBit k q) rowCount 0 n
  · intro j _ hj
    have h₀ : j ≤ q := by omega
    have h₁ : j < q := by omega
    simp [readTableBit, rowCount, counter_val h₀, h₁]
  · simp [readTableBit, rowCount, counter_val h]

private theorem read_rowSize (k q n r : Nat) (hn : n ≤ k) (hr : r ≤ q) :
    Reads (readTableBit k q) (rowSize 0 r) (unary n)
      (if n = 0 then afterRow r else some (rowValues n r)) := by
  apply read_measured_unary (readTableBit k q) (fun c => rowSize c r) 0 n
  · intro j _ hj
    have h₀ : j ≤ k := by omega
    have h₁ : j < k := by omega
    simp [readTableBit, rowSize, counter_val h₀, counter_val hr, h₁]
  · simp [readTableBit, rowSize, counter_val hn, counter_val hr]

private theorem read_rowValues (k q r : Nat) (hr : r ≤ q)
    (x : Nat) (xs : List Nat) (hk : (x :: xs).length ≤ k) :
    Reads (readTableBit k q) (rowValues (x :: xs).length r)
      ((x :: xs).flatMap unary) (afterRow r) := by
  induction xs generalizing x with
  | nil =>
    have full : 1 ≤ k := hk
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply read_unary_token
    · simp [readTableBit, rowValues, counter_val full, counter_val hr]
    · simp [readTableBit, rowValues, counter_val full, counter_val hr]
  | cons y ys ih =>
    have full : ys.length + 1 + 1 ≤ k := hk
    have htail : (y :: ys).length ≤ k := by simp; omega
    have hstep : Reads (readTableBit k q) (rowValues (x :: y :: ys).length r) (unary x)
        (some (rowValues (y :: ys).length r)) := by
      apply read_unary_token
      · simp [readTableBit, rowValues, counter_val full, counter_val hr]
      · simp [readTableBit, rowValues, counter_val full, counter_val hr]
    exact hstep.append (ih y htail)

private theorem read_row (k q r : Nat) (hr : r ≤ q) (xs : List Nat) (hk : xs.length ≤ k) :
    Reads (readTableBit k q) (rowSize 0 r) (writeList unary xs) (afterRow r) := by
  cases xs with
  | nil => simpa [writeList] using read_rowSize k q 0 r (Nat.zero_le _) hr
  | cons x xs =>
    have head := read_rowSize k q (x :: xs).length r hk hr
    simp only [List.length_cons, Nat.succ_ne_zero, ite_false] at head
    exact head.append (read_rowValues k q r hr x xs hk)

private theorem read_rows_nonempty (k q : Nat) (xs : List Nat) (ys : List (List Nat))
    (hq : (xs :: ys).length ≤ q) (hrow : ∀ row ∈ xs :: ys, row.length ≤ k) :
    Reads (readTableBit k q) (rowSize 0 (xs :: ys).length)
      ((xs :: ys).flatMap (writeList unary)) none := by
  induction ys generalizing xs with
  | nil =>
    simpa [afterRow] using read_row k q [xs].length hq xs (hrow xs (by simp))
  | cons y ys ih =>
    have head := read_row k q (xs :: y :: ys).length hq xs (hrow xs (by simp))
    have dest : afterRow (k := k) (q := q) (xs :: y :: ys).length =
        some (rowSize 0 (y :: ys).length) := by simp [afterRow]
    rw [dest] at head
    apply head.append
    apply ih y
    · simp at hq ⊢
      omega
    · exact fun row hr => hrow row (List.mem_cons_of_mem xs hr)

private theorem read_rows (k q : Nat) (rows : List (List Nat)) (hq : rows.length ≤ q)
    (hrow : ∀ row ∈ rows, row.length ≤ k) :
    Reads (readTableBit k q) (rowCount 0) (writeList (writeList unary) rows) none := by
  cases rows with
  | nil => simpa [writeList] using read_rowCount k q 0 (Nat.zero_le _)
  | cons xs ys =>
    have start := read_rowCount k q (xs :: ys).length hq
    simp only [List.length_cons, Nat.succ_ne_zero, ite_false] at start
    exact start.append (read_rows_nonempty k q xs ys hq hrow)

private theorem reads_table (k q : Nat) (T : TableRecord)
    (hscope : T.scope.length ≤ k) (hrows : T.rows.length ≤ q)
    (hrow : ∀ row ∈ T.rows, row.length ≤ k) :
    Reads (readTableBit k q) (scopeCount 0) (writeTable T) none := by
  have first := read_scopeCount k q T.scope.length hscope
  have next := read_scopeValues k q T.scope hscope
  have last := read_rows k q T.rows hrows hrow
  simpa only [writeTable, writeList, List.append_assoc] using first.append (next.append last)

/-- Split a stream after the first bounded-shape table record. Unary indices
and values are streamed without limiting their numeric magnitude. -/
def tablePrefix (scopeBound rowBound : Nat) (input : Word) : Word :=
  extract (readTableBit scopeBound rowBound) (scopeCount 0) input

theorem tablePrefix_exact (scopeBound rowBound : Nat) (T : TableRecord) (suffix : Word)
    (hscope : T.scope.length ≤ scopeBound) (hrows : T.rows.length ≤ rowBound)
    (hrow : ∀ row ∈ T.rows, row.length ≤ scopeBound) :
    tablePrefix scopeBound rowBound (writeTable T ++ suffix) =
      optionalPair (some (writeTable T, suffix)) :=
  extract_of_reads (reads_table scopeBound rowBound T hscope hrows hrow) suffix

/-- The routine consumes all input and releases its buffer, with at most
four transitions per input bit and two boundary transitions. -/
noncomputable def tablePrefixRoutine (scopeBound rowBound : Nat) :
    WordRoutine id id (tablePrefix scopeBound rowBound) :=
  routine (readTableBit scopeBound rowBound) (scopeCount 0)

/-- Split a single counted list of unary tokens from the rest of the word. -/
def unaryListPrefix (lengthBound : Nat) (input : Word) : Word :=
  extract (readTableBit lengthBound 1) (rowSize 0 1) input

theorem unaryListPrefix_exact (lengthBound : Nat) (xs : List Nat) (suffix : Word)
    (h : xs.length ≤ lengthBound) :
    unaryListPrefix lengthBound (writeList unary xs ++ suffix) =
      optionalPair (some (writeList unary xs, suffix)) := by
  have run := read_row lengthBound 1 1 le_rfl xs h
  exact extract_of_reads run suffix

noncomputable def unaryListPrefixRoutine (lengthBound : Nat) :
    WordRoutine id id (unaryListPrefix lengthBound) :=
  routine (readTableBit lengthBound 1) (rowSize 0 1)

end TopicsUA.CSP.ConsistencyTableWords.TableExtraction

namespace TopicsUA.CSP.ConsistencyTableWords

open FrameEncodingSpec FiniteDecisionSpec TimeModelSpec ConsistencyTableWordsSpec
open scoped BigOperators

universe u

section CapOutputSize


private theorem writeList_length {X : Type*} (f : X → Word) (xs : List X) :
    (writeList f xs).length = xs.length + 1 + (xs.flatMap f).length := by
  simp [writeList, unary, Nat.add_comm, Nat.add_assoc]

private theorem writeList_filter_length_le {X : Type*} (f : X → Word) (xs : List X)
    (p : X → Bool) : (writeList f (xs.filter p)).length ≤ (writeList f xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeList_length] at ih ⊢
    cases h : p x <;> simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.length_append, List.length_cons] <;> omega

private theorem writeList_map_length_le {X Y : Type*} (f : Y → Word) (xs : List X)
    (g h : X → Y) (bound : ∀ x, (f (g x)).length ≤ (f (h x)).length) :
    (writeList f (xs.map g)).length ≤ (writeList f (xs.map h)).length := by
  simp only [writeList_length, List.length_map, Nat.add_le_add_iff_left]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (bound x) ih

private theorem writeList_length_ge {X : Type*} (f : X → Word) (xs : List X) :
    xs.length ≤ (writeList f xs).length := by
  rw [writeList_length]
  omega

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem capTokens_length_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    (writeList (writeList unary) (capTokens number S C)).length ≤
      (writeList (writeList unary) (recordOf number S).domains).length := by
  simp only [capTokens, recordOf, ← maskTokens_eq_carrierTokens]
  apply writeList_map_length_le
  intro x
  simp only [maskTokens, writeList, List.length_map, List.flatMap_map]
  have h := writeList_filter_length_le (fun a : S.D x => unary (number a.val).val)
    (S.values x) (fun a => decide (a ∈ C x))
  exact h

private theorem capRecord_length_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    (writeRecord (capRecord (recordOf number S) (capTokens number S C))).length ≤
      (frameWord number S).length := by
  simp only [writeRecord, capRecord, frameWord, List.length_append]
  refine Nat.add_le_add (capTokens_length_le number S C) ?_
  have h := writeList_map_length_le writeTable (recordOf number S).tables
      (fun T => ⟨T.scope, T.rows.filter (rowFits (capTokens number S C) T.scope)⟩) id (fun T => by
        unfold writeTable
        simp only [id_eq, List.length_append]
        exact Nat.add_le_add_left (writeList_filter_length_le _ _ _) _)
  simpa only [List.map_id_fun, id_eq] using h

private theorem vars_length_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    S.vars.length ≤ (frameWord number S).length := by
  have h := writeList_length_ge (writeList unary) (recordOf number S).domains
  simp only [frameWord, writeRecord, List.length_append]
  have hd : (recordOf number S).domains.length = S.vars.length := by simp [recordOf]
  omega

private theorem tupleCharge_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    (∑ x, (C x).card ^ m) ≤ (frameWord number S).length * Fintype.card A ^ m := by
  have sizes (x : S.Variable) : (C x).card ≤ Fintype.card A := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_coe]
    exact Finset.card_le_univ _
  calc
    (∑ x, (C x).card ^ m) ≤ ∑ _ : S.Variable, Fintype.card A ^ m :=
      Finset.sum_le_sum fun x _ => Nat.pow_le_pow_left (sizes x) m
    _ = S.vars.length * Fintype.card A ^ m := by simp [Frame.vars]
    _ ≤ _ := Nat.mul_le_mul_right _ (vars_length_le number S)

/-- The full-mask checkpoint and raw result have a linear bound in the
original frame length for each fixed carrier and operation arity. -/
theorem capResult_length_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (C : ∀ x, Finset (S.D x)) :
    (capResult number S C).length ≤
      (2 * Fintype.card A ^ m + 3) * (frameWord number S).length + 6 := by
  rw [← capRecordOutput_exact number S C]
  let masks := capTokens number S C
  let N := (frameWord number S).length
  have mask : (writeList (writeList unary) masks).length ≤ N := by
    have h := capTokens_length_le number S C
    exact h.trans (by simp [N, frameWord, writeRecord])
  have tuples : ((masks.map fun xs => xs.length ^ m).sum) ≤ N * Fintype.card A ^ m := by
    rw [show masks = capTokens number S C from rfl, capsCount_eq]
    exact tupleCharge_le number S C
  have reply : (frameReply (capRawWord (recordOf number S) masks (masks.all (tokensClosed number w)))).length ≤
      N + 1 := by
    unfold capRawWord
    split
    · simp only [frameReply, List.length_cons]
      exact Nat.add_le_add_right (capRecord_length_le number S C) 1
    · simp [frameReply]
  change (capOutput (writeList (writeList unary) masks) (masks.all (tokensClosed number w))
    ((masks.map fun xs => xs.length ^ m).sum)
    (capRawWord (recordOf number S) masks (masks.all (tokensClosed number w)))).length ≤ _
  simp only [capOutput, TopicsUA.CSP.separatePair_length, List.length_cons, List.length_append,
    unary, List.length_replicate, List.length_nil]
  change _ ≤ (2 * Fintype.card A ^ m + 3) * N + 6
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (Fintype.card A ^ m) N]
  omega

/-- A proper single-coordinate cap adds its validity tag and reports the
smaller tuple charge. The underlying capped frame has the same size bound. -/
theorem capAtResult_length_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    (capAtResult number S x C).length ≤
      (2 * Fintype.card A ^ m + 3) * (frameWord number S).length + 7 := by
  by_cases proper : C.Nonempty ∧ C ⊂ Finset.univ
  · let masks : ∀ y, Finset (S.D y) := fun y => if e : x = y then e ▸ C else Finset.univ
    have count : C.card ^ m ≤ ∑ y, (masks y).card ^ m := by
      have h : (masks x).card ^ m ≤ ∑ y, (masks y).card ^ m :=
        Finset.single_le_sum (fun y _ => Nat.zero_le ((masks y).card ^ m)) (Finset.mem_univ x)
      simpa only [masks, dite_true] using h
    have shorter : (capAtResult number S x C).length ≤ (capResult number S masks).length + 1 := by
      simp only [capAtResult, ite_eq_left proper, capAt, masks, List.length_cons, capResult, capOutput,
        TopicsUA.CSP.separatePair_length, List.length_append, unary, List.length_replicate,
        List.length_nil]
      simp only [masks] at count
      omega
    exact shorter.trans (Nat.add_le_add_right (capResult_length_le number S masks) 1)
  · rw [capAtResult, ite_eq_right proper]
    exact Nat.zero_le _

/-- The singleton pin reports the full-mask tuple charge, including every
unchanged coordinate. -/
theorem pinAtResult_length_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (a : S.D x) :
    (pinAtResult number S x a).length ≤
      (2 * Fintype.card A ^ m + 3) * (frameWord number S).length + 6 := by
  simpa only [capResult, pinAtResult, pinAt] using
    capResult_length_le number S (fun y => if e : x = y then {e ▸ a} else Finset.univ)

/-- The lookup result contains one unary ordinal and one fixed-carrier mask. -/
theorem nonlinearPinResult_length_le (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (pc : Bool) :
    (nonlinearPinResult data number S pc).length ≤
      (frameWord number S).length + (Fintype.card A + 1 + Fintype.card A ^ 2) + 2 := by
  unfold nonlinearPinResult
  cases h : nonlinearPin data S pc with
  | none => simp [frameReply]
  | some found =>
    have idx : S.vars.idxOf found.1 ≤ (frameWord number S).length :=
      List.idxOf_le_length.trans (vars_length_le number S)
    have hm := carrierTokens_bits_le number (Frame.eraseSubtype found.2)
    rw [← maskTokens_eq_carrierTokens number S found.2] at hm
    simp only [Option.map_some, frameReply, List.length_cons, List.length_append, unary,
      List.length_replicate, List.length_nil]
    omega

end CapOutputSize
end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open FrameEncodingSpec FiniteDecisionSpec TimeModelSpec

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The record written for one occurrence in the original ordered frame. -/
def tableRecordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
    (ofLex (tableKey T)).2.map (fun r => r.map fun a => (number a).val)⟩

theorem recordOf_tables (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    (recordOf number S).tables = S.tables.map (tableRecordOf number S) := rfl

/-- A bound on the explicit table shape, including nullary tables and frames
with empty domains or an empty carrier. -/
theorem tableRecordOf_shape (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) {k : Nat} (scopeBound : T.scope.card ≤ k) :
    let R := tableRecordOf number S T
    R.scope.length ≤ k ∧ R.rows.length ≤ max (Fintype.card A) 1 ^ k ∧
      ∀ row ∈ R.rows, row.length ≤ k := by
  have carrierBound (x : S.Variable) : Fintype.card (S.D x) ≤ max (Fintype.card A) 1 :=
    (Fintype.card_le_of_injective (Subtype.val : S.D x → A) Subtype.val_injective).trans (le_max_left ..)
  have hpos : 0 < max (Fintype.card A) 1 := Nat.zero_lt_one.trans_le (le_max_right ..)
  have tuples : Fintype.card (ScopeTuple S.D T.scope) ≤ max (Fintype.card A) 1 ^ k := by
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _ : T.scope, max (Fintype.card A) 1 := Finset.prod_le_prod (fun x _ => carrierBound x.val)
      _ = max (Fintype.card A) 1 ^ T.scope.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right hpos scopeBound
  refine ⟨by simpa [tableRecordOf] using scopeBound, ?_, ?_⟩
  · simp only [tableRecordOf, tableKey, ofLex_toLex, List.length_map, Finset.length_sort]
    exact Finset.card_image_le.trans ((Finset.card_le_univ T.rows).trans tuples)
  · intro row mem
    simp only [tableRecordOf, tableKey, ofLex_toLex, List.mem_map, Finset.mem_sort,
      Finset.mem_image] at mem
    obtain ⟨_, ⟨tuple, _, rfl⟩, rfl⟩ := mem
    simpa [rowKey] using scopeBound

/-- Read the next canonical occurrence, preserving the stream which follows. -/
theorem TableExtraction.tablePrefix_frameTable (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (T : ExplicitTable S.D) {k : Nat} (scopeBound : T.scope.card ≤ k)
    (tail : Word) :
    tablePrefix k (max (Fintype.card A) 1 ^ k) (writeTable (tableRecordOf number S T) ++ tail) =
      optionalPair (some (writeTable (tableRecordOf number S T), tail)) := by
  obtain ⟨scope, rows, rowLength⟩ := tableRecordOf_shape number S T scopeBound
  exact tablePrefix_exact _ _ _ _ scope rows rowLength

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec (Word unary)
open scoped BigOperators
open Turing TM2.Stmt OracleDriver

namespace MaskListFold

open BoundedWordTest

private abbrev State (limit : Nat) := Bool × Option (Buffer limit) × Bool

private def emptyBuffer (limit : Nat) : Buffer limit := ⟨[], Nat.zero_le _⟩

private def start (limit : Nat) : State limit := (true, some (emptyBuffer limit), true)

private def advance {limit : Nat} (visit : Word → Option (Bool × Nat))
    (s : State limit) (b : Bool) : State limit × Nat :=
  if s.1 then ((b, s.2), 0)
  else
    match appendBit s.2.1 b with
    | none => ((false, none, false), 0)
    | some word =>
      match visit word.val with
      | none => ((false, some word, s.2.2), 0)
      | some (accepted, charge) => ((false, some (emptyBuffer limit), s.2.2 && accepted), charge)

private def foldBits {limit : Nat} (visit : Word → Option (Bool × Nat)) :
    State limit → Word → Bool × Nat
  | s, [] => (s.2.2, 0)
  | s, b :: tail =>
    let (s', k) := advance visit s b
    let (accept, count) := foldBits visit s' tail
    (accept, k + count)

def compute (limit : Nat) (visit : Word → Option (Bool × Nat)) (input : Word) : Word :=
  let (accept, count) := foldBits visit (start limit) input
  accept :: unary count

private abbrev Register (limit : Nat) := State limit × Option Bool
private abbrev Stmt (limit : Nat) := Turing.TM2.Stmt (fun _ : Bool => Bool) Bool (Register limit)
private abbrev Cfg (limit : Nat) := Turing.TM2.Cfg (fun _ : Bool => Bool) Bool (Register limit)

private def writeCharge {limit : Nat} (charge : Register limit → Nat) :
    Nat → Stmt limit → Stmt limit
  | 0, k => k
  | n + 1, k =>
    let rest := writeCharge charge n k
    branch (fun s => decide (n < charge s)) (push true (fun _ => true) rest) rest

private theorem writeCharge_step {limit : Nat} (charge : Register limit → Nat) (n : Nat)
    (k : Stmt limit) (s : Register limit) (input output : Word) :
    Turing.TM2.stepAux (writeCharge charge n k) s (stackContents input output) =
      Turing.TM2.stepAux k s (stackContents input (List.replicate (min n (charge s)) true ++ output)) := by
  induction n generalizing output with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < charge s
    · have h1 : min n (charge s) = n := Nat.min_eq_left (Nat.le_of_lt h)
      have h2 : min (n + 1) (charge s) = n + 1 := Nat.min_eq_left (Nat.succ_le_of_lt h)
      simp only [writeCharge, Turing.TM2.stepAux, h, decide_true, Bool.cond_true,
        update_output, stacks_output, ih, h1, h2, List.replicate_succ', List.append_assoc, List.singleton_append]
    · have h1 : min n (charge s) = charge s := Nat.min_eq_right (Nat.le_of_not_gt h)
      have h2 : min (n + 1) (charge s) = charge s := Nat.min_eq_right (by omega)
      simp only [writeCharge, Turing.TM2.stepAux, h, decide_false, Bool.cond_false, ih, h1, h2]

private def charge {limit : Nat} (visit : Word → Option (Bool × Nat)) (s : Register limit) : Nat :=
  (advance visit s.1 (s.2.getD false)).2

private noncomputable def maxCharge (limit : Nat) (visit : Word → Option (Bool × Nat)) : Nat :=
  Finset.univ.sup (charge (limit := limit) visit)

private theorem charge_le (limit : Nat) (visit : Word → Option (Bool × Nat)) (s : Register limit) :
    charge visit s ≤ maxCharge limit visit :=
  Finset.le_sup (f := charge visit) (Finset.mem_univ s)

private noncomputable def program (limit : Nat) (visit : Word → Option (Bool × Nat)) :
    Bool → Stmt limit
  | false => push true (fun _ => false) (goto fun _ => true)
  | true =>
    pop false (fun s bit => (s.1, bit))
      (branch (fun s => s.2.isSome)
        (writeCharge (charge visit) (maxCharge limit visit)
          (load (fun s => ((advance visit s.1 (s.2.getD false)).1, none)) (goto fun _ => true)))
        (push true (fun s => s.1.2.2) (load (fun _ => (start limit, none)) halt)))

private noncomputable def machine (limit : Nat) (visit : Word → Option (Bool × Nat)) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Register limit
  initialState := (start limit, none)
  m := program limit visit

private def cfg {limit : Nat} (side : Option Bool) (state : State limit) (input output : Word) :
    Cfg limit := ⟨side, (state, none), stackContents input output⟩

private theorem step_nil {limit : Nat} (visit : Word → Option (Bool × Nat)) (s : State limit) (output : Word) :
    Turing.TM2.step (program limit visit) (cfg (some true) s [] output) =
      some (cfg none (start limit) [] (s.2.2 :: output)) := by
  simp [cfg, program]

private theorem step_cons {limit : Nat} (visit : Word → Option (Bool × Nat)) (s : State limit)
    (b : Bool) (input output : Word) :
    Turing.TM2.step (program limit visit) (cfg (some true) s (b :: input) output) =
      some (cfg (some true) (advance visit s b).1 input
        (List.replicate (advance visit s b).2 true ++ output)) := by
  simp only [cfg, program, Turing.TM2.step, Turing.TM2.stepAux]
  change some (Turing.TM2.stepAux _ (s, some b)
    (Function.update (stackContents (b :: input) output) false input)) = _
  rw [update_input, writeCharge_step, Nat.min_eq_right (charge_le limit visit (s, some b))]
  rfl

private theorem runs {limit : Nat} (visit : Word → Option (Bool × Nat)) (s : State limit)
    (input output : Word) :
    ExactRun (Turing.TM2.step (program limit visit)) (cfg (some true) s input output)
      (cfg none (start limit) [] ((foldBits visit s input).1 ::
        (List.replicate (foldBits visit s input).2 true ++ output))) (input.length + 1) := by
  induction input generalizing s output with
  | nil => exact step_nil visit s output
  | cons b tail ih =>
    unfold ExactRun
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip Option.bind (Turing.TM2.step (program limit visit)))^[tail.length + 1]
      (Turing.TM2.step (program limit visit) (cfg (some true) s (b :: tail) output)) = _
    rw [step_cons]
    simp only [foldBits]
    rw [Nat.add_comm (advance visit s b).2, List.replicate_add, List.append_assoc]
    exact ih _ _

private theorem init_eq (limit : Nat) (visit : Word → Option (Bool × Nat)) (input : Word) :
    Turing.initList (machine limit visit) input =
      cfg (some false) (start limit) input [] := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (limit : Nat) (visit : Word → Option (Bool × Nat)) (output : Word) :
    Turing.haltList (machine limit visit) output =
      cfg none (start limit) [] output := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem step_init (limit : Nat) (visit : Word → Option (Bool × Nat)) (input : Word) :
    Turing.TM2.step (program limit visit) (cfg (some false) (start limit) input []) =
      some (cfg (some true) (start limit) input [false]) := by
  simp [cfg, program]

/-- Scan a header and bounded mask fields, combining closure bits and
writing the exact unary charge directly on the output stack. -/
noncomputable def routine (limit : Nat) (visit : Word → Option (Bool × Nat)) :
    WordRoutine id id (compute limit visit) where
  code := {
    tm := machine limit visit
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun := fun input => {
      steps := input.length + 2
      evals_in_steps := by
        change ExactRun (Turing.TM2.step (program limit visit))
          (Turing.initList (machine limit visit) (input.map id))
          (Turing.haltList (machine limit visit) ((compute limit visit input).map id)) (input.length + 2)
        simp only [List.map_id_fun, id, init_eq, halt_eq]
        unfold ExactRun
        rw [show input.length + 2 = input.length + 1 + 1 by omega, Function.iterate_succ_apply]
        change (flip Option.bind (Turing.TM2.step (program limit visit)))^[input.length + 1]
          (Turing.TM2.step (program limit visit) (cfg (some false) (start limit) input [])) = _
        rw [step_init]
        exact runs visit (start limit) input [false]
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem routine_work (limit : Nat) (visit : Word → Option (Bool × Nat)) (input : Word) :
    (routine limit visit).work input = input.length + 2 := rfl


private theorem feedHeader {limit : Nat} (visit : Word → Option (Bool × Nat))
    (n : Nat) (rest : Word) :
    foldBits visit (start limit) (unary n ++ rest) =
      foldBits visit (limit := limit) (false, some (emptyBuffer limit), true) rest := by
  induction n with
  | zero => simp [unary, foldBits, advance, start]
  | succ n ih =>
    rw [unary, List.replicate_succ, List.cons_append, List.cons_append]
    change foldBits visit (start limit) (true :: (unary n ++ rest)) = _
    simpa [foldBits, advance, start] using ih

private theorem feedField {limit : Nat} (visit : Word → Option (Bool × Nat))
    (part todo rest : Word) (fits : (part ++ todo).length ≤ limit)
    (valid : ∀ p t, todo = p ++ t → t ≠ [] → visit (part ++ p) = none)
    (parsed : Bool × Nat) (complete : visit (part ++ todo) = some parsed)
    (notDone : todo ≠ []) (ok : Bool) :
    foldBits visit
      (false, some (⟨part, by simp only [List.length_append] at fits; omega⟩ : Buffer limit), ok)
      (todo ++ rest) =
      let result := foldBits visit (false, some (emptyBuffer limit), ok && parsed.1) rest
      (result.1, parsed.2 + result.2) := by
  induction todo generalizing part with
  | nil => contradiction
  | cons b todo ih =>
    have small : (part ++ [b]).length ≤ limit := by
      simp only [List.length_append, List.length_cons, List.length_nil] at fits ⊢
      omega
    simp only [List.cons_append, foldBits, advance, Bool.false_eq_true, ite_false,
      appendBit, Option.bind_some, dite_eq_left small]
    cases todo with
    | nil =>
      rcases parsed with ⟨accepted, count⟩
      rw [complete]
      rfl
    | cons v todo =>
      have nonempty : v :: todo ≠ ([] : Word) := by simp
      have notEarly : visit (part ++ [b]) = none := valid [b] (v :: todo) rfl nonempty
      rw [notEarly]
      have hfits : ((part ++ [b]) ++ v :: todo).length ≤ limit := by
        simpa only [List.append_assoc, List.singleton_append] using fits
      have hvalid (p t : Word) (ht : v :: todo = p ++ t) (hne : t ≠ []) :
          visit ((part ++ [b]) ++ p) = none := by
        rw [List.append_assoc, List.singleton_append]
        exact valid (b :: p) t (by rw [ht]; rfl) hne
      have hcomplete : visit ((part ++ [b]) ++ v :: todo) = some parsed := by
        simpa only [List.append_assoc, List.singleton_append] using complete
      have applied := ih (part ++ [b]) hfits hvalid hcomplete nonempty
      simpa only [Nat.zero_add] using applied

open TimeModelSpec (readUnary readList)
open FrameEncodingSpec (writeList readCounted)
open FiniteDecisionSpec (Frame)
open ConsistencyTableWordsSpec (capsWord)

private theorem readUnary_extend {input tail : Word} {n : Nat}
    (parsed : readUnary input = some (n, tail)) (rest : Word) :
    readUnary (input ++ rest) = some (n, tail ++ rest) := by
  induction input generalizing n tail with
  | nil => contradiction
  | cons b input ih =>
    cases b
    · have h : some (0, input) = some (n, tail) := parsed
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
    · cases ht : readUnary input with
      | none => simp [readUnary, ht] at parsed
      | some p =>
        obtain ⟨n', tail'⟩ := p
        have ho := ih ht
        simp only [readUnary, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        simp only [List.cons_append, readUnary, ho, Option.map_some]

private theorem readList_extend {X : Type} {read : Word → Option (X × Word)}
    (grow : ∀ {input a tail}, read input = some (a, tail) → ∀ rest, read (input ++ rest) = some (a, tail ++ rest))
    {n : Nat} {input tail : Word} {as : List X}
    (parsed : readList read n input = some (as, tail)) (rest : Word) :
    readList read n (input ++ rest) = some (as, tail ++ rest) := by
  induction n generalizing input tail as with
  | zero =>
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    rfl
  | succ n ih =>
    cases h : read input with
    | none => simp [readList, h] at parsed
    | some p =>
      obtain ⟨a, remain⟩ := p
      cases h' : readList read n remain with
      | none => simp [readList, h, h'] at parsed
      | some q =>
        obtain ⟨ys, stop⟩ := q
        simp only [readList, h, h', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        simp only [readList, grow h rest, ih h', Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]

private theorem readMask_extend {input tail : Word} {as : List Nat}
    (parsed : readCounted readUnary input = some (as, tail)) (rest : Word) :
    readCounted readUnary (input ++ rest) = some (as, tail ++ rest) := by
  cases top : readUnary input with
  | none => simp [readCounted, top] at parsed
  | some p =>
    obtain ⟨n, remain⟩ := p
    simp only [readCounted, top, Option.bind_eq_bind, Option.bind_some] at parsed
    simp only [readCounted, readUnary_extend top rest, Option.bind_eq_bind, Option.bind_some]
    exact readList_extend readUnary_extend parsed rest

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)

private def visitMask (number : A ≃ Fin (Fintype.card A)) (input : Word) : Option (Bool × Nat) :=
  match readCounted readUnary input with
  | some (mask, []) => some (tokensClosed number w mask, mask.length ^ m)
  | _ => none

private theorem visitMask_complete (number : A ≃ Fin (Fintype.card A)) (mask : List Nat) :
    visitMask w number (writeList unary mask) = some (tokensClosed number w mask, mask.length ^ m) := by
  have h := readCounted_prefix readUnary_prefix mask []
  rw [List.append_nil] at h
  simp [visitMask, h]

private theorem visitMask_strict (number : A ≃ Fin (Fintype.card A)) (mask : List Nat)
    {front rest : Word} (full : writeList unary mask = front ++ rest) (hne : rest ≠ []) :
    visitMask w number front = none := by
  unfold visitMask
  cases h : readCounted readUnary front with
  | none => rfl
  | some p =>
    obtain ⟨xs, tail⟩ := p
    cases tail with
    | cons => rfl
    | nil =>
      have extend := readMask_extend h rest
      rw [← full, List.nil_append] at extend
      have exactRead := readCounted_prefix readUnary_prefix mask []
      rw [List.append_nil, extend] at exactRead
      exact False.elim (hne ((Prod.mk.inj (Option.some.inj exactRead)).2))

def closureListWord (number : A ≃ Fin (Fintype.card A)) : Word → Word :=
  compute (Fintype.card A + 1 + Fintype.card A ^ 2) (visitMask w number)

noncomputable def closureListRoutine (number : A ≃ Fin (Fintype.card A)) :
    WordRoutine id id (closureListWord w number) :=
  routine _ _

theorem closureListRoutine_work (number : A ≃ Fin (Fintype.card A)) (input : Word) :
    (closureListRoutine w number).work input = input.length + 2 := rfl

private theorem feedMasks (number : A ≃ Fin (Fintype.card A)) (masks : List (List Nat)) (ok : Bool)
    (h : ∀ C ∈ masks, (writeList unary C).length ≤ Fintype.card A + 1 + Fintype.card A ^ 2) :
    let limit := Fintype.card A + 1 + Fintype.card A ^ 2
    foldBits (visitMask w number) (false, some (emptyBuffer limit), ok) (masks.flatMap (writeList unary)) =
      (ok && masks.all (tokensClosed number w), (masks.map fun C => C.length ^ m).sum) := by
  induction masks generalizing ok with
  | nil => simp [foldBits]
  | cons C masks ih =>
    have hn : writeList unary C ≠ [] := by
      simp [writeList, unary]
    have hbound : ([] ++ writeList unary C).length ≤ Fintype.card A + 1 + Fintype.card A ^ 2 :=
      by simpa using h C (by simp)
    have hv (p t : Word) (ht : writeList unary C = p ++ t) (hne : t ≠ []) :
        visitMask w number ([] ++ p) = none := by
      rw [List.nil_append]
      exact visitMask_strict w number C ht hne
    have hend := visitMask_complete w number C
    simp only [List.flatMap_cons]
    change foldBits (visitMask w number) (false, some ⟨[], by simp⟩, ok)
      (writeList unary C ++ masks.flatMap (writeList unary)) = _
    rw [feedField (visitMask w number) [] (writeList unary C)
      (masks.flatMap (writeList unary)) hbound hv _
      (by simpa only [List.nil_append] using hend) hn ok]
    rw [ih _ (fun D hd => h D (by simp [hd]))]
    simp [Bool.and_assoc]

theorem closureListWord_exact (number : A ≃ Fin (Fintype.card A)) (masks : List (List Nat))
    (h : ∀ C ∈ masks, (writeList unary C).length ≤ Fintype.card A + 1 + Fintype.card A ^ 2) :
    closureListWord w number (writeList (writeList unary) masks) =
      masks.all (tokensClosed number w) :: unary ((masks.map fun C => C.length ^ m).sum) := by
  rw [closureListWord, compute, writeList, feedHeader, feedMasks w number masks true h]
  simp

theorem closureListWord_capsWord (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) :
    closureListWord w number (capsWord number S C) =
      decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))) ::
        unary (∑ x, (C x).card ^ m) := by
  rw [capsWord_eq, closureListWord_exact w number, capsClosed_eq, capsCount_eq]
  intro xs hx
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
  exact carrierTokens_bits_le number (Frame.eraseSubtype (C x))

end MaskListFold
end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec FrameEncodingSpec FiniteDecisionSpec OracleDriver
universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

open scoped BigOperators

/-- The record of a single table, using original variable identifiers. -/
def capTableRecord (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
    (ofLex (tableKey T)).2.map fun r => r.map fun a => (number a).val⟩

private theorem capTableRecord_rows_length_le (number : A ≃ Fin (Fintype.card A))
    {S : Frame.{u,0} w} (T : ExplicitTable S.D) {k : Nat} (bounded : T.scope.card ≤ k) :
    (capTableRecord number T).rows.length ≤ (max (Fintype.card A) 1) ^ k := by
  let d := max (Fintype.card A) 1
  have dPos : 0 < d := (by omega : 0 < max (Fintype.card A) 1)
  have vals (x : S.Variable) : Fintype.card (S.D x) ≤ d :=
    (Fintype.card_le_of_injective (Subtype.val : S.D x → A) Subtype.val_injective).trans
      (le_max_left ..)
  simp only [capTableRecord, tableKey, ofLex_toLex, List.length_map, Finset.length_sort]
  calc
    _ ≤ T.rows.card := Finset.card_image_le
    _ ≤ Fintype.card (ScopeTuple S.D T.scope) := Finset.card_le_univ _
    _ = ∏ i : T.scope, Fintype.card (S.D i.val) := Fintype.card_pi
    _ ≤ ∏ _i : T.scope, d := Finset.prod_le_prod (fun i _ => vals i.val)
    _ = d ^ T.scope.card := by simp
    _ ≤ d ^ k := Nat.pow_le_pow_right dPos bounded

private theorem capTableRecord_row_bits_le (number : A ≃ Fin (Fintype.card A))
    {S : Frame.{u,0} w} (T : ExplicitTable S.D) {k : Nat} (bounded : T.scope.card ≤ k)
    (row : List Nat) (present : row ∈ (capTableRecord number T).rows) :
    (writeList unary row).length ≤ k + 1 + k * Fintype.card A := by
  simp only [capTableRecord, tableKey, ofLex_toLex, List.mem_map, Finset.mem_sort,
    Finset.mem_image] at present
  obtain ⟨key, ⟨tuple, _, rfl⟩, rfl⟩ := present
  have hLen : ((rowKey tuple).map fun a => (number a).val).length ≤ k := by
    simpa [rowKey] using bounded
  apply (writeList_length_limit unary _ (Fintype.card A) ?_).trans
  · exact Nat.add_le_add (Nat.add_le_add_right hLen 1) (Nat.mul_le_mul_right _ hLen)
  · intro n hn
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hn
    simp [unary, (number a).isLt]

/-- Bounded-arity table row data and gathered masks fit the actual
finite-control row-kernel input limit. -/
theorem capTableRecord_payload_le (number : A ≃ Fin (Fintype.card A))
    {S : Frame.{u,0} w} (T : ExplicitTable S.D) {k : Nat} (bounded : T.scope.card ≤ k)
    (C : ∀ x, Finset (S.D x)) :
    (rowsMaskInput ((capTableRecord number T).scope.map fun i => ((capTokens number S C)[i]?).getD [])
      (capTableRecord number T).rows).length ≤ filterRowsPayloadBound (Fintype.card A) k := by
  let R := capTableRecord number T
  let masks := R.scope.map fun i => ((capTokens number S C)[i]?).getD []
  let d := Fintype.card A
  have fields : masks.length ≤ k := by simpa [masks, R, capTableRecord] using bounded
  have maskBits : ∀ C ∈ masks, (writeList unary C).length ≤ d + 1 + d * d := by
    intro xs hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    cases e : (capTokens number S C)[i]? with
    | none => simp [writeList, unary]; omega
    | some Y =>
      have hy : Y ∈ capTokens number S C := List.mem_of_getElem? e
      have he : ∃ x : S.Variable, carrierTokens number (Frame.eraseSubtype (C x)) = Y := by
        obtain ⟨x, _, hh⟩ := List.mem_map.mp hy
        exact ⟨x, hh⟩
      obtain ⟨x, rfl⟩ := he
      simpa [pow_two, d] using carrierTokens_bits_le number (Frame.eraseSubtype (C x))
  have each := capTableRecord_row_bits_le number T bounded
  have rows := capTableRecord_rows_length_le number T bounded
  unfold rowsMaskInput filterRowsPayloadBound
  dsimp only [d, masks, R] at *
  simp only [List.length_append]
  have hm := writeList_length_limit _ _ _ maskBits
  have hr := writeList_length_limit _ _ _ each
  exact Nat.add_le_add
    (hm.trans (Nat.add_le_add (Nat.add_le_add_right fields 1) (Nat.mul_le_mul_right _ fields)))
    (hr.trans (Nat.add_le_add (Nat.add_le_add_right rows 1) (Nat.mul_le_mul_right _ rows)))

theorem filterRowsWord_capTableRecord (number : A ≃ Fin (Fintype.card A))
    {S : Frame.{u,0} w} (T : ExplicitTable S.D) {k : Nat} (bounded : T.scope.card ≤ k)
    (C : ∀ x, Finset (S.D x)) :
    let R := capTableRecord number T
    filterRowsWord (Fintype.card A) k
      (rowsMaskInput (R.scope.map fun i => ((capTokens number S C)[i]?).getD []) R.rows) =
      writeList (writeList unary) (R.rows.filter (rowFits (capTokens number S C) R.scope)) := by
  exact filterRowsWord_exact _ _ _ (capTableRecord_payload_le number T bounded C)


/-- The bounded capAt checkpoint tests old and new masks before looking at
any tables. A passing precheck carries the changed-coordinate closure
bit and its tuple charge, even when closure fails. -/
def pointedMaskCheck (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    Word → Word :=
  boundedWordMap (2 * (Fintype.card A + 1 + Fintype.card A ^ 2)) fun input =>
    let answer : Option Word := do
      let (old, rest) ← readCounted readUnary input
      let (new, []) ← readCounted readUnary rest | none
      if new.isEmpty || new == old then none else
        some (true :: tokensClosed number w new :: unary (new.length ^ m))
    answer.getD []

noncomputable def pointedMaskRoutine (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    WordRoutine id id (pointedMaskCheck number w) :=
  boundedWordMapRoutine _ _

theorem pointedMaskRoutine_work (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (input : Word) :
    (pointedMaskRoutine number w).work input = input.length + 1 := rfl

theorem pointedMaskCheck_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (old new : Finset A) :
    pointedMaskCheck number w (writeList unary (carrierTokens number old) ++
      writeList unary (carrierTokens number new)) =
      if (carrierTokens number new).isEmpty || carrierTokens number new == carrierTokens number old then
        [] else true :: tokensClosed number w (carrierTokens number new) :: unary (new.card ^ m) := by
  have bounded :
      (writeList unary (carrierTokens number old) ++ writeList unary (carrierTokens number new)).length ≤
        2 * (Fintype.card A + 1 + Fintype.card A ^ 2) := by
    rw [List.length_append, two_mul]
    exact Nat.add_le_add (carrierTokens_bits_le number old) (carrierTokens_bits_le number new)
  have opt := readCounted_prefix readUnary_prefix (carrierTokens number new) []
  rw [List.append_nil] at opt
  simp only [pointedMaskCheck, boundedWordMap, ite_eq_left bounded,
    readCounted_prefix readUnary_prefix, opt, Option.bind_eq_bind, Option.bind_some]
  split <;> simp [carrierTokens]


theorem pointedMaskCheck_capAt (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    pointedMaskCheck number w (writeList unary (carrierTokens number (S.domains x)) ++
      writeList unary (ConsistencyTableWordsSpec.maskTokens number S C)) =
      if C.Nonempty ∧ C ⊂ Finset.univ then
        true :: decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C)) :: unary (C.card ^ m)
      else [] := by
  rw [maskTokens_eq_carrierTokens, pointedMaskCheck_exact, tokensClosed_carrierTokens]
  have card : (Frame.eraseSubtype C).card = C.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [card]
  by_cases h : C.Nonempty ∧ C ⊂ Finset.univ
  · have test := Bool.eq_false_iff.mpr ((maskedProper_iff number S C).not.mpr (not_not_intro h))
    simp only [test, Bool.false_eq_true, ite_false, ite_eq_left h]
  · simp only [(maskedProper_iff number S C).mpr h, ite_true, ite_eq_right h]

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open FrameEncodingSpec (writeList readCounted writeTable readTable recordOf frameReply TableRecord)
open FiniteDecisionSpec
open FrameEncoding
open scoped BigOperators

universe u

namespace CapAssembly

open private RetainedPair.truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readTable_exact readValueLists_exact RecordNormalization.domainReply_written
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

/-- The success-tagged encoding of an optional typed payload. -/
def optionEncoding {α : Type} (e : α → Word) (p : Option α) : Word :=
  (p.map (fun a => true :: e a)).getD []

@[simp] theorem optionEncoding_pair (p : Option (Word × Word)) :
    optionEncoding separatePair p = optionalPair p := by
  cases p <;> rfl

theorem optionBindTime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → Option β}
    (hf : polyTime ea (optionEncoding eb) f) :
    polyTime (optionEncoding ea) (optionEncoding eb) (fun p => p.bind f) := by
  apply RetainedPair.reencode (id : Option α → Option α) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ (RetainedPair.runOptional hf)
  intro p
  cases p <;> rfl

theorem keepOptionalRightTime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → Option β}
    (hf : polyTime ea (optionEncoding eb) f) :
    polyTime (fun p : Word × α => separatePair (p.1, ea p.2))
      (optionEncoding (fun p : Word × β => separatePair (p.1, eb p.2)))
      (fun p => (f p.2).map fun b => (p.1, b)) := by
  have hm := RetainedPair.mapRightEncoded false ea some (fun _ => rfl) hf
  let enc (p : Word × Option β) := separatePair (p.1, optionEncoding eb p.2)
  have hmap : polyTime (fun p : Word × α => separatePair (p.1, ea p.2)) enc
      (fun p => (p.1, f p.2)) :=
    RetainedPair.reencode (id : Word × α → Word × α) (fun _ => rfl) (fun _ => rfl) hm
  have hp : polyTime enc (optionEncoding (fun p : Word × β => separatePair (p.1, eb p.2)))
      (fun p : Word × Option β => p.2.map fun b => (p.1, b)) := by
    apply RetainedPair.reencode (id : Word × Option β → Word × Option β)
      (fun p => by obtain ⟨w, _ | b⟩ := p <;> rfl)
      (fun p => by obtain ⟨w, _ | b⟩ := p <;> rfl)
      (RetainedPair.promoteEncodedTime eb)
  exact FrameWordScans.polyTime_comp hmap hp

theorem pairFanoutTime {α β γ : Type} {ea : α → Word} {eb : β → Word}
    {ec : γ → Word} {f : α → β} {g : α → γ}
    (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (fun p : β × γ => separatePair (eb p.1, ec p.2)) (fun a => (f a, g a)) :=
  RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

private theorem strip_true (tail : Word) : QueryDispatch.strip (true :: tail) = tail := rfl

private def tableFields (T : TableRecord) : Word × Word :=
  (writeList unary T.scope, writeList (writeList unary) T.rows)

private theorem tableFieldsTime : polyTime writeTable separatePair tableFields := by
  have strip : polyTime optionalPair id (QueryDispatch.strip ∘ optionalPair) :=
    RetainedPair.reencode optionalPair (fun _ => rfl) (fun _ => rfl) QueryDispatch.stripTime
  have h := FrameWordScans.polyTime_comp TablePrefix.splitScopeTime strip
  apply RetainedPair.reencode writeTable (eb := (id : Word → Word)) (fun _ => rfl) ?_ h
  intro T
  simp only [Function.comp_apply, TablePrefix.splitScope, writeTable, readCounted_prefix readUnary_prefix,
    Option.map_some, TimeModelSpec.optionalPair, strip_true, tableFields, id_eq]

private def storeAndTable (p : Word × TableRecord) : Word :=
  separatePair (p.1, writeTable p.2)

private def gatheredInput (p : (Word × Word) × Word) : Word :=
  QueryDispatch.strip (IndexedDomains.gather p.1) ++ p.2

private theorem gatheredInputTime :
    polyTime (fun p : (Word × Word) × Word => separatePair (separatePair p.1, p.2)) id
      gatheredInput :=
  FrameWordScans.polyTime_comp
    (RetainedPair.mapLeftEncoded (FrameWordScans.polyTime_comp IndexedDomains.gatherTime
      QueryDispatch.stripTime))
    RetainedPair.concatTime

private def report (d k : Nat) (p : Word × TableRecord) : Word :=
  (tableFields p.2).1 ++ filterRowsWord d k
    (gatheredInput (((tableFields p.2).1, p.1), (tableFields p.2).2))

private theorem routineTime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (r : OracleDriver.WordRoutine ea eb f) : polyTime ea eb f :=
  ⟨r.code, ⟨r.finiteAlphabet⟩⟩

private theorem reportTime (d k : Nat) : polyTime storeAndTable id (report d k) := by
  have hs : polyTime storeAndTable id (Prod.fst : Word × TableRecord → Word) :=
    ScopeMask.pairFirst id writeTable
  have ht : polyTime storeAndTable writeTable (Prod.snd : Word × TableRecord → TableRecord) :=
    ScopeMask.pairSecond id writeTable
  have hfields := FrameWordScans.polyTime_comp ht tableFieldsTime
  have hscope := FrameWordScans.polyTime_comp hfields (ScopeMask.pairFirst (id : Word → Word) id)
  have hrows := FrameWordScans.polyTime_comp hfields RetainedPair.secondTime
  have hprep := pairFanoutTime (pairFanoutTime hscope hs) hrows
  have hfilter := FrameWordScans.polyTime_comp gatheredInputTime (routineTime (filterRowsRoutine d k))
  exact FrameWordScans.polyTime_comp
    (RetainedPair.fanout hscope (FrameWordScans.polyTime_comp hprep hfilter))
    RetainedPair.concatTime

private def readOne (d k : Nat) (store input : Word) : Option (Word × Word) :=
  (readTable input).map fun (T, suffix) => (report d k (store, T), suffix)

private theorem readOneTime (d k : Nat) :
    polyTime separatePair optionalPair (fun p : Word × Word => readOne d k p.1 p.2) := by
  let tableTail (p : TableRecord × Word) := separatePair (writeTable p.1, p.2)
  let joined (p : Word × TableRecord × Word) := separatePair (p.1, tableTail p.2)
  have hread : polyTime id (optionEncoding tableTail) readTable := by
    apply RetainedPair.reencode (id : Word → Word) (eb := optionalPair) (f := TablePrefix.split)
      (fun _ => rfl) ?_ TablePrefix.splitTime
    intro input
    cases h : readTable input with
    | none => simp [TablePrefix.split, h, optionEncoding, TimeModelSpec.optionalPair]
    | some p =>
      obtain ⟨T, tail⟩ := p
      simp [TablePrefix.split, h, optionEncoding, tableTail, TimeModelSpec.optionalPair]
  have hparse : polyTime separatePair (optionEncoding joined)
      (fun p : Word × Word => (readTable p.2).map fun data => (p.1, data)) :=
    keepOptionalRightTime hread
  have hs : polyTime joined id (Prod.fst : Word × TableRecord × Word → Word) :=
    ScopeMask.pairFirst id tableTail
  have hd : polyTime joined tableTail (Prod.snd : Word × TableRecord × Word → TableRecord × Word) :=
    ScopeMask.pairSecond id tableTail
  have ht := FrameWordScans.polyTime_comp hd (ScopeMask.pairFirst writeTable (id : Word → Word))
  have htail := FrameWordScans.polyTime_comp hd (ScopeMask.pairSecond writeTable (id : Word → Word))
  have hrep : polyTime joined id
      (fun p : Word × TableRecord × Word => report d k (p.1, p.2.1)) :=
    FrameWordScans.polyTime_comp (pairFanoutTime hs ht) (reportTime d k)
  have hmap := RetainedPair.mapOptionalTime (RetainedPair.fanout hrep htail)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp hparse hmap)
  rintro ⟨store, input⟩
  cases h : readTable input with
  | none => simp [readOne, h, TimeModelSpec.optionalPair]
  | some p => obtain ⟨T, tail⟩ := p; simp [readOne, h, TimeModelSpec.optionalPair]

private theorem filterRowsWord_length_le (d k : Nat) (input : Word) :
    (filterRowsWord d k input).length ≤ filterRowsPayloadBound d k := by
  unfold filterRowsWord boundedWordMap
  split
  · rename_i h
    unfold filterRowsPayload
    cases hm : readCounted (readCounted readUnary) input with
    | none => simp [Option.bind_eq_bind]
    | some p =>
      obtain ⟨masks, rest⟩ := p
      cases hr : readCounted (readCounted readUnary) rest with
      | none => simp [hr, Option.bind_eq_bind]
      | some p =>
        obtain ⟨rows, tail⟩ := p
        cases tail with
        | cons => simp [hr, Option.bind_eq_bind]
        | nil =>
          have e := (readValueLists_exact _ _ _).mp hm
          have e' := (readValueLists_exact _ _ _).mp hr
          subst rest
          subst input
          simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
          exact (writeList_filter_length_le _ _ _).trans
            (Nat.le_trans (by simp) h)
  · simp

private theorem readOne_bound (d k : Nat) (store input output tail : Word)
    (h : readOne d k store input = some (output, tail)) :
    tail.length ≤ input.length ∧
      output.length ≤ (filterRowsPayloadBound d k + 1) * (store.length + input.length + 1) := by
  unfold readOne at h
  obtain ⟨⟨T, suffix⟩, ht, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  rw [readTable_exact.mp ht]
  have hs := filterRowsWord_length_le d k (gatheredInput
    (((tableFields T).1, store), (tableFields T).2))
  simp only [writeTable, List.length_append, report, tableFields] at hs ⊢
  refine ⟨by omega, ?_⟩
  have hm : filterRowsPayloadBound d k ≤ filterRowsPayloadBound d k *
      (store.length + ((writeList unary T.scope).length +
         (writeList (writeList unary) T.rows).length + tail.length) + 1) := by
    simpa using Nat.mul_le_mul_left (filterRowsPayloadBound d k)
      (show 1 ≤ store.length + ((writeList unary T.scope).length +
         (writeList (writeList unary) T.rows).length + tail.length) + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem collectTime (d k : Nat) :
    polyTime optionalPair optionalPair (TableScan.collect (readOne d k)) :=
  TableScan.collectTypedTime (readOne d k) (filterRowsPayloadBound d k + 1)
    (readOne_bound d k) (TableScan.stepStateTime (readOne d k) (readOneTime d k))

private def maskAllowed (d : Nat) (mask : Word) : Bool :=
  decide (mask.length ≤ d + 1 + d ^ 2)

private def splitMasks (d : Nat) : Word → Option (Word × Word) :=
  DomainHeader.paired (maskAllowed d)

private theorem splitMasksTime (d : Nat) : polyTime id optionalPair (splitMasks d) := by
  apply RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word)) (fun _ => rfl) ?_
    (DomainHeader.time (maskAllowed d) (d + 1 + d ^ 2) (fun _ h => of_decide_eq_true h))
  intro input
  unfold splitMasks DomainHeader.paired DomainHeader.reply
  cases h : DomainHeader.read (maskAllowed d) input with
  | none => simp [h, TimeModelSpec.optionalPair]
  | some p => obtain ⟨ds, tail⟩ := p; simp [h, TimeModelSpec.optionalPair]

private theorem splitMasks_exact (d : Nat) (masks : List (List Nat)) (suffix : Word)
    (h : ∀ xs ∈ masks, (writeList unary xs).length ≤ d + 1 + d ^ 2) :
    splitMasks d (writeList (writeList unary) masks ++ suffix) =
      some (DomainHeader.encode masks, suffix) := by
  have htest : masks.all (fun xs => maskAllowed d (writeList unary xs)) = true := by
    rw [List.all_eq_true]
    intro xs hx
    exact decide_eq_true (h xs hx)
  simp [splitMasks, DomainHeader.paired, DomainHeader.read_eq,
    readCounted_prefix (readCounted_prefix readUnary_prefix), htest, Option.filter]

private def tableInput (test : Word → Bool) (p : Word × Word) : Option (Word × Word) :=
  (DomainHeader.paired test p.2).map fun q => (DomainHeader.dropCounts p.1, q.2)

private theorem tableInputTime (test : Word → Bool)
    (htest : polyTime id optionalPair (DomainHeader.paired test)) :
    polyTime separatePair optionalPair (tableInput test) := by
  have hparse : polyTime id (optionEncoding separatePair) (DomainHeader.paired test) :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
      (fun _ => optionEncoding_pair _) htest
  have hmap := keepOptionalRightTime hparse
  have hfst := ScopeMask.pairFirst (id : Word → Word) separatePair
  have hsnd := ScopeMask.pairSecond (id : Word → Word) separatePair
  have hfinal := RetainedPair.mapOptionalTime
    (RetainedPair.fanout (FrameWordScans.polyTime_comp hfst DomainHeader.dropCountsTime)
      (FrameWordScans.polyTime_comp hsnd RetainedPair.secondTime))
  apply RetainedPair.reencode (id : Word × Word → Word × Word)
    (fun _ => rfl) ?_ (FrameWordScans.polyTime_comp hmap hfinal)
  intro p
  cases h : DomainHeader.paired test p.2 <;> simp [h, tableInput, TimeModelSpec.optionalPair]

private def renderedTables (stream : Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (QueryDispatch.strip (CountedRecords.dropEmpty stream)))

private theorem renderedTablesTime : polyTime id id renderedTables := by
  have hdrop := FrameWordScans.polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime
  have hflat := FrameWordScans.polyTime_comp hdrop CountedRecords.flattenTime
  exact FrameWordScans.polyTime_comp hflat QueryDispatch.stripTime

private def rawCap (d k : Nat) (test : Word → Bool) (p : Word × Word) : Word :=
  ((TableScan.collect (readOne d k) (tableInput test p)).map fun q =>
    QueryDispatch.strip (DomainHeader.rawDomains p.1) ++ renderedTables q.2).getD []

private theorem rawCapTime (d k : Nat) (test : Word → Bool)
    (htest : polyTime id optionalPair (DomainHeader.paired test)) :
    polyTime separatePair id (rawCap d k test) := by
  let getMask := QueryDispatch.strip ∘ DomainHeader.rawDomains
  have hm := FrameWordScans.polyTime_comp DomainHeader.rawDomainsTime QueryDispatch.stripTime
  have hmask : polyTime separatePair id (getMask ∘ Prod.fst : Word × Word → Word) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairFirst id id) hm
  have htables := FrameWordScans.polyTime_comp (tableInputTime test htest) (collectTime d k)
  have hview : polyTime separatePair (fun q : Word × Option (Word × Word) =>
      separatePair (q.1, optionEncoding separatePair q.2))
      (fun p : Word × Word => (getMask p.1, TableScan.collect (readOne d k) (tableInput test p))) :=
    pairFanoutTime hmask <| RetainedPair.reencode (id : Word × Word → Word × Word)
      (fun _ => rfl) (fun _ => optionEncoding_pair _) htables
  have hpromote := RetainedPair.promoteOptionalTime
  have hpromote' : polyTime (fun q : Word × Option (Word × Word) =>
      separatePair (q.1, optionEncoding separatePair q.2))
      (optionEncoding (fun p : Word × (Word × Word) => separatePair (p.1, separatePair p.2)))
      (fun q : Word × Option (Word × Word) => q.2.map fun p => (q.1, p)) := by
    apply RetainedPair.reencode (id : Word × Option (Word × Word) → Word × Option (Word × Word))
      (fun ⟨_, q⟩ => by cases q <;> rfl) (fun ⟨_, q⟩ => by cases q <;> rfl) hpromote
  have hfirst := ScopeMask.pairFirst (id : Word → Word) separatePair
  have hsecond := ScopeMask.pairSecond (id : Word → Word) separatePair
  have hrender := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hsecond RetainedPair.secondTime) renderedTablesTime
  have hjoin := FrameWordScans.polyTime_comp (RetainedPair.fanout hfirst hrender)
    RetainedPair.concatTime
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hview hpromote')
      (RetainedPair.runOptional hjoin))
  intro p
  cases h : TableScan.collect (readOne d k) (tableInput test p) <;>
    simp [rawCap, h, Function.comp_def, getMask]

private theorem report_exact {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) (T : ExplicitTable S.D)
    {k : Nat} (bound : T.scope.card ≤ k) :
    let R := capTableRecord number T
    report (Fintype.card A) k (DomainHeader.dropCounts (DomainHeader.encode (capTokens number S C)), R) =
      writeTable ⟨R.scope, R.rows.filter (rowFits (capTokens number S C) R.scope)⟩ := by
  let masks := capTokens number S C
  let R := capTableRecord number T
  have ords : ∀ i ∈ R.scope, i < masks.length := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    rw [show masks.length = S.vars.length by simp [masks, capTokens]]
    exact List.idxOf_lt_length_iff.mpr (by simp [Frame.vars])
  have gatherAll (scope : List Nat) (h : ∀ i ∈ scope, i < masks.length) :
      (scope.mapM fun i => masks[i]?) = some (scope.map fun i => (masks[i]?).getD []) := by
    induction scope with
    | nil => rfl
    | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have his := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      simp [List.mapM_cons, List.getElem?_eq_getElem hx, his]
  have hstore : DomainHeader.dropCounts (DomainHeader.encode masks) =
      FrameWordScansSpec.writeCounted (masks.map (writeList unary)) := by
    exact DomainHeader.dropCounts_encode masks
  have hg := IndexedDomains.tableInput_exact masks R.scope ([] : List (List Nat))
  rw [gatherAll R.scope ords] at hg
  have hlocal :
      IndexedDomains.tableInput (FrameWordScansSpec.writeCounted (masks.map (writeList unary))) R.scope [] =
        some (writeList (writeList unary) (R.scope.map fun i => (masks[i]?).getD [])) := by
    unfold IndexedDomains.tableInput at hg ⊢
    cases h : R.scope.mapM (fun i => IndexedDomains.readReply
      (IndexedDomains.lookup (unary i, FrameWordScansSpec.writeCounted (masks.map (writeList unary))))) with
    | none => simp [h] at hg
    | some sel =>
      simp only [h, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq,
        List.append_cancel_right_eq, List.append_nil] at hg ⊢
      exact hg
  change report _ _ (DomainHeader.dropCounts (DomainHeader.encode masks), R) =
    writeTable ⟨R.scope, R.rows.filter (rowFits masks R.scope)⟩
  simp only [report, tableFields, gatheredInput, hstore, IndexedDomains.gather_scope, hlocal,
    FrameWordScansSpec.reply, strip_true, writeTable]
  exact congrArg ((writeList unary R.scope) ++ ·)
    (filterRowsWord_capTableRecord number T bound C)

private theorem collect_exact {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) {k : Nat}
    (bound : arityBounded k S) :
    let masks := capTokens number S C
    let R := capRecord (recordOf number S) masks
    let store := DomainHeader.dropCounts (DomainHeader.encode masks)
    TableScan.collect (readOne (Fintype.card A) k)
      (some (store, writeList writeTable (recordOf number S).tables)) =
      some (store, FrameWordScans.recordStream (R.tables.map writeTable)) := by
  let masks := capTokens number S C
  let store := DomainHeader.dropCounts (DomainHeader.encode masks)
  let render (T : TableRecord) := writeTable ⟨T.scope, T.rows.filter (rowFits masks T.scope)⟩
  have readTables (ts : List (ExplicitTable S.D)) (ok : ∀ T ∈ ts, T.scope.card ≤ k) :
      readList (readOne (Fintype.card A) k store) ts.length
        ((ts.map (capTableRecord number)).flatMap writeTable) =
      some ((ts.map (capTableRecord number)).map render, []) := by
    induction ts with
    | nil => rfl
    | cons T ts ih =>
      have ht := report_exact number S C T (ok T List.mem_cons_self)
      have htail := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
      have hread : readTable (writeTable (capTableRecord number T) ++
          (ts.map (capTableRecord number)).flatMap writeTable) =
          some (capTableRecord number T, (ts.map (capTableRecord number)).flatMap writeTable) :=
        readTable_exact.mpr rfl
      simp [readList, readOne, hread, ht, render, store, masks, htail]
  have ok : ∀ T ∈ S.tables, T.scope.card ≤ k := bound
  have ht := readTables S.tables ok
  change TableScan.collect _ (some (store, writeList writeTable (S.tables.map (capTableRecord number)))) =
    some (store, FrameWordScans.recordStream
      (((S.tables.map (capTableRecord number)).map fun T =>
        TableRecord.mk T.scope (T.rows.filter (rowFits masks T.scope))).map writeTable))
  simp only [TableScan.collect, writeList, readUnary_prefix, Option.bind_eq_bind,
    Option.bind_some, List.length_map, ht, List.map_map]
  rfl

private theorem renderedTables_exact (tables : List TableRecord) :
    renderedTables (FrameWordScans.recordStream (tables.map writeTable)) =
      writeList writeTable tables := by
  have h : ((tables.map writeTable).filter fun report => !report.isEmpty) = tables.map writeTable := by
    apply List.filter_eq_self.mpr
    intro report hreport
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hreport
    simp [writeTable, writeList, unary]
  simp only [renderedTables, CountedRecords.dropEmpty_recordStream, h, strip_true,
    CountedRecords.flatten_writeCounted, List.length_map, writeList, List.flatMap, List.cons_append]

private theorem rawCap_exact {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) {k : Nat}
    (bound : arityBounded k S) :
    rawCap (Fintype.card A) k (DomainHeader.closedTest number w)
      (DomainHeader.encode (capTokens number S C), FrameEncodingSpec.frameWord number S) =
    FrameEncodingSpec.writeRecord (capRecord (recordOf number S) (capTokens number S C)) := by
  let R := recordOf number S
  let masks := capTokens number S C
  have hclosed : R.domains.all (fun xs => DomainHeader.closedTest number w (writeList unary xs)) = true := by
    rw [List.all_eq_true]
    intro xs hxs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hxs
    unfold DomainHeader.closedTest
    rw [RecordNormalization.domainReply_written number S x]
    rfl
  have hread : DomainHeader.paired (DomainHeader.closedTest number w) (FrameEncodingSpec.frameWord number S) =
      some (DomainHeader.encode R.domains, writeList writeTable R.tables) := by
    rw [DomainHeader.paired, DomainHeader.read_eq]
    change (((readCounted (readCounted readUnary)
      (writeList (writeList unary) R.domains ++ writeList writeTable R.tables)).filter _).map _) = _
    rw [readCounted_prefix (readCounted_prefix readUnary_prefix)]
    simp [Option.filter, hclosed]
  dsimp only [R] at hread
  simp only [rawCap, tableInput, hread, Option.map_some, collect_exact number S C bound,
    Option.getD_some, DomainHeader.rawDomains_encode, strip_true, renderedTables_exact]
  rfl

private def keepTag (input : Word) : Word :=
  ((RetainedPair.nextArgument true input).map fun rest => true :: rest).getD []

private theorem keepTagTime : polyTime id id keepTag :=
  RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) <|
    FrameWordScans.polyTime_comp RetainedPair.duplicateTime
      (FrameWordScans.polyTime_comp (RetainedPair.mapRight true RetainedPair.truePrefixTime)
        RetainedPair.secondTime)

private def closedRaw (p : Word × Word) : Word :=
  keepTag (RetainedPair.selectPayload (true :: p.1, p.2))

private theorem closedRawTime : polyTime separatePair id closedRaw := by
  have h := FrameWordScans.polyTime_comp RetainedPair.selectPayloadTime keepTagTime
  have h' := FrameWordScans.polyTime_comp (RetainedPair.mapLeft RetainedPair.truePrefixTime) h
  exact h'

section

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private def maskWord (summary : Word) : Word :=
  QueryDispatch.strip (DomainHeader.rawDomains summary)

private theorem maskWordTime : polyTime id id maskWord :=
  FrameWordScans.polyTime_comp DomainHeader.rawDomainsTime QueryDispatch.stripTime

private noncomputable def fullResult (p : Word × Word) : Word :=
  let mask := maskWord p.1
  let closedCount := MaskListFold.closureListWord w number mask
  separatePair (closedCount ++ mask,
    closedRaw (rawCap (Fintype.card A) k (DomainHeader.closedTest number w) p, closedCount))

private theorem fullResultTime : polyTime separatePair id (fullResult number w k) := by
  have hm : polyTime separatePair id (maskWord ∘ Prod.fst : Word × Word → Word) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairFirst id id) maskWordTime
  have hc := FrameWordScans.polyTime_comp hm (routineTime (MaskListFold.closureListRoutine w number))
  have hleft := FrameWordScans.polyTime_comp (RetainedPair.fanout hc hm) RetainedPair.concatTime
  have hr := rawCapTime (Fintype.card A) k (DomainHeader.closedTest number w)
    (DomainHeader.closedPairTime number w)
  have hright := FrameWordScans.polyTime_comp (RetainedPair.fanout hr hc) closedRawTime
  exact RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
    (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hleft hright)

private noncomputable def run (input : Word) : Word :=
  ((splitMasks (Fintype.card A) input).map (fullResult number w k)).getD []

private theorem runTime : polyTime id id (run number w k) :=
  FrameWordScans.polyTime_comp (splitMasksTime (Fintype.card A))
    (RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word)) (ed := id)
      (fun p => (optionEncoding_pair p).symm) (fun _ => rfl)
      (RetainedPair.runOptional (fullResultTime number w k)))

private theorem closedRaw_exact (R : FrameEncodingSpec.FrameRecord) (C : List (List Nat))
    (closed : Bool) (count : Nat) :
    closedRaw (FrameEncodingSpec.writeRecord (capRecord R C), closed :: unary count) =
      frameReply (capRawWord R C closed) := by
  cases closed <;> rfl

private theorem run_exact (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x))
    (bound : arityBounded k S) :
    run number w k (ConsistencyTableWordsSpec.capInput number S C) =
      ConsistencyTableWordsSpec.capResult number S C := by
  have h : ∀ xs ∈ capTokens number S C, (writeList unary xs).length ≤
      Fintype.card A + 1 + Fintype.card A ^ 2 := by
    intro xs hx
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
    exact carrierTokens_bits_le number (Frame.eraseSubtype (C x))
  have hm : maskWord (DomainHeader.encode (capTokens number S C)) =
      ConsistencyTableWordsSpec.capsWord number S C := by
    rw [capsWord_eq]
    simp [maskWord, DomainHeader.rawDomains_encode, QueryDispatch.strip, RetainedPair.nextArgument]
  rw [ConsistencyTableWordsSpec.capInput, run, capsWord_eq, splitMasks_exact _ _ _ h]
  simp only [Option.map_some, Option.getD_some, fullResult, hm,
    MaskListFold.closureListWord_capsWord, rawCap_exact number S C bound, closedRaw_exact,
    capRawWord_eq, ConsistencyTableWordsSpec.capResult, ConsistencyTableWordsSpec.capOutput,
    List.cons_append]

end


end CapAssembly
theorem capTime : ConsistencyTableWordsSpec.CapTime.{u} := by
  intro A _ _ m w number k
  exact ⟨CapAssembly.run number w k, CapAssembly.runTime number w k,
    CapAssembly.run_exact number w k⟩


end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords.TableExtraction

open TimeModelSpec (Word unary optionalPair separatePair polyTime)
open FrameEncodingSpec (writeList)
open OracleDriver (WordRoutine)


private def parsed {S : Type} (read : Reader S) (start : S) : Word → Option (Word × Word)
  | [] => none
  | b :: bits =>
    match read start b with
    | none => none
    | some none => some ([b], bits)
    | some (some next) => (parsed read next bits).map fun p => (b :: p.1, p.2)

private theorem fold_failed {S : Type} (read : Reader S) (input buffer : Word) :
    input.foldl (accumulate read) (Mode.failed, buffer) = (Mode.failed, buffer) := by
  induction input with
  | nil => rfl
  | cons b rest ih => simpa [accumulate, emit] using ih

private theorem extract_parsed_aux {S : Type} (read : Reader S) (s : S) (input buffer : Word) :
    (let out := input.foldl (accumulate read) (Mode.scanning s, buffer)
     if Mode.accepted out.1 then true :: out.2.reverse else []) =
    ((parsed read s input).map fun p => true :: (buffer.reverse ++ separatePair p)).getD [] := by
  induction input generalizing s buffer with
  | nil => rfl
  | cons b rest ih =>
    cases h : read s b with
    | none =>
      simp [parsed, h, accumulate, emit, fold_failed, Mode.accepted]
    | some q =>
      cases q with
      | none =>
        simp [parsed, h, accumulate, emit, fold_suffix, Mode.accepted, separatePair, List.reverse_append,
          List.append_assoc]
      | some n =>
        simp only [parsed, h, List.foldl_cons, accumulate, emit]
        change (let out := List.foldl (accumulate read) (Mode.scanning n, [b, true] ++ buffer) rest
                if Mode.accepted out.1 then true :: out.2.reverse else []) = _
        rw [ih]
        cases parsed read n rest with
        | none => rfl
        | some p =>
          rcases p with ⟨body, tail⟩
          simp [separatePair, List.append_assoc]

private theorem extract_parsed {S : Type} (read : Reader S) (s : S) (input : Word) :
    TableExtraction.extract read s input = optionalPair (parsed read s input) := by
  rw [TableExtraction.extract, extract_parsed_aux]
  cases parsed read s input <;> rfl

private theorem routineTime {f : Word → Word} (r : WordRoutine id id f) :
    polyTime id id f :=
  ⟨r.code, ⟨r.finiteAlphabet⟩⟩

private theorem optionalPair_inj : Function.Injective optionalPair := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => cases h
  | some a =>
    cases b with
    | none => cases h
    | some b =>
      change true :: separatePair a = true :: separatePair b at h
      have eq := congrArg FrameWordScansSpec.readSeparatePair (List.cons.inj h).2
      rw [(FrameWordScans.separatePairCodec _ _ _).mpr rfl,
        (FrameWordScans.separatePairCodec _ _ _).mpr rfl] at eq
      exact congrArg some (Option.some.inj eq)

private def readUnaryBit : Reader Unit := fun _ b => some (if b then some () else none)

def unarySplit : Word → Option (Word × Word) := parsed readUnaryBit ()

theorem unarySplitTime : polyTime id optionalPair unarySplit := by
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (routineTime (TableExtraction.routine readUnaryBit ()))
  intro input
  exact (extract_parsed readUnaryBit () input).symm

theorem unarySplit_exact (i : Nat) (tail : Word) :
    unarySplit (unary i ++ tail) = some (unary i, tail) := by
  apply optionalPair_inj
  rw [unarySplit, ← extract_parsed]
  exact extract_of_reads (read_unary_token readUnaryBit () i none rfl rfl) tail

def maskSplit (d : Nat) : Word → Option (Word × Word) :=
  parsed (readTableBit d 1) (rowSize 0 1)

theorem maskSplitTime (d : Nat) : polyTime id optionalPair (maskSplit d) := by
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (routineTime (unaryListPrefixRoutine d))
  intro input
  exact (extract_parsed (readTableBit d 1) (rowSize 0 1) input).symm

theorem maskSplit_exact (d : Nat) (xs : List Nat) (tail : Word) (h : xs.length ≤ d) :
    maskSplit d (writeList unary xs ++ tail) = some (writeList unary xs, tail) := by
  apply optionalPair_inj
  rw [maskSplit, ← extract_parsed]
  exact unaryListPrefix_exact d xs tail h

end TopicsUA.CSP.ConsistencyTableWords.TableExtraction

namespace TopicsUA.CSP.ConsistencyTableWords.PointedAssembly

open TimeModelSpec (Word unary readUnary pairWords unpairWords separatePair optionalPair polyTime)
open FrameEncodingSpec (recordOf writeList frameReply)
open FrameEncoding
open FrameWordScans (recordStream polyTime_comp)
open OracleDriver (WordRoutine)
open TableExtraction (unarySplit unarySplitTime unarySplit_exact maskSplit maskSplitTime maskSplit_exact)

open private TableScan.encStateSize RetainedPair.truePrefixTime TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

private def readOld (_ input : Word) : Option (Word × Word) := unpairWords input

private def readNew (replacement input : Word) : Option (Word × Word) :=
  (unpairWords input).map fun p => (replacement, p.2)

private def iterateOld (x : Nat × TableScan.ScanState) : TableScan.ScanState :=
  (TableScan.stepState readOld)^[x.1] x.2

/-- Replace the indexed block of a marked stream. The original framing of
every other block is preserved. Missing records cause an empty reply. -/
private def updateStream (p : Word × Word) : Option Word :=
  ((TableScan.stepState readNew) (iterateOld (TableScan.prepareState (some p)))).map
    fun (_, written, unread) => written ++ unread

private theorem oldBound (store input old tail : Word) (h : readOld store input = some (old, tail)) :
    tail.length ≤ input.length ∧ old.length ≤ 1 * (store.length + input.length + 1) := by
  have hh := (TopicsUA.CSP.unpairWords_exact input old tail).mp h
  rw [← hh]
  simp [TimeModelSpec.pairWords]
  omega

private theorem readOldTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readOld p.1 p.2) :=
  polyTime_comp RetainedPair.secondTime TopicsUA.CSP.unpairWords_polyTime

private theorem readNewTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readNew p.1 p.2) := by
  have hread : polyTime (id : Word → Word) (CapAssembly.optionEncoding separatePair)
      unpairWords := RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
      (fun w => by simp only [id_eq]; cases unpairWords w <;> rfl) TopicsUA.CSP.unpairWords_polyTime
  have h := CapAssembly.keepOptionalRightTime hread
  let enc (p : Word × (Word × Word)) := separatePair (p.1, separatePair p.2)
  have hkeep : polyTime enc separatePair (fun p : Word × (Word × Word) => (p.1, p.2.2)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) RetainedPair.secondTime
  have hmap := RetainedPair.mapOptionalTime hkeep
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp h hmap)
  rintro ⟨new, input⟩
  unfold readNew
  simp only [Function.comp_apply, id_eq]
  cases unpairWords input <;> rfl

private theorem prepareStateTime :
    polyTime optionalPair (CountedWordLoop.encodeWith TableScan.encodeState) TableScan.prepareState :=
  RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun _ => rfl) (fun input => by
      unfold CountedWordLoop.encodeWith CountedWordLoop.encode
      change unary (TableScan.prepare input).1 ++
        TableScan.encodeState (TableScan.prepareState input).2 =
        unary (TableScan.prepare input).1 ++ (TableScan.prepare input).2
      rw [TableScan.prepareState_enc]) TableScan.prepareTime

private theorem finishStreamTime :
    polyTime TableScan.encodeState frameReply (fun p : TableScan.ScanState =>
      p.map fun (_, written, unread) => written ++ unread) := by
  let enc (p : Word × Word × Word) := separatePair (p.1, separatePair p.2)
  have hdrop : polyTime enc separatePair Prod.snd := ScopeMask.pairSecond id separatePair
  have hout := RetainedPair.mapOptionalTime (polyTime_comp hdrop RetainedPair.concatTime)
  exact RetainedPair.reencode (id : TableScan.ScanState → TableScan.ScanState)
    (fun p => by cases p with | none => rfl | some p => rcases p with ⟨_, _, _⟩; rfl)
    (fun p => by cases p with | none => rfl | some p => rcases p with ⟨_, _, _⟩; rfl) hout

private theorem updateStreamTime : polyTime separatePair frameReply updateStream := by
  have htag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode (fun p : Word × Word => separatePair p) (fun _ => rfl) (fun _ => rfl)
      RetainedPair.truePrefixTime
  obtain ⟨size, hsize⟩ := TableScan.encStateSize readOld 1 oldBound
  have hloop : polyTime (CountedWordLoop.encodeWith TableScan.encodeState) TableScan.encodeState
      iterateOld := CountedWordLoop.iterateEncodedTime (TableScan.stepStateTime readOld readOldTime)
        size hsize
  have hnew := TableScan.stepStateTime readNew readNewTime
  exact polyTime_comp (polyTime_comp (polyTime_comp (polyTime_comp htag prepareStateTime) hloop)
    hnew) finishStreamTime

private theorem recordStream_cons (p : Word) (ps : List Word) :
    recordStream (p :: ps) = pairWords p (recordStream ps) := by
  simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]

private theorem stepOld_iterates (new done : Word) (ps : List Word) (i : Nat)
    (valid : i ≤ ps.length) :
    (TableScan.stepState readOld)^[i] (some (new, done, recordStream ps)) =
      some (new, done ++ recordStream (ps.take i), recordStream (ps.drop i)) := by
  induction i generalizing ps done with
  | zero => simp [recordStream]
  | succ i ih =>
    cases ps with
    | nil => simp at valid
    | cons p ps =>
      rw [Function.iterate_succ_apply, recordStream_cons]
      simp only [TableScan.stepState, readOld, TopicsUA.CSP.unpairWords_pair, Option.bind_eq_bind,
        Option.bind_some]
      rw [ih _ _ (Nat.le_of_succ_le_succ valid)]
      simp [recordStream, List.append_assoc]

private theorem updateStream_exact (new : Word) (ps : List Word) (i : Nat)
    (valid : i < ps.length) :
    updateStream (new, unary i ++ recordStream ps) = some (recordStream (ps.set i new)) := by
  have hprepare : TableScan.prepareState (some (new, unary i ++ recordStream ps)) =
      (i, some (new, [], recordStream ps)) := by
    simp [TableScan.prepareState, TableScan.prepare, readUnary_prefix, TableScan.state_decode]
  rw [updateStream, hprepare, iterateOld, stepOld_iterates new [] ps i valid.le]
  rw [List.set_eq_take_append_cons_drop, ite_eq_left valid, List.drop_eq_getElem_cons valid,
    recordStream_cons]
  simp [TableScan.stepState, readNew, TopicsUA.CSP.unpairWords_pair, recordStream,
    List.append_assoc]

private abbrev Pointed := Word × Word × Word

private def pointWire (p : Pointed) : Word :=
  separatePair (p.1, separatePair p.2)

private def readPointed (readSecond : Word → Option (Word × Word)) (input : Word) : Option Pointed :=
  (unarySplit input).bind fun p => (readSecond p.2).map fun x => (p.1, x)

private theorem readPointedTime (readSecond : Word → Option (Word × Word))
    (hr : polyTime id optionalPair readSecond) :
    polyTime id (CapAssembly.optionEncoding pointWire) (readPointed readSecond) := by
  have hr' : polyTime (id : Word → Word) (CapAssembly.optionEncoding separatePair) readSecond :=
    RetainedPair.reencode id (fun _ => rfl) (fun p => by simp only [id_eq]; cases readSecond p <;> rfl) hr
  have h₁ : polyTime (id : Word → Word) (CapAssembly.optionEncoding separatePair) unarySplit :=
    RetainedPair.reencode id (fun _ => rfl) (fun p => by simp only [id_eq]; cases unarySplit p <;> rfl) unarySplitTime
  exact polyTime_comp h₁ (CapAssembly.optionBindTime (CapAssembly.keepOptionalRightTime hr'))

private def pinField (input : Word) : Option (Word × Word) :=
  (unarySplit input).map fun (a, rest) => (unary 1 ++ a, rest)

private theorem pinFieldTime : polyTime id optionalPair pinField := by
  have hm := RetainedPair.mapOptionalTime (RetainedPair.mapLeft (TableReplyParts.prependTime (unary 1)))
  have hm' : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (unary 1 ++ p.1, p.2))) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) hm
  exact polyTime_comp unarySplitTime hm'

universe u

open FiniteDecisionSpec
open ConsistencyTableWordsSpec (maskTokens capsWord capInput capAtInput pinAtInput
  capResult capAtResult pinAtResult capOutput)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

open private RecordNormalization.domainReply_written from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private noncomputable def markedDomains (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (input : Word) : Word :=
  ((DomainHeader.paired (DomainHeader.closedTest number w) input).map fun p =>
    DomainHeader.dropCounts p.1).getD []

private theorem markedDomainsTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (markedDomains number w) := by
  have ht : polyTime separatePair id (fun p : Word × Word => DomainHeader.dropCounts p.1) :=
    polyTime_comp (ScopeMask.pairFirst id id) DomainHeader.dropCountsTime
  have h := RetainedPair.runOptional ht
  have h' : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map (fun q => DomainHeader.dropCounts q.1)).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) h
  exact polyTime_comp (DomainHeader.closedPairTime number w) h'

private theorem markedDomains_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    markedDomains number w (frameWord number S) =
      FrameWordScansSpec.writeCounted ((recordOf number S).domains.map (writeList unary)) := by
  let R := recordOf number S
  have htest : R.domains.all (fun d => DomainHeader.closedTest number w (writeList unary d)) = true := by
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    unfold DomainHeader.closedTest
    rw [RecordNormalization.domainReply_written number S x]
    rfl

  change markedDomains number w (FrameEncodingSpec.writeRecord R) = _
  rw [markedDomains, DomainHeader.paired, DomainHeader.read_eq, FrameEncodingSpec.writeRecord,
    readCounted_prefix (readCounted_prefix readUnary_prefix)]
  simp only [Option.filter_some, htest, ite_true, Option.map_some, Option.getD_some]
  exact DomainHeader.dropCounts_encode R.domains

private def dropUnary (input : Word) : Word := ((unarySplit input).map Prod.snd).getD []

private theorem dropUnaryTime : polyTime id id dropUnary := by
  have ht := RetainedPair.runOptional RetainedPair.secondTime
  have ht' : polyTime optionalPair id (fun q : Option (Word × Word) => (q.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) ht
  exact polyTime_comp unarySplitTime ht'

private def maskedWire (p : Pointed × Word) : Word := separatePair (pointWire p.1, p.2)

private theorem idxTime : polyTime maskedWire id (fun p : Pointed × Word => p.1.1) :=
  polyTime_comp (ScopeMask.pairFirst pointWire id) (ScopeMask.pairFirst id separatePair)

private theorem pointNewTime : polyTime maskedWire id (fun p : Pointed × Word => p.1.2.1) :=
  polyTime_comp (polyTime_comp (ScopeMask.pairFirst pointWire id)
    (ScopeMask.pairSecond id separatePair)) (ScopeMask.pairFirst id id)

private theorem pointFrameTime : polyTime maskedWire id (fun p : Pointed × Word => p.1.2.2) :=
  polyTime_comp (polyTime_comp (ScopeMask.pairFirst pointWire id)
    (ScopeMask.pairSecond id separatePair)) RetainedPair.secondTime

private theorem markedTime : polyTime maskedWire id (Prod.snd : Pointed × Word → Word) :=
  ScopeMask.pairSecond pointWire id

private def changedMasks (p : Pointed × Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (DomainHeader.unaryPrefix p.2 ++
    QueryDispatch.strip (frameReply (updateStream (p.1.2.1, p.1.1 ++ dropUnary p.2)))))

private theorem changedMasksTime : polyTime maskedWire id changedMasks := by
  have hskip := polyTime_comp (RetainedPair.fanout idxTime (polyTime_comp markedTime dropUnaryTime))
    RetainedPair.concatTime
  have hword : polyTime separatePair id (fun p : Word × Word => frameReply (updateStream p)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      updateStreamTime
  have hupdate := polyTime_comp (CapAssembly.pairFanoutTime pointNewTime hskip) hword
  have hraw : polyTime maskedWire id (fun p : Pointed × Word =>
      DomainHeader.unaryPrefix p.2 ++
        QueryDispatch.strip (frameReply (updateStream (p.1.2.1, p.1.1 ++ dropUnary p.2)))) :=
    polyTime_comp (RetainedPair.fanout (polyTime_comp markedTime DomainHeader.unaryPrefixTime)
      (polyTime_comp hupdate QueryDispatch.stripTime)) RetainedPair.concatTime
  have hflatten := polyTime_comp (em := (id : Word → Word)) hraw CountedRecords.flattenTime
  have hresult := polyTime_comp (em := (id : Word → Word)) hflatten QueryDispatch.stripTime
  exact RetainedPair.reencode (id : Pointed × Word → Pointed × Word)
    (fun _ => rfl) (fun _ => rfl) hresult

private theorem changedMasks_exact (idx : Nat) (C : List Nat) (frame : Word) (ds : List (List Nat))
    (hi : idx < ds.length) :
    changedMasks ((unary idx, writeList unary C, frame),
      FrameWordScansSpec.writeCounted (ds.map (writeList unary))) =
        writeList (writeList unary) (ds.set idx C) := by
  let ps := ds.map (writeList unary)
  have hstore : FrameWordScansSpec.writeCounted ps = unary ps.length ++ recordStream ps := rfl
  have hlen : idx < ps.length := by simpa [ps] using hi
  change changedMasks ((unary idx, writeList unary C, frame), FrameWordScansSpec.writeCounted ps) = _
  have hset : ps.set idx (writeList unary C) = (ds.set idx C).map (writeList unary) := by
    simp [ps, List.map_set]
  simp only [changedMasks, hstore, DomainHeader.unaryPrefix, readUnary_prefix, Option.map_some,
    Function.comp_apply, Option.getD_some, dropUnary, updateStream_exact _ _ _ hlen, frameReply,
    QueryDispatch.strip, RetainedPair.nextArgument, unarySplit_exact]
  rw [hset]
  have hcount : ps.length = ((ds.set idx C).map (writeList unary)).length := by simp [ps]
  rw [hcount]
  change QueryDispatch.strip (CountedRecords.flatten
    (FrameWordScansSpec.writeCounted ((ds.set idx C).map (writeList unary)))) = _
  rw [CountedRecords.flatten_writeCounted]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, writeList, List.flatMap_def]

private def checkpoint (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (p : Pointed × Word) : Word :=
  pointedMaskCheck number w (QueryDispatch.strip (IndexedDomains.lookup (p.1.1, p.2)) ++ p.1.2.1)

private theorem checkpointTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime maskedWire id (checkpoint number w) := by
  have hlookup := polyTime_comp (CapAssembly.pairFanoutTime idxTime markedTime)
    (polyTime_comp IndexedDomains.lookupTime QueryDispatch.stripTime)
  have harg := polyTime_comp (RetainedPair.fanout hlookup pointNewTime) RetainedPair.concatTime
  let r := pointedMaskRoutine number w
  exact polyTime_comp harg (show polyTime id id (pointedMaskCheck number w) from
    ⟨r.code, ⟨r.finiteAlphabet⟩⟩)

private noncomputable def storeFor (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (p : Pointed) : Pointed × Word :=
  (p, markedDomains number w p.2.2)

private theorem storeForTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime pointWire maskedWire (storeFor number w) := by
  have hid : polyTime pointWire pointWire (id : Pointed → Pointed) :=
    RetainedPair.reencode pointWire (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
  have hframe : polyTime pointWire id (fun p : Pointed => p.2.2) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime
  exact CapAssembly.pairFanoutTime hid (polyTime_comp hframe (markedDomainsTime number w))

private def capArgument (p : Pointed × Word) : Word :=
  changedMasks p ++ p.1.2.2

private theorem capArgumentTime : polyTime maskedWire id capArgument :=
  polyTime_comp (RetainedPair.fanout changedMasksTime pointFrameTime) RetainedPair.concatTime


private def singleMask (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x))
    (y : S.Variable) : Finset (S.D y) :=
  if e : x = y then e ▸ C else Finset.univ

private def pointInput (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) : Pointed :=
  (unary (S.vars.idxOf x), writeList unary (maskTokens number S C), frameWord number S)

private theorem changedMasks_point (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    changedMasks (storeFor number w (pointInput number S x C)) =
      capsWord number S (singleMask S x C) := by
  have hi : S.vars.idxOf x < (recordOf number S).domains.length := by
    rw [show (recordOf number S).domains.length = S.vars.length by simp [recordOf]]
    exact List.idxOf_lt_length_iff.mpr (by simp [Frame.vars])
  simp only [pointInput, storeFor, markedDomains_exact]
  rw [changedMasks_exact _ _ _ _ hi, maskTokens_eq_carrierTokens, pointedTokens_set, capsWord_eq]
  rfl

private theorem capArgument_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    capArgument (storeFor number w (pointInput number S x C)) =
      capInput number S (singleMask S x C) := by
  rw [capArgument, changedMasks_point]
  rfl

private theorem checkpoint_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    checkpoint number w (storeFor number w (pointInput number S x C)) =
      if C.Nonempty ∧ C ⊂ Finset.univ then
        true :: decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C)) :: unary (C.card ^ m)
      else [] := by
  have hget : (recordOf number S).domains[S.vars.idxOf x]? =
      some (carrierTokens number (S.domains x)) := by
    rw [recordDomains_eq, capTokens_at, eraseSubtype_univ]
  simp only [checkpoint, pointInput, storeFor, markedDomains_exact, IndexedDomains.lookup_exact,
    List.getElem?_map, hget, Option.map_some, FrameWordScansSpec.reply, QueryDispatch.strip,
    RetainedPair.nextArgument]
  exact pointedMaskCheck_capAt number S x C

private theorem readPointed_capAt (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) :
    readPointed (maskSplit (Fintype.card A)) (capAtInput number S x C) =
      some (pointInput number S x C) := by
  have hlen : (maskTokens number S C).length ≤ Fintype.card A := by
    rw [maskTokens_eq_carrierTokens, carrierTokens_length]
    exact Finset.card_le_univ _
  simp only [readPointed, capAtInput, List.append_assoc, unarySplit_exact, Option.bind_some,
    maskSplit_exact _ _ _ hlen, Option.map_some, pointInput]

private theorem readPointed_pinAt (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (a : S.D x) :
    readPointed pinField (pinAtInput number S x a) = some (pointInput number S x {a}) := by
  have hmask : maskTokens number S ({a} : Finset (S.D x)) = [(number a.val).val] := by
    rw [maskTokens_eq_carrierTokens]
    simp [carrierTokens, Frame.eraseSubtype]
  simp only [readPointed, pinAtInput, List.append_assoc, unarySplit_exact, Option.bind_some,
    pinField, Option.map_some, pointInput, hmask, writeList, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]

private noncomputable def rawFromArgument (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) : Word :=
  ((CapAssembly.splitMasks (Fintype.card A) input).map
    (CapAssembly.rawCap (Fintype.card A) k (DomainHeader.closedTest number w))).getD []

private theorem rawFromArgumentTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    polyTime id id (rawFromArgument number w k) := by
  have h := CapAssembly.rawCapTime (Fintype.card A) k (DomainHeader.closedTest number w)
    (DomainHeader.closedPairTime number w)
  have ht := RetainedPair.runOptional h
  exact polyTime_comp (CapAssembly.splitMasksTime (Fintype.card A))
    (RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) ht)

private theorem rawFromArgument_exact (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) {k : Nat} (h : arityBounded k S) :
    rawFromArgument number w k (capInput number S C) =
      FrameEncodingSpec.writeRecord (capRecord (recordOf number S) (capTokens number S C)) := by
  have hbits : ∀ xs ∈ capTokens number S C, (writeList unary xs).length ≤
      Fintype.card A + 1 + Fintype.card A ^ 2 := by
    intro xs hx
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
    exact carrierTokens_bits_le number (Frame.eraseSubtype (C x))
  rw [rawFromArgument, capInput, capsWord_eq, CapAssembly.splitMasks_exact _ _ _ hbits]
  exact CapAssembly.rawCap_exact number S C h

private noncomputable def finishCapAt (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (p : Pointed × Word) : Word :=
  let checked := checkpoint number w p
  let control := QueryDispatch.strip checked
  let raw := CapAssembly.closedRaw (rawFromArgument number w k (capArgument p), control)
  RetainedPair.selectPayload (true :: separatePair (control ++ changedMasks p, raw), checked)

private theorem finishCapAtTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) : polyTime maskedWire id (finishCapAt number w k) := by
  have hc := checkpointTime number w
  have hcontrol := polyTime_comp hc QueryDispatch.stripTime
  have hleft := polyTime_comp (RetainedPair.fanout hcontrol changedMasksTime) RetainedPair.concatTime
  have hraw := polyTime_comp capArgumentTime (rawFromArgumentTime number w k)
  have hright := polyTime_comp (RetainedPair.fanout hraw hcontrol) CapAssembly.closedRawTime
  have hpair : polyTime maskedWire id (fun p : Pointed × Word =>
      separatePair (QueryDispatch.strip (checkpoint number w p) ++ changedMasks p,
        CapAssembly.closedRaw (rawFromArgument number w k (capArgument p),
          QueryDispatch.strip (checkpoint number w p)))) :=
    RetainedPair.reencode (id : Pointed × Word → Pointed × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout hleft hright)
  have hout := polyTime_comp (RetainedPair.fanout
    (polyTime_comp hpair RetainedPair.truePrefixTime) hc) RetainedPair.selectPayloadTime
  exact hout

private theorem finishCapAt_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) {k : Nat} (h : arityBounded k S) :
    finishCapAt number w k (storeFor number w (pointInput number S x C)) =
      capAtResult number S x C := by
  rw [finishCapAt, checkpoint_exact, capAtResult]
  by_cases hC : C.Nonempty ∧ C ⊂ Finset.univ
  · rw [ite_eq_left hC, ite_eq_left hC, capArgument_exact, rawFromArgument_exact number S _ h,
      changedMasks_point]
    have bit :
        decide (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype (singleMask S x C y))) =
          decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C)) :=
      Bool.decide_congr (pointClosed_iff S x C)
    have raw : capRawWord (recordOf number S) (capTokens number S (singleMask S x C))
        (decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C))) =
        (S.cap (singleMask S x C)).map (FrameEncodingSpec.frameWord number) := by
      rw [← bit, capRawWord_eq]
    simp only [RetainedPair.selectPayload, List.head?_cons, ite_true, QueryDispatch.strip,
      RetainedPair.nextArgument, Option.getD_some, CapAssembly.closedRaw_exact, capOutput,
      List.cons_append, capAt, ite_eq_left hC, raw]
    rfl
  · rw [ite_eq_right hC, ite_eq_right hC]
    rfl

private noncomputable def capAtRun (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  ((readPointed (maskSplit (Fintype.card A)) input).map fun p =>
    finishCapAt number w k (storeFor number w p)).getD []

private theorem capAtRunTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) : polyTime id id (capAtRun number w k) :=
  polyTime_comp (readPointedTime _ (maskSplitTime (Fintype.card A)))
    (RetainedPair.runOptional (polyTime_comp (storeForTime number w) (finishCapAtTime number w k)))

private theorem capAtRun_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (C : Finset (S.D x)) {k : Nat} (h : arityBounded k S) :
    capAtRun number w k (capAtInput number S x C) = capAtResult number S x C := by
  rw [capAtRun, readPointed_capAt]
  exact finishCapAt_exact number S x C h

private noncomputable def pinAtRun (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  ((readPointed pinField input).map fun p =>
    CapAssembly.run number w k (capArgument (storeFor number w p))).getD []

private theorem pinAtRunTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) : polyTime id id (pinAtRun number w k) :=
  polyTime_comp (readPointedTime _ pinFieldTime)
    (RetainedPair.runOptional (polyTime_comp
      (polyTime_comp (storeForTime number w) capArgumentTime) (CapAssembly.runTime number w k)))

private theorem pinAtRun_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) (a : S.D x) {k : Nat} (h : arityBounded k S) :
    pinAtRun number w k (pinAtInput number S x a) = pinAtResult number S x a := by
  simp only [pinAtRun, readPointed_pinAt, Option.map_some, Option.getD_some, capArgument_exact,
    CapAssembly.run_exact number w k S _ h]
  have he : singleMask S x {a} = fun y => if e : x = y then {e ▸ a} else Finset.univ := by
    funext y
    by_cases e : x = y
    · subst y
      simp [singleMask]
    · simp [singleMask, e]
  rw [he]
  rfl

end TopicsUA.CSP.ConsistencyTableWords.PointedAssembly

namespace TopicsUA.CSP.ConsistencyTableWords

universe u

theorem capAtTime : ConsistencyTableWordsSpec.CapAtTime.{u} := by
  intro A _ _ m w number k
  exact ⟨PointedAssembly.capAtRun number w k, PointedAssembly.capAtRunTime number w k,
    fun S x C h => PointedAssembly.capAtRun_exact number S x C h⟩

theorem pinAtTime : ConsistencyTableWordsSpec.PinAtTime.{u} := by
  intro A _ _ m w number k
  exact ⟨PointedAssembly.pinAtRun number w k, PointedAssembly.pinAtRunTime number w k,
    fun S x a h => PointedAssembly.pinAtRun_exact number S x a h⟩

end TopicsUA.CSP.ConsistencyTableWords


namespace TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

open TimeModelSpec (Word unary)
open FrameEncodingSpec (TableRecord writeList writeTable)

/-- A terminator precedes every continuation in Boolean lexicographic order. -/
def listKey (atom : X → Word) : List X → Word
  | [] => [false]
  | x :: xs => true :: (atom x ++ listKey atom xs)

private theorem unary_lt_append (n m : Nat) (h : n < m) (a b : Word) :
    unary n ++ a < unary m ++ b := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      change false :: a < true :: (unary m ++ b)
      exact List.Lex.rel (by decide)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      change true :: (unary n ++ a) < true :: (unary m ++ b)
      exact List.Lex.cons (ih m (Nat.lt_of_succ_lt_succ h))

private theorem listKey_lt_append {X : Type*} [LT X] (atom : X → Word)
    (hAtom : ∀ x y : X, x < y → ∀ a b : Word, atom x ++ a < atom y ++ b)
    {xs ys : List X} (h : xs < ys) (a b : Word) :
    listKey atom xs ++ a < listKey atom ys ++ b := by
  change List.Lex (· < ·) xs ys at h
  induction h with
  | nil =>
    exact List.Lex.rel (by decide)
  | cons h ih =>
    simp only [listKey, List.cons_append, List.append_assoc]
    exact List.Lex.cons (List.Lex.append_left _ ih _)
  | rel h =>
    simp only [listKey, List.cons_append, List.append_assoc]
    exact List.Lex.cons (hAtom _ _ h _ _)

universe u

variable {A : Type u} [Fintype A] [LinearOrder A]

def key (number : A ≃ Fin (Fintype.card A)) (T : TableRecord) : Word :=
  listKey unary T.scope ++ listKey (listKey unary) (T.rows.map (List.map (tokenRank number)))

theorem key_lt (number : A ≃ Fin (Fintype.card A)) (P Q : TableRecord)
    (less : recordOrderKey number P < recordOrderKey number Q) :
    key number P < key number Q := by
  rcases Prod.Lex.lt_iff.mp less with lessScope | ⟨sameScope, lessRows⟩
  · exact listKey_lt_append unary unary_lt_append lessScope _ _
  · change P.scope = Q.scope at sameScope
    change P.rows.map (List.map (tokenRank number)) < Q.rows.map (List.map (tokenRank number)) at lessRows
    unfold key
    rw [sameScope]
    apply List.Lex.append_left
    have h := listKey_lt_append (listKey unary)
      (fun _ _ lt => listKey_lt_append unary unary_lt_append lt) lessRows [] []
    simpa using h

theorem key_lt_iff (number : A ≃ Fin (Fintype.card A)) (P Q : TableRecord) :
    key number P < key number Q ↔ recordOrderKey number P < recordOrderKey number Q := by
  constructor
  · intro lt
    rcases lt_trichotomy (recordOrderKey number P) (recordOrderKey number Q) with h | h | h
    · exact h
    · have e := recordOrderKey_injective number h
      exact False.elim ((ne_of_lt lt) (congrArg (key number) e))
    · exact False.elim (asymm lt (key_lt number Q P h))
  · exact key_lt number P Q

private theorem separatePair_lt {a b : Word} (h : a < b) (p q : Word) :
    TimeModelSpec.separatePair (a, p) < TimeModelSpec.separatePair (b, q) := by
  change List.Lex (· < ·) a b at h
  induction h with
  | nil => exact List.Lex.rel (by decide)
  | cons h ih => exact List.Lex.cons (List.Lex.cons ih)
  | rel h => exact List.Lex.cons (List.Lex.rel h)

/-- A lexicographic comparison sees the carrier-order key before the table
record. Equal keys correspond to identical records. -/
def entry (number : A ≃ Fin (Fintype.card A)) (T : TableRecord) : Word :=
  TimeModelSpec.separatePair (key number T, writeTable T)

private theorem entry_lt (number : A ≃ Fin (Fintype.card A)) (P Q : TableRecord)
    (h : recordOrderKey number P < recordOrderKey number Q) :
    entry number P < entry number Q :=
  separatePair_lt (key_lt number P Q h) _ _

private theorem entry_lt_iff (number : A ≃ Fin (Fintype.card A)) (P Q : TableRecord) :
    entry number P < entry number Q ↔ recordOrderKey number P < recordOrderKey number Q := by
  constructor
  · intro lt
    rcases lt_trichotomy (recordOrderKey number P) (recordOrderKey number Q) with h | h | h
    · exact h
    · exact False.elim ((ne_of_lt lt) (congrArg (entry number) (recordOrderKey_injective number h)))
    · exact False.elim (asymm lt (entry_lt number Q P h))
  · exact entry_lt number P Q

private theorem entry_injective (number : A ≃ Fin (Fintype.card A)) :
    Function.Injective (entry number) := by
  intro P Q same
  apply recordOrderKey_injective number
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    exact (ne_of_lt (entry_lt number Q P h)) same.symm
  · apply le_of_not_gt
    intro h
    exact (ne_of_lt (entry_lt number P Q h)) same

theorem sort_entries (number : A ≃ Fin (Fintype.card A)) (tables : List TableRecord) :
    (tables.map (entry number)).toFinset.sort = (sortRecords number tables).map (entry number) := by
  let toWord : TableRecord ↪ Word := ⟨entry number, entry_injective number⟩
  let : LinearOrder TableRecord := LinearOrder.lift' (recordOrderKey number) (recordOrderKey_injective number)
  have hmap : tables.toFinset.map toWord = (tables.map (entry number)).toFinset := by
    ext a
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_map]
    rfl
  rw [← hmap]
  apply (Finset.map_sort toWord tables.toFinset (· ≤ ·) (· ≤ ·) ?_).symm
  intro P _ Q _
  change recordOrderKey number P ≤ recordOrderKey number Q ↔ entry number P ≤ entry number Q
  rw [← not_lt, ← not_lt, entry_lt_iff]

end TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

namespace TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

open TimeModelSpec (Word unary readUnary separatePair optionalPair polyTime)
open FrameEncodingSpec (TableRecord writeList writeTable readCounted)
open FrameEncoding
open FrameWordScansSpec (Config Runs ExactRuns Instruction compile unaryNext
  transfer_runs skipUnary_runs machine words_polyTime_of_runs)
open Turing TM2
open Function (update)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace ScopeKey

set_option backward.isDefEq.respectTransparency false

private inductive Stack
  | input | buffer | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .output}, by intro k; cases k <;> simp⟩

private inductive Label
  | count | read (boundary : Bool) | mark (bit : Bool) | put (bit : Bool) | endKey
  | write | halt
  deriving Fintype

private def code : Label → Instruction Stack Label
  | .count => .pop .input (unaryNext .count (.read true) .halt)
  | .read boundary => .pop .input fun
    | none => .endKey
    | some b => if boundary then .mark b else .put b
  | .mark b => .push .buffer true (.put b)
  | .put b => .push .buffer b (.read (!b))
  | .endKey => .push .buffer false .write
  | .write => .transfer .buffer .output (by decide) .halt
  | .halt => .stop

private def stock (input buffer output : Word) : Stack → Word
  | .input => input
  | .buffer => buffer
  | .output => output

@[local simp] private theorem input_update (a b c a' : Word) :
    update (stock a b c) Stack.input a' = stock a' b c := by
  funext i
  cases i <;> rfl

@[local simp] private theorem buffer_update (a b c b' : Word) :
    update (stock a b c) Stack.buffer b' = stock a b' c := by
  funext i
  cases i <;> rfl

@[local simp] private theorem output_update (a b c c' : Word) :
    update (stock a b c) Stack.output c' = stock a b c' := by
  funext i
  cases i <;> rfl

/-- Insert a continuation before each unary token and terminate the list
after the last token. -/
private def encode : Bool → Word → Word
  | _, [] => [false]
  | boundary, bit :: tail =>
    (if boundary then [true, bit] else [bit]) ++ encode (!bit) tail

def run (input : Word) : Word :=
  ((readUnary input).map fun (_, tail) => encode true tail).getD []

private def cfg (label : Option Label) (reg : Option Bool) (input buffer output : Word) :
    Config Stack Label :=
  ⟨label, reg, stock input buffer output⟩

private theorem readRuns (input buffer : Word) (boundary : Bool) (reg : Option Bool) :
    Runs code (cfg (some (.read boundary)) reg input buffer [])
      (cfg (some .write) none [] ((encode boundary input).reverse ++ buffer) [])
      (3 * input.length + 2) := by
  induction input generalizing buffer boundary reg with
  | nil =>
    have h₁ : Runs code (cfg (some (.read boundary)) reg [] buffer [])
        (cfg (some .endKey) none [] buffer []) 1 := by
      apply Runs.one
      simp [cfg, stock, compile, code]
    have h₂ : Runs code (cfg (some .endKey) none [] buffer [])
        (cfg (some .write) none [] (false :: buffer) []) 1 := by
      apply Runs.one
      simp [cfg, stock, compile, code]
    exact h₁.append h₂
  | cons b input ih =>
    cases boundary
    · have h₁ : Runs code (cfg (some (.read false)) reg (b :: input) buffer [])
          (cfg (some (.put b)) (some b) input buffer []) 1 := by
        apply Runs.one
        simp [cfg, stock, compile, code]
      have h₂ : Runs code (cfg (some (.put b)) (some b) input buffer [])
          (cfg (some (.read (!b))) (some b) input (b :: buffer) []) 1 := by
        apply Runs.one
        simp [cfg, stock, compile, code]
      have h := ((h₁.append h₂).append (ih (b :: buffer) (!b) (some b))).mono
        (show 1 + 1 + (3 * input.length + 2) ≤ 3 * (b :: input).length + 2 by simp; omega)
      simpa [encode, List.reverse_append, List.append_assoc] using h
    · have h₁ : Runs code (cfg (some (.read true)) reg (b :: input) buffer [])
          (cfg (some (.mark b)) (some b) input buffer []) 1 := by
        apply Runs.one
        simp [cfg, stock, compile, code]
      have h₂ : Runs code (cfg (some (.mark b)) (some b) input buffer [])
          (cfg (some (.put b)) (some b) input (true :: buffer) []) 1 := by
        apply Runs.one
        simp [cfg, stock, compile, code]
      have h₃ : Runs code (cfg (some (.put b)) (some b) input (true :: buffer) [])
          (cfg (some (.read (!b))) (some b) input (b :: true :: buffer) []) 1 := by
        apply Runs.one
        simp [cfg, stock, compile, code]
      have h := (((h₁.append h₂).append h₃).append (ih (b :: true :: buffer) (!b) (some b))).mono
        (show 1 + 1 + 1 + (3 * input.length + 2) ≤ 3 * (b :: input).length + 2 by simp; omega)
      simpa [encode, List.reverse_append, List.append_assoc] using h

private theorem encode_length (b : Bool) (input : Word) :
    (encode b input).length ≤ 2 * input.length + 1 := by
  induction input generalizing b with
  | nil => simp [encode]
  | cons bit input ih =>
    have h := ih (!bit)
    cases b <;> simp [encode] <;> omega

theorem run_length (input : Word) : (run input).length ≤ 2 * input.length + 1 := by
  unfold run
  cases h : readUnary input with
  | none => simp
  | some p =>
    rcases p with ⟨n, tail⟩
    rw [readUnary_exact.mp h]
    simp only [Option.map_some, Option.getD_some, List.length_append, unary,
      List.length_replicate, List.length_cons, List.length_nil]
    have h := encode_length true tail
    omega

private theorem runs (input : Word) :
    Runs code (cfg (some .count) none input [] [])
      (cfg none none [] [] (run input)) (6 * input.length + 6) := by
  have scan := skipUnary_runs code Stack.input .count (.read true) .halt rfl (stock [] [] []) none input
  cases h : readUnary input with
  | none =>
    rw [h] at scan
    have scan' : ExactRuns code (cfg (some .count) none input [] [])
        (cfg (some .halt) none [] [] []) (input.length + 1) := by
      simpa only [input_update, cfg] using scan
    have stop : Runs code (cfg (some .halt) none [] [] []) (cfg none none [] [] []) 1 :=
      Runs.one rfl
    simpa [run, h] using ((scan'.bounded le_rfl).append stop).mono
      (show input.length + 1 + 1 ≤ 6 * input.length + 6 by omega)
  | some p =>
    obtain ⟨n, tail⟩ := p
    rw [h] at scan
    have scan' : ExactRuns code (cfg (some .count) none input [] [])
        (cfg (some (.read true)) (some false) tail [] []) (n + 1) := by
      simpa only [input_update, cfg] using scan
    let output := encode true tail
    have body : Runs code (cfg (some (.read true)) (some false) tail [] [])
        (cfg (some .write) none [] output.reverse []) (3 * tail.length + 2) := by
      simpa [output] using readRuns tail [] true (some false)
    have emit : ExactRuns code (cfg (some .write) none [] output.reverse [])
        (cfg (some .halt) none [] [] output) (output.length + 1) := by
      simpa [cfg, stock] using transfer_runs code .write .halt Stack.buffer Stack.output
        (by decide) rfl (stock [] output.reverse []) none
    have stop : Runs code (cfg (some .halt) none [] [] output) (cfg none none [] [] output) 1 :=
      Runs.one rfl
    have size : input.length = n + 1 + tail.length := by
      rw [readUnary_exact.mp h]
      simp [unary]
      omega
    have hlen := encode_length true tail
    simpa [run, h, output] using ((((scan'.bounded le_rfl).append body).append
      (emit.bounded le_rfl)).append stop).mono
      (show n + 1 + (3 * tail.length + 2) + (output.length + 1) + 1 ≤
        6 * input.length + 6 by dsimp [output]; omega)

theorem time : polyTime id id run := by
  let machine' := machine code .input .output .count
  apply words_polyTime_of_runs code .input .output .count
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 6)
  intro input
  have hi : initList machine' input = cfg (some .count) none input [] [] := by
    change Cfg.mk _ _ _ = Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : haltList machine' (run input) = cfg none none [] [] (run input) := by
    change Cfg.mk _ _ _ = Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  change Runs code (initList machine' input) (haltList machine' (run input)) _
  rw [hi, ho]
  simpa using runs input

private theorem encode_unary (n : Nat) (tail : Word) :
    encode false (unary n ++ tail) = unary n ++ encode true tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: encode false (unary n ++ tail) = true :: (unary n ++ encode true tail)
    rw [ih]

private theorem encode_unary_marker (n : Nat) (tail : Word) :
    encode true (unary n ++ tail) = true :: (unary n ++ encode true tail) := by
  cases n with
  | zero => rfl
  | succ n =>
    change true :: true :: encode false (unary n ++ tail) =
      true :: true :: (unary n ++ encode true tail)
    rw [encode_unary]

theorem written (xs : List Nat) : run (writeList unary xs) = listKey unary xs := by
  simp only [run, writeList, readUnary_prefix, Option.map_some, Option.getD_some]
  induction xs with
  | nil => rfl
  | cons n xs ih => simp only [List.flatMap_cons, encode_unary_marker, listKey, ih]

end ScopeKey

end TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

namespace TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

open TimeModelSpec (Word unary readUnary separatePair optionalPair polyTime)
open FrameEncodingSpec (TableRecord writeList writeTable readCounted)
open FrameEncoding
open FiniteDecisionSpec

set_option backward.isDefEq.respectTransparency false

universe u

variable {A : Type u} [Fintype A] [LinearOrder A]

def rowsInputBound (d k : Nat) : Nat :=
  let q := (max d 1) ^ k
  q + 1 + q * (k + 1 + k * d)

theorem rowsInputBound_le {d k : Nat} (rows : List (List Nat))
    (hrows : rows.length ≤ (max d 1) ^ k)
    (hwidth : ∀ row ∈ rows, row.length ≤ k)
    (hvals : ∀ row ∈ rows, ∀ a ∈ row, a < d) :
    (writeList (writeList unary) rows).length ≤ rowsInputBound d k := by
  have hunary (row : List Nat) (hrow : row ∈ rows) :
      (writeList unary row).length ≤ k + 1 + k * d := by
    have hlen := hwidth row hrow
    refine (writeList_length_limit unary row d (fun a ha => ?_)).trans
      (Nat.add_le_add (Nat.add_le_add_right hlen 1) (Nat.mul_le_mul_right d hlen))
    have v := hvals row hrow a ha
    simpa [unary] using v
  exact (writeList_length_limit (writeList unary) rows _ hunary).trans
    (Nat.add_le_add (Nat.add_le_add_right hrows 1) (Nat.mul_le_mul_right _ hrows))

private def rowKeyPayload (number : A ≃ Fin (Fintype.card A)) (input : Word) : Word :=
  let result : Option Word := do
    let (rows, []) ← readCounted (readCounted readUnary) input | none
    pure (listKey (listKey unary) (rows.map (List.map (tokenRank number))))
  result.getD []

private def rowKeyWord (number : A ≃ Fin (Fintype.card A)) (k : Nat) : Word → Word :=
  boundedWordMap (rowsInputBound (Fintype.card A) k) (rowKeyPayload number)

private theorem rowKeyWordTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime id id (rowKeyWord number k) := by
  let r := boundedWordMapRoutine (rowsInputBound (Fintype.card A) k) (rowKeyPayload number)
  exact ⟨r.code, ⟨r.finiteAlphabet⟩⟩

private theorem rowKeyWord_exact (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (rows : List (List Nat))
    (bound : (writeList (writeList unary) rows).length ≤ rowsInputBound (Fintype.card A) k) :
    rowKeyWord number k (writeList (writeList unary) rows) =
      listKey (listKey unary) (rows.map (List.map (tokenRank number))) := by
  have h := readCounted_prefix (readCounted_prefix readUnary_prefix) rows []
  rw [List.append_nil] at h
  simp [rowKeyWord, boundedWordMap, rowKeyPayload, bound, h, Option.bind_eq_bind]

private def fieldsWord (number : A ≃ Fin (Fintype.card A)) (k : Nat) (p : Word × Word) : Word :=
  ScopeKey.run p.1 ++ rowKeyWord number k p.2

private theorem fieldsWordTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime separatePair id (fieldsWord number k) :=
  FrameWordScans.polyTime_comp (RetainedPair.mapPair ScopeKey.time (rowKeyWordTime number k))
    RetainedPair.concatTime

def keyWord (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word) : Word :=
  ((TablePrefix.splitScope input).map (fieldsWord number k)).getD []

theorem keyWordTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime id id (keyWord number k) :=
  FrameWordScans.polyTime_comp TablePrefix.splitScopeTime
    (RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word)) (ed := id)
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (fieldsWordTime number k)))

theorem keyWord_exact (number : A ≃ Fin (Fintype.card A)) (k : Nat) (T : TableRecord)
    (hrows : T.rows.length ≤ (max (Fintype.card A) 1) ^ k)
    (hwidth : ∀ row ∈ T.rows, row.length ≤ k)
    (hvals : ∀ row ∈ T.rows, ∀ a ∈ row, a < Fintype.card A) :
    keyWord number k (writeTable T) = key number T := by
  have h := rowsInputBound_le T.rows hrows hwidth hvals
  simp only [keyWord, TablePrefix.splitScope, writeTable, readCounted_prefix readUnary_prefix,
    Option.map_some, Option.getD_some, fieldsWord, ScopeKey.written, rowKeyWord_exact _ _ _ h, key]

/-- Preserve the original table as payload and use the carrier-order key
only for comparisons. -/
def attach (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word) : Word :=
  separatePair (keyWord number k input, input)

theorem attachTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime id id (attach number k) := by
  have hf : polyTime id separatePair (fun input => (input, keyWord number k input)) :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.retain (keyWordTime number k))
  have h := FrameWordScans.polyTime_comp hf RetainedPair.swapTime
  exact RetainedPair.reencode (id : Word → Word) (eb := separatePair)
    (fun _ => rfl) (fun _ => rfl) h

theorem attach_exact (number : A ≃ Fin (Fintype.card A)) (k : Nat) (T : TableRecord)
    (hrows : T.rows.length ≤ (max (Fintype.card A) 1) ^ k)
    (hwidth : ∀ row ∈ T.rows, row.length ≤ k)
    (hvals : ∀ row ∈ T.rows, ∀ a ∈ row, a < Fintype.card A) :
    attach number k (writeTable T) = separatePair (key number T, writeTable T) := by
  rw [attach, keyWord_exact number k T hrows hwidth hvals]

theorem attach_frameTable {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) {k : Nat} (bound : T.scope.card ≤ k) :
    let R := tableRecordOf number S T
    attach number k (writeTable R) = separatePair (key number R, writeTable R) := by
  obtain ⟨_, hrows, hwidth⟩ := tableRecordOf_shape number S T bound
  apply attach_exact number k _ hrows hwidth
  intro row hrow a ha
  simp only [tableRecordOf, tableKey, ofLex_toLex, List.mem_map, Finset.mem_sort,
    Finset.mem_image] at hrow
  obtain ⟨_, ⟨tuple, _, rfl⟩, rfl⟩ := hrow
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp ha
  exact (number value).isLt

end TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

namespace TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

open TimeModelSpec (Word separatePair polyTime)
open FrameWordScansSpec (Config Runs ExactRuns Instruction compile unaryNext transfer_runs
  machine words_polyTime_of_runs readSeparatePair)
open Turing TM2
open Function (update)

set_option backward.isDefEq.respectTransparency false

namespace PayloadProjection

private inductive Stack
  | input | buffer | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .output}, by intro k; cases k <;> simp⟩

private inductive Label
  | tag | skip | reverse | emit | halt
  deriving Fintype

private def code : Label → Instruction Stack Label
  | .tag => .pop .input (unaryNext .skip .reverse .halt)
  | .skip => .pop .input (fun b => if b.isSome then .tag else .halt)
  | .reverse => .transfer .input .buffer (by decide) .emit
  | .emit => .transfer .buffer .output (by decide) .halt
  | .halt => .stop

private def stock (input buffer output : Word) : Stack → Word
  | .input => input
  | .buffer => buffer
  | .output => output

@[local simp] private theorem input_update (a b c a' : Word) :
    update (stock a b c) Stack.input a' = stock a' b c := by
  funext i
  cases i <;> rfl

@[local simp] private theorem buffer_update (a b c b' : Word) :
    update (stock a b c) Stack.buffer b' = stock a b' c := by
  funext i
  cases i <;> rfl

@[local simp] private theorem output_update (a b c c' : Word) :
    update (stock a b c) Stack.output c' = stock a b c' := by
  funext i
  cases i <;> rfl

private def cfg (label : Option Label) (reg : Option Bool) (input buffer output : Word) :
    Config Stack Label :=
  ⟨label, reg, stock input buffer output⟩

def output (input : Word) : Word := ((readSeparatePair input).map Prod.snd).getD []

private theorem emitRuns (input : Word) :
    Runs code (cfg (some .reverse) (some false) input [] [])
      (cfg none none [] [] input) (2 * input.length + 3) := by
  have h₁ : ExactRuns code (cfg (some .reverse) (some false) input [] [])
      (cfg (some .emit) none [] input.reverse []) (input.length + 1) := by
    simpa [cfg, stock] using transfer_runs code .reverse .emit Stack.input Stack.buffer
      (by decide) rfl (stock input [] []) (some false)
  have h₂ : ExactRuns code (cfg (some .emit) none [] input.reverse [])
      (cfg (some .halt) none [] [] input) (input.length + 1) := by
    simpa [cfg, stock] using transfer_runs code .emit .halt Stack.buffer Stack.output
      (by decide) rfl (stock [] input.reverse []) none
  have h₃ : Runs code (cfg (some .halt) none [] [] input) (cfg none none [] [] input) 1 :=
    Runs.one rfl
  exact (((h₁.bounded le_rfl).append (h₂.bounded le_rfl)).append h₃).mono (by omega)

private theorem runs (input : Word) (reg : Option Bool) :
    Runs code (cfg (some .tag) reg input [] [])
      (cfg none none [] [] (output input)) (2 * input.length + 4) := by
  induction input using readSeparatePair.induct generalizing reg with
  | case1 tail =>
    have h₁ : Runs code (cfg (some .tag) reg (false :: tail) [] [])
        (cfg (some .reverse) (some false) tail [] []) 1 := by
      apply Runs.one
      simp [cfg, stock, compile, code, unaryNext]
    exact (h₁.append (emitRuns tail)).mono (by simp; omega)
  | case2 b input ih =>
    have h₁ : Runs code (cfg (some .tag) reg (true :: b :: input) [] [])
        (cfg (some .skip) (some true) (b :: input) [] []) 1 := by
      apply Runs.one
      simp [cfg, stock, compile, code, unaryNext]
    have h₂ : Runs code (cfg (some .skip) (some true) (b :: input) [] [])
        (cfg (some .tag) (some b) input [] []) 1 := by
      apply Runs.one
      simp [cfg, stock, compile, code]
    have h := ((h₁.append h₂).append (ih (some b))).mono
      (show 1 + 1 + (2 * input.length + 4) ≤ 2 * (true :: b :: input).length + 4 by simp; omega)
    cases hr : readSeparatePair input with
    | none => simpa [output, readSeparatePair, hr] using h
    | some p => obtain ⟨x, y⟩ := p; simpa [output, readSeparatePair, hr] using h
  | case3 input hfalse htrue =>
    cases input with
    | nil =>
      have h₁ : Runs code (cfg (some .tag) reg [] [] [])
          (cfg (some .halt) none [] [] []) 1 := by
        apply Runs.one
        simp [cfg, stock, compile, code, unaryNext]
      have h₂ : Runs code (cfg (some .halt) none [] [] []) (cfg none none [] [] []) 1 :=
        Runs.one rfl
      exact (h₁.append h₂).mono (by decide)
    | cons h tail =>
      cases h
      · exact (hfalse tail rfl).elim
      · cases tail with
        | cons b tail => exact (htrue b tail rfl).elim
        | nil =>
          have h₁ : Runs code (cfg (some .tag) reg [true] [] [])
              (cfg (some .skip) (some true) [] [] []) 1 := by
            apply Runs.one
            simp [cfg, stock, compile, code, unaryNext]
          have h₂ : Runs code (cfg (some .skip) (some true) [] [] [])
              (cfg (some .halt) none [] [] []) 1 := by
            apply Runs.one
            simp [cfg, stock, compile, code]
          have h₃ : Runs code (cfg (some .halt) none [] [] []) (cfg none none [] [] []) 1 :=
            Runs.one rfl
          exact ((h₁.append h₂).append h₃).mono (by decide)

theorem time : polyTime id id output := by
  let tm := machine code .input .output .tag
  apply words_polyTime_of_runs code .input .output .tag
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  intro input
  have hi : initList tm input = cfg (some .tag) none input [] [] := by
    change Cfg.mk _ _ _ = Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : haltList tm (output input) = cfg none none [] [] (output input) := by
    change Cfg.mk _ _ _ = Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  change Runs code (initList tm input) (haltList tm (output input)) _
  rw [hi, ho]
  simpa using runs input none

end PayloadProjection

def detach : Word → Word := PayloadProjection.output

theorem detachTime : polyTime id id detach := PayloadProjection.time

theorem detach_exact (a b : Word) : detach (separatePair (a, b)) = b := by
  unfold detach PayloadProjection.output
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr rfl]
  rfl

end TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec (Word unary readUnary separatePair polyTime)
open FrameEncoding
open private TableReplyParts.prependTime CountedRecords.stream_roundTrip
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

namespace WeakeningGroups

private theorem strip_true (tail : Word) : QueryDispatch.strip (true :: tail) = tail := rfl

private theorem emit_recordStream (xs : List Word) :
    FrameWordScansSpec.emit (FrameWordScans.recordStream xs) =
      true :: FrameWordScansSpec.writeCounted xs := by
  unfold FrameWordScansSpec.emit
  rw [CountedRecords.stream_roundTrip xs _ (recordStream_length_ge xs)]
  rfl

private theorem recordStream_flatten (groups : List (List Word)) :
    FrameWordScans.recordStream groups.flatten = (groups.map FrameWordScans.recordStream).flatten := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
    simp [FrameWordScans.recordStream] at ih ⊢
    rw [ih]

/-- Merge streams of table records after dropping only the count of groups. -/
def flatten (input : Word) : Word :=
  let groups := QueryDispatch.strip (FrameWordScansSpec.emit input)
  let counted := QueryDispatch.strip (CountedRecords.flatten groups)
  let records := DomainHeader.dropCounts (false :: counted)
  QueryDispatch.strip (FrameWordScansSpec.emit records)

theorem flattenTime : polyTime id id flatten := by
  have he := FrameWordScans.polyTime_comp (RetainedPair.forget FrameWordScans.emitTime)
    QueryDispatch.stripTime
  have hf := FrameWordScans.polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime
  have hd := FrameWordScans.polyTime_comp (TableReplyParts.prependTime [false])
    DomainHeader.dropCountsTime
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp he hf) hd) he

theorem flatten_exact (groups : List (List Word)) :
    flatten (FrameWordScans.recordStream (groups.map FrameWordScans.recordStream)) =
      FrameWordScansSpec.writeCounted groups.flatten := by
  unfold flatten
  simp only [emit_recordStream, strip_true, CountedRecords.flatten_writeCounted, List.cons_append,
    List.length_map]
  have h (n : Nat) (tail : Word) :
      DomainHeader.dropCounts (false :: (unary n ++ tail)) = tail := by
    change (((readUnary (unary 0 ++ (unary n ++ tail))).bind fun (_, rest) =>
      readUnary rest).map Prod.snd).getD [] = tail
    simp only [readUnary_prefix, Option.bind_eq_bind, Option.bind_some, Option.map_some, Prod.snd, Option.getD_some]
  rw [h, ← recordStream_flatten, emit_recordStream, strip_true]

theorem retainStoreTime : polyTime separatePair separatePair (fun p : Word × Word =>
    (p.1, flatten p.2)) := by
  simpa only [RetainedPair.nextArgument, Bool.false_eq_true, ite_false, Option.map_some,
    Option.getD_some] using RetainedPair.mapRight false flattenTime

end WeakeningGroups
end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open FrameEncodingSpec (RecordRoundTrip recordOf)
open FiniteDecisionSpec
open ExplicitCSPTablesSpec (weakenings normalize essentialScope project)


universe u

private theorem weakeningCandidatesShape {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (hrec : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) {k : Nat}
    (bound : arityBounded k S) :
    ∀ Q ∈ ((recordOf number S).tables.flatMap
      (weakenRecordTable number w k (recordOf number S))),
      Q.scope.length ≤ k ∧ Q.rows.length ≤ (max (Fintype.card A) 1) ^ k ∧
        ∀ row ∈ Q.rows, row.length ≤ k ∧ ∀ a ∈ row, a < Fintype.card A := by
  intro Q hQ
  obtain ⟨R, hR, hQ⟩ := List.mem_flatMap.mp hQ
  rw [recordOf_tables] at hR
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hR
  change Q ∈ weakenRecordTable number w k (recordOf number S) (encodeTable number S T) at hQ
  have he := weakenRecordTable_exact hrec number k S T (bound T hT)
  have hmem : Q ∈ (weakenings S.operations T).image (encodeTable number S) := by
    rw [← he, List.mem_toFinset]
    exact hQ
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hmem
  have hscope : P.scope ⊆ T.scope := by
    obtain ⟨hP, _⟩ := Finset.mem_filter.mp hP
    obtain ⟨rows, _, rfl⟩ := Finset.mem_image.mp hP
    change (Finset.filter _ T.scope) ⊆ T.scope
    exact Finset.filter_subset _ _
  have hP := (Finset.card_le_card hscope).trans (bound T hT)
  obtain ⟨hs, hr, hrow⟩ := tableRecordOf_shape number S P hP
  refine ⟨hs, hr, fun row hr => ⟨hrow row hr, ?_⟩⟩
  intro a ha
  change row ∈ ((ofLex (tableKey P)).2.map fun r => r.map fun v => (number v).val) at hr
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact (number v).isLt

end TopicsUA.CSP.ConsistencyTableWords


namespace TopicsUA.CSP.ConsistencyTableWords.WordSort

open TimeModelSpec (Word unary unpairWords pairWords polyTime)
open FrameWordScansSpec
open FrameWordScans (recordStream scanMarkedRecord compareNext)
open Turing
open Function (update)
open Polynomial (C X)
open private RetainStack RetainLabel retainWork countedWorkTime
  RetainStack.source RetainStack.length RetainStack.candidate RetainStack.comparison RetainStack.trial
  RetainStack.a RetainStack.search RetainStack.accumulator RetainStack.count
  duplicate_runs retainingCode CountedWorkLabel CountedWorkLabel.validate CountedWorkLabel.work
  countedWorkCode RetainLabel.body RetainLabel.finish RetainLabel.rejectSource from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

set_option maxHeartbeats 600000

/-- Move the greatest remaining record to the end by a left-to-right pass. -/
def carry (x : Word) : List Word → List Word
  | [] => [x]
  | y :: ys =>
    if compare x y == .gt then y :: carry x ys else x :: carry y ys

def pass : List Word → List Word
  | [] => []
  | x :: xs => carry x xs

private inductive Scan
  | count | increment | saveTrue | saveFalse | loop | bit | save (bit : Bool)
  deriving Fintype

private inductive Stage
  | first | initialHead (bit : Bool) | next | nextHead (bit : Bool)
  | scan (first : Bool) (s : Scan)
  | copyLeft | restoreLeft | copyRight | restoreRight | skipLeft | skipRight
  | compare | right (bit : Option Bool)
  | clearLeft (takeRight : Bool) | clearRight (takeRight : Bool)
  | emit (takeRight final : Bool) | append (takeRight final : Bool)
  | move | moveBack | tick (final : Bool)
  deriving Fintype

private def recordSlot (first : Bool) : RetainStack :=
  if first then RetainStack.candidate else RetainStack.trial

private def scanCode {L : Type} (label : Scan → L) (slot : RetainStack)
    (done reject : L) : Scan → Instruction RetainStack L
  | .count => .pop RetainStack.source (unaryNext (label .increment) (label .saveFalse) reject)
  | .increment => .push RetainStack.length true (label .saveTrue)
  | .saveTrue => .push slot true (label .count)
  | .saveFalse => .push slot false (label .loop)
  | .loop => .pop RetainStack.length (fun b => if b.isSome then label .bit else done)
  | .bit => .pop RetainStack.source (unaryNext (label (.save true)) (label (.save false)) reject)
  | .save bit => .push slot bit (label .loop)

private def workCode {L : Type} (label : Stage → L) (finish reject : L) :
    Stage → Instruction RetainStack L
  | .first => .pop RetainStack.source (fun b => b.elim finish (fun bit => label (.initialHead bit)))
  | .initialHead b => .push RetainStack.source b (label (.scan true .count))
  | .next => .pop RetainStack.source (fun b => b.elim (label (.emit false true)) (fun bit => label (.nextHead bit)))
  | .nextHead b => .push RetainStack.source b (label (.scan false .count))
  | .scan first s => scanCode (fun l => label (.scan first l)) (recordSlot first)
      (label (if first then .next else .copyLeft)) reject s
  | .copyLeft => .duplicate RetainStack.candidate RetainStack.comparison RetainStack.a (by decide) (by decide) (by decide)
      (label .restoreLeft)
  | .restoreLeft => .transfer RetainStack.a RetainStack.candidate (by decide) (label .copyRight)
  | .copyRight => .duplicate RetainStack.trial RetainStack.search RetainStack.a (by decide) (by decide) (by decide)
      (label .restoreRight)
  | .restoreRight => .transfer RetainStack.a RetainStack.trial (by decide) (label .skipLeft)
  | .skipLeft => .pop RetainStack.comparison (unaryNext (label .skipLeft) (label .skipRight) reject)
  | .skipRight => .pop RetainStack.search (unaryNext (label .skipRight) (label .compare) reject)
  | .compare => .pop RetainStack.comparison (fun b => label (.right b))
  | .right b => .pop RetainStack.search (compareNext (label .compare) (fun o => label (.clearLeft (o == .gt))) b)
  | .clearLeft t => .discard RetainStack.comparison (label (.clearRight t))
  | .clearRight t => .discard RetainStack.search (label (.emit t false))
  | .emit t final => .transfer (recordSlot (!t)) RetainStack.a (by cases t <;> decide) (label (.append t final))
  | .append t final => .transfer RetainStack.a RetainStack.accumulator (by decide) (label (if t || final then .tick final else .move))
  | .move => .transfer RetainStack.trial RetainStack.a (by decide) (label .moveBack)
  | .moveBack => .transfer RetainStack.a RetainStack.candidate (by decide) (label (.tick false))
  | .tick final => .push RetainStack.count true (if final then finish else label .next)

private def raw (x : Word) : Word := pairWords x []

private theorem raw_length (x : Word) : (raw x).length = 2 * x.length + 1 := by
  simpa [raw] using TopicsUA.CSP.pairWords_length x []

private theorem stream_cons (x : Word) (xs : List Word) :
    recordStream (x :: xs) = pairWords x (recordStream xs) := by
  simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]

private theorem stream_cons_length (x : Word) (xs : List Word) :
    (recordStream (x :: xs)).length = (raw x).length + (recordStream xs).length := by
  simp [raw, recordStream]

private def mem (input source acc : Word) (count : Nat)
    (carry trial a left right : Word) : RetainStack → Word
  | RetainStack.candidate => carry
  | RetainStack.trial => trial
  | RetainStack.a => a
  | RetainStack.comparison => left
  | RetainStack.search => right
  | port => retainWork input source acc (List.replicate count true) port

variable {L : Type} (code : L → Instruction RetainStack L)
  (label : Stage → L) (finish reject : L)
  (hc : ∀ l, code (label l) = workCode label finish reject l)

include hc in
private theorem probe (first : Bool) (input acc : Word) (count : Nat)
    (x : Word) (xs : List Word) (prior : Word) (reg : Option Bool)
    (hprior : first = true → prior = []) :
    Runs code ⟨some (label (if first then .first else .next)), reg,
        mem input (recordStream (x :: xs)) acc count prior [] [] [] []⟩
      ⟨some (label (if first then .next else .copyLeft)), none,
        mem input (recordStream xs) acc count (if first then (raw x).reverse else prior)
          (if first then [] else (raw x).reverse) [] [] []⟩
      (2 + 3 * (raw x).length) := by
  let bits := recordStream (x :: xs)
  let base := mem input bits acc count prior [] [] [] []
  have hs : TimeModelSpec.unpairWords bits = some (x, recordStream xs) := by
    rw [show bits = _ from stream_cons x xs]
    exact TopicsUA.CSP.unpairWords_pair _ _
  have hlen := stream_cons_length x xs
  have nonempty : bits ≠ [] := by
    intro e
    change bits.length = _ at hlen
    rw [e, List.length_nil, raw_length] at hlen
    omega
  obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil nonempty
  let hlabel := fun s => label (.scan first s)
  have hpop : Runs code ⟨some (label (if first then .first else .next)), reg, base⟩
      ⟨some (label (if first then .initialHead b else .nextHead b)), some b,
        update base RetainStack.source bs⟩ 1 := by
    cases first <;> exact Runs.one (by simp [compile, hc, workCode, base, mem, retainWork, he])
  have hrestore : Runs code
      ⟨some (label (if first then .initialHead b else .nextHead b)), some b, update base RetainStack.source bs⟩
      ⟨some (hlabel .count), some b, base⟩ 1 := by
    cases first <;> exact Runs.one (by
      simp [compile, hc, workCode, hlabel, Function.update_idem, ← he]
      rfl)
  have read := scanMarkedRecord code RetainStack.source RetainStack.length (recordSlot first) (by decide) (by cases first <;> decide)
    (by cases first <;> decide) (hlabel .count) (hlabel .increment) (hlabel .saveTrue) (hlabel .saveFalse)
    (hlabel .loop) (hlabel .bit) (hlabel (.save false)) (hlabel (.save true))
    (label (if first then .next else .copyLeft)) reject
    (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) base (some b) bits rfl
  rw [hs] at read
  have hin : update base RetainStack.source bits = base := Function.update_eq_self _ _
  have hout :
      update (update base RetainStack.source (recordStream xs)) (recordSlot first)
        ((raw x).reverse ++ base (recordSlot first)) =
      mem input (recordStream xs) acc count (if first then (raw x).reverse else prior)
        (if first then [] else (raw x).reverse) [] [] [] := by
    funext k
    cases first
    · cases k <;> simp [base, mem, retainWork, recordSlot]
    · have hzero := hprior rfl
      cases k <;> simp [base, mem, retainWork, recordSlot, hzero]
  change Runs code ⟨some (hlabel .count), some b, update base RetainStack.source bits⟩
    ⟨some (label (if first then .next else .copyLeft)), none,
      update (update base RetainStack.source (recordStream xs)) (recordSlot first)
        ((raw x).reverse ++ base (recordSlot first))⟩ _ at read
  rw [hin, hout, show bits.length - (recordStream xs).length = (raw x).length by
    change bits.length = _ at hlen
    omega] at read
  exact (hpop.append hrestore).append read

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem raw_header (x : Word) :
    TimeModelSpec.readUnary (raw x) = some (x.length, x) := by
  exact readUnary_exact.mpr (by simp [raw, TimeModelSpec.pairWords, TimeModelSpec.unary, List.append_assoc])

set_option linter.unusedSimpArgs false in
include hc in
private theorem compareCarried (input rest acc : Word) (count : Nat) (x y : Word) :
    let base := mem input rest acc count (raw x).reverse (raw y).reverse [] [] []
    Runs code ⟨some (label .copyLeft), none, base⟩
      ⟨some (label (.emit (compare x y == .gt) false)), none, base⟩
      (25 * ((raw x).length + (raw y).length + 1)) := by
  let mid (a left right : Word) :=
    mem input rest acc count (raw x).reverse (raw y).reverse a left right
  let base := mid [] [] []
  have h₁ := duplicate_runs code (label .copyLeft) (label .restoreLeft)
    RetainStack.candidate RetainStack.comparison RetainStack.a (by decide) (by decide) (by decide)
    (hc _) base none
  have e₁ : update (update (update base RetainStack.candidate []) RetainStack.comparison (raw x))
      RetainStack.a (raw x) =
      mem input rest acc count [] (raw y).reverse (raw x) (raw x) [] := by
    funext k; cases k <;> rfl
  have first : ExactRuns code ⟨some (label .copyLeft), none, base⟩
      ⟨some (label .restoreLeft), none, mem input rest acc count [] (raw y).reverse (raw x) (raw x) []⟩
      ((raw x).length + 1) := by
    simpa only [base, mid, mem, List.reverse_reverse, List.append_nil, List.length_reverse, e₁] using h₁
  let clearedLeft := mem input rest acc count [] (raw y).reverse (raw x) (raw x) []
  have h₂ := transfer_runs code (label .restoreLeft) (label .copyRight)
    RetainStack.a RetainStack.candidate (by decide) (hc _) clearedLeft none
  have e₂ : update (update clearedLeft RetainStack.a []) RetainStack.candidate (raw x).reverse =
      mid [] (raw x) [] := by
    funext k; cases k <;> rfl
  have second : ExactRuns code ⟨some (label .restoreLeft), none, clearedLeft⟩
      ⟨some (label .copyRight), none, mid [] (raw x) []⟩ ((raw x).length + 1) := by
    change ExactRuns code _ ⟨some _, _, update (update clearedLeft RetainStack.a [])
      RetainStack.candidate ((raw x).reverse ++ [])⟩ ((raw x).length + 1) at h₂
    simpa only [List.append_nil, e₂] using h₂
  have h₃ := duplicate_runs code (label .copyRight) (label .restoreRight)
    RetainStack.trial RetainStack.search RetainStack.a (by decide) (by decide) (by decide)
    (hc _) (mid [] (raw x) []) none
  let clearedRight := mem input rest acc count (raw x).reverse [] (raw y) (raw x) (raw y)
  have e₃ : update (update (update (mid [] (raw x) []) RetainStack.trial []) RetainStack.search (raw y))
      RetainStack.a (raw y) = clearedRight := by
    funext k; cases k <;> rfl
  have third : ExactRuns code ⟨some (label .copyRight), none, mid [] (raw x) []⟩
      ⟨some (label .restoreRight), none, clearedRight⟩ ((raw y).length + 1) := by
    change ExactRuns code _ ⟨some _, _, update (update (update (mid [] (raw x) []) RetainStack.trial [])
      RetainStack.search ((raw y).reverse.reverse ++ [])) RetainStack.a ((raw y).reverse.reverse ++ [])⟩
      ((raw y).reverse.length + 1) at h₃
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse, e₃] using h₃
  have h₄ := transfer_runs code (label .restoreRight) (label .skipLeft)
    RetainStack.a RetainStack.trial (by decide) (hc _) clearedRight none
  have e₄ : update (update clearedRight RetainStack.a []) RetainStack.trial (raw y).reverse =
      mid [] (raw x) (raw y) := by funext k; cases k <;> rfl
  have fourth : ExactRuns code ⟨some (label .restoreRight), none, clearedRight⟩
      ⟨some (label .skipLeft), none, mid [] (raw x) (raw y)⟩ ((raw y).length + 1) := by
    change ExactRuns code _ ⟨some _, _, update (update clearedRight RetainStack.a [])
      RetainStack.trial ((raw y).reverse ++ [])⟩ ((raw y).length + 1) at h₄
    simpa only [List.append_nil, e₄] using h₄
  have h₅ := skipUnary_runs code RetainStack.comparison (label .skipLeft) (label .skipRight) reject
    (hc _) (mid [] (raw x) (raw y)) none (raw x)
  simp only [raw_header] at h₅
  have e₅ (l r : Word) :
      update (mid [] l r) RetainStack.comparison x = mid [] x r := by
    funext k; cases k <;> rfl
  have sameL : update (mid [] (raw x) (raw y)) RetainStack.comparison (raw x) = mid [] (raw x) (raw y) :=
    Function.update_eq_self _ _
  rw [e₅, sameL] at h₅
  have h₆ := skipUnary_runs code RetainStack.search (label .skipRight) (label .compare) reject
    (hc _) (mid [] x (raw y)) (some false) (raw y)
  simp only [raw_header] at h₆
  have e₆ (l r : Word) :
      update (mid [] l r) RetainStack.search y = mid [] l y := by
    funext k; cases k <;> rfl
  have sameR : update (mid [] x (raw y)) RetainStack.search (raw y) = mid [] x (raw y) :=
    Function.update_eq_self _ _
  rw [e₆, sameR] at h₆
  let route := fun o : Ordering => label (.clearLeft (o == .gt))
  have eCompare (l r : Word) :
      update (update base RetainStack.comparison l) RetainStack.search r = mid [] l r := by
    funext k; cases k <;> rfl
  obtain ⟨left, right, reg, hcmp⟩ :=
    FrameWordScans.compare_runs code RetainStack.comparison RetainStack.search (by decide)
      (label .compare) (fun b => label (.right b)) route (hc _) (fun b => hc (.right b)) base
      (some false) x y
  simp only [eCompare] at hcmp
  have leftLen := hcmp.stackLength_le RetainStack.comparison
  have rightLen := hcmp.stackLength_le RetainStack.search
  change left.length ≤ x.length + 2 * (2 * (x.length + 1)) at leftLen
  change right.length ≤ y.length + 2 * (2 * (x.length + 1)) at rightLen
  let takeRight := compare x y == .gt
  have dropL := discard_runs code (label (.clearLeft takeRight)) (label (.clearRight takeRight))
    RetainStack.comparison (hc _) (mid [] left right) reg
  have dropR := discard_runs code (label (.clearRight takeRight)) (label (.emit takeRight false))
    RetainStack.search (hc _) (mid [] [] right) none
  have eL : update (mid [] left right) RetainStack.comparison [] = mid [] [] right := by
    funext k; cases k <;> rfl
  have eR : update (mid [] [] right) RetainStack.search [] = base := by
    funext k; cases k <;> rfl
  rw [eL] at dropL
  rw [eR] at dropR
  have hcost :
      ((raw x).length + 1 + ((raw x).length + 1) + ((raw y).length + 1) + ((raw y).length + 1)) +
        (x.length + 1) + (y.length + 1) + 2 * (x.length + 1) +
        (left.length + 1) + (right.length + 1) ≤ 25 * ((raw x).length + (raw y).length + 1) := by
    rw [raw_length, raw_length]
    omega
  have p := (((first.append second).append third).append fourth).bounded le_rfl
  have h := ((((p.append (h₅.bounded le_rfl)).append (h₆.bounded le_rfl)).append hcmp).append
    (dropL.bounded le_rfl)).append (dropR.bounded le_rfl)
  exact h.mono hcost

set_option linter.unusedSimpArgs false in
include hc in
private theorem emitSelected (input rest acc : Word) (count : Nat)
    (left right : Word) (takeRight final : Bool) :
    let chosen := if takeRight then right else left
    Runs code ⟨some (label (.emit takeRight final)), none, mem input rest acc count left right [] [] []⟩
      ⟨some (label (if takeRight || final then .tick final else .move)), none,
        mem input rest (chosen ++ acc) count (if takeRight then left else [])
          (if takeRight then [] else right) [] [] []⟩
      (2 * chosen.length + 2) := by
  let chosen := if takeRight then right else left
  let keepLeft := if takeRight then left else []
  let keepRight := if takeRight then [] else right
  let start := mem input rest acc count left right [] [] []
  let middle := mem input rest acc count keepLeft keepRight chosen.reverse [] []
  let stop := mem input rest (chosen ++ acc) count keepLeft keepRight [] [] []
  let slot := recordSlot (!takeRight)
  have step := transfer_runs code (label (.emit takeRight final)) (label (.append takeRight final))
    slot RetainStack.a (by cases takeRight <;> decide) (hc _) start none
  have h₁ : start slot = chosen := by cases takeRight <;> rfl
  have he₁ : update (update start slot []) RetainStack.a chosen.reverse = middle := by
    funext k; cases takeRight <;> cases k <;> rfl
  have first : ExactRuns code ⟨some (label (.emit takeRight final)), none, start⟩
      ⟨some (label (.append takeRight final)), none, middle⟩ (chosen.length + 1) := by
    simp only [h₁, show start RetainStack.a = [] from rfl, List.append_nil, he₁] at step
    exact step
  have h₂ := transfer_runs code (label (.append takeRight final))
    (label (if takeRight || final then .tick final else .move)) RetainStack.a RetainStack.accumulator
    (by decide) (hc _) middle none
  have he₂ : update (update middle RetainStack.a []) RetainStack.accumulator (chosen ++ acc) = stop := by
    funext k; cases k <;> rfl
  have second : ExactRuns code ⟨some (label (.append takeRight final)), none, middle⟩
      ⟨some (label (if takeRight || final then .tick final else .move)), none, stop⟩ (chosen.length + 1) := by
    simp only [show middle RetainStack.a = chosen.reverse from rfl,
      show middle RetainStack.accumulator = acc from rfl, List.reverse_reverse, List.length_reverse, he₂] at h₂
    exact h₂
  change Runs code _ _ (2 * chosen.length + 2)
  exact (first.append second).bounded (by omega)

set_option linter.unusedSimpArgs false in
include hc in
private theorem moveTrial (input rest acc : Word) (count : Nat) (right : Word) :
    Runs code ⟨some (label .move), none, mem input rest acc count [] right [] [] []⟩
      ⟨some (label (.tick false)), none, mem input rest acc count right [] [] [] []⟩
      (2 * right.length + 2) := by
  let start := mem input rest acc count [] right [] [] []
  let middle := mem input rest acc count [] [] right.reverse [] []
  let stop := mem input rest acc count right [] [] [] []
  have he₁ : update (update start RetainStack.trial []) RetainStack.a right.reverse = middle := by
    funext k; cases k <;> rfl
  have first := transfer_runs code (label .move) (label .moveBack)
    RetainStack.trial RetainStack.a (by decide) (hc _) start none
  simp only [show start RetainStack.trial = right from rfl,
    show start RetainStack.a = [] from rfl, List.append_nil, he₁] at first
  have he₂ : update (update middle RetainStack.a []) RetainStack.candidate right = stop := by
    funext k; cases k <;> rfl
  have second := transfer_runs code (label .moveBack) (label (.tick false))
    RetainStack.a RetainStack.candidate (by decide) (hc _) middle none
  simp only [show middle RetainStack.a = right.reverse from rfl,
    show middle RetainStack.candidate = [] from rfl, List.length_reverse,
    List.reverse_reverse, List.append_nil, he₂] at second
  exact (first.append second).bounded (by omega)

include hc in
private theorem tick (input rest acc : Word) (count : Nat) (left : Word) (final : Bool) :
    Runs code ⟨some (label (.tick final)), none, mem input rest acc count left [] [] [] []⟩
      ⟨some (if final then finish else label .next), none,
        mem input rest acc (count + 1) left [] [] [] []⟩ 1 := by
  apply Runs.one
  simp [compile, hc, workCode, mem, retainWork]
  funext k
  cases k <;> rfl

private theorem carry_length (x : Word) (xs : List Word) :
    (carry x xs).length = xs.length + 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : compare x y == .gt <;> simp [carry, h, ih]

include hc in
private theorem emitAndMove (input rest acc : Word) (count : Nat) (x y : Word) (swap : Bool) :
    let low := if swap then y else x
    let high := if swap then x else y
    Runs code ⟨some (label (.emit swap false)), none,
        mem input rest acc count (raw x).reverse (raw y).reverse [] [] []⟩
      ⟨some (label .next), none, mem input rest ((raw low).reverse ++ acc) (count + 1)
        (raw high).reverse [] [] [] []⟩
      (2 * ((raw x).length + (raw y).length) + 5) := by
  cases swap with
  | false =>
    change Runs code _ ⟨some (label .next), none,
      mem input rest ((raw x).reverse ++ acc) (count + 1) (raw y).reverse [] [] [] []⟩ _
    have first := emitSelected code label finish reject hc input rest acc count (raw x).reverse
      (raw y).reverse false false
    have second := moveTrial code label finish reject hc input rest ((raw x).reverse ++ acc)
      count (raw y).reverse
    have third := tick code label finish reject hc input rest ((raw x).reverse ++ acc) count
      (raw y).reverse false
    refine ((first.append second).append third).mono ?_
    simp only [Bool.false_eq_true, ite_false, List.length_reverse]
    omega
  | true =>
    change Runs code _ ⟨some (label .next), none,
      mem input rest ((raw y).reverse ++ acc) (count + 1) (raw x).reverse [] [] [] []⟩ _
    have first := emitSelected code label finish reject hc input rest acc count (raw x).reverse
      (raw y).reverse true false
    have second := tick code label finish reject hc input rest ((raw y).reverse ++ acc) count
      (raw x).reverse false
    refine (first.append second).mono ?_
    simp only [ite_true, List.length_reverse]
    omega

private theorem stream_count_le (xs : List Word) : xs.length ≤ (recordStream xs).length := by
  induction xs with
  | nil => simp [recordStream]
  | cons x xs ih =>
    rw [List.length_cons, stream_cons_length, raw_length]
    omega

include hc in
private theorem carryRuns (input : Word) (budget : Nat) (x : Word) (xs : List Word)
    (hx : (raw x).length ≤ budget) (hxs : (recordStream xs).length ≤ budget)
    (acc : Word) (count : Nat) (reg : Option Bool) :
    Runs code ⟨some (label .next), reg,
        mem input (recordStream xs) acc count (raw x).reverse [] [] [] []⟩
      ⟨some finish, none,
        retainWork input [] ((recordStream (carry x xs)).reverse ++ acc)
          (List.replicate (count + (carry x xs).length) true)⟩
      ((xs.length + 1) * (100 * (budget + 1))) := by
  induction xs generalizing x acc count reg with
  | nil =>
    have probe : Runs code ⟨some (label .next), reg,
          mem input [] acc count (raw x).reverse [] [] [] []⟩
        ⟨some (label (.emit false true)), none,
          mem input [] acc count (raw x).reverse [] [] [] []⟩ 1 := by
      exact Runs.one (by simp [compile, hc, workCode, mem, retainWork])
    have save := emitSelected code label finish reject hc input [] acc count (raw x).reverse
      [] false true
    have last := tick code label finish reject hc input [] ((raw x).reverse ++ acc) count [] true
    have ready := ((probe.append save).append last)
    have hfin :
        mem input [] ((raw x).reverse ++ acc) (count + 1) [] [] [] [] [] =
          retainWork input [] ((recordStream (carry x [])).reverse ++ acc)
            (List.replicate (count + (carry x []).length) true) := by
      funext k
      cases k <;> simp [mem, retainWork, carry, recordStream, raw]
    rw [hfin] at ready
    refine ready.mono ?_
    simp only [List.length_nil, Bool.false_eq_true, ite_false, List.length_reverse]
    omega
  | cons y ys ih =>
    let swap := compare x y == .gt
    let low := if swap then y else x
    let high := if swap then x else y
    have hy : (raw y).length ≤ budget := by
      rw [stream_cons_length] at hxs
      omega
    have hys : (recordStream ys).length ≤ budget := by
      rw [stream_cons_length] at hxs
      omega
    have hhigh : (raw high).length ≤ budget := by
      unfold high
      split
      · exact hx
      · exact hy
    have first := probe code label finish reject hc false input acc count y ys
      (raw x).reverse reg (fun h => by cases h)
    have second := compareCarried code label finish reject hc input (recordStream ys) acc count x y
    have third := emitAndMove code label finish reject hc input (recordStream ys) acc count x y swap
    have next := ih high hhigh hys ((raw low).reverse ++ acc) (count + 1) none
    have hcarry : carry x (y :: ys) = low :: carry high ys := by
      change (if swap then y :: carry x ys else x :: carry y ys) = low :: carry high ys
      cases hs : swap <;> simp [low, high, hs]
    have rev_eq :
        (recordStream (carry high ys)).reverse ++ ((raw low).reverse ++ acc) =
          (recordStream (carry x (y :: ys))).reverse ++ acc := by
      rw [hcarry]
      simp [recordStream, raw, List.reverse_append, List.append_assoc]
    have count_eq : count + 1 + (carry high ys).length = count + (carry x (y :: ys)).length := by
      rw [hcarry, List.length_cons]
      omega
    have ready := (((first.append second).append third).append next)
    rw [rev_eq, count_eq] at ready
    refine ready.mono ?_
    simp only [List.length_cons, Nat.succ_mul]
    omega

include hc in
private theorem traverse (input : Word) (xs : List Word) (reg : Option Bool) :
    Runs code ⟨some (label .first), reg, retainWork input (recordStream xs) [] []⟩
      ⟨some finish, none, retainWork input [] (recordStream (pass xs)).reverse
        (List.replicate (pass xs).length true)⟩
      (110 * ((recordStream xs).length + 1)^2) := by
  cases xs with
  | nil =>
    have empty : Runs code ⟨some (label .first), reg, retainWork input [] [] []⟩
        ⟨some finish, none, retainWork input [] [] []⟩ 1 := by
      exact Runs.one (by simp [compile, hc, workCode, retainWork])
    simpa [pass, recordStream] using empty.mono (by omega : 1 ≤ 110)
  | cons x xs =>
    let budget := (recordStream (x :: xs)).length
    have hx : (raw x).length ≤ budget := by
      dsimp only [budget]
      rw [stream_cons_length]
      omega
    have hxs : (recordStream xs).length ≤ budget := by
      dsimp only [budget]
      rw [stream_cons_length]
      omega
    have first := probe code label finish reject hc true input [] 0 x xs [] reg (fun _ => rfl)
    have next := carryRuns code label finish reject hc input budget x xs hx hxs [] 0 none
    have init : mem input (recordStream (x :: xs)) [] 0 [] [] [] [] [] =
        retainWork input (recordStream (x :: xs)) [] [] := by
      funext k; cases k <;> rfl
    have ready := first.append next
    simp only [init, Nat.zero_add, List.append_nil] at ready
    change Runs code _ ⟨some finish, none, retainWork input [] (recordStream (pass (x :: xs))).reverse
      (List.replicate (pass (x :: xs)).length true)⟩ _ at ready
    refine ready.mono ?_
    change 2 + 3 * (raw x).length + (xs.length + 1) * (100 * (budget + 1)) ≤ 110 * (budget + 1)^2
    have hmul := Nat.mul_le_mul_right (100 * (budget+1))
      (Nat.succ_le_succ ((stream_count_le xs).trans hxs))
    have hbig : 2 + 3 * (raw x).length ≤ 10 * (budget + 1)^2 := by
      have hp := Nat.mul_le_mul_left (budget+1) (show 1 ≤ budget+1 by omega)
      rw [pow_two]
      simp only [Nat.mul_one] at hp
      omega
    apply (Nat.add_le_add hbig hmul).trans
    apply le_of_eq
    rw [Nat.succ_eq_add_one]
    ring

def passWord (input : Word) : Word :=
  reply (((readWhole input).map pass).map writeCounted)

theorem passWordTime : polyTime id id passWord := by
  apply FrameEncoding.RetainedPair.forget
  unfold passWord
  apply countedWorkTime .first workCode pass (C 110 * (X + 1)^2)
  intro input xs
  have h := traverse (retainingCode CountedWorkLabel.validate (countedWorkCode .first workCode))
    (fun p => RetainLabel.body (CountedWorkLabel.work p)) RetainLabel.finish RetainLabel.rejectSource
    (fun _ => rfl) input xs (some false)
  simpa only [recordStream, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h

private theorem carry_perm (x : Word) (xs : List Word) : List.Perm (carry x xs) (x :: xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : (compare x y == .gt) = true
    · simpa [carry, h] using ((ih x).cons y).trans (List.Perm.swap x y ys)
    · simpa [carry, h] using (ih y).cons x

private theorem pass_perm (xs : List Word) : List.Perm (pass xs) xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact carry_perm x xs

private theorem compare_gt_iff (x y : Word) : (compare x y == .gt) = true ↔ y < x := by
  rw [beq_iff_eq]
  induction x generalizing y with
  | nil => cases y <;> simp [List.compare_nil_cons]
  | cons a xs ih =>
    cases y with
    | nil => simp [List.compare_cons_nil]
    | cons b ys =>
      cases a <;> cases b <;>
        simp [List.compare_cons_cons, Ordering.then, List.cons_lt_cons_iff, Bool.lt_iff, ih]; rfl

private theorem carry_snoc (x : Word) (xs : List Word) (z : Word)
    (h : ∀ y ∈ x :: xs, y ≤ z) : carry x (xs ++ [z]) = carry x xs ++ [z] := by
  induction xs generalizing x with
  | nil =>
    have hx := h x (by simp)
    have hcompare : ¬(compare x z == .gt) = true := (compare_gt_iff _ _).not.mpr (not_lt_of_ge hx)
    simp [carry, hcompare]
  | cons y ys ih =>
    by_cases hc : (compare x y == .gt) = true
    · simp only [List.cons_append, carry, hc, ite_true]
      rw [ih _ (fun v hv => h v (by simpa only [List.mem_cons, or_assoc] using
        (show v = x ∨ v = y ∨ v ∈ ys from (List.mem_cons.mp hv).imp_right Or.inr)))]
    · simp only [List.cons_append, carry, hc, Bool.false_eq_true, ite_false]
      rw [ih _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]

private theorem pass_snoc (xs : List Word) (z : Word)
    (h : ∀ y ∈ xs, y ≤ z) : pass (xs ++ [z]) = pass xs ++ [z] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact carry_snoc x xs z h

private theorem carry_max (x : Word) (xs : List Word) :
    ∃ ys z, carry x xs = ys ++ [z] ∧ ∀ y ∈ ys, y ≤ z := by
  induction xs generalizing x with
  | nil =>
    exact ⟨[], x, rfl, by simp⟩
  | cons y ys ih =>
    by_cases hc : (compare x y == .gt) = true
    · obtain ⟨front, last, hsplit, hbound⟩ := ih x
      have hx : x ≤ last := by
        have member : x ∈ front ++ [last] := hsplit ▸ (carry_perm x ys).symm.mem_iff.mp (by simp)
        simpa using (List.mem_append.mp member).elim (hbound x)
          (fun h => le_of_eq (List.mem_singleton.mp h))
      refine ⟨y :: front, last, ?_, ?_⟩
      · simp [carry, hc, hsplit]
      · simpa [or_imp, forall_and] using ⟨(compare_gt_iff x y).mp hc |>.le.trans hx, hbound⟩
    · obtain ⟨front, last, hsplit, hbound⟩ := ih y
      have hy : y ≤ last := by
        have member : y ∈ front ++ [last] := hsplit ▸ (carry_perm y ys).symm.mem_iff.mp (by simp)
        simpa using (List.mem_append.mp member).elim (hbound y)
          (fun h => le_of_eq (List.mem_singleton.mp h))
      refine ⟨x :: front, last, ?_, ?_⟩
      · simp [carry, hc, hsplit]
      · simpa [or_imp, forall_and] using ⟨(le_of_not_gt ((compare_gt_iff x y).not.mp hc)).trans hy, hbound⟩

private theorem iterate_perm (n : Nat) (xs : List Word) : List.Perm (pass^[n] xs) xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (pass_perm _)

private theorem iterate_snoc (n : Nat) (xs : List Word) (z : Word)
    (h : ∀ y ∈ xs, y ≤ z) : pass^[n] (xs ++ [z]) = pass^[n] xs ++ [z] := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pass_snoc xs z h]
    exact ih _ (fun y hy => h y ((pass_perm xs).mem_iff.mp hy))

private theorem iterate_sorted (n : Nat) (xs : List Word) (h : xs.length ≤ n) :
    (pass^[n] xs).Pairwise (· ≤ ·) := by
  induction n generalizing xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp
  | succ n ih =>
    cases xs with
    | nil =>
      have e : pass^[n + 1] [] = [] := (iterate_perm (n+1) []).eq_nil
      rw [e]
      exact .nil
    | cons x xs =>
      obtain ⟨front, last, hsplit, hbound⟩ := carry_max x xs
      have hlen := congrArg List.length hsplit
      simp only [List.length_append, carry_length, List.length_cons] at hlen h
      have hsmall : front.length ≤ n := by omega
      have eq : pass (x :: xs) = front ++ [last] := hsplit
      rw [Function.iterate_succ_apply, eq, iterate_snoc n front last hbound, List.pairwise_append]
      refine ⟨ih _ hsmall, ?_, ?_⟩
      · simp
      · intro y hy z hz
        rw [List.mem_singleton.mp hz]
        exact hbound y ((iterate_perm n front).mem_iff.mp hy)

open FrameEncoding
open FrameWordScans (polyTime_comp codec)

private def passTotal (input : Word) : Word := QueryDispatch.strip (passWord input)

private theorem passTotalTime : polyTime id id passTotal :=
  polyTime_comp passWordTime QueryDispatch.stripTime

private theorem readWhole_write (xs : List Word) : readWhole (writeCounted xs) = some xs := by
  have h := codec.1 xs []
  simp only [List.append_nil] at h
  simp [readWhole, h]

private theorem readWhole_exact {input : Word} {xs : List Word} (h : readWhole input = some xs) :
    writeCounted xs = input := by
  have h' : readCounted input = some (xs, []) := by
    unfold readWhole at h
    cases hc : readCounted input with
    | none => simp [hc] at h
    | some p =>
      obtain ⟨a, tail⟩ := p
      cases tail with
      | nil =>
        have eq : a = xs := by simpa [hc] using h
        subst xs
        rfl
      | cons b bs => simp [hc] at h
  simpa only [List.append_nil] using (codec.2.1 input xs [] h').symm

private theorem passTotal_write (xs : List Word) :
    passTotal (writeCounted xs) = writeCounted (pass xs) := by
  simp [passTotal, passWord, readWhole_write, reply, QueryDispatch.strip, RetainedPair.nextArgument]

private theorem writeCounted_perm_length {xs ys : List Word} (h : List.Perm xs ys) :
    (writeCounted xs).length = (writeCounted ys).length := by
  unfold writeCounted
  rw [List.length_append, List.length_append, h.length_eq]
  rw [(List.Perm.flatMap_right (fun w => TimeModelSpec.pairWords w []) h).length_eq]

private theorem passTotal_size (input : Word) : (passTotal input).length ≤ input.length := by
  cases h : readWhole input with
  | none =>
    simp [passTotal, passWord, h, reply, QueryDispatch.strip, RetainedPair.nextArgument]
  | some xs =>
    rw [← readWhole_exact h, passTotal_write, writeCounted_perm_length (pass_perm xs)]

private theorem iterate_write (n : Nat) (xs : List Word) :
    passTotal^[n] (writeCounted xs) = writeCounted (pass^[n] xs) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, passTotal_write, ih]

private theorem iterate_size (n : Nat) (w : Word) :
    (passTotal^[n] w).length ≤ w.length := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (passTotal_size w)

private def runPasses (input : Word) : Word := passTotal^[input.length] input

private theorem runPassesTime : polyTime id id runPasses := by
  have hl (n : Nat) (w : Word) (i : Nat) (_hi : i ≤ n) :
      (passTotal^[i] w).length ≤ (X : Polynomial Nat).eval (CountedWordLoop.encode (n, w)).length := by
    apply (iterate_size i w).trans
    simp [CountedWordLoop.encode, CountedWordLoop.encodeWith]
  have h := CountedWordLoop.iterateTime passTotalTime X hl
  have hin : polyTime (id : Word → Word) CountedWordLoop.encode (fun w => (w.length, w)) := by
    exact RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
      (f := fun w => TimeModelSpec.pairWords w []) (fun _ => rfl)
      (fun w => by simp [CountedWordLoop.encode, CountedWordLoop.encodeWith, TimeModelSpec.pairWords,
        TimeModelSpec.unary, List.append_assoc]) RetainedPair.frameReportTime
  exact polyTime_comp hin h

/-- Sort a counted list of words lexicographically and keep one of each. -/
def sort (input : Word) : Word :=
  QueryDispatch.strip (dedup (runPasses input))

theorem sortTime : polyTime id id sort := by
  have hd : polyTime id id FrameWordScansSpec.dedup := RetainedPair.forget FrameWordScans.dedupTime
  have h := polyTime_comp (f := runPasses) (g := FrameWordScansSpec.dedup) runPassesTime hd
  exact polyTime_comp (g := QueryDispatch.strip) h QueryDispatch.stripTime

theorem sort_writeCounted (xs : List Word) :
    sort (writeCounted xs) = writeCounted (xs.toFinset.sort) := by
  have hlen : xs.length ≤ (writeCounted xs).length := by
    simp [writeCounted, TimeModelSpec.unary]
  let ys := pass^[(writeCounted xs).length] xs
  have hperm : List.Perm ys xs := iterate_perm _ _
  have hsort : ys.Pairwise (· ≤ ·) := iterate_sorted _ _ hlen
  have hset : ys.dedup.toFinset = xs.toFinset := by
    ext w
    simp [hperm.mem_iff]
  have eq : ys.dedup = xs.toFinset.sort := by
    rw [← hset]
    symm
    exact (List.toFinset_sort (· ≤ ·) (List.nodup_dedup _)).mpr (hsort.sublist (List.dedup_sublist _))
  unfold sort runPasses
  rw [iterate_write]
  change QueryDispatch.strip (dedup (writeCounted ys)) = _
  simp [FrameWordScansSpec.dedup, readWhole_write, QueryDispatch.strip, RetainedPair.nextArgument,
    reply, eq]

end TopicsUA.CSP.ConsistencyTableWords.WordSort

namespace TopicsUA.CSP.ConsistencyTableWords

open FiniteDecisionSpec FrameEncodingSpec TimeModelSpec ExplicitCSPTablesSpec
open private lookupArgumentTime stagedTable_ordered stagedTable readTable_exact domainReply_written from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact readList_exact readList_length splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

namespace WeakeningAssembly

private def weakenedOf (P : CompactTables w k) : List TableRecord :=
  (recordOf number (allWeakened P.2.toFrame)).tables

private def weakenedSlots : Nat :=
  Finset.univ.sup fun P : CompactTables w k => (weakenedOf number w k P).length

private theorem weakenedSlots_le (P : CompactTables w k) :
    (weakenedOf number w k P).length ≤ weakenedSlots number w k :=
  Finset.le_sup (f := fun Q => (weakenedOf number w k Q).length) (Finset.mem_univ P)

private def compactArgument (R : FrameRecord) (T : TableRecord) : Word :=
  writeList (writeList unary) (compactRecord R T).domains ++ writeList (writeList unary) T.rows

private theorem compactArgument_bound (P : CompactTables w k) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D)
    (h : recordOf number P.2.toFrame = compactRecord (recordOf number S) (encodeTable number S T)) :
    (compactArgument (recordOf number S) (encodeTable number S T)).length ≤
      compactLimit number w k := by
  refine Nat.le_trans ?_ (Finset.le_sup (Finset.mem_univ P))
  change _ ≤ (writeRecord (recordOf number P.2.toFrame)).length
  rw [h]
  simp only [compactArgument, writeRecord, compactRecord, writeList, writeTable, List.length_append,
    List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  omega

private def payloadTable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (j : Nat) (input : Word) : Option (Nat × TableRecord) := do
  let (ds, rest) ← readCounted (readCounted readUnary) input
  let (rows, []) ← readCounted (readCounted readUnary) rest | none
  let localRecord : FrameRecord := ⟨ds, [⟨List.range ds.length, rows⟩]⟩
  let result ← readRecord (weakenSmall number w k (writeRecord localRecord))
  let candidate ← result.tables[j]?
  some (ds.length, candidate)

private def scopeMask (n : Nat) (ids : List Nat) : Word :=
  (List.range n).map fun i => decide (i ∈ ids)

/-- The bounded part of one strict weakening. Its coordinate mask is later
applied to the original, unbounded ordinal list. -/
private def payloadParts (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k j : Nat) (input : Word) : Option (Word × Word) :=
  if input.length ≤ compactLimit number w k then
    (payloadTable number w k j input).map fun (n, T) =>
      (unary n ++ scopeMask n T.scope, writeList (writeList unary) T.rows)
  else none

private theorem payloadPartsTime (j : Nat) : polyTime id optionalPair (payloadParts number w k j) := by
  let output (x : Word) := optionalPair ((payloadTable number w k j x).map fun (n, T) =>
    (unary n ++ scopeMask n T.scope, writeList (writeList unary) T.rows))
  let machine := boundedWordMapRoutine (compactLimit number w k) output
  have hm : polyTime id id (boundedWordMap (compactLimit number w k) output) :=
    ⟨machine.code, ⟨machine.finiteAlphabet⟩⟩
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ hm
  intro input
  by_cases h : input.length ≤ compactLimit number w k <;> simp [payloadParts, boundedWordMap, h, output, TimeModelSpec.optionalPair]


private theorem payloadTable_exact (hrec : RecordRoundTrip) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (hT : T.scope.card ≤ k) (j : Nat) :
    payloadTable number w k j (compactArgument (recordOf number S) (encodeTable number S T)) =
      ((weakenedOf number w k ⟨⟨T.scope.card, Nat.lt_succ_of_le hT⟩, compactify S T⟩)[j]?).map
        (fun Q => (T.scope.card, Q)) := by
  let R := compactRecord (recordOf number S) (encodeTable number S T)
  let P : CompactTables w k := ⟨⟨T.scope.card, Nat.lt_succ_of_le hT⟩, compactify S T⟩
  have hR : R = recordOf number P.2.toFrame := compactRecord_exact number S T
  have hlen : R.domains.length = T.scope.card := by
    simp [R, compactRecord, encodeTable]
  have hlocal : (⟨R.domains, [⟨List.range R.domains.length, (encodeTable number S T).rows⟩]⟩ :
      FrameRecord) = R := by
    change _ = (⟨R.domains, [⟨List.range (encodeTable number S T).scope.length,
      (encodeTable number S T).rows⟩]⟩ : FrameRecord)
    simp [hlen, encodeTable]
  change payloadTable number w k j
    (writeList (writeList unary) R.domains ++ writeList (writeList unary) (encodeTable number S T).rows) = _
  unfold payloadTable
  have hrows := readCounted_prefix (readCounted_prefix readUnary_prefix)
    (encodeTable number S T).rows []
  rw [List.append_nil] at hrows
  simp only [readCounted_prefix (readCounted_prefix readUnary_prefix), hrows,
    Option.bind_eq_bind, Option.bind_some]
  rw [hlocal, hR, ← frameWord, weakenSmall_exact hrec, frameWord, hrec.1]
  simp only [Option.bind_some, ← hR, hlen]
  change ((weakenedOf number w k P)[j]?).bind (fun Q => some (T.scope.card, Q)) = _
  cases (weakenedOf number w k P)[j]? <;> rfl


private def liftedPair (k : Nat) (p : List Nat × (Word × Word)) : Option (Word × Word) :=
  FrameEncoding.ScopeMask.attach k (p.2.1 ++ p.1.flatMap unary ++ p.2.2)

private def liftArgument (p : List Nat × (Word × Word)) : Word :=
  separatePair (writeList unary p.1, separatePair p.2)

private theorem liftedPairTime (k : Nat) : polyTime liftArgument optionalPair (liftedPair k) := by
  let view (p : List Nat × (Word × Word)) := (p.1.flatMap unary, p.2)
  have h : polyTime liftArgument FrameEncoding.ScopeMask.encodeFields view := by
    have h₀ := FrameEncoding.ScopeMask.pairFirst (writeList unary) separatePair
    have h₁ := FrameEncoding.ScopeMask.pairSecond (writeList unary) separatePair
    have h₂ := FrameEncoding.RetainedPair.fanout (FrameWordScans.polyTime_comp h₀
      FrameEncoding.ScopeMask.scopePayloadTime) h₁
    exact FrameEncoding.RetainedPair.reencode (id : List Nat × (Word × Word) → List Nat × (Word × Word))
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h₂
  refine FrameEncoding.RetainedPair.reencode (id : List Nat × (Word × Word) → List Nat × (Word × Word))
    (eb := optionalPair) (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp h (FrameEncoding.ScopeMask.attachFieldsTime k))
  rintro ⟨scope, mask, rows⟩
  simp [liftedPair, FrameEncoding.ScopeMask.joinFields, view, List.append_assoc]

private def liftSlot (j : Nat) (p : List Nat × Word) : Word :=
  (((payloadParts number w k j p.2).bind (fun fields => liftedPair k (p.1, fields))).map
    (fun q => pairWords (q.1 ++ q.2) [])).getD []

private theorem liftSlotTime (j : Nat) :
    polyTime FrameEncoding.TableReplyParts.lookupInput id (liftSlot number w k j) := by
  let staged (p : List Nat × Option (Word × Word)) :=
    separatePair (writeList unary p.1, optionalPair p.2)
  let tagged (p : Option (List Nat × (Word × Word))) := (p.map fun a => true :: liftArgument a).getD []
  have hslot : polyTime FrameEncoding.TableReplyParts.lookupInput staged
      (fun p => (p.1, payloadParts number w k j p.2)) := by
    have hm := FrameEncoding.RetainedPair.mapRightEncoded false id some
      (fun _ => rfl) (payloadPartsTime number w k j)
    exact FrameEncoding.RetainedPair.reencode
      (fun p : List Nat × Word => (writeList unary p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) hm
  have hpromote : polyTime staged tagged (fun p => p.2.map fun fields => (p.1, fields)) := by
    refine FrameEncoding.RetainedPair.reencode (fun p : List Nat × Option (Word × Word) =>
      (writeList unary p.1, p.2)) (fun _ => rfl) ?_ FrameEncoding.RetainedPair.promoteOptionalTime
    rintro ⟨_, _ | _⟩ <;> rfl
  have hrender : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map fun q => pairWords (q.1 ++ q.2) []).getD []) := by
    refine FrameEncoding.RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (eb := (id : Word → Word)) ?_ (fun _ => rfl)
      (FrameEncoding.RetainedPair.runOptional
        (FrameWordScans.polyTime_comp FrameEncoding.RetainedPair.concatTime FrameEncoding.RetainedPair.frameReportTime))
    intro p
    cases p <;> rfl
  have h := FrameWordScans.polyTime_comp hslot (FrameWordScans.polyTime_comp hpromote
    (FrameEncoding.RetainedPair.runOptional (FrameWordScans.polyTime_comp (liftedPairTime k) hrender)))
  refine FrameEncoding.RetainedPair.reencode (id : List Nat × Word → List Nat × Word) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  rintro ⟨scope, argument⟩
  unfold liftSlot
  cases he : payloadParts number w k j argument <;> simp [Function.comp_def, he]

private def occurrenceReport (p : List Nat × Word) : Word :=
  (List.range (weakenedSlots number w k)).flatMap fun j => liftSlot number w k j p

private theorem occurrenceReportTime :
    polyTime FrameEncoding.TableReplyParts.lookupInput id (occurrenceReport number w k) := by
  unfold occurrenceReport
  generalize List.range (weakenedSlots number w k) = slots
  induction slots with
  | nil =>
    have hzero : polyTime (id : Word → Word) id (fun _ => ([] : Word)) := by
      let machine := boundedWordMapRoutine 0 (fun _ => [])
      refine FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
        (show polyTime id id (boundedWordMap 0 (fun _ => [])) from
          ⟨machine.code, ⟨machine.finiteAlphabet⟩⟩)
      intro input
      simp [boundedWordMap]
    exact FrameEncoding.RetainedPair.reencode FrameEncoding.TableReplyParts.lookupInput (fun _ => rfl)
      (fun _ => rfl) hzero
  | cons j rest ih =>
    have h := FrameWordScans.polyTime_comp (FrameEncoding.RetainedPair.fanout
      (liftSlotTime number w k j) ih) FrameEncoding.RetainedPair.concatTime
    exact FrameEncoding.RetainedPair.reencode (id : List Nat × Word → List Nat × Word)
      (fun _ => rfl) (fun _ => rfl) h

private theorem selected_sublist (ids : List Nat) (mask : Word) :
    (FrameEncoding.ScopeMask.selected ids mask).Sublist ids := by
  induction ids generalizing mask with
  | nil => exact List.Sublist.slnil
  | cons a ids ih =>
    cases mask with
    | nil => exact List.nil_sublist _
    | cons keep mask =>
      cases keep with
      | false => exact (ih mask).cons a
      | true => exact (ih mask).cons_cons a

private theorem attach_length {k : Nat} {input out rows : Word}
    (h : FrameEncoding.ScopeMask.attach k input = some (out, rows)) :
    out.length + rows.length ≤ input.length + 1 := by
  unfold FrameEncoding.ScopeMask.attach at h
  obtain ⟨⟨n, tail⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  by_cases hnk : n ≤ k
  · simp only [hnk, ite_true] at h
    obtain ⟨⟨mask, rest⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
    rw [FrameEncoding.ScopeMask.readSelected_eq] at h
    cases hread : readList readUnary mask.length rest with
    | none => simp [hread] at h
    | some p =>
      obtain ⟨ids, rowdata⟩ := p
      have he : writeList unary (FrameEncoding.ScopeMask.selected ids mask) = out ∧ rowdata = rows := by
        simpa [hread] using h
      rcases he with ⟨rfl, rfl⟩
      have hi : ids.length = mask.length := readList_length readUnary hread
      rw [← hi] at hread
      have heq := (readList_exact readUnary_exact ids rest rowdata).mp hread
      have hsum := ((selected_sublist ids mask).flatMap unary).length_le
      have hsize := (selected_sublist ids mask).length_le
      simp only [writeList, List.length_append]
      rw [show (unary (FrameEncoding.ScopeMask.selected ids mask).length).length =
        (FrameEncoding.ScopeMask.selected ids mask).length + 1 by simp [unary]]
      have hcount : (FrameEncoding.ScopeMask.selected ids mask).length ≤ mask.length := by omega
      have htail : tail = mask ++ rest := (splitPrefix_exact.mp hm).2
      rw [readUnary_exact.mp hn, htail, heq]
      simp only [List.length_append]
      omega
  · simp [hnk] at h

private theorem payloadParts_bound (j : Nat) :
    ∃ c, ∀ input out rows, payloadParts number w k j input = some (out, rows) →
      out.length + rows.length ≤ c := by
  let measure (x : BoundedWordTest.Buffer (compactLimit number w k)) :=
    ((payloadParts number w k j x.val).map fun q => q.1.length + q.2.length).getD 0
  refine ⟨Finset.univ.sup measure, ?_⟩
  intro input out rows h
  by_cases hlo : input.length ≤ compactLimit number w k
  · let x : BoundedWordTest.Buffer _ := ⟨input, hlo⟩
    have hle := Finset.le_sup (f := measure) (Finset.mem_univ x)
    simpa [measure, x, h] using hle
  · simp [payloadParts, hlo] at h

private theorem liftSlot_bound (j : Nat) :
    ∃ c, ∀ p : List Nat × Word,
      (liftSlot number w k j p).length ≤ 2 * (p.1.flatMap unary).length + c := by
  obtain ⟨c, hc⟩ := payloadParts_bound number w k j
  refine ⟨2 * c + 3, ?_⟩
  rintro ⟨ids, input⟩
  unfold liftSlot
  cases hp : payloadParts number w k j input with
  | none => simp
  | some parts =>
    rcases parts with ⟨mask, rows⟩
    have hsize := hc input mask rows hp
    simp only [Option.bind_some]
    cases ha : liftedPair k (ids, mask, rows) with
    | none => simp
    | some q =>
      rcases q with ⟨out, ret⟩
      have hbound := attach_length ha
      simp only [List.length_append] at hbound
      simp only [Option.map_some, Option.getD_some]
      change (TopicsUA.CSP.pairWords (out ++ ret) []).length ≤ _
      simp only [TopicsUA.CSP.pairWords_length, List.length_append, List.length_nil, Nat.add_zero]
      omega

private theorem occurrenceReport_bound :
    ∃ c, ∀ p : List Nat × Word,
      (occurrenceReport number w k p).length ≤ c * ((p.1.flatMap unary).length + 1) := by
  unfold occurrenceReport
  generalize List.range (weakenedSlots number w k) = slots
  induction slots with
  | nil => exact ⟨0, fun _ => Nat.zero_le _⟩
  | cons j slots ih =>
    obtain ⟨c, hc⟩ := liftSlot_bound number w k j
    obtain ⟨b, hb⟩ := ih
    refine ⟨c + 2 + b, ?_⟩
    intro p
    simp only [List.flatMap_cons, List.length_append, Nat.add_mul]
    have hpos : 1 ≤ (p.1.flatMap unary).length + 1 := by omega
    have hlarge : c ≤ c * ((p.1.flatMap unary).length + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hpos
    have hs := hc p
    have hr := hb p
    omega

private def localArgument (k : Nat) (p : Word × TableRecord) : List Nat × Word :=
  (p.2.scope, stagedTable (FrameEncoding.IndexedDomains.gatherOrdered k (p.2.scope, p.1),
    writeList (writeList unary) p.2.rows))

private theorem localArgumentTime (k : Nat) :
    polyTime FrameEncoding.RecordNormalization.inspectArgument FrameEncoding.TableReplyParts.lookupInput
      (localArgument k) :=
  lookupArgumentTime k

private def readWeakened (store input : Word) : Option (Word × Word) :=
  (readTable input).map fun (T, tail) =>
    (occurrenceReport number w k (localArgument k (store, T)), tail)

private theorem readWeakenedTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readWeakened number w k p.1 p.2) := by
  let tableTail (p : TableRecord × Word) := separatePair (writeTable p.1, p.2)
  let stage (p : Word × Option (TableRecord × Word)) :=
    separatePair (p.1, frameReply (p.2.map tableTail))
  let saved (p : Word × (TableRecord × Word)) := separatePair (p.1, tableTail p.2)
  let savedOpt (p : Option (Word × (TableRecord × Word))) := frameReply (p.map saved)
  have hs₀ := FrameEncoding.RetainedPair.mapRightEncoded false id some
    (fun _ => rfl) FrameEncoding.TablePrefix.splitTime
  have hs : polyTime separatePair stage (fun p : Word × Word => (p.1, readTable p.2)) := by
    refine FrameEncoding.RetainedPair.reencode (id : Word × Word → Word × Word)
      (eb := separatePair) (fun _ => rfl) ?_ hs₀
    rintro ⟨store, input⟩
    cases hh : readTable input <;>
      simp [stage, frameReply, FrameEncoding.TablePrefix.split, tableTail, hh, TimeModelSpec.optionalPair]
  have hp : polyTime stage savedOpt (fun p => p.2.map fun t => (p.1, t)) := by
    refine FrameEncoding.RetainedPair.reencode (fun p : Word × Option (TableRecord × Word) =>
      (p.1, p.2.map fun (T, tail) => (writeTable T, tail)))
      ?_ ?_ FrameEncoding.RetainedPair.promoteOptionalTime
    · rintro ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
    · rintro ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have hstore : polyTime saved id (Prod.fst : Word × (TableRecord × Word) → Word) :=
    FrameEncoding.ScopeMask.pairFirst id tableTail
  have hpdata : polyTime saved tableTail (Prod.snd : Word × (TableRecord × Word) → TableRecord × Word) :=
    FrameEncoding.ScopeMask.pairSecond id tableTail
  have htable := FrameWordScans.polyTime_comp hpdata (FrameEncoding.ScopeMask.pairFirst writeTable id)
  have htail := FrameWordScans.polyTime_comp hpdata (FrameEncoding.ScopeMask.pairSecond writeTable id)
  have hinput : polyTime saved FrameEncoding.RecordNormalization.inspectArgument
      (fun p : Word × (TableRecord × Word) => (p.1, p.2.1)) :=
    FrameEncoding.RetainedPair.reencode (id : Word × (TableRecord × Word) → Word × (TableRecord × Word))
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (FrameEncoding.RetainedPair.fanout hstore htable)
  have hreport := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hinput (localArgumentTime k)) (occurrenceReportTime number w k)
  have hpair := FrameEncoding.RetainedPair.fanout (eb := (id : Word → Word))
    (ec := (id : Word → Word)) hreport htail
  have hout := FrameEncoding.RetainedPair.mapOptionalTime hpair
  have hout' : polyTime savedOpt optionalPair
      (Option.map fun p : Word × (TableRecord × Word) =>
        (occurrenceReport number w k (localArgument k (p.1, p.2.1)), p.2.2)) := by
    refine FrameEncoding.RetainedPair.reencode
      (id : Option (Word × (TableRecord × Word)) → Option (Word × (TableRecord × Word)))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) hout
  have h := FrameWordScans.polyTime_comp hs (FrameWordScans.polyTime_comp hp hout')
  refine FrameEncoding.RetainedPair.reencode (id : Word × Word → Word × Word)
    (eb := optionalPair) (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  cases he : readTable input <;> simp [Function.comp_def, readWeakened, he]

private theorem readWeakened_bound :
    ∃ c, ∀ store input output tail,
      readWeakened number w k store input = some (output, tail) →
      tail.length ≤ input.length ∧ output.length ≤ c * (store.length + input.length + 1) := by
  obtain ⟨c, hc⟩ := occurrenceReport_bound number w k
  refine ⟨c, ?_⟩
  intro store input output tail h
  unfold readWeakened at h
  cases ht : readTable input with
  | none => simp [ht] at h
  | some q =>
    rcases q with ⟨T, rest⟩
    have he : occurrenceReport number w k (localArgument k (store, T)) = output ∧ rest = tail := by
      simpa [ht] using h
    rcases he with ⟨rfl, rfl⟩
    have hi := readTable_exact.mp ht
    have hsize : (T.scope.flatMap unary).length ≤ input.length := by
      rw [hi]
      simp only [writeTable, writeList, List.length_append]
      omega
    constructor
    · rw [hi, List.length_append]
      omega
    · refine (hc _).trans (Nat.mul_le_mul_left _ ?_)
      change (T.scope.flatMap unary).length + 1 ≤ store.length + input.length + 1
      omega

private theorem scopeMask_select (ids kept : List Nat)
    (hs : kept.Pairwise (· < ·)) (hb : ∀ i ∈ kept, i < ids.length) :
    FrameEncoding.ScopeMask.selected ids (scopeMask ids.length kept) =
      kept.map (fun i => ids[i]?.getD 0) := by
  let rank := fun i : Nat => ids[i]?.getD 0
  let membership := fun i : Nat => decide (i ∈ kept)
  have hzip : ids.zip (scopeMask ids.length kept) =
      (List.range ids.length).map (fun i => (rank i, membership i)) := by
    apply List.ext_getElem
    · simp [scopeMask]
    · intro i hi hj
      have hi' : i < ids.length := by simpa [scopeMask] using hi
      simp [scopeMask, rank, membership, List.getElem?_eq_getElem hi']
  have hkept : ((List.range ids.length).filter membership) = kept := by
    have hs' : ((List.range ids.length).filter membership).Pairwise (· < ·) :=
      List.pairwise_lt_range.sublist List.filter_sublist
    refine List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim)
      hs' hs ((List.perm_ext_iff_of_nodup (hs'.imp Nat.ne_of_lt) (hs.imp Nat.ne_of_lt)).mpr ?_)
    intro i
    simp only [List.mem_filter, List.mem_range, membership, decide_eq_true_eq]
    exact ⟨And.right, fun hm => ⟨hb i hm, hm⟩⟩
  unfold FrameEncoding.ScopeMask.selected
  rw [hzip, List.filterMap_map, ← hkept, ← List.filterMap_eq_filter, List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  by_cases hi : i ∈ kept <;> simp [rank, membership, Option.guard, hi]

private theorem weakenedScope {P : CompactTables w k} {Q : TableRecord}
    (hQ : Q ∈ weakenedOf number w k P) :
    Q.scope.Pairwise (· < ·) ∧ ∀ i ∈ Q.scope, i < P.1.val := by
  obtain ⟨T, _, rfl⟩ := List.mem_map.mp hQ
  change (T.scope.sort.map (allWeakened P.2.toFrame).vars.idxOf).Pairwise (· < ·) ∧
    ∀ i ∈ T.scope.sort.map (allWeakened P.2.toFrame).vars.idxOf, i < P.1.val
  change (T.scope.sort.map P.2.toFrame.vars.idxOf).Pairwise (· < ·) ∧
    ∀ i ∈ T.scope.sort.map P.2.toFrame.vars.idxOf, i < P.1.val
  constructor
  · rw [List.pairwise_map]
    exact T.scope.sortedLT_sort.pairwise.imp (fun h => ordinal_strictMono P.2.toFrame h)
  · intro i hi
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    rw [compact_idx]
    exact x.isLt

private theorem liftSlot_exact (hrec : RecordRoundTrip) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (hT : T.scope.card ≤ k) (j : Nat) :
    liftSlot number w k j
      ((encodeTable number S T).scope, compactArgument (recordOf number S) (encodeTable number S T)) =
      (((weakenRecordTable number w k (recordOf number S) (encodeTable number S T))[j]?).map
        (fun Q => pairWords (writeTable Q) [])).getD [] := by
  let R := compactRecord (recordOf number S) (encodeTable number S T)
  let P : CompactTables w k := ⟨⟨T.scope.card, Nat.lt_succ_of_le hT⟩, compactify S T⟩
  have hR : R = recordOf number P.2.toFrame := compactRecord_exact number S T
  have hbound := compactArgument_bound number w k P S T hR.symm
  have hlocal : weakenRecordTable number w k (recordOf number S) (encodeTable number S T) =
      (weakenedOf number w k P).map (liftRecord (encodeTable number S T)) := by
    unfold weakenRecordTable
    change ((readRecord (weakenSmall number w k (writeRecord R))).map
      (fun answer => answer.tables.map (liftRecord (encodeTable number S T)))).getD [] = _
    rw [hR, ← frameWord, weakenSmall_exact hrec, frameWord, hrec.1]
    rfl
  unfold liftSlot
  rw [hlocal, List.getElem?_map]
  simp only [payloadParts, hbound, ite_true, payloadTable_exact number w k hrec S T hT]
  change (((Option.map
    (fun (n, T) => (unary n ++ scopeMask n T.scope, writeList (writeList unary) T.rows))
    (((weakenedOf number w k P)[j]?).map (fun Q => (T.scope.card, Q)))).bind
      (fun fields => liftedPair k ((encodeTable number S T).scope, fields))).map
      (fun q => pairWords (q.1 ++ q.2) [])).getD [] = _
  cases he : (weakenedOf number w k P)[j]? with
  | none => rfl
  | some Q =>
    have hs := weakenedScope number w k (List.mem_of_getElem? he)
    have hn : (encodeTable number S T).scope.length = T.scope.card := by simp [encodeTable]
    have hmask : (scopeMask T.scope.card Q.scope).length = T.scope.card := by simp [scopeMask]
    have ha := FrameEncoding.ScopeMask.attach_exact k (encodeTable number S T).scope
      (scopeMask T.scope.card Q.scope) (writeList (writeList unary) Q.rows)
      (hn.trans hmask.symm) (hn ▸ hT)
    have hscope := scopeMask_select (encodeTable number S T).scope Q.scope hs.1
      (fun i hi => hn ▸ hs.2 i hi)
    rw [hmask] at ha
    rw [hn] at hscope
    simp only [List.append_assoc, hscope] at ha
    simp [liftedPair, List.append_assoc, ha, liftRecord, writeTable]

private theorem list_slots {X : Type} (n : Nat) (xs : List X) (h : xs.length ≤ n)
    (write : X → Word) :
    (List.range n).flatMap (fun j => (xs[j]?.map write).getD []) = xs.flatMap write := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.range_succ_eq_map]
      simp only [List.flatMap_cons, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        List.flatMap_map, List.getElem?_cons_succ]
      have hn : xs.length ≤ n := by simpa using h
      rw [ih n hn]

private theorem occurrenceReport_exact (hrec : RecordRoundTrip) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (hT : T.scope.card ≤ k) :
    occurrenceReport number w k
      ((encodeTable number S T).scope, compactArgument (recordOf number S) (encodeTable number S T)) =
      FrameWordScans.recordStream
        ((weakenRecordTable number w k (recordOf number S) (encodeTable number S T)).map writeTable) := by
  let R := compactRecord (recordOf number S) (encodeTable number S T)
  let P : CompactTables w k := ⟨⟨T.scope.card, Nat.lt_succ_of_le hT⟩, compactify S T⟩
  have hR : R = recordOf number P.2.toFrame := compactRecord_exact number S T
  have hsize : (weakenRecordTable number w k (recordOf number S) (encodeTable number S T)).length ≤
      weakenedSlots number w k := by
    unfold weakenRecordTable
    change (((readRecord (weakenSmall number w k (writeRecord R))).map
      (fun answer => answer.tables.map (liftRecord (encodeTable number S T)))).getD []).length ≤ _
    rw [hR, ← frameWord, weakenSmall_exact hrec, frameWord, hrec.1]
    simp only [Option.map_some, Option.getD_some, List.length_map]
    exact weakenedSlots_le number w k P
  unfold occurrenceReport
  have key := funext (liftSlot_exact number w k hrec S T hT)
  rw [key, list_slots _ _ hsize]
  simp [FrameWordScans.recordStream, List.flatMap_map]

private theorem localArgument_exact (S : Frame.{u,0} w) (T : ExplicitTable S.D)
    (hT : T.scope.card ≤ k) :
    localArgument k (FrameWordScansSpec.writeCounted
        ((recordOf number S).domains.map (writeList unary)), encodeTable number S T) =
      ((encodeTable number S T).scope, compactArgument (recordOf number S) (encodeTable number S T)) := by
  let P := encodeTable number S T
  let ds := (recordOf number S).domains
  have hn : P.scope.length = T.scope.card := by simp [P, encodeTable]
  have hs : P.scope.Pairwise (· < ·) := by
    change (T.scope.sort.map S.vars.idxOf).Pairwise _
    rw [List.pairwise_map]
    exact T.scope.sortedLT_sort.pairwise.imp (fun h => ordinal_strictMono S h)
  have hw (i : Nat) (hi : i ∈ P.scope) : ∃ x, ds[i]? = some x := by
    change i ∈ T.scope.sort.map S.vars.idxOf at hi
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hi
    have hy : y ∈ S.vars := by simp [Frame.vars]
    change ∃ x, (S.vars.map (encodeDomain number S))[S.vars.idxOf y]? = some x
    rw [List.getElem?_map, List.getElem?_idxOf hy]
    exact ⟨_, rfl⟩
  have hd : (P.scope.mapM (fun i => ds[i]?)) = some (P.scope.map (fun i => ds[i]?.getD [])) := by
    suffices ∀ scope : List Nat, (∀ i ∈ scope, ∃ x, ds[i]? = some x) →
        scope.mapM (fun i => ds[i]?) = some (scope.map (fun i => ds[i]?.getD [])) from
      this _ hw
    intro scope
    induction scope with
    | nil => intro; rfl
    | cons i scope ih =>
      intro hall
      obtain ⟨x, hx⟩ := hall i (List.mem_cons_self ..)
      simp [List.mapM_cons, hx, ih (fun j hj => hall j (List.mem_cons_of_mem _ hj))]
  unfold localArgument
  rw [stagedTable_ordered k P.scope]
  rw [ite_eq_left ⟨hn ▸ hT, hs⟩, FrameEncoding.IndexedDomains.tableInput_exact, hd]
  rfl

private def domainStore (ds : List (List Nat)) : Word :=
  FrameWordScansSpec.writeCounted (ds.map (writeList unary))

private def prepare (input : Word) : Option (Word × Word) :=
  (FrameEncoding.DomainHeader.paired (FrameEncoding.DomainHeader.closedTest number w) input).map
    (fun p => (FrameEncoding.DomainHeader.dropCounts p.1, p.2))

private theorem prepareTime : polyTime id optionalPair (prepare number w) := by
  have h := FrameEncoding.RetainedPair.mapOptionalTime
    (FrameEncoding.RetainedPair.mapLeft FrameEncoding.DomainHeader.dropCountsTime)
  have h' : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (FrameEncoding.DomainHeader.dropCounts p.1, p.2)) :=
    FrameEncoding.RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) h
  exact FrameWordScans.polyTime_comp (FrameEncoding.DomainHeader.closedPairTime number w) h'

private theorem prepare_exact (S : Frame.{u,0} w) :
    prepare number w (frameWord number S) =
      some (domainStore (recordOf number S).domains, writeList writeTable (recordOf number S).tables) := by
  let ds := (recordOf number S).domains
  let tables := writeList writeTable (recordOf number S).tables
  have he : readCounted (readCounted readUnary) (frameWord number S) = some (ds, tables) :=
    readCounted_prefix (readCounted_prefix readUnary_prefix) ds tables
  have hclosed : ds.all (fun d => FrameEncoding.DomainHeader.closedTest number w (writeList unary d)) =
      true := by
    change ((S.vars.map (encodeDomain number S)).all _ : Bool) = true
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    unfold FrameEncoding.DomainHeader.closedTest
    have h : FrameLocalTablesSpec.domainReply number w
        (writeList unary (encodeDomain number S x)) = [true, true] := domainReply_written number S x
    rw [h]
    rfl
  unfold prepare FrameEncoding.DomainHeader.paired
  rw [FrameEncoding.DomainHeader.read_eq, he]
  simp only [Option.filter, hclosed, ite_true, Option.map_some,
    FrameEncoding.DomainHeader.dropCounts_encode, domainStore]
  rfl

private theorem collect_exact (S : Frame.{u,0} w) (bound : arityBounded k S) :
    FrameEncoding.TableScan.collect (readWeakened number w k) (prepare number w (frameWord number S)) =
      some (domainStore (recordOf number S).domains,
        FrameWordScans.recordStream (((recordOf number S).tables).map (fun T =>
          FrameWordScans.recordStream ((weakenRecordTable number w k (recordOf number S) T).map writeTable)))) := by
  let store := domainStore (recordOf number S).domains
  let report (T : TableRecord) :=
    FrameWordScans.recordStream ((weakenRecordTable number w k (recordOf number S) T).map writeTable)
  rw [prepare_exact]
  unfold FrameEncoding.TableScan.collect
  have hread (ts : List (ExplicitTable S.D)) (hts : ∀ T ∈ ts, T.scope.card ≤ k) :
      readList (readWeakened number w k store) ts.length
        ((ts.map (encodeTable number S)).flatMap writeTable) =
      some ((ts.map (encodeTable number S)).map report, []) := by
    induction ts with
    | nil => rfl
    | cons T ts ih =>
      have he : readTable (writeTable (encodeTable number S T) ++
          (ts.map (encodeTable number S)).flatMap writeTable) =
          some (encodeTable number S T, (ts.map (encodeTable number S)).flatMap writeTable) := readTable_exact.mpr rfl
      have hT := hts T (List.mem_cons_self ..)
      have hs := localArgument_exact number w k S T hT
      change localArgument k (store, encodeTable number S T) = _ at hs
      have htail := ih (fun P hP => hts P (List.mem_cons_of_mem _ hP))
      simp only [List.length_cons, List.map_cons, List.flatMap_cons, readList, readWeakened, he,
        Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [htail]
      change some (occurrenceReport number w k (localArgument k (store, encodeTable number S T)) ::
        (ts.map (encodeTable number S)).map report, []) = _
      rw [hs, occurrenceReport_exact number w k FrameEncoding.recordRoundTrip S T hT]
  change (do
    let (n, unread) ← readUnary (writeList writeTable (S.tables.map (encodeTable number S)))
    let (reports, []) ← readList (readWeakened number w k store) n unread | none
    some (store, FrameWordScans.recordStream reports)) = _
  simp only [writeList, readUnary_prefix, List.length_map, Option.bind_eq_bind, Option.bind_some,
    hread S.tables bound]
  rfl

private def finish (sort : Word → Word) (p : Word × Word) : Word :=
  let flat := WeakeningGroups.flatten p.2
  FrameEncoding.QueryDispatch.strip (FrameEncoding.CountedRecords.flatten p.1) ++
    FrameEncoding.QueryDispatch.strip (FrameEncoding.CountedRecords.flatten (sort flat))

private theorem finishTime {sort : Word → Word} (hsort : polyTime id id sort) :
    polyTime separatePair id (finish sort) := by
  have flattenCounted := FrameWordScans.polyTime_comp FrameEncoding.CountedRecords.flattenTime
    FrameEncoding.QueryDispatch.stripTime
  have h := FrameWordScans.polyTime_comp WeakeningGroups.retainStoreTime
    (FrameWordScans.polyTime_comp (FrameEncoding.RetainedPair.mapPair flattenCounted
      (FrameWordScans.polyTime_comp hsort flattenCounted)) FrameEncoding.RetainedPair.concatTime)
  exact FrameEncoding.RetainedPair.reencode (id : Word × Word → Word × Word)
    (fun _ => rfl) (fun _ => rfl) h

private def runWeakening (sort : Word → Word) (input : Word) : Word :=
  ((FrameEncoding.TableScan.collect (readWeakened number w k) (prepare number w input)).map
    (finish sort)).getD []

private theorem runWeakeningTime {sort : Word → Word} (hsort : polyTime id id sort) :
    polyTime id id (runWeakening number w k sort) := by
  obtain ⟨c, hc⟩ := readWeakened_bound number w k
  let reader := readWeakened number w k
  have ht := FrameEncoding.TableScan.collectTypedTime reader c hc
    (FrameEncoding.TableScan.stepStateTime reader (readWeakenedTime number w k))
  have hfinish : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map (finish sort)).getD []) :=
    FrameEncoding.RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (FrameEncoding.RetainedPair.runOptional (finishTime hsort))
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp (prepareTime number w) ht) hfinish

private theorem runWeakening_exact {sort : Word → Word}
    (hsort : ∀ tables : List TableRecord,
      (∀ T ∈ tables, T.scope.length ≤ k ∧ T.rows.length ≤ (max (Fintype.card A) 1) ^ k ∧
        ∀ row ∈ T.rows, row.length ≤ k ∧ ∀ a ∈ row, a < Fintype.card A) →
      sort (FrameWordScansSpec.writeCounted (tables.map writeTable)) =
        FrameWordScansSpec.writeCounted ((sortRecords number tables).map writeTable))
    (S : Frame.{u,0} w) (bound : arityBounded k S) :
    runWeakening number w k sort (frameWord number S) = frameWord number (allWeakened S) := by
  unfold runWeakening
  rw [collect_exact number w k S bound]
  simp only [Option.map_some, Option.getD_some]
  simp only [finish]
  let groups := (recordOf number S).tables.map (fun T =>
      (weakenRecordTable number w k (recordOf number S) T).map writeTable)
  have hgroup : ((recordOf number S).tables.map (fun T => FrameWordScans.recordStream
      ((weakenRecordTable number w k (recordOf number S) T).map writeTable))) =
      groups.map FrameWordScans.recordStream := by simp [groups, List.map_map, Function.comp_def]
  rw [hgroup, WeakeningGroups.flatten_exact]
  have he : ((recordOf number S).tables.map (fun T =>
      (weakenRecordTable number w k (recordOf number S) T).map writeTable)).flatten =
      (((recordOf number S).tables.flatMap (weakenRecordTable number w k (recordOf number S)))).map
        writeTable := by
    simp [List.flatMap_def, List.map_map, Function.comp_def]
  change groups.flatten = _ at he
  rw [he, hsort _ (weakeningCandidatesShape FrameEncoding.recordRoundTrip number S bound)]
  simp only [domainStore, FrameEncoding.CountedRecords.flatten_writeCounted]
  have hstrip (tail : Word) : FrameEncoding.QueryDispatch.strip (true :: tail) = tail := rfl
  simp only [List.cons_append, hstrip]
  have he := weakenRecord_exact FrameEncoding.recordRoundTrip number k S bound
  change _ = writeRecord (recordOf number (allWeakened S))
  rw [← he]
  simp [weakenRecord, writeRecord, writeList, List.flatMap_def, List.append_assoc]

end WeakeningAssembly

/-- Assemble the strict weakening scan with its checked occurrence ordering. -/
private theorem allWeakenedTime_of_sort
    (sorter : ∀ {A : Type u} [Fintype A] [LinearOrder A]
      (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      ∃ sort : Word → Word, polyTime id id sort ∧
        ∀ tables : List TableRecord,
          (∀ T ∈ tables, T.scope.length ≤ k ∧ T.rows.length ≤ (max (Fintype.card A) 1) ^ k ∧
            ∀ row ∈ T.rows, row.length ≤ k ∧ ∀ a ∈ row, a < Fintype.card A) →
          sort (FrameWordScansSpec.writeCounted (tables.map writeTable)) =
            FrameWordScansSpec.writeCounted ((sortRecords number tables).map writeTable)) :
    ConsistencyTableWordsSpec.AllWeakenedTime.{u} := by
  intro A a order m w number k
  obtain ⟨sort, htime, hexact⟩ := sorter number k
  exact ⟨WeakeningAssembly.runWeakening number w k sort, WeakeningAssembly.runWeakeningTime number w k htime,
    WeakeningAssembly.runWeakening_exact number w k hexact⟩

end
end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords

open TimeModelSpec (Word unary pairWords unpairWords readList separatePair optionalPair polyTime)
open FrameEncoding
open FrameWordScans (recordStream polyTime_comp)
open FrameWordScansSpec (writeCounted emit)
open Polynomial (C X)

open private TableReplyParts.prependTime CountedRecords.stream_roundTrip
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameWordScans.polynomial_eval_mono recordStream_length_ge
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

namespace CountedMap

private def readOne (f : Word → Word) (_ input : Word) : Option (Word × Word) :=
  (unpairWords input).map (fun p => (f p.1, p.2))

private theorem readOneTime (f : Word → Word) (hf : polyTime id id f) :
    polyTime separatePair optionalPair (fun p : Word × Word => readOne f p.1 p.2) := by
  have hmap := RetainedPair.mapOptionalTime (RetainedPair.mapLeft hf)
  have hmap' : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (f p.1, p.2))) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) hmap
  exact polyTime_comp (polyTime_comp RetainedPair.secondTime TopicsUA.CSP.unpairWords_polyTime) hmap'

private theorem readList_length_bound (f : Word → Word) (size : Polynomial Nat)
    (hsize : ∀ x : Word, (f x).length ≤ size.eval x.length) (store : Word)
    (n : Nat) (input : Word) (reports : List Word) (tail : Word)
    (h : readList (readOne f store) n input = some (reports, tail)) :
    tail.length ≤ input.length ∧ (recordStream reports).length ≤
      n * (2 * size.eval input.length + 1) := by
  induction n generalizing input reports tail with
  | zero =>
    change some ([], input) = some (reports, tail) at h
    cases h
    simp [recordStream]
  | succ n ih =>
    change ((readOne f store input).bind fun p =>
      (readList (readOne f store) n p.2).bind fun q => some (p.1 :: q.1, q.2)) =
      some (reports, tail) at h
    obtain ⟨⟨report, rest⟩, hfirst, hmore⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out, ending⟩, hn, he⟩ := Option.bind_eq_some_iff.mp hmore
    have he := Option.some.inj he
    change (report :: out, ending) = (reports, tail) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have ha : ∃ a, unpairWords input = some (a, rest) ∧ report = f a := by
      unfold readOne at hfirst
      cases hr : unpairWords input with
      | none => simp [hr] at hfirst
      | some p =>
        rcases p with ⟨a, r⟩
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfirst
        obtain ⟨ha, rfl⟩ := hfirst
        exact ⟨a, rfl, ha.symm⟩
    obtain ⟨a, ha, rfl⟩ := ha
    have hlen : input.length = 2 * a.length + rest.length + 1 := by
      rw [← (TopicsUA.CSP.unpairWords_exact input a rest).mp ha, TopicsUA.CSP.pairWords_length]
      omega
    have hrest : rest.length ≤ input.length := by omega
    have hval : a.length ≤ input.length := by omega
    obtain ⟨htail, hout⟩ := ih rest out ending hn
    refine ⟨htail.trans hrest, ?_⟩
    simp only [recordStream, List.flatMap_cons, List.length_append, TopicsUA.CSP.pairWords_length,
      List.length_nil, Nat.add_zero]
    change 2 * (f a).length + 1 + (recordStream out).length ≤ _
    rw [Nat.succ_mul n]
    have hmul := Nat.mul_le_mul_left n (show 2 * size.eval rest.length + 1 ≤
      2 * size.eval input.length + 1 by
        have hm : size.eval rest.length ≤ size.eval input.length :=
          FrameWordScans.polynomial_eval_mono size hrest
        omega)
    have hm : (f a).length ≤ size.eval input.length :=
      (hsize a).trans (FrameWordScans.polynomial_eval_mono size hval)
    omega

private theorem stateBound (f : Word → Word) (size : Polynomial Nat)
    (hsize : ∀ x : Word, (f x).length ≤ size.eval x.length) :
    ∀ (n : Nat) (value : TableScan.ScanState) i, i ≤ n →
      (TableScan.encodeState ((TableScan.stepState (readOne f))^[i] value)).length ≤
        (X + C 2 * X * (C 2 * size + 1)).eval
          (CountedWordLoop.encodeWith TableScan.encodeState (n, value)).length := by
  intro n value i hi
  rw [TableScan.iteratedState_agrees]
  cases value with
  | none =>
    change ((TableScan.step (readOne f))^[i] []).length ≤ _
    rw [Function.iterate_fixed (TableScan.step_empty (readOne f))]
    exact Nat.zero_le _
  | some v =>
    obtain ⟨store, written, remaining⟩ := v
    let s := (CountedWordLoop.encodeWith TableScan.encodeState (n, some (store, written, remaining))).length
    change ((TableScan.step (readOne f))^[i]
      (TableScan.state store written remaining)).length ≤ (X + C 2 * X * (C 2 * size + 1)).eval s
    rw [TableScan.iterate_state]
    have hraw : 2 * store.length + 2 * written.length + remaining.length + 3 ≤ s := by
      simp only [s, CountedWordLoop.encodeWith, TableScan.encodeState, List.length_append,
        TableScan.state_length]
      omega
    have hn : n ≤ s := by simp [s, CountedWordLoop.encodeWith, unary]
    have hq : (X + C 2 * X * (C 2 * size + 1)).eval s = s + 2 * s * (2 * size.eval s + 1) := by simp
    rw [hq]
    cases h : readList (readOne f store) i remaining with
    | none => exact Nat.zero_le _
    | some p =>
      obtain ⟨reports, tail⟩ := p
      simp only [Option.map_some, Option.getD_some, TableScan.state_length, List.length_append]
      obtain ⟨htail, hout⟩ := readList_length_bound f size hsize store i remaining reports tail h
      have hremain : remaining.length ≤ s := by omega
      have hval : size.eval remaining.length ≤ size.eval s :=
        FrameWordScans.polynomial_eval_mono size hremain
      have hper : 2 * size.eval remaining.length + 1 ≤ 2 * size.eval s + 1 := by omega
      have hall := Nat.mul_le_mul_left i hper
      have hitems := Nat.mul_le_mul_right (2 * size.eval s + 1) (hi.trans hn)
      have hacc := hout.trans (hall.trans hitems)
      change 2 * store.length + 2 * (written.length + (recordStream reports).length) +
        tail.length + 3 ≤ _
      rw [Nat.mul_assoc 2 s]
      omega

private theorem collectTime (f : Word → Word) (hf : polyTime id id f) :
    polyTime optionalPair optionalPair (TableScan.collect (readOne f)) := by
  obtain ⟨size, hsize⟩ := FrameWordScans.encodedOutputSize hf
  have hiterate := CountedWordLoop.iterateEncodedTime (TableScan.stepStateTime _ (readOneTime f hf))
    _ (stateBound f size hsize)
  have hprepare : polyTime optionalPair (CountedWordLoop.encodeWith TableScan.encodeState)
      TableScan.prepareState :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun _ => rfl) (fun input => by
        unfold CountedWordLoop.encodeWith CountedWordLoop.encode
        change unary (TableScan.prepare input).1 ++
          TableScan.encodeState (TableScan.prepareState input).2 =
          unary (TableScan.prepare input).1 ++ (TableScan.prepare input).2
        rw [TableScan.prepareState_enc]) TableScan.prepareTime
  have hfinish : polyTime TableScan.encodeState optionalPair (TableScan.finish ∘ TableScan.encodeState) :=
    RetainedPair.reencode TableScan.encodeState (fun _ => rfl) (fun _ => rfl) TableScan.finishTime
  have h := polyTime_comp (polyTime_comp hprepare hiterate) hfinish
  refine RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word)) (fun _ => rfl) ?_ h
  intro input
  simp only [Function.comp_apply, id_eq, TableScan.iteratedState_agrees, TableScan.prepareState_enc]
  change optionalPair (TableScan.collect (readOne f) input) =
    optionalPair (TableScan.finish ((TableScan.step (readOne f))^[(TableScan.prepare input).1]
      (TableScan.prepare input).2))
  rw [TableScan.collect_agrees]

private theorem readList_recordStream (f : Word → Word) (store : Word) (ps : List Word) :
    readList (readOne f store) ps.length (recordStream ps) = some (ps.map f, []) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have hs : recordStream (a :: ps) = pairWords a (recordStream ps) := by
      simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]
    rw [hs]
    simp only [List.length_cons, readList, readOne, TopicsUA.CSP.unpairWords_pair,
      Option.map_some, Option.bind_eq_bind, Option.bind_some, List.map_cons]
    rw [ih]
    rfl

private theorem collect_writeCounted (f : Word → Word) (store : Word) (ps : List Word) :
    TableScan.collect (readOne f) (some (store, writeCounted ps)) = some (store, recordStream (ps.map f)) := by
  change TableScan.collect (readOne f) (some (store, unary ps.length ++ recordStream ps)) = _
  simp [TableScan.collect, readUnary_prefix, readList_recordStream]

private theorem emit_recordStream (words : List Word) :
    emit (recordStream words) = true :: writeCounted words := by
  have h := CountedRecords.stream_roundTrip words _ (recordStream_length_ge words)
  simp [emit, h, FrameWordScansSpec.reply]

/-- Apply a total word computation independently to each record in a
length-delimited counted list. A malformed list returns the empty word. -/
def mapWords (f : Word → Word) (input : Word) : Word :=
  ((TableScan.collect (readOne f) (some ([], input))).map
    (fun p => QueryDispatch.strip (emit p.2))).getD []

theorem mapWordsTime (f : Word → Word) (hf : polyTime id id f) :
    polyTime id id (mapWords f) := by
  have hprep : polyTime id optionalPair (fun input : Word => some ([], input)) :=
    RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
      (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true, false])
  have hemit := polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime
  have hinner := polyTime_comp RetainedPair.secondTime hemit
  have hout : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map (fun q => QueryDispatch.strip (emit q.2))).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional hinner)
  exact polyTime_comp (polyTime_comp hprep (collectTime f hf)) hout

theorem mapWords_writeCounted (f : Word → Word) (records : List Word) :
    mapWords f (writeCounted records) = writeCounted (records.map f) := by
  rw [mapWords, collect_writeCounted]
  simp [emit_recordStream, QueryDispatch.strip, RetainedPair.nextArgument]

end CountedMap

end TopicsUA.CSP.ConsistencyTableWords

namespace TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

open FrameEncodingSpec (TableRecord writeTable)
open FrameWordScansSpec (writeCounted)
open TimeModelSpec (Word polyTime)
open FrameWordScans (polyTime_comp)

universe u

variable {A : Type u} [Fintype A] [LinearOrder A]

/-- Attach order keys, sort the decorated occurrences with duplicate removal,
and recover the original table encodings. -/
def sortWords (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word) : Word :=
  CountedMap.mapWords detach (WordSort.sort (CountedMap.mapWords (attach number k) input))

theorem sortWordsTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime id id (sortWords number k) := by
  have ha := CountedMap.mapWordsTime (attach number k) (attachTime number k)
  have hd := CountedMap.mapWordsTime detach detachTime
  have hs := polyTime_comp (f := CountedMap.mapWords (attach number k)) (g := WordSort.sort)
    ha WordSort.sortTime
  exact polyTime_comp (g := CountedMap.mapWords detach) hs hd

theorem sortWords_exact (number : A ≃ Fin (Fintype.card A)) (k : Nat) (tables : List TableRecord)
    (shape : ∀ T ∈ tables, T.scope.length ≤ k ∧ T.rows.length ≤ (max (Fintype.card A) 1) ^ k ∧
      ∀ row ∈ T.rows, row.length ≤ k ∧ ∀ a ∈ row, a < Fintype.card A) :
    sortWords number k (writeCounted (tables.map writeTable)) =
      writeCounted ((sortRecords number tables).map writeTable) := by
  have hw : (tables.map writeTable).map (attach number k) = tables.map (entry number) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro T hT
    obtain ⟨_, hrows, hrow⟩ := shape T hT
    exact attach_exact number k T hrows (fun row h => (hrow row h).1)
      (fun row h => (hrow row h).2)
  unfold sortWords
  rw [CountedMap.mapWords_writeCounted, hw, WordSort.sort_writeCounted, sort_entries,
    CountedMap.mapWords_writeCounted, List.map_map]
  congr 1
  apply List.map_congr_left
  intro T _
  exact detach_exact (key number T) (writeTable T)

end TopicsUA.CSP.ConsistencyTableWords.RecordOrdering

namespace TopicsUA.CSP.ConsistencyTableWords

universe u

theorem allWeakenedTime : ConsistencyTableWordsSpec.AllWeakenedTime.{u} := by
  apply allWeakenedTime_of_sort
  intro A finite order number k
  exact ⟨RecordOrdering.sortWords number k, RecordOrdering.sortWordsTime number k,
    RecordOrdering.sortWords_exact number k⟩

end TopicsUA.CSP.ConsistencyTableWords
