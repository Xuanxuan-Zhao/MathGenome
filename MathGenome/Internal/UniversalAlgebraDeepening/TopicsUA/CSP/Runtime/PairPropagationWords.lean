import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.PairPropagationWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.PairPropagationWords

open FiniteDecisionSpec PairPropagation PairPropagationWordsSpec
open TimeModelSpec (Word unary separatePair)
open FrameEncodingSpec (FrameRecord TableRecord recordOf frameWord writeList writeTable writeRecord readRecord)

universe u v

namespace PairSweepStream

open TimeModelSpec (Word)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

/-- Witness records carry both membership bits. A group delimiter moves from
one middle variable to the next. A cell delimiter closes the final group and
emits the new membership bit for the ordered pair. -/
def reduce (all any : Bool) : Word → Word
  | true :: left :: right :: rest => reduce all (any || (left && right)) rest
  | false :: true :: rest => reduce (all && any) false rest
  | false :: false :: rest => (all && any) :: reduce true false rest
  | _ => []

def sweepBits : Word → Word := reduce true false

private theorem reduce_length (all any : Bool) (input : Word) :
    (reduce all any input).length ≤ input.length := by
  match input with
  | true :: left :: right :: rest =>
    simpa [reduce] using (reduce_length all (any || (left && right)) rest).trans
      (show rest.length ≤ (true :: left :: right :: rest).length by simp only [List.length_cons]; omega)
  | false :: true :: rest =>
    simpa [reduce] using (reduce_length (all && any) false rest).trans
      (show rest.length ≤ (false :: true :: rest).length by simp only [List.length_cons]; omega)
  | false :: false :: rest =>
    have next := reduce_length true false rest
    simp only [reduce, List.length_cons]
    omega
  | [] => simp [reduce]
  | [_] => simp [reduce]
  | [true, _] => simp [reduce]
termination_by input.length

theorem sweepBits_length (input : Word) : (sweepBits input).length ≤ input.length :=
  reduce_length true false input

private inductive Stack | input | buffer | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .output}, fun k => by cases k <;> simp⟩

private inductive Phase | scan (all any : Bool) | reverse
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.scan false false, .scan false true, .scan true false, .scan true true, .reverse}, fun p => by
    cases p with
    | scan all any => cases all <;> cases any <;> simp
    | reverse => simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)

private def get (stack : Stack) (read : Bool → Stmt) (eof : Stmt) : Stmt :=
  pop stack (fun _ b => b)
    (branch Option.isSome (branch (fun b => b.getD false) (read true) (read false)) eof)

private def program : Phase → Stmt
  | .scan all any =>
    let eof := jump .reverse
    get .input (fun first =>
      if first then
        get .input (fun left =>
          get .input (fun right => jump (.scan all (any || (left && right)))) eof) eof
      else
        get .input (fun group =>
          if group then jump (.scan (all && any) false)
          else push .buffer (fun _ => all && any) (jump (.scan true false))) eof) eof
  | .reverse =>
    get .buffer (fun b => push .output (fun _ => b) (jump .reverse))
      (load (fun _ => none) halt)

private abbrev tm : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .scan true false
  σ := Option Bool
  initialState := none
  m := program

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

private def cfg (p : Option Phase) (input buffer output : Word) : tm.Cfg :=
  ⟨p, none, contents input buffer output⟩

private theorem init_eq (input : Word) :
    initList tm input = cfg (some (.scan true false)) input [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (output : Word) :
    haltList tm output = cfg none [] [] output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

local macro "word_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, get, jump, contents] <;> rfl)

private theorem reverse_run (buffer output : Word) :
    ExactRun tm.step (cfg (some .reverse) [] buffer output)
      (cfg none [] [] (buffer.reverse ++ output)) (buffer.length + 1) := by
  induction buffer generalizing output with
  | nil => exact ExactRun.one (by word_step)
  | cons b tail ih =>
    have step : tm.step (cfg (some .reverse) [] (b :: tail) output) =
        some (cfg (some .reverse) [] tail (b :: output)) := by
      cases b <;> word_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using (ExactRun.one step).append (ih (b :: output))

private theorem scan_run (all any : Bool) (input buffer : Word) :
    ∃ ticks ≤ input.length + 1,
      ExactRun tm.step (cfg (some (.scan all any)) input buffer [])
        (cfg (some .reverse) [] ((reduce all any input).reverse ++ buffer) []) ticks := by
  match input with
  | true :: left :: right :: rest =>
    have step : tm.step (cfg (some (.scan all any)) (true :: left :: right :: rest) buffer []) =
        some (cfg (some (.scan all (any || (left && right)))) rest buffer []) := by
      cases left <;> cases right <;> word_step
    obtain ⟨ticks, limit, run⟩ := scan_run all (any || (left && right)) rest buffer
    refine ⟨1 + ticks, by simp only [List.length_cons]; omega, ?_⟩
    exact (ExactRun.one step).append run
  | false :: true :: rest =>
    have step : tm.step (cfg (some (.scan all any)) (false :: true :: rest) buffer []) =
        some (cfg (some (.scan (all && any) false)) rest buffer []) := by word_step
    obtain ⟨ticks, limit, run⟩ := scan_run (all && any) false rest buffer
    refine ⟨1 + ticks, by simp only [List.length_cons]; omega, ?_⟩
    exact (ExactRun.one step).append run
  | false :: false :: rest =>
    have step : tm.step (cfg (some (.scan all any)) (false :: false :: rest) buffer []) =
        some (cfg (some (.scan true false)) rest ((all && any) :: buffer) []) := by word_step
    obtain ⟨ticks, limit, run⟩ := scan_run true false rest ((all && any) :: buffer)
    refine ⟨1 + ticks, by simp only [List.length_cons]; omega, ?_⟩
    simpa only [reduce, List.reverse_cons, List.append_assoc, List.singleton_append] using
      (ExactRun.one step).append run
  | [] => exact ⟨1, by simp, ExactRun.one (by word_step)⟩
  | [b] => cases b <;> exact ⟨1, by simp, ExactRun.one (by word_step)⟩
  | [true, b] => cases b <;> exact ⟨1, by simp, ExactRun.one (by word_step)⟩
termination_by input.length

private theorem run (input : Word) :
    ∃ ticks ≤ 2 * input.length + 2, ExactRun tm.step (initList tm input)
      (haltList tm (sweepBits input)) ticks := by
  obtain ⟨ticks, duration, scan⟩ := scan_run true false input []
  simp only [List.append_nil] at scan
  have rev := reverse_run (sweepBits input).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rev
  rw [init_eq, halt_eq]
  refine ⟨ticks + (sweepBits input).length + 1, ?_, ?_⟩
  · have := reduce_length true false input
    change (sweepBits input).length ≤ input.length at this
    omega
  · rw [Nat.add_assoc]
    exact scan.append rev

/-- Install a simultaneous pair sweep over a stream of its matrix probes.
The native machine computes the witness conjunctions and group reductions
and emits one result bit per completed cell. Incomplete input is total. -/
noncomputable def routine : WordRoutine id id sweepBits where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + 2
    outputsFun := fun input => {
      steps := Classical.choose (run input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (run input)).2
      steps_le_m := by simpa using (Classical.choose_spec (run input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)


/-- Two membership bits for each candidate witness. -/
def witnessBits (group : List (Bool × Bool)) : Word :=
  group.flatMap fun pair => [true, pair.1, pair.2]

/-- One field per quantified middle variable, followed by a delimiter. -/
def groupBits (groups : List (List (Bool × Bool))) : Word :=
  groups.flatMap fun group => witnessBits group ++ [false, true]

/-- Include the old cell value as a singleton group. An extra true witness
closes the cell after all of the middle-variable groups have been processed. -/
def cellBits (old : Bool) (groups : List (List (Bool × Bool))) : Word :=
  groupBits ([(old, true)] :: groups) ++ [true, true, true, false, false]

private theorem reduce_witnessBits (all any : Bool) (group : List (Bool × Bool)) (tail : Word) :
    reduce all any (witnessBits group ++ tail) =
      reduce all (any || group.any (fun pair => pair.1 && pair.2)) tail := by
  induction group generalizing any with
  | nil => simp [witnessBits]
  | cons pair group ih =>
    simp only [witnessBits, List.flatMap_cons, List.cons_append, List.nil_append,
      reduce, List.any_cons] at ih ⊢
    rw [ih, Bool.or_assoc]

private theorem reduce_groupBits (all : Bool) (groups : List (List (Bool × Bool))) (tail : Word) :
    reduce all false (groupBits groups ++ tail) =
      reduce (all && groups.all (fun group => group.any (fun pair => pair.1 && pair.2))) false tail := by
  induction groups generalizing all with
  | nil => simp [groupBits]
  | cons group groups ih =>
    simp only [groupBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      reduce_witnessBits, Bool.false_or, reduce, List.all_cons] at ih ⊢
    rw [ih, Bool.and_assoc]

/-- A complete cell emits its old bit intersected with support at every
middle variable. The empty universal or existential scans have their ordinary
Boolean values, including an active variable with empty domain. -/
theorem sweepBits_cell (old : Bool) (groups : List (List (Bool × Bool))) (tail : Word) :
    sweepBits (cellBits old groups ++ tail) =
      (old && groups.all (fun group => group.any (fun pair => pair.1 && pair.2))) :: sweepBits tail := by
  simp [sweepBits, cellBits, List.append_assoc, reduce_groupBits, reduce]

theorem witnessBits_length (group : List (Bool × Bool)) :
    (witnessBits group).length = 3 * group.length := by
  induction group with
  | nil => rfl
  | cons pair group ih =>
    simp only [witnessBits, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem cellBits_length_le (old : Bool) (groups : List (List (Bool × Bool))) (d : Nat)
    (bounded : ∀ group ∈ groups, group.length ≤ d) :
    (cellBits old groups).length ≤ 10 + groups.length * (3 * d + 2) := by
  have bound : (groupBits groups).length ≤ groups.length * (3*d + 2) := by
    induction groups with
    | nil => simp [groupBits]
    | cons group groups ih =>
      have first := bounded group (by simp)
      have rest := ih (fun g hg => bounded g (by simp [hg]))
      simp only [groupBits, List.flatMap_cons, List.length_cons, List.length_append,
        List.length_nil, witnessBits_length, Nat.succ_mul] at rest ⊢
      omega
  change (groupBits ([(old, true)] :: groups) ++ _).length ≤ _
  simp only [groupBits, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
    witnessBits_length] at bound ⊢
  omega

section Matrix

open PairPropagation

variable {V : Type v} {D : V → Type u}
variable [DecidableEq V] [Fintype V] [∀ x, DecidableEq (D x)] [∀ x, Fintype (D x)]

/-- The cell order is supplied by the caller. For actual stage frames it is
the ordered product of variable-value tags. -/
def matrixWord (cells : List (Value D × Value D)) (P : PairTable D) : Word :=
  cells.map (fun cell => decide (cell ∈ P))

/-- Return the bit for a cell in the supplied matrix layout. -/
def matrixBit (cells : List (Value D × Value D)) (matrix : Word) (p : Value D × Value D) : Bool :=
  matrix[cells.idxOf p]?.getD false

omit [Fintype V] [∀ x, Fintype (D x)] in
theorem matrixBit_exact (cells : List (Value D × Value D)) (P : PairTable D)
    {p : Value D × Value D} (present : p ∈ cells) :
    matrixBit cells (matrixWord cells P) p = decide (p ∈ P) := by
  have hi := List.idxOf_lt_length_of_mem present
  simp only [matrixBit, matrixWord, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem_idxOf hi, Option.map_some, Option.getD_some]

/-- The serialized lookup plan depends on the frame layout, middle-variable
list and current relation bits. Both lookups for a witness read the old matrix. -/
def sweepProbes (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (matrix : Word) : Word :=
  cells.flatMap fun p =>
    cellBits (matrixBit cells matrix p)
      (middle.map fun z => (values z).map fun c =>
        (matrixBit cells matrix (p.1, ⟨z, c⟩), matrixBit cells matrix (⟨z, c⟩, p.2)))

omit [Fintype V] [∀ x, Fintype (D x)] in
theorem sweepProbes_length_le (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (matrix : Word) (d : Nat) (bounded : ∀ x, (values x).length ≤ d) :
    (sweepProbes cells values middle matrix).length ≤
      cells.length * (10 + middle.length * (3 * d + 2)) := by
  let probes (p : Value D × Value D) := cellBits (matrixBit cells matrix p)
      (middle.map fun z => (values z).map fun c =>
        (matrixBit cells matrix (p.1, ⟨z, c⟩), matrixBit cells matrix (⟨z, c⟩, p.2)))
  have each (p : Value D × Value D) :
      (probes p).length ≤ 10 + middle.length * (3 * d + 2) := by
    unfold probes
    refine (cellBits_length_le _ _ d ?_).trans (by simp only [List.length_map, le_refl])
    intro group hg
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hg
    simpa using bounded z
  suffices count : ∀ xs : List (Value D × Value D), (xs.flatMap probes).length ≤
      xs.length * (10 + middle.length * (3*d + 2)) by exact count cells
  intro xs
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add ih (each p)

/-- Exact pointwise equality between the support bits and one recipe sweep.
The list of active variables may repeat entries, since support is universal. -/
theorem sweepBits_exact (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (A : Finset V) (P : PairTable D)
    (allCells : ∀ p : Value D × Value D, p ∈ cells) (allValues : ∀ x c, c ∈ values x)
    (active : ∀ z, z ∈ middle ↔ z ∈ A) :
    sweepBits (sweepProbes cells values middle (matrixWord cells P)) =
      matrixWord cells (Recipe.sweep A P) := by
  let probes (p : Value D × Value D) := cellBits (matrixBit cells (matrixWord cells P) p)
      (middle.map fun z => (values z).map fun c =>
        (matrixBit cells (matrixWord cells P) (p.1, ⟨z, c⟩),
          matrixBit cells (matrixWord cells P) (⟨z, c⟩, p.2)))
  have step (p : Value D × Value D) (tail : Word) :
      sweepBits (probes p ++ tail) = decide (p ∈ Recipe.sweep A P) :: sweepBits tail := by
    unfold probes
    rw [sweepBits_cell, List.cons.injEq]
    refine ⟨?_, rfl⟩
    apply Bool.eq_iff_iff.mpr
    simp only [matrixBit_exact cells P (allCells _), Bool.and_eq_true, decide_eq_true_eq,
      List.all_map, List.all_eq_true, Function.comp_apply, List.any_map, List.any_eq_true,
      Recipe.sweep, Finset.mem_filter, Recipe.supported]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · intro h z hz
      obtain ⟨c, _, hc⟩ := h z ((active z).mpr hz)
      exact ⟨c, hc⟩
    · intro h z hz
      obtain ⟨c, hc⟩ := h z ((active z).mp hz)
      exact ⟨c, allValues z c, hc⟩
  suffices output : ∀ xs, sweepBits (xs.flatMap probes) = matrixWord xs (Recipe.sweep A P) by
    exact output cells
  intro xs
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.flatMap_cons, step, ih]; rfl

/-- Repeating the complete sweep for a fixed fuel computes the same relation
as the recipe's optimized stop at the first unchanged sweep. -/
theorem settle_fst_eq_iterate (A : Finset V) (fuel : Nat) (P : PairTable D) :
    (Recipe.settle A fuel P).1 = (Recipe.sweep A)^[fuel] P := by
  induction fuel generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Recipe.settle, Function.iterate_succ_apply]
    split
    · next fixed =>
      rw [fixed]
      exact (Function.iterate_fixed fixed n).symm
    · exact ih _

/-- The word-level sweep is length stable on all well-formed relation matrices.
The preceding native routine realizes the reduction of the lookup stream.
The stream materialization itself is a separate word operation. -/
def matrixSweep (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (matrix : Word) : Word :=
  sweepBits (sweepProbes cells values middle matrix)

theorem matrixSweep_iterate_exact (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (A : Finset V) (P : PairTable D)
    (allCells : ∀ p : Value D × Value D, p ∈ cells) (allValues : ∀ x c, c ∈ values x)
    (active : ∀ z, z ∈ middle ↔ z ∈ A) (fuel : Nat) :
    (matrixSweep cells values middle)^[fuel] (matrixWord cells P) =
      matrixWord cells (Recipe.settle A fuel P).1 := by
  rw [settle_fst_eq_iterate]
  induction fuel generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have step := sweepBits_exact cells values middle A P allCells allValues active
    change matrixSweep cells values middle (matrixWord cells P) = _ at step
    rw [step, ih]

end Matrix


end PairSweepStream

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

namespace MatrixLookup

open TimeModelSpec (Word unary separatePair)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

/-- A directive is either a literal bit or an index into the immutable matrix. -/
inductive Probe where
  | literal (bit : Bool)
  | lookup (index : Nat)

def Probe.write : Probe → Word
  | .literal b => [false, b]
  | .lookup n => true :: unary n

def Probe.value (matrix : Word) : Probe → Bool
  | .literal b => b
  | .lookup n => matrix[n]?.getD false

private def seek (matrix : Word) : Word → Option (Bool × Word)
  | [] => none
  | false :: rest => some (matrix.headD false, rest)
  | true :: rest => seek matrix.tail rest

private theorem seek_shorter {matrix code : Word} {b : Bool} {tail : Word}
    (h : seek matrix code = some (b, tail)) :
    tail.length < code.length := by
  induction code generalizing matrix with
  | nil => simp [seek] at h
  | cons c code ih =>
    cases c
    · simp only [seek, Option.some.injEq, Prod.mk.injEq] at h
      simp [← h.2]
    · have := ih h
      simp only [List.length_cons]
      omega

/-- Decode the complete prefix of the plan, with a false bit for an
out-of-range lookup. An incomplete directive produces no bit. -/
def materialize (matrix : Word) : Word → Word
  | false :: b :: tail => b :: materialize matrix tail
  | true :: code =>
    match _h : seek matrix code with
    | none => []
    | some (b, tail) => b :: materialize matrix tail
  | _ => []
termination_by code => code.length
decreasing_by
  · simp
  · have := seek_shorter _h
    simp only [List.length_cons]
    omega

private theorem materialize_true_none (matrix code : Word) (h : seek matrix code = none) :
    materialize matrix (true :: code) = [] := by
  rw [materialize]
  split <;> simp_all

private theorem materialize_true_some (matrix code : Word) {b : Bool} {tail : Word}
    (h : seek matrix code = some (b, tail)) :
    materialize matrix (true :: code) = b :: materialize matrix tail := by
  rw [materialize]
  split <;> simp_all

private theorem seek_unary (matrix : Word) (n : Nat) (tail : Word) :
    seek matrix (unary n ++ tail) = some (matrix[n]?.getD false, tail) := by
  induction n generalizing matrix with
  | zero => cases matrix <;> rfl
  | succ n ih =>
    have hunary : unary (n + 1) = true :: unary n := by
      simp [unary, List.replicate_succ]
    rw [hunary]
    cases matrix with
    | nil => simpa only [List.cons_append, seek, List.tail_nil, List.getElem?_nil] using ih ([] : Word)
    | cons b matrix =>
      simpa only [List.cons_append, seek, List.tail_cons, List.getElem?_cons_succ] using ih matrix

theorem materialize_probes (matrix : Word) (probes : List Probe) (tail : Word) :
    materialize matrix (probes.flatMap Probe.write ++ tail) =
      probes.map (Probe.value matrix) ++ materialize matrix tail := by
  induction probes with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | literal b =>
      simp [Probe.write, Probe.value, materialize, ih]
    | lookup n =>
      simp only [Probe.write, Probe.value, List.flatMap_cons, List.cons_append, List.append_assoc,
        materialize_true_some _ _ (seek_unary _ _ _), List.map_cons, ih]

private def field : Word → Option (Word × Word)
  | false :: code => some ([], code)
  | true :: b :: rest => (field rest).map fun (matrix, code) => (b :: matrix, code)
  | _ => none

def runWord (input : Word) : Word :=
  match field input with
  | none => []
  | some (matrix, code) => materialize matrix code

private theorem field_pair (matrix code : Word) :
    field (separatePair (matrix, code)) = some (matrix, code) := by
  induction matrix with
  | nil => rfl
  | cons b matrix ih =>
    change (field (separatePair (matrix, code))).map _ = _
    rw [ih]
    rfl

theorem runWord_pair (matrix code : Word) :
    runWord (separatePair (matrix, code)) = materialize matrix code := by
  simp [runWord, field_pair]

private inductive Stack | input | matrix | moved | buffer | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .matrix, .moved, .buffer, .output}, fun k => by cases k <;> simp⟩

private inductive Phase | start | loadMatrix | read | index | restore | clear | clearMoved | reverse
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.start, .loadMatrix, .read, .index, .restore, .clear, .clearMoved, .reverse},
   fun p => by cases p <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)

private def get (stack : Stack) (someBit : Bool → Stmt) (eof : Stmt) : Stmt :=
  pop stack (fun _ b => b)
    (branch Option.isSome (branch (fun b => b.getD false) (someBit true) (someBit false)) eof)

private def program : Phase → Stmt
  | .start => get .input (fun tag =>
      if tag then get .input
        (fun b => push .moved (fun _ => b) (jump .start)) (jump .clear)
      else jump .loadMatrix) (jump .clear)
  | .loadMatrix => get .moved
      (fun b => push .matrix (fun _ => b) (jump .loadMatrix)) (jump .read)
  | .read => get .input (fun tag =>
      if tag then jump .index
      else get .input (fun b => push .buffer (fun _ => b) (jump .read)) (jump .clear))
      (jump .clear)
  | .index => get .input (fun advance =>
      if advance then get .matrix (fun b => push .moved (fun _ => b) (jump .index)) (jump .index)
      else get .matrix (fun b => push .matrix (fun _ => b)
        (push .buffer (fun _ => b) (jump .restore))) (push .buffer (fun _ => false) (jump .restore)))
      (jump .clear)
  | .restore => get .moved
      (fun b => push .matrix (fun _ => b) (jump .restore)) (jump .read)
  | .clear => pop .matrix (fun _ b => b)
      (branch Option.isSome (jump .clear) (jump .clearMoved))
  | .clearMoved => pop .moved (fun _ b => b)
      (branch Option.isSome (jump .clearMoved) (jump .reverse))
  | .reverse => get .buffer (fun b => push .output (fun _ => b) (jump .reverse))
      (load (fun _ => none) halt)

private abbrev tm : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .start
  σ := Option Bool
  initialState := none
  m := program

private def contents (input matrix moved buffer output : Word) : Stack → Word
  | .input => input
  | .matrix => matrix
  | .moved => moved
  | .buffer => buffer
  | .output => output

@[simp] private theorem update_input (i m s b o x : Word) :
    Function.update (contents i m s b o) Stack.input x = contents x m s b o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_matrix (i m s b o x : Word) :
    Function.update (contents i m s b o) Stack.matrix x = contents i x s b o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_moved (i m s b o x : Word) :
    Function.update (contents i m s b o) Stack.moved x = contents i m x b o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_buffer (i m s b o x : Word) :
    Function.update (contents i m s b o) Stack.buffer x = contents i m s x o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i m s b o x : Word) :
    Function.update (contents i m s b o) Stack.output x = contents i m s b x := by
  funext k
  cases k <;> rfl

private def cfg (p : Option Phase) (input matrix moved buffer output : Word) : tm.Cfg :=
  ⟨p, none, contents input matrix moved buffer output⟩

private def atPhase (p : Phase) (input matrix moved buffer : Word) : tm.Cfg :=
  cfg (some p) input matrix moved buffer []

private def stopped (output : Word) : tm.Cfg :=
  cfg none [] [] [] [] output

private def Within (a b : tm.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun tm.step a b ticks

private theorem Within.one {a b : tm.Cfg} (step : tm.step a = some b) :
    Within a b 1 :=
  ⟨1, Nat.le_refl _, ExactRun.one step⟩

private theorem Within.append {a b c : tm.Cfg} {m n : Nat}
    (left : Within a b m) (right : Within b c n) : Within a c (m + n) := by
  obtain ⟨s, hs, left⟩ := left
  obtain ⟨t, ht, right⟩ := right
  exact ⟨s+t, Nat.add_le_add hs ht, left.append right⟩

private theorem Within.mono {a b : tm.Cfg} {m n : Nat}
    (run : Within a b m) (bound : m ≤ n) : Within a b n := by
  obtain ⟨ticks, ticks_le, exactRun⟩ := run
  exact ⟨ticks, ticks_le.trans bound, exactRun⟩

private theorem Within.next {a b c : tm.Cfg} {m n : Nat}
    (step : tm.step a = some b) (rest : Within b c m) (bound : 1 + m ≤ n) :
    Within a c n :=
  ((Within.one step).append rest).mono bound

local macro "lookup_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, get, jump, contents, atPhase, stopped] <;> rfl)

private theorem init_eq (input : Word) :
    initList tm input = atPhase .start input [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (output : Word) :
    haltList tm output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem reverse_run (buffer output : Word) :
    Within (cfg (some .reverse) [] [] [] buffer output)
      (stopped (buffer.reverse ++ output)) (buffer.length + 1) := by
  induction buffer generalizing output with
  | nil => exact Within.one (by lookup_step)
  | cons b tail ih =>
    have step : tm.step (cfg (some .reverse) [] [] [] (b :: tail) output) =
        some (cfg (some .reverse) [] [] [] tail (b :: output)) := by
      cases b <;> lookup_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      Within.next step (ih (b :: output))
        (show 1 + (tail.length + 1) ≤ (b :: tail).length + 1 by simp only [List.length_cons]; omega)

private theorem clearMoved_run (moved buffer : Word) :
    Within (atPhase .clearMoved [] [] moved buffer) (atPhase .reverse [] [] [] buffer)
      (moved.length + 1) := by
  induction moved with
  | nil => exact Within.one (by lookup_step)
  | cons b moved ih =>
    exact Within.next
      (show tm.step (atPhase .clearMoved [] [] (b :: moved) buffer) =
        some (atPhase .clearMoved [] [] moved buffer) by cases b <;> lookup_step)
      ih (by simp only [List.length_cons]; omega)

private theorem clear_run (matrix moved buffer : Word) :
    Within (atPhase .clear [] matrix moved buffer) (atPhase .reverse [] [] [] buffer)
      (matrix.length + moved.length + 2) := by
  induction matrix with
  | nil =>
    exact Within.next
      (show tm.step (atPhase .clear [] [] moved buffer) = some (atPhase .clearMoved [] [] moved buffer) by lookup_step)
      (clearMoved_run moved buffer) (by simp only [List.length_nil]; omega)
  | cons b matrix ih =>
    exact Within.next
      (show tm.step (atPhase .clear [] (b :: matrix) moved buffer) =
        some (atPhase .clear [] matrix moved buffer) by cases b <;> lookup_step)
      ih (by simp only [List.length_cons]; omega)

private theorem restore_run (phase : Phase) (h : phase = .restore ∨ phase = .loadMatrix)
    (plan matrix moved buffer : Word) :
    Within (atPhase phase plan matrix moved buffer)
      (atPhase .read plan (moved.reverse ++ matrix) [] buffer) (moved.length + 1) := by
  induction moved generalizing matrix with
  | nil =>
    rcases h with rfl | rfl <;> exact Within.one (by lookup_step)
  | cons b moved ih =>
    have step : tm.step (atPhase phase plan matrix (b :: moved) buffer) =
        some (atPhase phase plan (b :: matrix) moved buffer) := by
      rcases h with rfl | rfl <;> cases b <;> lookup_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      Within.next step (ih (b :: matrix))
        (show 1 + (moved.length + 1) ≤ (b :: moved).length + 1 by simp only [List.length_cons]; omega)

private theorem index_success (code matrix moved buffer : Word) {b : Bool} {tail : Word}
    (h : seek matrix code = some (b, tail)) :
    Within (atPhase .index code matrix moved buffer)
      (atPhase .read tail (moved.reverse ++ matrix) [] (b :: buffer))
      (2*(code.length-tail.length) + moved.length) := by
  induction code generalizing matrix moved with
  | nil => simp [seek] at h
  | cons bit code ih =>
    cases bit with
    | false =>
      simp only [seek, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Within.next
        (show tm.step (atPhase .index (false :: code) matrix moved buffer) =
          some (atPhase .restore code matrix moved (matrix.headD false :: buffer)) by
          cases matrix with
          | nil => lookup_step
          | cons b matrix => cases b <;> lookup_step)
        (restore_run .restore (.inl rfl) code matrix moved (matrix.headD false :: buffer))
        (by simp only [List.length_cons]; omega)
    | true =>
      cases matrix with
      | nil =>
        have hs : seek [] code = some (b, tail) := h
        have size := seek_shorter hs
        exact Within.next
          (show tm.step (atPhase .index (true :: code) [] moved buffer) =
            some (atPhase .index code [] moved buffer) by lookup_step)
          (ih [] moved hs)
          (by simp only [List.length_cons]; omega)
      | cons bit matrix =>
        have hs : seek matrix code = some (b, tail) := h
        have size := seek_shorter hs
        have next := ih matrix (bit :: moved) hs
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at next
        exact Within.next
          (show tm.step (atPhase .index (true :: code) (bit :: matrix) moved buffer) =
            some (atPhase .index code matrix (bit :: moved) buffer) by cases bit <;> lookup_step)
          next
          (by simp only [List.length_cons]; omega)

private theorem index_failure (code matrix moved buffer : Word) (h : seek matrix code = none) :
    Within (atPhase .index code matrix moved buffer) (atPhase .reverse [] [] [] buffer)
      (code.length + matrix.length + moved.length + 3) := by
  induction code generalizing matrix moved with
  | nil =>
    exact Within.next
      (show tm.step (atPhase .index [] matrix moved buffer) =
        some (atPhase .clear [] matrix moved buffer) by lookup_step)
      (clear_run matrix moved buffer) (by simp only [List.length_nil]; omega)
  | cons bit code ih =>
    cases bit with
    | false => simp [seek] at h
    | true =>
      cases matrix with
      | nil =>
        exact Within.next
          (show tm.step (atPhase .index (true :: code) [] moved buffer) =
            some (atPhase .index code [] moved buffer) by lookup_step)
          (ih [] moved h) (by simp only [List.length_cons]; omega)
      | cons bit matrix =>
        exact Within.next
          (show tm.step (atPhase .index (true :: code) (bit :: matrix) moved buffer) =
            some (atPhase .index code matrix (bit :: moved) buffer) by cases bit <;> lookup_step)
          (ih matrix (bit :: moved) h) (by simp only [List.length_cons]; omega)

private theorem materialize_run (matrix code buffer : Word) :
    Within (atPhase .read code matrix [] buffer)
      (atPhase .reverse [] [] [] ((materialize matrix code).reverse ++ buffer))
      (3*code.length + matrix.length + 4) := by
  match code with
  | [] =>
    simp only [materialize, List.reverse_nil, List.nil_append]
    exact Within.next
      (show tm.step (atPhase .read [] matrix [] buffer) =
        some (atPhase .clear [] matrix [] buffer) by lookup_step)
      (clear_run matrix [] buffer) (by simp only [List.length_nil]; omega)
  | [false] =>
    simp only [materialize, List.reverse_nil, List.nil_append]
    exact Within.next
      (show tm.step (atPhase .read [false] matrix [] buffer) =
        some (atPhase .clear [] matrix [] buffer) by lookup_step)
      (clear_run matrix [] buffer) (by simp only [List.length_cons, List.length_nil]; omega)
  | false :: b :: code =>
    have step : tm.step (atPhase .read (false :: b :: code) matrix [] buffer) =
        some (atPhase .read code matrix [] (b :: buffer)) := by cases b <;> lookup_step
    simp only [materialize, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact Within.next step (materialize_run matrix code (b :: buffer))
      (by simp only [List.length_cons]; omega)
  | true :: code =>
    have step : tm.step (atPhase .read (true :: code) matrix [] buffer) =
        some (atPhase .index code matrix [] buffer) := by lookup_step
    cases he : seek matrix code with
    | none =>
      simp only [materialize_true_none matrix code he, List.reverse_nil, List.nil_append]
      exact Within.next step (index_failure code matrix [] buffer he)
        (by simp only [List.length_cons, List.length_nil]; omega)
    | some result =>
      rcases result with ⟨b, tail⟩
      have smaller := seek_shorter he
      have advance := index_success code matrix [] buffer he
      simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at advance
      simp only [materialize_true_some matrix code he, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Within.next step (advance.append (materialize_run matrix tail (b :: buffer)))
        (by simp only [List.length_cons]; omega)
termination_by code.length
decreasing_by all_goals simp only [List.length_cons]; omega

private def fieldOutput (input prior : Word) : Word :=
  match field input with
  | none => []
  | some (matrix, code) => materialize (prior.reverse ++ matrix) code

private theorem field_run (input prior : Word) :
    Within (atPhase .start input [] prior [])
      (atPhase .reverse [] [] [] (fieldOutput input prior).reverse)
      (4*input.length + 2*prior.length + 6) := by
  match input with
  | [] =>
    exact Within.next
      (show tm.step (atPhase .start [] [] prior []) = some (atPhase .clear [] [] prior []) by lookup_step)
      (clear_run [] prior []) (by simp only [List.length_nil]; omega)
  | [true] =>
    exact Within.next
      (show tm.step (atPhase .start [true] [] prior []) = some (atPhase .clear [] [] prior []) by lookup_step)
      (clear_run [] prior []) (by simp only [List.length_cons, List.length_nil]; omega)
  | false :: code =>
    have step : tm.step (atPhase .start (false :: code) [] prior []) =
        some (atPhase .loadMatrix code [] prior []) := by lookup_step
    have load := restore_run .loadMatrix (.inr rfl) code [] prior []
    simp only [List.append_nil] at load
    simp only [fieldOutput, field, List.append_nil]
    have run := materialize_run prior.reverse code []
    simp only [List.length_reverse, List.append_nil] at run
    exact Within.next step (load.append run) (by simp only [List.length_cons]; omega)
  | true :: b :: input =>
    have step : tm.step (atPhase .start (true :: b :: input) [] prior []) =
        some (atPhase .start input [] (b :: prior) []) := by cases b <;> lookup_step
    have eq : fieldOutput (true :: b :: input) prior = fieldOutput input (b :: prior) := by
      simp only [fieldOutput, field]
      cases h : field input with
      | none => rfl
      | some result =>
        cases result
        simp [List.reverse_cons, List.append_assoc]
    rw [eq]
    exact Within.next step (field_run input (b :: prior)) (by simp only [List.length_cons]; omega)
termination_by input.length

private theorem materialize_length (matrix code : Word) :
    (materialize matrix code).length ≤ code.length := by
  match code with
  | [] => simp [materialize]
  | [false] => simp [materialize]
  | false :: b :: code =>
    have next := materialize_length matrix code
    simp only [materialize, List.length_cons]
    omega
  | true :: code =>
    cases h : seek matrix code with
    | none => simp [materialize_true_none matrix code h]
    | some result =>
      obtain ⟨b, tail⟩ := result
      have shorter := seek_shorter h
      have next := materialize_length matrix tail
      simp only [materialize_true_some matrix code h, List.length_cons]
      omega
termination_by code.length
decreasing_by all_goals simp only [List.length_cons]; omega

private theorem field_length {input matrix code : Word} (h : field input = some (matrix, code)) :
    code.length ≤ input.length := by
  match input with
  | [] => simp [field] at h
  | [true] => simp [field] at h
  | false :: rest =>
    simp only [field, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | true :: b :: rest =>
    simp only [field, Option.map_eq_some_iff] at h
    obtain ⟨⟨mat, tail⟩, he, h⟩ := h
    simp only [Prod.mk.injEq] at h
    have := field_length he
    simp only [← h.2, List.length_cons]
    omega
termination_by input.length

theorem runWord_length (input : Word) : (runWord input).length ≤ input.length := by
  unfold runWord
  cases he : field input with
  | none => simp
  | some p => exact (materialize_length p.1 p.2).trans (field_length he)

private theorem run (input : Word) :
    Within (initList tm input) (haltList tm (runWord input)) (5*input.length + 7) := by
  rw [init_eq, halt_eq]
  have first := field_run input []
  simp only [fieldOutput, List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.add_zero] at first
  change Within _ (atPhase .reverse [] [] [] (runWord input).reverse) _ at first
  have rest := reverse_run (runWord input).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rest
  exact (first.append rest).mono (by have := runWord_length input; omega)

/-- Native unary-index materialization. Restoring the matrix uses one stack
move for each skipped symbol. Its full work is linear in the encoded plan. -/
noncomputable def routine : WordRoutine id id runWord where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 5 * Polynomial.X + 7
    outputsFun := fun input => {
      steps := Classical.choose (run input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (run input)).2
      steps_le_m := by simpa using (Classical.choose_spec (run input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

open PairPropagation
open PairSweepStream (matrixBit matrixWord sweepProbes sweepBits matrixSweep)

def sweepWord (input : Word) : Word := sweepBits (runWord input)

theorem sweepWord_length (input : Word) : (sweepWord input).length ≤ input.length := by
  exact (PairSweepStream.sweepBits_length _).trans (runWord_length input)

noncomputable def sweepRoutine : OracleDriver.WordRoutine id id sweepWord :=
  RoutineComposition.composeWithBounds routine PairSweepStream.routine Polynomial.X Polynomial.X
    (by intro input; simpa using runWord_length input)
    (by intro input; simpa using PairSweepStream.sweepBits_length input)

section Layout

variable {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]

private def witnessPlan (left right : Nat) : List Probe :=
  [.literal true, .lookup left, .lookup right]

private def oldCellPlan (i : Nat) : List Probe :=
  [.literal true, .lookup i, .literal true, .literal false, .literal true]

private def groupDelimiter : List Probe := [.literal false, .literal true]

private def cellDelimiter : List Probe :=
  [.literal true, .literal true, .literal true, .literal false, .literal false]

/-- Orders match the pair sweep's cell, active-variable and value scans. -/
def sweepPlan (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) : List Probe :=
  cells.flatMap fun p =>
    oldCellPlan (cells.idxOf p) ++
    (middle.flatMap fun z =>
      (values z).flatMap (fun c : D z =>
        witnessPlan (cells.idxOf (p.1, ⟨z, c⟩)) (cells.idxOf (⟨z, c⟩, p.2))) ++
        groupDelimiter) ++
    cellDelimiter

theorem sweepPlan_exact (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (matrix : Word) :
    (sweepPlan cells values middle).map (Probe.value matrix) =
      sweepProbes cells values middle matrix := by
  have useful (p : Value D × Value D) (z : V) :
      ((values z).flatMap (fun c : D z => witnessPlan (cells.idxOf (p.1, ⟨z, c⟩))
        (cells.idxOf (⟨z, c⟩, p.2)))).map (Probe.value matrix) =
      PairSweepStream.witnessBits ((values z).map fun c =>
        (matrixBit cells matrix (p.1, ⟨z, c⟩), matrixBit cells matrix (⟨z, c⟩, p.2))) := by
    simp [PairSweepStream.witnessBits, List.map_flatMap, List.flatMap_map,
      witnessPlan, Probe.value, matrixBit]
  have groups (p : Value D × Value D) :
      (middle.flatMap fun z =>
        (values z).flatMap (fun c : D z =>
          witnessPlan (cells.idxOf (p.1, ⟨z, c⟩)) (cells.idxOf (⟨z, c⟩, p.2))) ++
          groupDelimiter).map (Probe.value matrix) =
      PairSweepStream.groupBits (middle.map fun z => (values z).map fun c =>
        (matrixBit cells matrix (p.1, ⟨z, c⟩), matrixBit cells matrix (⟨z, c⟩, p.2))) := by
    simp [PairSweepStream.groupBits, List.map_flatMap, List.flatMap_map,
      List.map_append, groupDelimiter, Probe.value, useful]
  simp [sweepPlan, sweepProbes, List.map_flatMap, List.map_append, groups,
    PairSweepStream.cellBits, PairSweepStream.groupBits, PairSweepStream.witnessBits,
    oldCellPlan, cellDelimiter, Probe.value, matrixBit]

def sweepPlanWord (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) : Word :=
  (sweepPlan cells values middle).flatMap Probe.write

theorem sweepWord_exact (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (matrix : Word) :
    sweepWord (separatePair (matrix, sweepPlanWord cells values middle)) =
      matrixSweep cells values middle matrix := by
  simp only [sweepWord, runWord_pair, sweepPlanWord]
  rw [← List.append_nil ((sweepPlan cells values middle).flatMap Probe.write),
    materialize_probes, show materialize matrix [] = [] by simp [materialize],
    List.append_nil, sweepPlan_exact, matrixSweep]

private theorem length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ a ∈ xs, (f a).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := bound a (by simp)
    have ht := ih (fun b hb => bound b (by simp [hb]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem sweepPlan_probe_le (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (p : Probe) (hp : p ∈ sweepPlan cells values middle) :
    p.write.length ≤ cells.length + 2 := by
  simp only [sweepPlan, List.mem_flatMap, List.mem_append] at hp
  obtain ⟨cell, hcell, (hold | hmiddle) | hclose⟩ := hp
  · simp only [oldCellPlan, List.mem_cons, List.not_mem_nil, or_false] at hold
    rcases hold with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Probe.write, List.length_cons, List.length_nil]
    · omega
    · simp only [unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      have := List.idxOf_le_length (a := cell) (l := cells)
      omega
    all_goals omega
  · obtain ⟨z, _, h⟩ := hmiddle
    rcases h with h | h
    · obtain ⟨c, _, h⟩ := h
      simp only [witnessPlan, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;>
        simp only [Probe.write, unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      · omega
      · have := List.idxOf_le_length (a := (cell.1, (⟨z, c⟩ : Value D))) (l := cells)
        omega
      · have := List.idxOf_le_length (a := ((⟨z, c⟩ : Value D), cell.2)) (l := cells)
        omega
    · simp only [groupDelimiter, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [Probe.write]
  · simp only [cellDelimiter, List.mem_cons, List.not_mem_nil, or_false] at hclose
    rcases hclose with rfl | rfl | rfl | rfl | rfl <;> simp [Probe.write]

theorem sweepPlanWord_length_le (cells : List (Value D × Value D)) (values : ∀ x, List (D x))
    (middle : List V) (d : Nat) (bounded : ∀ x, (values x).length ≤ d) :
    (sweepPlanWord cells values middle).length ≤
      cells.length * (10 + middle.length * (3*d+2)) * (cells.length+2) := by
  have planCount := congrArg List.length (sweepPlan_exact cells values middle [])
  simp only [List.length_map] at planCount
  calc
    _ ≤ (sweepPlan cells values middle).length * (cells.length + 2) :=
      length_flatMap_le _ _ _ (sweepPlan_probe_le cells values middle)
    _ ≤ _ := by
      rw [planCount]
      exact Nat.mul_le_mul_right _ (PairSweepStream.sweepProbes_length_le cells values middle [] d bounded)

end Layout



end MatrixLookup

section Preparation

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The record for one original occurrence, with scope and row order from
the shared frame codec. -/
def recordTable (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨T.scope.sort.map S.vars.idxOf,
    (ofLex (tableKey T)).2.map (fun r => r.map (fun a => (number a).val))⟩

/-- Read both marked columns of each row when the occurrence mentions
both queried variable indices. -/
def edgeRows (T : TableRecord) (source target : Nat) : Option (List (Nat × Nat)) := do
  let i ← T.scope.idxOf? source
  let j ← T.scope.idxOf? target
  pure (T.rows.filterMap fun r => do
    let a ← r[i]?
    let b ← r[j]?
    pure (a, b))

/-- In the absence of the requested columns, the occurrence imposes no
condition on the pair. -/
def recordFits (T : TableRecord) (x a y b : Nat) : Bool :=
  (edgeRows T x y).all (fun rows => rows.contains (a, b))

def recordActive (R : FrameRecord) (i : Nat) : Bool :=
  R.tables.any (fun T => T.scope.contains i)

def recordInvalid (R : FrameRecord) : Bool :=
  R.domains.any List.isEmpty || R.tables.any (fun T => T.rows.isEmpty)

def encodeValueTag (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (p : Value S.D) : Nat × Nat :=
  (S.vars.idxOf p.1, (number p.2.val).val)

/-- All actual variable-value tags in record order. -/
def recordTags (R : FrameRecord) : List (Nat × Nat) :=
  (List.range R.domains.length).flatMap fun i => (R.domains[i]?.getD []).map (i, ·)

def recordInitialBit (R : FrameRecord) (p : (Nat × Nat) × (Nat × Nat)) : Bool :=
  let ((x, a), (y, b)) := p
  recordActive R x && recordActive R y && (x != y || a == b) &&
    R.tables.all (fun T => recordFits T x a y b)

def recordInitial (R : FrameRecord) : Word :=
  ((recordTags R).product (recordTags R)).map (recordInitialBit R)

omit [Fintype A] [LinearOrder A] in
theorem vars_mem (S : Frame.{u,0} w) (x : S.Variable) : x ∈ S.vars :=
  (Finset.mem_sort _).mpr (Finset.mem_univ x)

omit [Fintype A] [LinearOrder A] in
theorem varsIndex_injective (S : Frame.{u,0} w) : Function.Injective S.vars.idxOf := by
  intro x y eq
  exact (List.idxOf_inj (vars_mem S x)).mp eq

omit [LinearOrder A] in
theorem encodeValueTag_injective (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    Function.Injective (encodeValueTag (S := S) number) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ same
  have xy : x = y := varsIndex_injective S (congrArg Prod.fst same)
  subst y
  have ab : a = b :=
    Subtype.ext (number.injective (Fin.ext (congrArg Prod.snd same)))
  subst b
  rfl

theorem recordVariables_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    List.range (recordOf number S).domains.length = S.vars.map S.vars.idxOf := by
  have size : (recordOf number S).domains.length = S.vars.length := by simp [recordOf]
  rw [size]
  apply List.ext_get (by simp)
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_range, List.getElem_map]
  have hi : i < S.vars.length := by simpa only [List.length_map] using h₂
  exact ((Finset.sort_nodup _ _).idxOf_getElem i hi).symm

theorem recordDomain_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) :
    ((recordOf number S).domains[S.vars.idxOf x]?).getD [] =
      (S.values x).map (fun a => (number a.val).val) := by
  simp only [recordOf, List.getElem?_map, List.getElem?_idxOf (vars_mem S x),
    Option.map_some, Option.getD_some]

theorem recordTags_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordTags (recordOf number S) = (valueTags S).map (encodeValueTag number) := by
  simp only [recordTags, recordVariables_exact, valueTags, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, recordDomain_exact, encodeValueTag]

theorem recordActive_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) :
    recordActive (recordOf number S) (S.vars.idxOf x) =
      decide (x ∈ Recipe.activeVariables S.tables) := by
  apply Bool.eq_iff_iff.mpr
  change (S.tables.map (recordTable number)).any (fun T => T.scope.contains (S.vars.idxOf x)) = true ↔
    decide (x ∈ Recipe.activeVariables S.tables) = true
  rw [decide_eq_true_eq]
  change _ ↔ x ∈ (Finset.univ : Finset S.Variable).filter
    (fun x => ∃ T ∈ Recipe.realTables S.tables, x ∈ T.scope)
  rw [Finset.mem_filter]
  simp only [List.any_eq_true, List.mem_map, List.contains_iff_mem,
    Recipe.realTables, List.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨T, ht, rfl⟩, hx⟩
    change S.vars.idxOf x ∈ T.scope.sort.map S.vars.idxOf at hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
    have eq := varsIndex_injective S hxy
    subst x
    have h : y ∈ T.scope := (Finset.mem_sort _).mp hy
    exact ⟨T, ⟨ht, ⟨y, h⟩⟩, h⟩
  · rintro ⟨T, ⟨ht, _⟩, hx⟩
    refine ⟨recordTable number T, ⟨T, ht, rfl⟩, ?_⟩
    exact List.mem_map_of_mem ((Finset.mem_sort _).mpr hx)

theorem recordInvalid_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordInvalid (recordOf number S) = decide (Recipe.badInput S.tables) := by
  apply Bool.eq_iff_iff.mpr
  change ((S.vars.map (fun x => (S.values x).map (fun a => (number a.val).val))).any List.isEmpty ||
    (S.tables.map (recordTable number)).any (fun T => T.rows.isEmpty)) = true ↔
    decide (Recipe.badInput S.tables) = true
  rw [decide_eq_true_eq]
  simp only [Recipe.badInput, Bool.or_eq_true, List.any_map, List.any_eq_true, Function.comp_def,
    List.isEmpty_iff, List.map_eq_nil_iff]
  apply or_congr
  · simp [vars_mem, Frame.values, ← List.length_eq_zero_iff, Finset.length_sort]
  · simp [recordTable, tableKey, ← List.length_eq_zero_iff, Finset.length_sort]

private theorem idxOf?_map_injective {X Y : Type*} [BEq X] [LawfulBEq X] [BEq Y] [LawfulBEq Y]
    (f : X → Y) (inj : Function.Injective f) (xs : List X) (x : X) :
    (xs.map f).idxOf? (f x) = xs.idxOf? x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [List.idxOf?_cons]
    · simp [List.idxOf?_cons, (Ne.symm h), inj.eq_iff, ih]

omit [Fintype A] [LinearOrder A] in
private theorem scopeCoordinates {S : Frame.{u,0} w} (T : ExplicitTable S.D) :
    ((Finset.univ : Finset T.scope).sort.map Subtype.val) = T.scope.sort := by
  have sorted := Finset.map_sort (Function.Embedding.subtype (· ∈ T.scope))
    (Finset.univ : Finset T.scope) (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  change (Finset.univ : Finset T.scope).sort.map Subtype.val =
    T.scope.sort
  rw [show (⇑(Function.Embedding.subtype (· ∈ T.scope))) = Subtype.val from rfl] at sorted
  rw [Finset.univ_map_subtype] at sorted
  convert sorted using 2
  ext x
  simp

omit [LinearOrder A] in
private theorem selected_row_token (number : A ≃ Fin (Fintype.card A))
    {S : Frame.{u,0} w} (T : ExplicitTable S.D) (r : ScopeTuple S.D T.scope) (i : T.scope)
    {pos : Nat} (position : T.scope.sort.idxOf? i.val = some pos) :
    ((rowKey r).map (fun x => (number x).val))[pos]? = some (number (r i).val).val := by
  have h := (idxOf?_map_injective (fun a : T.scope => a.val) Subtype.val_injective
    (Finset.univ : Finset T.scope).sort i)
  rw [scopeCoordinates] at h
  obtain ⟨bounds, get, _⟩ := List.idxOf?_eq_some_iff.mp (h.symm.trans position)
  rw [rowKey, List.map_map, List.getElem?_map, List.getElem?_eq_getElem bounds, Option.map_some, get]
  rfl

private theorem recordFits_iff (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (x y : S.Variable) (a : S.D x) (b : S.D y) :
    recordFits (recordTable number T) (S.vars.idxOf x) (number a.val).val
      (S.vars.idxOf y) (number b.val).val = true ↔
      ∀ (hx : x ∈ T.scope) (hy : y ∈ T.scope), ∃ r ∈ T.rows,
        r ⟨x, hx⟩ = a ∧ r ⟨y, hy⟩ = b := by
  have atScope (z : S.Variable) :
      (recordTable number T).scope.idxOf? (S.vars.idxOf z) = (T.scope.sort (· ≤ ·)).idxOf? z :=
    idxOf?_map_injective S.vars.idxOf (varsIndex_injective S) (T.scope.sort (· ≤ ·)) z
  unfold recordFits edgeRows
  rw [atScope x, atScope y]
  by_cases hx : x ∈ T.scope
  · by_cases hy : y ∈ T.scope
    · have ip : x ∈ T.scope.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
      have jp : y ∈ T.scope.sort (· ≤ ·) := (Finset.mem_sort _).mpr hy
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr ip)
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr jp)
      rw [hi, hj]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.all_some,
        List.contains_iff_mem, List.mem_filterMap, recordTable, List.mem_map, tableKey,
        ofLex_toLex, Finset.mem_sort, Finset.mem_image]
      constructor
      · rintro ⟨key, ⟨rkey, ⟨r, hr, rfl⟩, rfl⟩, row⟩ hx' hy'
        simp only [selected_row_token number T r ⟨x, hx⟩ hi,
          selected_row_token number T r ⟨y, hy⟩ hj, Option.bind_some, Option.some.injEq,
          Prod.mk.injEq] at row
        exact ⟨r, hr, Subtype.ext (number.injective (Fin.ext row.1)),
          Subtype.ext (number.injective (Fin.ext row.2))⟩
      · intro h
        obtain ⟨r, hr, ha, hb⟩ := h hx hy
        refine ⟨_, ⟨rowKey r, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
        simp only [selected_row_token number T r ⟨x, hx⟩ hi,
          selected_row_token number T r ⟨y, hy⟩ hj, Option.bind_some, ha, hb]
    · have none : T.scope.sort.idxOf? y = none :=
        List.idxOf?_eq_none_iff.mpr (mt (Finset.mem_sort _).mp hy)
      rw [none]
      cases T.scope.sort.idxOf? x <;> simp [hy]
  · have none : T.scope.sort.idxOf? x = none :=
      List.idxOf?_eq_none_iff.mpr (mt (Finset.mem_sort _).mp hx)
    simp [none, hx]

theorem recordInitialBit_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (p : Value S.D × Value S.D) :
    recordInitialBit (recordOf number S) (encodeValueTag number p.1, encodeValueTag number p.2) =
      decide (p ∈ Recipe.initial S.tables (Recipe.activeVariables S.tables)) := by
  obtain ⟨⟨x, a⟩, ⟨y, b⟩⟩ := p
  have tables : (recordOf number S).tables = S.tables.map (recordTable number) := rfl
  have diagonal :
      (S.vars.idxOf x != S.vars.idxOf y || (number a.val).val == (number b.val).val) = true ↔
        (⟨x, a⟩ : Value S.D) = ⟨y, b⟩ ∨ x ≠ y := by
    by_cases h : x = y
    · subst y
      have ha : (number a.val).val = (number b.val).val ↔ a = b :=
        Fin.val_injective.eq_iff.trans (number.injective.eq_iff.trans Subtype.val_injective.eq_iff)
      simpa using ha
    · have ht := (varsIndex_injective S).ne h
      simp [h, ht]
  have fits :
      (∀ T ∈ S.tables, recordFits (recordTable number T) (S.vars.idxOf x) (number a.val).val
        (S.vars.idxOf y) (number b.val).val = true) ↔
      ∀ T ∈ Recipe.realTables S.tables, ∀ (hx : x ∈ T.scope) (hy : y ∈ T.scope),
        ∃ r ∈ T.rows, r ⟨x, hx⟩ = a ∧ r ⟨y, hy⟩ = b := by
    simp only [Recipe.realTables, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro h T ⟨ht, _⟩
      exact (recordFits_iff number T x y a b).mp (h T ht)
    · intro h T ht
      apply (recordFits_iff number T x y a b).mpr
      intro hx hy
      exact h T ⟨ht, ⟨x, hx⟩⟩ hx hy
  apply Bool.eq_iff_iff.mpr
  simp only [recordInitialBit, encodeValueTag, Bool.and_eq_true, recordActive_exact,
    decide_eq_true_eq, tables, List.all_eq_true, List.forall_mem_map, Recipe.initial,
    Finset.mem_filter, Finset.mem_univ, true_and, diagonal, fits]
  tauto

theorem recordInitial_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordInitial (recordOf number S) =
      matrixWord S (Recipe.initial S.tables (Recipe.activeVariables S.tables)) := by
  simp only [recordInitial, recordTags_exact, matrixWord, List.product, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def]
  congr 1
  funext a
  congr 1
  funext b
  exact recordInitialBit_exact number S (a, b)

end Preparation

private theorem writeList_length_mono {X : Type*} (write : X → Word)
    {xs ys : List X} (h : List.Sublist xs ys) :
    (writeList write xs).length ≤ (writeList write ys).length := by
  have count := h.length_le
  have payload := (h.flatMap write).length_le
  simpa only [writeList, List.length_append, unary, List.length_replicate,
    List.length_cons, List.length_nil] using Nat.add_le_add (Nat.add_le_add_right count 1) payload

private theorem flatMap_length_le {X : Type*} (xs : List X) {write₁ write₂ : X → Word}
    (h : ∀ x ∈ xs, (write₁ x).length ≤ (write₂ x).length) :
    (xs.flatMap write₁).length ≤ (xs.flatMap write₂).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Encoding a pair outcome uses at most one bit more than the original frame.
The restriction payload includes one ordered sublist of every original domain. -/
theorem replyWord_length_le {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (outcome : Outcome S.D) : (replyWord number S outcome).length ≤ (frameWord number S).length + 1 := by
  cases outcome with
  | reject =>
    simp only [replyWord, List.length_cons, List.length_nil]
    simp only [frameWord, writeRecord, writeList, List.length_append, unary, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  | certify =>
    simp only [replyWord, List.length_cons, List.length_nil]
    simp only [frameWord, writeRecord, writeList, List.length_append, unary, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  | restrict U =>
    let value := fun a : A => (number a).val
    let full := fun x : S.Variable => (S.values x).map (fun a => value a.val)
    let mask := fun x : S.Variable =>
      ((S.values x).filter fun a => decide ((⟨x, a⟩ : Value S.D) ∈ U)).map (fun a => value a.val)
    have h (x : S.Variable) : (writeList unary (mask x)).length ≤ (writeList unary (full x)).length :=
      writeList_length_mono unary (List.filter_sublist.map _)
    have payload := flatMap_length_le S.vars (fun x _ => h x)
    have boundPrefix : (writeList (writeList unary) (S.vars.map mask)).length ≤
        (writeList (writeList unary) (S.vars.map full)).length := by
      simpa only [writeList, List.length_append, List.length_map, List.flatMap_map] using
        Nat.add_le_add_left payload (unary S.vars.length).length
    change (true :: writeList (writeList unary) (S.vars.map mask)).length ≤
      (writeList (writeList unary) (S.vars.map full) ++
        writeList FrameEncodingSpec.writeTable (recordOf number S).tables).length + 1
    simp only [List.length_cons, List.length_append]
    omega

/-- Every variable-value tag occurs in the prescribed matrix order. -/
theorem mem_valueTags {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w) (p : Value S.D) :
    p ∈ valueTags S := by
  rcases p with ⟨x, a⟩
  refine List.mem_flatMap.mpr ⟨x, ?_, List.mem_map.mpr ⟨a, ?_, rfl⟩⟩
  · simp [Frame.vars]
  · simp [Frame.values]

theorem valueTags_nodup {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w) :
    (valueTags S).Nodup := by
  unfold valueTags
  apply List.Nodup.sigma
  · exact Finset.sort_nodup _ _
  · intro x
    exact Finset.sort_nodup _ _

theorem matrixWord_count_true {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w) (P : PairTable S.D) :
    (matrixWord S P).count true = P.card := by
  let cells := (valueTags S).product (valueTags S)
  let : DecidablePred (fun c : Value S.D × Value S.D => c ∈ P) :=
    fun c => Finset.decidableMem c P
  have complete : cells.toFinset = Finset.univ := by
    ext p
    rcases p with ⟨p, q⟩
    simp [cells, mem_valueTags]
  have count := ((valueTags_nodup S).product (valueTags_nodup S)).card_eq_countP
    (P := fun c : Value S.D × Value S.D => c ∈ P)
  change (cells.toFinset.filter (fun c : Value S.D × Value S.D => c ∈ P)).card = _ at count
  rw [complete] at count
  have h : Finset.univ.filter (fun c : Value S.D × Value S.D => c ∈ P) = P := by ext; simp
  rw [h] at count
  calc
    _ = List.countP (fun c => decide (c ∈ P)) cells := by
      simp [matrixWord, cells, List.count_eq_countP, List.countP_map, Function.comp_def]
    _ = P.card := count.symm

/-- The active-variable flags follow the original variable order. -/
def recordActiveWord (R : FrameRecord) : Word :=
  (List.range R.domains.length).map (recordActive R)

theorem recordActiveWord_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordActiveWord (recordOf number S) =
      S.vars.map (fun x => decide (x ∈ Recipe.activeVariables S.tables)) := by
  simp only [recordActiveWord, recordVariables_exact, List.map_map, Function.comp_def,
    recordActive_exact]

/-- The sweep budget is the number of initially present cells plus one.
The other preparation fields are kept even when the invalid flag is set. -/
def prepareRecord (context : FrameRecord → Word) (R : FrameRecord) : Prepared :=
  let initial := recordInitial R
  ⟨recordInvalid R, recordActiveWord R, initial, initial.count true + 1, context R⟩

/-- A syntactically malformed word produces an invalid preparation. -/
def prepareFromWord (context : FrameRecord → Word) (input : Word) : Prepared :=
  match readRecord input with
  | none => ⟨true, [], [], 0, []⟩
  | some R => prepareRecord context R

theorem prepareFromWord_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    (context : FrameRecord → Word) (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    let p := prepareFromWord context (frameWord number S)
    let active := Recipe.activeVariables S.tables
    let initial := Recipe.initial S.tables active
    p.invalid = decide (Recipe.badInput S.tables) ∧
      p.active = S.vars.map (fun x => decide (x ∈ active)) ∧
      p.initial = matrixWord S initial ∧ p.fuel = initial.card + 1 ∧
      p.context = context (recordOf number S) := by
  simp only [prepareFromWord, frameWord, roundTrip.1, prepareRecord, recordInvalid_exact,
    recordActiveWord_exact, recordInitial_exact, matrixWord_count_true, and_self]

private theorem recordTags_length_eq (R : FrameRecord) :
    (recordTags R).length = (R.domains.map List.length).sum := by
  rw [recordTags, List.length_flatMap]
  congr 1
  apply List.ext_get (by simp)
  intro i h₁ h₂
  have hi : i < R.domains.length := by simpa using h₂
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range,
    List.getElem?_eq_getElem hi, Option.getD_some, List.length_map]

private theorem writeDomains_length_ge (domains : List (List Nat)) :
    domains.length + (domains.map List.length).sum ≤
      (writeList (writeList unary) domains).length := by
  have payload : (domains.map List.length).sum ≤
      (domains.flatMap (writeList unary)).length := by
    induction domains with
    | nil => rfl
    | cons domain domains ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
      have len : domain.length ≤ (writeList unary domain).length := by
        simp [writeList, unary]
      exact Nat.add_le_add len ih
  rw [writeList, List.length_append]
  have head : domains.length ≤ (unary domains.length).length := by simp [unary]
  exact Nat.add_le_add head payload

theorem recordTags_length_le (R : FrameRecord) :
    (recordTags R).length ≤ (writeRecord R).length := by
  rw [recordTags_length_eq, writeRecord, List.length_append]
  have h := writeDomains_length_ge R.domains
  omega

theorem recordActiveWord_length_le (R : FrameRecord) :
    (recordActiveWord R).length ≤ (writeRecord R).length := by
  simp only [recordActiveWord, List.length_map, List.length_range, writeRecord, List.length_append]
  have h := writeDomains_length_ge R.domains
  omega

theorem recordInitial_length_le (R : FrameRecord) :
    (recordInitial R).length ≤ (writeRecord R).length ^ 2 := by
  rw [recordInitial, List.length_map, pow_two]
  calc
    _ = (recordTags R).length * (recordTags R).length := List.length_product _ _
    _ ≤ _ := Nat.mul_le_mul (recordTags_length_le R) (recordTags_length_le R)

theorem preparedWord_length_le (context : FrameRecord → Word) (R : FrameRecord) :
    (preparedWord (prepareRecord context R)).length ≤
      2 * (writeRecord R).length + 4 * (writeRecord R).length ^ 2 + (context R).length + 8 := by
  have active := recordActiveWord_length_le R
  have matrix := recordInitial_length_le R
  have fuel : (recordInitial R).count true ≤ (recordInitial R).length := List.count_le_length
  simp only [preparedWord, prepareRecord, List.length_cons, separatePair_length,
    unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega


namespace MatrixLookup

open PairSweepStream (matrixWord)

section RecordLayout

open FrameEncodingSpec (FrameRecord recordOf)
open FiniteDecisionSpec

def recordCells (R : FrameRecord) : List ((Nat × Nat) × (Nat × Nat)) :=
  (recordTags R).product (recordTags R)

def recordMiddle (R : FrameRecord) : List Nat :=
  (List.range R.domains.length).filter (recordActive R)

def recordSweepPlan (R : FrameRecord) : List Probe :=
  let cells := recordCells R
  cells.flatMap fun p =>
    oldCellPlan (cells.idxOf p) ++
    ((recordMiddle R).flatMap fun z =>
      (R.domains[z]?.getD []).flatMap (fun c =>
        witnessPlan (cells.idxOf (p.1, (z, c))) (cells.idxOf ((z, c), p.2))) ++
        groupDelimiter) ++
    cellDelimiter

def recordSweepPlanWord (R : FrameRecord) : Word :=
  (recordSweepPlan R).flatMap Probe.write

private theorem idxOf_map_eq {X Y : Type*} [BEq X] [LawfulBEq X]
    [BEq Y] [LawfulBEq Y] {f : X → Y} (inj : Function.Injective f)
    (xs : List X) (x : X) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = x
    · subst a
      simp
    · simp [h, inj.eq_iff, ih]

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem recordCells_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordCells (recordOf number S) =
      ((PairPropagationWordsSpec.valueTags S).product (PairPropagationWordsSpec.valueTags S)).map
        (Prod.map (encodeValueTag number) (encodeValueTag number)) := by
  simp only [recordCells, recordTags_exact, List.product, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, Prod.map_apply]

theorem recordMiddle_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordMiddle (recordOf number S) =
      (S.vars.filter fun x => decide (x ∈ Recipe.activeVariables S.tables)).map S.vars.idxOf := by
  simp only [recordMiddle, recordVariables_exact, List.filter_map, Function.comp_def, recordActive_exact]

theorem recordSweepPlan_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordSweepPlan (recordOf number S) =
      sweepPlan ((PairPropagationWordsSpec.valueTags S).product
        (PairPropagationWordsSpec.valueTags S)) S.values
        (S.vars.filter fun x => decide (x ∈ Recipe.activeVariables S.tables)) := by
  let enc : Value S.D → Nat × Nat := encodeValueTag number
  let cells := (PairPropagationWordsSpec.valueTags S).product (PairPropagationWordsSpec.valueTags S)
  let middle := S.vars.filter fun x => decide (x ∈ Recipe.activeVariables S.tables)
  have encInj : Function.Injective (Prod.map enc enc) :=
    (encodeValueTag_injective number S).prodMap (encodeValueTag_injective number S)
  have idx (p q : Value S.D) : (cells.map (Prod.map enc enc)).idxOf (enc p, enc q) =
      cells.idxOf (p, q) := idxOf_map_eq encInj cells (p, q)
  simp only [recordSweepPlan, recordCells_exact, recordMiddle_exact, sweepPlan, List.flatMap_map,
    recordDomain_exact]
  change (cells.flatMap fun p =>
      oldCellPlan ((cells.map (Prod.map enc enc)).idxOf (enc p.1, enc p.2)) ++
      (middle.flatMap fun z => (S.values z).flatMap (fun a =>
        witnessPlan ((cells.map (Prod.map enc enc)).idxOf (enc p.1, enc ⟨z,a⟩))
          ((cells.map (Prod.map enc enc)).idxOf (enc ⟨z,a⟩, enc p.2))) ++ groupDelimiter) ++
      cellDelimiter) = _
  simp [idx]
  rfl

theorem recordSweepWord_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : PairTable S.D) :
    sweepWord (separatePair (PairPropagationWordsSpec.matrixWord S P,
        recordSweepPlanWord (recordOf number S))) =
      PairPropagationWordsSpec.matrixWord S (Recipe.sweep (Recipe.activeVariables S.tables) P) := by
  let cells := (PairPropagationWordsSpec.valueTags S).product (PairPropagationWordsSpec.valueTags S)
  let middle := S.vars.filter fun x => decide (x ∈ Recipe.activeVariables S.tables)
  have allCells (p : Value S.D × Value S.D) : p ∈ cells :=
    List.mem_product.mpr ⟨mem_valueTags S p.1, mem_valueTags S p.2⟩
  have allValues (x : S.Variable) (a : S.D x) : a ∈ S.values x := by simp [Frame.values]
  have active (x : S.Variable) : x ∈ middle ↔ x ∈ Recipe.activeVariables S.tables := by
    simp [middle, vars_mem]
  rw [recordSweepPlanWord, recordSweepPlan_exact]
  change sweepWord (separatePair (matrixWord cells P, sweepPlanWord cells S.values middle)) = _
  rw [sweepWord_exact]
  exact PairSweepStream.sweepBits_exact cells S.values middle _ P allCells allValues active

private theorem recordMiddle_length_le (R : FrameRecord) :
    (recordMiddle R).length ≤ (writeRecord R).length := by
  have h := recordActiveWord_length_le R
  unfold recordActiveWord at h
  rw [List.length_map] at h
  exact (List.length_filter_le _ _).trans h

private theorem recordDomain_length_le (R : FrameRecord) (z : Nat) :
    (R.domains[z]?.getD []).length ≤ (writeRecord R).length := by
  cases eq : R.domains[z]? with
  | none => simp
  | some domain =>
    have present : domain ∈ R.domains := List.mem_of_getElem? eq
    have h : domain.length ≤ (R.domains.map List.length).sum := by
      suffices ∀ (xs : List Nat) a, a ∈ xs → a ≤ xs.sum from
        this _ _ (List.mem_map_of_mem present)
      intro xs a ha
      induction xs with
      | nil => simp at ha
      | cons x xs ih =>
        rcases List.mem_cons.mp ha with rfl | ht
        · simp
        · simp only [List.sum_cons]
          have := ih ht
          omega
    simpa only [Option.getD_some, ← recordTags_length_eq] using h.trans (by
      rw [← recordTags_length_eq]
      exact recordTags_length_le R)

private theorem recordCells_length_le (R : FrameRecord) :
    (recordCells R).length ≤ (writeRecord R).length ^ 2 := by
  rw [pow_two]
  calc
    _ = (recordTags R).length * (recordTags R).length := List.length_product _ _
    _ ≤ _ := Nat.mul_le_mul (recordTags_length_le R) (recordTags_length_le R)

/-- The static indexed sweep plan has a uniform bound even on a noncanonical
record. Each index is at most the number of ordered cells. -/
theorem recordSweepPlanWord_length_le (R : FrameRecord) :
    (recordSweepPlanWord R).length ≤
      (writeRecord R).length ^ 2 *
      (10 + (writeRecord R).length * (3 * (writeRecord R).length + 2)) *
      ((writeRecord R).length ^ 2 + 2) := by
  let cells := recordCells R
  let n := (writeRecord R).length
  let group (p : (Nat × Nat) × (Nat × Nat)) (z : Nat) :=
    (R.domains[z]?.getD []).flatMap (fun c =>
      witnessPlan (cells.idxOf (p.1, (z, c))) (cells.idxOf ((z, c), p.2))) ++ groupDelimiter
  have groupLength (p : (Nat × Nat) × (Nat × Nat)) (z : Nat) :
      (group p z).length ≤ 3*n+2 := by
    unfold group
    rw [List.length_append]
    have h := length_flatMap_le (R.domains[z]?.getD [])
      (fun c => witnessPlan (cells.idxOf (p.1, (z, c))) (cells.idxOf ((z, c), p.2))) 3
      (by intro a ha; rfl)
    have sz := Nat.mul_le_mul_right 3 (recordDomain_length_le R z)
    change (R.domains[z]?.getD []).length * 3 ≤ n * 3 at sz
    change _ + 2 ≤ 3 * n + 2
    omega
  have planCount : (recordSweepPlan R).length ≤ cells.length * (10 + n*(3*n+2)) := by
    unfold recordSweepPlan
    apply length_flatMap_le
    intro p hp
    change (oldCellPlan (cells.idxOf p) ++ (recordMiddle R).flatMap (group p) ++
      cellDelimiter).length ≤ 10 + n * (3*n+2)
    have h := length_flatMap_le (recordMiddle R) (group p) (3*n+2)
      (fun z _ => groupLength p z)
    have hh : ((recordMiddle R).flatMap (group p)).length ≤ n * (3 * n + 2) :=
      h.trans (Nat.mul_le_mul_right _ (recordMiddle_length_le R))
    simp only [List.length_append]
    change 5 + ((recordMiddle R).flatMap (group p)).length + 5 ≤ 10 + n * (3*n+2)
    omega
  have literalLength (b : Bool) : (Probe.literal b).write.length ≤ cells.length + 2 := by
    change 2 ≤ cells.length + 2
    omega
  have lookupLength (p : (Nat × Nat) × (Nat × Nat)) :
      (Probe.lookup (cells.idxOf p)).write.length ≤ cells.length + 2 := by
    have h := List.idxOf_le_length (a := p) (l := cells)
    simp only [Probe.write, unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega
  have probeLength (probe : Probe) (hp : probe ∈ recordSweepPlan R) :
      probe.write.length ≤ cells.length + 2 := by
    change probe ∈ cells.flatMap (fun p => oldCellPlan (cells.idxOf p) ++
      (recordMiddle R).flatMap (group p) ++ cellDelimiter) at hp
    obtain ⟨p, _, h⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_append] at h
    rcases h with (old | groups) | close
    · simp only [oldCellPlan, List.mem_cons, List.not_mem_nil, or_false] at old
      rcases old with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact literalLength _ | exact lookupLength _
    · obtain ⟨z, _, h⟩ := List.mem_flatMap.mp groups
      simp only [group, List.mem_append] at h
      rcases h with witnesses | separator
      · obtain ⟨c, _, w⟩ := List.mem_flatMap.mp witnesses
        simp only [witnessPlan, List.mem_cons, List.not_mem_nil, or_false] at w
        rcases w with rfl | rfl | rfl
        all_goals first | exact literalLength _ | exact lookupLength _
      · simp only [groupDelimiter, List.mem_cons, List.not_mem_nil, or_false] at separator
        rcases separator with rfl | rfl <;> exact literalLength _
    · simp only [cellDelimiter, List.mem_cons, List.not_mem_nil, or_false] at close
      rcases close with rfl | rfl | rfl | rfl | rfl <;> exact literalLength _
  have estimate := recordCells_length_le R
  exact (length_flatMap_le _ _ _ probeLength).trans
    (Nat.mul_le_mul (planCount.trans (Nat.mul_le_mul_right _ estimate))
      (Nat.add_le_add_right estimate 2))

private theorem sweepPlan_materialized (R : FrameRecord) (matrix : Word) :
    runWord (separatePair (matrix, recordSweepPlanWord R)) =
      (recordSweepPlan R).map (Probe.value matrix) := by
  simp only [runWord_pair, recordSweepPlanWord]
  rw [← List.append_nil ((recordSweepPlan R).flatMap Probe.write), materialize_probes,
    show materialize matrix [] = [] by simp [materialize], List.append_nil]

theorem recordSweep_length (R : FrameRecord) (matrix : Word) :
    (sweepWord (separatePair (matrix, recordSweepPlanWord R))).length =
      (recordCells R).length := by
  let cells := recordCells R
  let groups (p : (Nat × Nat) × (Nat × Nat)) :=
    (recordMiddle R).map fun z => (R.domains[z]?.getD []).map fun c =>
      (matrix[cells.idxOf (p.1, (z, c))]?.getD false, matrix[cells.idxOf ((z, c), p.2)]?.getD false)
  let probes (p : (Nat × Nat) × (Nat × Nat)) :=
    oldCellPlan (cells.idxOf p) ++
      ((recordMiddle R).flatMap fun z => (R.domains[z]?.getD []).flatMap (fun c =>
        witnessPlan (cells.idxOf (p.1, (z, c))) (cells.idxOf ((z, c), p.2))) ++ groupDelimiter) ++
      cellDelimiter
  have unit (p : (Nat × Nat) × (Nat × Nat)) :
      (probes p).map (Probe.value matrix) =
        PairSweepStream.cellBits (matrix[cells.idxOf p]?.getD false) (groups p) := by
    have witness (z : Nat) :
        ((R.domains[z]?.getD []).flatMap (fun c =>
          witnessPlan (cells.idxOf (p.1, (z, c))) (cells.idxOf ((z, c), p.2)))).map
          (Probe.value matrix) =
        PairSweepStream.witnessBits (((R.domains[z]?.getD []).map fun c =>
          (matrix[cells.idxOf (p.1, (z, c))]?.getD false, matrix[cells.idxOf ((z, c), p.2)]?.getD false))) := by
      simp [PairSweepStream.witnessBits, List.map_flatMap, List.flatMap_map, witnessPlan, Probe.value]
    simp [probes, groups, PairSweepStream.cellBits, PairSweepStream.groupBits, List.map_flatMap,
      List.flatMap_map, witness, groupDelimiter, oldCellPlan, cellDelimiter, Probe.value]
    rfl
  simp only [sweepWord, sweepPlan_materialized]
  change (PairSweepStream.sweepBits ((cells.flatMap probes).map (Probe.value matrix))).length =
    cells.length
  suffices h : ∀ xs : List ((Nat × Nat) × (Nat × Nat)),
      (PairSweepStream.sweepBits ((xs.flatMap probes).map (Probe.value matrix))).length =
        xs.length from h cells
  intro xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.map_append, unit, PairSweepStream.sweepBits_cell]
    simp only [List.length_cons, ih]


end RecordLayout

end MatrixLookup

section Classification

private theorem exists_mem_map {X Y : Type*} {xs : List X} {f : X → Y} {p : Y → Prop} :
    (∃ y ∈ xs.map f, p y) ↔ ∃ x ∈ xs, p (f x) := by
  constructor
  · rintro ⟨_, hy, hp⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, hp⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨f x, List.mem_map_of_mem hx, hp⟩

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Read the cell for two ordinal/value tags from a dense matrix. Missing
cells in truncated input are false. -/
def recordMatrixBit (R : FrameRecord) (matrix : Word)
    (u v : Nat × Nat) : Bool :=
  matrix[(MatrixLookup.recordCells R).idxOf (u, v)]?.getD false

private theorem index_map_injective {X Y : Type*} [BEq X] [LawfulBEq X]
    [BEq Y] [LawfulBEq Y] {f : X → Y} (inj : Function.Injective f)
    (xs : List X) (x : X) : (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = x
    · subst a
      simp
    · simp [h, inj.eq_iff, ih]

theorem recordMatrixBit_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : PairTable S.D) (p q : Value S.D) :
    recordMatrixBit (recordOf number S) (matrixWord S P)
      (encodeValueTag number p) (encodeValueTag number q) = decide ((p, q) ∈ P) := by
  let cells := (valueTags S).product (valueTags S)
  let enc : Value S.D × Value S.D → (Nat × Nat) × (Nat × Nat) :=
    Prod.map (encodeValueTag number) (encodeValueTag number)
  have inj : Function.Injective enc := (encodeValueTag_injective number S).prodMap
    (encodeValueTag_injective number S)
  have mem : (p, q) ∈ cells := List.mem_product.mpr
    ⟨mem_valueTags S p, mem_valueTags S q⟩
  unfold recordMatrixBit
  rw [MatrixLookup.recordCells_exact]
  change (matrixWord S P)[(cells.map enc).idxOf (enc (p, q))]?.getD false = _
  rw [index_map_injective inj]
  exact PairSweepStream.matrixBit_exact cells P mem

def recordHasPair (R : FrameRecord) (matrix : Word) (i j : Nat) : Bool :=
  (R.domains[i]?.getD []).any fun a =>
    (R.domains[j]?.getD []).any fun b => recordMatrixBit R matrix (i, a) (j, b)

theorem recordHasPair_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : PairTable S.D) (x y : S.Variable) :
    recordHasPair (recordOf number S) (matrixWord S P) (S.vars.idxOf x) (S.vars.idxOf y) = true ↔
      ∃ (a : S.D x) (b : S.D y), (⟨x, a⟩, ⟨y, b⟩) ∈ P := by
  have lookup (a : S.D x) (b : S.D y) :
      recordMatrixBit (recordOf number S) (matrixWord S P) (S.vars.idxOf x, (number a.val).val)
        (S.vars.idxOf y, (number b.val).val) = true ↔ (⟨x, a⟩, ⟨y, b⟩) ∈ P := by
    exact (congrArg (· = true) (recordMatrixBit_exact number S P ⟨x, a⟩ ⟨y, b⟩)).to_iff.trans
      decide_eq_true_eq.to_iff
  simp only [recordHasPair, recordDomain_exact, List.any_eq_true, exists_mem_map, lookup]
  simp only [Frame.values, Finset.mem_sort, Finset.mem_univ, true_and]

def recordBadPair (R : FrameRecord) (matrix : Word) : Bool :=
  (List.range R.domains.length).any fun i => recordActive R i &&
    (List.range R.domains.length).any fun j =>
      recordActive R j && !(recordHasPair R matrix i j)

theorem recordBadPair_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : PairTable S.D) :
    recordBadPair (recordOf number S) (matrixWord S P) =
      decide (Recipe.badPair (Recipe.activeVariables S.tables) P) := by
  apply Bool.eq_iff_iff.mpr
  simp only [recordBadPair, recordVariables_exact, List.any_eq_true, exists_mem_map,
    Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    recordActive_exact, recordHasPair_exact, decide_eq_true_eq, vars_mem, true_and, Recipe.badPair]

def recordKeeps (R : FrameRecord) (matrix : Word) (p : Nat × Nat) : Bool :=
  !(recordActive R p.1) || recordMatrixBit R matrix p p

theorem recordKeeps_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : PairTable S.D) (p : Value S.D) :
    recordKeeps (recordOf number S) (matrixWord S P) (encodeValueTag number p) =
      decide (p ∈ Recipe.allowed (Recipe.activeVariables S.tables) P) := by
  apply Bool.eq_iff_iff.mpr
  have variableIndex : (encodeValueTag number p).1 = S.vars.idxOf p.1 := rfl
  simp only [recordKeeps, recordMatrixBit_exact, variableIndex, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, recordActive_exact, decide_eq_true_eq,
    Recipe.allowed, Finset.mem_filter, Finset.mem_univ, true_and]

def recordMasks (R : FrameRecord) (matrix : Word) : List (List Nat) :=
  (List.range R.domains.length).map fun i =>
    (R.domains[i]?.getD []).filter fun a => recordKeeps R matrix (i, a)

theorem recordMasks_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : PairTable S.D) :
    recordMasks (recordOf number S) (matrixWord S P) =
      S.vars.map (fun x => ((S.values x).filter fun a => decide
        ((⟨x, a⟩ : Value S.D) ∈ Recipe.allowed (Recipe.activeVariables S.tables) P)).map
        fun a => (number a.val).val) := by
  simp only [recordMasks, recordVariables_exact, List.map_map, Function.comp_def, recordDomain_exact,
    List.filter_map]
  apply List.map_congr_left
  intro x _
  congr 1
  congr 1
  funext a
  exact recordKeeps_exact number S P ⟨x, a⟩

def recordClassify (R : FrameRecord) (matrix : Word) : Word :=
  if recordBadPair R matrix then [false, false]
  else if (recordTags R).all (recordKeeps R matrix) then [false, true]
  else true :: writeList (writeList unary) (recordMasks R matrix)

theorem recordClassify_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : PairTable S.D) :
    recordClassify (recordOf number S) (matrixWord S P) = replyWord number S (classify S P) := by
  have keepAll :
      (recordTags (recordOf number S)).all (recordKeeps (recordOf number S) (matrixWord S P)) = true ↔
        Recipe.allowed (Recipe.activeVariables S.tables) P = Finset.univ := by
    simp [recordTags_exact, List.all_eq_true, recordKeeps_exact,
      mem_valueTags, Finset.eq_univ_iff_forall]
  simp only [recordClassify, recordBadPair_exact, classify, decide_eq_true_eq, keepAll, recordMasks_exact]
  split
  · rfl
  · split <;> rfl

private theorem getDomains (R : FrameRecord) :
    (List.range R.domains.length).map (fun i => R.domains[i]?.getD []) = R.domains := by
  apply List.ext_get (by simp)
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range,
    List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Classification can only remove values from the recorded input domains.
The raw length bound also holds for noncanonical records and short matrices. -/
theorem recordClassify_length_le (R : FrameRecord) (matrix : Word) :
    (recordClassify R matrix).length ≤ (writeRecord R).length + 1 := by
  have head :
      (writeList (writeList unary) (recordMasks R matrix)).length ≤
        (writeList (writeList unary) R.domains).length := by
    rw [← getDomains R]
    have count : (recordMasks R matrix).length = R.domains.length := by
      simp [recordMasks]
    have payload :
        ((recordMasks R matrix).flatMap (writeList unary)).length ≤
          ((List.range R.domains.length).map (fun i => R.domains[i]?.getD []) |>.flatMap
            (writeList unary)).length := by
      simp only [recordMasks, List.flatMap_map]
      apply flatMap_length_le
      intro i _
      exact writeList_length_mono unary (List.filter_sublist)
    simp only [writeList, List.length_append, List.length_map, List.length_range, count]
    exact Nat.add_le_add_left payload _
  have headLe : (writeList (writeList unary) R.domains).length ≤ (writeRecord R).length := by
    simp only [writeRecord, List.length_append]
    omega
  have positive : 1 ≤ (writeList (writeList unary) R.domains).length := by
    simp only [writeList, unary, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  unfold recordClassify
  split
  · simp only [List.length_cons, List.length_nil]
    omega
  · split
    · simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.length_cons]
      omega

end Classification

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

namespace UnaryField

open TimeModelSpec (Word unary readUnary optionalPair separatePair)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

/-- Keep the unary token and the unconsumed suffix as two separately
encoded words. A missing unary delimiter fails. -/
def output : Option (Nat × Word) → Word
  | none => []
  | some (count, tail) => true :: separatePair (unary count, tail)

private inductive Stack | input | buffer | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .output}, fun x => by cases x <;> simp⟩

private inductive Phase | count | copy | restore | discard
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.count, .copy, .restore, .discard}, fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false

private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)

private def program : Phase → Stmt
  | .count =>
    popBit .input
      (branch bit
        (push .buffer (fun _ => true) (push .buffer (fun _ => true) (jump .count)))
        (push .buffer (fun _ => true) (push .buffer (fun _ => false)
          (push .buffer (fun _ => false) (jump .copy)))))
      (jump .discard)
  | .copy =>
    popBit .input (push .buffer bit (jump .copy)) (jump .restore)
  | .restore =>
    popBit .buffer (push .output bit (jump .restore)) (push .output (fun _ => true) finish)
  | .discard =>
    popBit .buffer (jump .discard) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .count
  σ := Option Bool
  initialState := none
  m := program

private def words (input buffer result : Word) : Stack → Word
  | .input => input
  | .buffer => buffer
  | .output => result

@[simp] private theorem update_input (i b o xs : Word) :
    Function.update (words i b o) .input xs = words xs b o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_buffer (i b o xs : Word) :
    Function.update (words i b o) .buffer xs = words i xs o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i b o xs : Word) :
    Function.update (words i b o) .output xs = words i b xs := by
  funext k
  cases k <;> rfl

private def cfg (phase : Option Phase) (input buffer result : Word) : machine.Cfg :=
  ⟨phase, none, words input buffer result⟩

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

local macro "unary_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, popBit,
    bit, finish, words] <;> rfl)

private theorem discard (buffer : Word) :
    Within (atPhase .discard [] buffer []) (stopped []) (buffer.length + 1) := by
  induction buffer with
  | nil => exact one (by unary_step)
  | cons b buffer ih => exact next (by unary_step) ih (by simp; omega)

private theorem restore (buffer result : Word) :
    Within (atPhase .restore [] buffer result) (stopped (true :: (buffer.reverse ++ result)))
      (buffer.length + 1) := by
  induction buffer generalizing result with
  | nil => exact one (by unary_step)
  | cons b buffer ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact next (by unary_step) (ih (b :: result)) (by simp; omega)

private theorem copy (input buffer : Word) :
    Within (atPhase .copy input buffer []) (stopped (true :: (buffer.reverse ++ input)))
      (2 * input.length + buffer.length + 2) := by
  induction input generalizing buffer with
  | nil =>
    simpa using next (by unary_step :
      machine.step (atPhase .copy [] buffer []) = some (atPhase .restore [] buffer []))
        (restore buffer []) (by omega)
  | cons b input ih =>
    rw [show buffer.reverse ++ b :: input = (b :: buffer).reverse ++ input by
        simp [List.reverse_cons, List.append_assoc]]
    exact next (by unary_step) (ih (b :: buffer)) (by simp; omega)

private def resultWith (buffer : Word) : Option (Nat × Word) → Word
  | none => []
  | some (n, rest) => true :: (buffer.reverse ++ separatePair (unary n, rest))

private theorem separate_succ (n : Nat) (rest : Word) :
    separatePair (unary (n + 1), rest) = true :: true :: separatePair (unary n, rest) := by
  simp [unary, List.replicate_succ, separatePair]

private theorem count (input buffer : Word) :
    Within (atPhase .count input buffer []) (stopped (resultWith buffer (readUnary input)))
      (3 * input.length + buffer.length + 3) := by
  induction input generalizing buffer with
  | nil => exact next (by unary_step) (discard buffer) (by simp; omega)
  | cons b rest ih =>
    cases b with
    | false =>
      have result : resultWith buffer (readUnary (false :: rest)) =
          true :: ((false :: false :: true :: buffer).reverse ++ rest) := by
        simp [resultWith, readUnary, unary, separatePair, List.reverse_cons, List.append_assoc]
      rw [result]
      exact next (by unary_step) (copy rest (false :: false :: true :: buffer)) (by simp; omega)
    | true =>
      have result : resultWith buffer (readUnary (true :: rest)) =
          resultWith (true :: true :: buffer) (readUnary rest) := by
        cases val : readUnary rest with
        | none => simp [resultWith, readUnary, val]
        | some fields =>
          obtain ⟨n, tail⟩ := fields
          simp [resultWith, readUnary, val, separate_succ, List.reverse_cons, List.append_assoc]
      rw [result]
      exact next (by unary_step) (ih (true :: true :: buffer)) (by simp; omega)

private theorem init_eq (input : Word) :
    initList machine input = atPhase .count input [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (result : Word) :
    haltList machine result = stopped result := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (output (readUnary input)))
      (3 * input.length + 3) := by
  rw [init_eq, halt_eq]
  have out : resultWith [] (readUnary input) = output (readUnary input) := by
    cases parse : readUnary input with
    | none => rfl
    | some fields => obtain ⟨n, tail⟩ := fields; rfl
  rw [← out]
  exact widen (count input []) (by simp)

/-- The machine consumes the original unary prefix and returns its count
together with the suffix. The time bound includes copying both fields. -/
noncomputable def routine : WordRoutine id output readUnary where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 3
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by simpa using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end UnaryField

namespace DomainSection

open TimeModelSpec (Word unary optionalPair separatePair)
open FrameEncodingSpec (writeList writeTable writeRecord FrameRecord)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

private inductive ParseState
  | domains (count : Nat)
  | values (domains count : Nat)
  | value (domains values : Nat)
  | done

private def nextDomain : Nat → ParseState
  | 0 => .done
  | n + 1 => .values n 0

private def nextValue (domains : Nat) : Nat → ParseState
  | 0 => nextDomain domains
  | n + 1 => .value domains n

private def advance : ParseState → Bool → ParseState
  | .domains n, true => .domains (n + 1)
  | .domains n, false => nextDomain n
  | .values n k, true => .values n (k + 1)
  | .values n k, false => nextValue n k
  | .value n k, true => .value n k
  | .value n k, false => nextValue n k
  | .done, _ => .done

private def readFrom (state : ParseState) (input : Word) : Option (Word × Word) :=
  match state with
  | .done => some ([], input)
  | .domains _ | .values _ _ | .value _ _ =>
    match input with
    | [] => none
    | b :: tail => (readFrom (advance state b) tail).map (fun (pre, rest) => (b :: pre, rest))
termination_by input.length

/-- Split the domain section, including its original unary count, from the
table section. The parser checks the nested unary syntax of the domain
section and leaves all following input bits for the table parser. -/
def readDomains (input : Word) : Option (Word × Word) := readFrom (.domains 0) input

private theorem readDomainCount (n k : Nat) (rest : Word) :
    readFrom (.domains n) (unary k ++ rest) =
      (readFrom (nextDomain (n + k)) rest).map (fun (pre, tail) => (unary k ++ pre, tail)) := by
  induction k generalizing n with
  | zero => simp [unary, readFrom, advance]
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append]
    change readFrom (.domains n) (true :: (unary k ++ rest)) = _
    rw [readFrom, show advance (.domains n) true = .domains (n + 1) from rfl, ih]
    simp [Nat.add_right_comm, Nat.add_assoc, Option.map_map, Function.comp_def, unary]

private theorem readValueCount (d n k : Nat) (rest : Word) :
    readFrom (.values d n) (unary k ++ rest) =
      (readFrom (nextValue d (n + k)) rest).map (fun (pre, tail) => (unary k ++ pre, tail)) := by
  induction k generalizing n with
  | zero => simp [unary, readFrom, advance]
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append]
    change readFrom (.values d n) (true :: (unary k ++ rest)) = _
    rw [readFrom, show advance (.values d n) true = .values d (n + 1) from rfl, ih]
    simp [Nat.add_right_comm, Nat.add_assoc, Option.map_map, Function.comp_def, unary]

private theorem readValue (d n k : Nat) (rest : Word) :
    readFrom (.value d n) (unary k ++ rest) =
      (readFrom (nextValue d n) rest).map (fun (pre, tail) => (unary k ++ pre, tail)) := by
  induction k with
  | zero => simp [unary, readFrom, advance]
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append]
    change readFrom (.value d n) (true :: (unary k ++ rest)) = _
    rw [readFrom, show advance (.value d n) true = .value d n from rfl, ih]
    simp [Option.map_map, Function.comp_def, unary]

private theorem readValues (d : Nat) (domain : List Nat) (rest : Word) :
    readFrom (nextValue d domain.length) (domain.flatMap unary ++ rest) =
      (readFrom (nextDomain d) rest).map (fun (pre, tail) => (domain.flatMap unary ++ pre, tail)) := by
  induction domain with
  | nil => simp [nextValue]
  | cons k values ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, nextValue]
    rw [readValue, ih]
    simp [Option.map_map, Function.comp_def]

private theorem readDomainList (domains : List (List Nat)) (rest : Word) :
    readFrom (nextDomain domains.length) (domains.flatMap (writeList unary) ++ rest) =
      some (domains.flatMap (writeList unary), rest) := by
  induction domains with
  | nil => simp [nextDomain, readFrom]
  | cons values domains ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, nextDomain, writeList]
    rw [readValueCount]
    simp only [Nat.zero_add]
    rw [readValues, ih]
    rfl

theorem readDomains_write (domains : List (List Nat)) (rest : Word) :
    readDomains (writeList (writeList unary) domains ++ rest) =
      some (writeList (writeList unary) domains, rest) := by
  rw [readDomains, writeList, List.append_assoc, readDomainCount]
  simp only [Nat.zero_add]
  rw [readDomainList]
  rfl

theorem readDomains_record (R : FrameRecord) :
    readDomains (writeRecord R) =
      some (writeList (writeList unary) R.domains, writeList writeTable R.tables) := by
  exact readDomains_write R.domains (writeList writeTable R.tables)

/-- Split a single counted unary list from its suffix. For a table this
extracts the scope and leaves the nested row section. -/
def readUnaryList (input : Word) : Option (Word × Word) := readFrom (.values 0 0) input

theorem readUnaryList_write (items : List Nat) (rest : Word) :
    readUnaryList (writeList unary items ++ rest) = some (writeList unary items, rest) := by
  rw [readUnaryList, writeList, List.append_assoc, readValueCount, Nat.zero_add, readValues]
  simp [nextDomain, readFrom]

theorem readUnaryList_table (T : FrameEncodingSpec.TableRecord) (rest : Word) :
    readUnaryList (writeTable T ++ rest) =
      some (writeList unary T.scope, writeList (writeList unary) T.rows ++ rest) := by
  simpa only [writeTable, List.append_assoc] using
    readUnaryList_write T.scope (writeList (writeList unary) T.rows ++ rest)

private inductive Stack | input | buffer | domains | values | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .domains, .values, .output}, fun x => by cases x <;> simp⟩

private inductive Phase
  | domains | values | value | done | copy | restore | discardDomains | discardValues | discardBuffer
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.domains, .values, .value, .done, .copy, .restore, .discardDomains, .discardValues, .discardBuffer},
    fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false

private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)

private def keepBit (b : Bool) (next : Stmt) : Stmt :=
  push .buffer (fun _ => true) (push .buffer (fun _ => b) next)

private def gotoDomain : Stmt := popBit .domains (jump .values) (jump .done)
private def gotoValue : Stmt := popBit .values (jump .value) gotoDomain

private def parse (t f : Stmt) : Stmt :=
  popBit .input (branch bit (keepBit true t) (keepBit false f)) (jump .discardDomains)

private def program : Phase → Stmt
  | .domains => parse (push .domains (fun _ => true) (jump .domains)) gotoDomain
  | .values => parse (push .values (fun _ => true) (jump .values)) gotoValue
  | .value => parse (jump .value) gotoValue
  | .done => push .buffer (fun _ => false) (jump .copy)
  | .copy => popBit .input (push .buffer bit (jump .copy)) (jump .restore)
  | .restore => popBit .buffer (push .output bit (jump .restore)) (push .output (fun _ => true) finish)
  | .discardDomains => popBit .domains (jump .discardDomains) (jump .discardValues)
  | .discardValues => popBit .values (jump .discardValues) (jump .discardBuffer)
  | .discardBuffer => popBit .buffer (jump .discardBuffer) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .domains
  σ := Option Bool
  initialState := none
  m := program

private def words (i b d v o : Word) : Stack → Word
  | .input => i
  | .buffer => b
  | .domains => d
  | .values => v
  | .output => o

@[simp] private theorem update_input (i b d v o xs : Word) :
    Function.update (words i b d v o) .input xs = words xs b d v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_buffer (i b d v o xs : Word) :
    Function.update (words i b d v o) .buffer xs = words i xs d v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_domains (i b d v o xs : Word) :
    Function.update (words i b d v o) .domains xs = words i b xs v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_values (i b d v o xs : Word) :
    Function.update (words i b d v o) .values xs = words i b d xs o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i b d v o xs : Word) :
    Function.update (words i b d v o) .output xs = words i b d v xs := by
  funext k
  cases k <;> rfl

private def cfg (p : Option Phase) (input buffer domains values result : Word) : machine.Cfg :=
  ⟨p, none, words input buffer domains values result⟩

private abbrev atPhase (p : Phase) := cfg (some p)
private abbrev stopped := cfg none [] [] [] []

private def cfgParse (state : ParseState) (input buffer : Word) : machine.Cfg :=
  match state with
  | .domains d => atPhase .domains input buffer (List.replicate d true) [] []
  | .values d v => atPhase .values input buffer (List.replicate d true) (List.replicate v true) []
  | .value d v => atPhase .value input buffer (List.replicate d true) (List.replicate v true) []
  | .done => atPhase .done input buffer [] [] []

private def pending : ParseState → Nat
  | .domains d => d
  | .values d v | .value d v => d + v
  | .done => 0

private theorem nextDomain_pending (d : Nat) : pending (nextDomain d) ≤ d := by
  cases d <;> simp [nextDomain, pending]

private theorem nextValue_pending (d v : Nat) : pending (nextValue d v) ≤ d + v := by
  cases v with
  | zero => simpa [nextValue] using nextDomain_pending d
  | succ v => simp [nextValue, pending]

private theorem advance_pending (s : ParseState) (b : Bool) : pending (advance s b) ≤ pending s + 1 := by
  cases s <;> cases b <;> simp only [advance, pending, Nat.add_assoc] <;>
    first | omega | exact (nextDomain_pending _).trans (Nat.le_succ _) |
      exact (nextValue_pending _ _).trans (Nat.le_succ _)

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

local macro "domain_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, cfgParse, program, jump, popBit, parse,
    gotoDomain, gotoValue, keepBit, bit, finish, words, advance, nextDomain, nextValue,
    List.replicate_succ] <;> rfl)

private theorem discardBuffer (buffer : Word) :
    Within (atPhase .discardBuffer [] buffer [] [] []) (stopped []) (buffer.length + 1) := by
  induction buffer with
  | nil => exact one (by domain_step)
  | cons b buffer ih => exact next (by domain_step) ih (by simp; omega)

private theorem discardValues (v buffer : Word) :
    Within (atPhase .discardValues [] buffer [] v []) (stopped [])
      (v.length + buffer.length + 2) := by
  induction v with
  | nil => exact next (by domain_step) (discardBuffer buffer) (by simp; omega)
  | cons b v ih => exact next (by domain_step) ih (by simp; omega)

private theorem discardDomains (d v buffer : Word) :
    Within (atPhase .discardDomains [] buffer d v []) (stopped [])
      (d.length + v.length + buffer.length + 3) := by
  induction d with
  | nil => exact next (by domain_step) (discardValues v buffer) (by simp; omega)
  | cons b d ih => exact next (by domain_step) ih (by simp; omega)

private theorem restore (buffer result : Word) :
    Within (atPhase .restore [] buffer [] [] result) (stopped (true :: (buffer.reverse ++ result)))
      (buffer.length + 1) := by
  induction buffer generalizing result with
  | nil => exact one (by domain_step)
  | cons b buffer ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact next (by domain_step) (ih (b :: result)) (by simp; omega)

private theorem copy (input buffer : Word) :
    Within (atPhase .copy input buffer [] [] []) (stopped (true :: (buffer.reverse ++ input)))
      (2 * input.length + buffer.length + 2) := by
  induction input generalizing buffer with
  | nil =>
    simpa using next (by domain_step :
      machine.step (atPhase .copy [] buffer [] [] []) = some (atPhase .restore [] buffer [] [] []))
        (restore buffer []) (by omega)
  | cons b input ih =>
    rw [show buffer.reverse ++ b :: input = (b :: buffer).reverse ++ input by
        simp [List.reverse_cons, List.append_assoc]]
    exact next (by domain_step) (ih (b :: buffer)) (by simp; omega)

private def resultWith (buffer : Word) : Option (Word × Word) → Word
  | none => []
  | some (pre, rest) => true :: (buffer.reverse ++ separatePair (pre, rest))

private theorem resultWith_cons (buffer : Word) (b : Bool) (x : Option (Word × Word)) :
    resultWith buffer (x.map (fun (l, r) => (b :: l, r))) = resultWith (b :: true :: buffer) x := by
  cases x with
  | none => rfl
  | some pair =>
    obtain ⟨l, r⟩ := pair
    simp [resultWith, separatePair, List.reverse_cons, List.append_assoc]

private theorem parseBit (state : ParseState) (b : Bool) (tail buffer : Word)
    (notDone : state ≠ .done) :
    machine.step (cfgParse state (b :: tail) buffer) =
      some (cfgParse (advance state b) tail (b :: true :: buffer)) := by
  cases state with
  | done => exact (notDone rfl).elim
  | domains d => cases b <;> cases d <;> domain_step
  | values d v => cases b <;> cases d <;> cases v <;> domain_step
  | value d v => cases b <;> cases d <;> cases v <;> domain_step

private theorem parseEmpty (state : ParseState) (buffer : Word)
    (notDone : state ≠ .done) :
    Within (cfgParse state [] buffer) (stopped []) (pending state + buffer.length + 4) := by
  cases state with
  | done => exact (notDone rfl).elim
  | domains d =>
    exact next (by domain_step) (discardDomains (List.replicate d true) [] buffer)
      (by simp [pending]; omega)
  | values d v =>
    exact next (by domain_step) (discardDomains (List.replicate d true) (List.replicate v true) buffer)
      (by simp [pending]; omega)
  | value d v =>
    exact next (by domain_step) (discardDomains (List.replicate d true) (List.replicate v true) buffer)
      (by simp [pending]; omega)

private theorem scan (input buffer : Word) (state : ParseState) :
    Within (cfgParse state input buffer) (stopped (resultWith buffer (readFrom state input)))
      (4 * input.length + pending state + buffer.length + 4) := by
  have ordered :
      (state = .done → Within (cfgParse state input buffer)
        (stopped (resultWith buffer (readFrom state input)))
        (4 * input.length + pending state + buffer.length + 4)) := by
    rintro rfl
    simp only [readFrom, resultWith, TimeModelSpec.separatePair, List.flatMap_nil, List.nil_append, pending,
      Nat.add_zero]
    rw [show buffer.reverse ++ false :: input = (false :: buffer).reverse ++ input by
      simp [List.reverse_cons, List.append_assoc]]
    exact next (by domain_step) (copy input (false :: buffer)) (by simp; omega)
  by_cases done : state = .done
  · exact ordered done
  · cases input with
    | nil =>
      rw [show readFrom state [] = none by cases state <;> simp_all [readFrom]]
      simpa [resultWith] using parseEmpty state buffer done
    | cons b tail =>
      have read : readFrom state (b :: tail) =
          (readFrom (advance state b) tail).map (fun (pre, rest) => (b :: pre, rest)) := by
        cases state <;> simp_all [readFrom]
      rw [read, resultWith_cons]
      have hp := advance_pending state b
      exact next (parseBit state b tail buffer done) (scan tail (b :: true :: buffer) (advance state b))
        (by simp only [List.length_cons]; omega)
termination_by input.length

private theorem init_eq (input : Word) :
    initList machine input = cfgParse (.domains 0) input [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (result : Word) :
    haltList machine result = stopped result := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (optionalPair (readDomains input)))
      (4 * input.length + 4) := by
  rw [init_eq, halt_eq]
  have out : resultWith [] (readDomains input) = optionalPair (readDomains input) := by
    cases found : readDomains input with
    | none => rfl
    | some pair => obtain ⟨l, r⟩ := pair; rfl
  rw [← out]
  simpa [pending, readDomains] using scan input [] (.domains 0)

/-- Read the original domain section and preserve the exact table suffix.
All malformed or prematurely ended domain prefixfixes have certified linear
work as well. -/
noncomputable def routine : WordRoutine id optionalPair readDomains where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X + 4
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by simpa using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

private abbrev unaryListMachine : FinTM2 := { machine with main := .values }

private theorem runsUnaryList (input : Word) :
    ∃ ticks ≤ 4 * input.length + 4, ExactRun unaryListMachine.step (initList unaryListMachine input)
      (haltList unaryListMachine (optionalPair (readUnaryList input))) ticks := by
  have start : initList unaryListMachine input = cfgParse (.values 0 0) input [] := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have out : resultWith [] (readUnaryList input) = optionalPair (readUnaryList input) := by
    cases found : readUnaryList input with
    | none => rfl
    | some pair => obtain ⟨l, r⟩ := pair; rfl
  rw [start, ← out]
  change Within (cfgParse (.values 0 0) input [])
    (haltList machine (resultWith [] (readUnaryList input))) _
  rw [halt_eq]
  simpa [pending, readUnaryList] using scan input [] (.values 0 0)

/-- The same native parser with entry at the list-count phase handles a
standalone current domain, table scope, or row. -/
noncomputable def unaryListRoutine : WordRoutine id optionalPair readUnaryList where
  code := {
    tm := unaryListMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X + 4
    outputsFun := fun input => {
      steps := Classical.choose (runsUnaryList input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runsUnaryList input)).2
      steps_le_m := by simpa using (Classical.choose_spec (runsUnaryList input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end DomainSection

namespace FrameActivityInput

open TimeModelSpec (Word unary)
open FrameEncodingSpec (FrameRecord TableRecord writeList writeTable writeRecord)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

private inductive ParseState
  | domainCount (n : Nat)
  | domainSize (n c : Nat)
  | domainValue (n c : Nat)
  | tables (n : Nat)
  | scopeCount (n c : Nat)
  | scopeIndex (n c : Nat)
  | rows (n r : Nat)
  | columnCount (n r c : Nat)
  | rowValue (n r c : Nat)
  | done

private def nextDomain : Nat → ParseState
  | 0 => .tables 0
  | n + 1 => .domainSize n 0

private def nextDomainValue (n : Nat) : Nat → ParseState
  | 0 => nextDomain n
  | c + 1 => .domainValue n c

private def nextTable : Nat → ParseState
  | 0 => .done
  | n + 1 => .scopeCount n 0

private def nextScope (n : Nat) : Nat → ParseState
  | 0 => .rows n 0
  | c + 1 => .scopeIndex n c

private def nextRow (n : Nat) : Nat → ParseState
  | 0 => nextTable n
  | r + 1 => .columnCount n r 0

private def nextColumn (n r : Nat) : Nat → ParseState
  | 0 => nextRow n r
  | c + 1 => .rowValue n r c

private def keeps : ParseState → Bool
  | .domainCount _ | .scopeIndex _ _ => true
  | _ => false

private def advance : ParseState → Bool → ParseState
  | .domainCount n, true => .domainCount (n + 1)
  | .domainCount n, false => nextDomain n
  | .domainSize n c, true => .domainSize n (c + 1)
  | .domainSize n c, false => nextDomainValue n c
  | .domainValue n c, true => .domainValue n c
  | .domainValue n c, false => nextDomainValue n c
  | .tables n, true => .tables (n + 1)
  | .tables n, false => nextTable n
  | .scopeCount n c, true => .scopeCount n (c + 1)
  | .scopeCount n c, false => nextScope n c
  | .scopeIndex n c, true => .scopeIndex n c
  | .scopeIndex n c, false => nextScope n c
  | .rows n r, true => .rows n (r + 1)
  | .rows n r, false => nextRow n r
  | .columnCount n r c, true => .columnCount n r (c + 1)
  | .columnCount n r c, false => nextColumn n r c
  | .rowValue n r c, true => .rowValue n r c
  | .rowValue n r c, false => nextColumn n r c
  | .done, _ => .done

private def readFrom (state : ParseState) (input : Word) : Option (Word × Word) :=
  match state with
  | .done => some ([], input)
  | .domainCount _ | .domainSize _ _ | .domainValue _ _
  | .tables _ | .scopeCount _ _ | .scopeIndex _ _ | .rows _ _ | .columnCount _ _ _ | .rowValue _ _ _ =>
    match input with
    | [] => none
    | b :: tail => (readFrom (advance state b) tail).map
        (if keeps state then fun (pre, rest) => (b :: pre, rest) else id)
termination_by input.length

/-- Read the raw frame's variable count and every original scope index.
All nested unary counts are read. The domain and row entries are traversed
without copying them to the result. -/
def collect (input : Word) : Word := ((readFrom (.domainCount 0) input).map Prod.fst).getD []

private theorem readFrom_cons (state : ParseState) (live : state ≠ .done) (b : Bool) (tail : Word) :
    readFrom state (b :: tail) = (readFrom (advance state b) tail).map
      (if keeps state then fun (pre, rest) => (b :: pre, rest) else id) := by
  cases state <;> first | exact (live rfl).elim | rw [readFrom]

private theorem parseUnary (state : Nat → ParseState) (after : Nat → ParseState) (keep : Bool)
    (live : ∀ n, state n ≠ .done)
    (retain : ∀ n, keeps (state n) = keep)
    (more : ∀ n, advance (state n) true = state (n + 1))
    (finish : ∀ n, advance (state n) false = after n)
    (offset n : Nat) (tail : Word) :
    readFrom (state offset) (unary n ++ tail) =
      (readFrom (after (offset + n)) tail).map
        (fun (pre, rest) => ((if keep then unary n else []) ++ pre, rest)) := by
  induction n generalizing offset with
  | zero =>
    rw [show unary 0 ++ tail = false :: tail from rfl,
      readFrom_cons _ (live offset), retain, finish, Nat.add_zero]
    cases keep <;> simp [unary]
  | succ n ih =>
    rw [show unary (n + 1) ++ tail = true :: (unary n ++ tail) by
      simp [unary, List.replicate_succ]]
    rw [readFrom_cons _ (live offset), retain, more, ih]
    cases keep <;> simp [Nat.add_right_comm, Nat.add_assoc, Option.map_map,
      Function.comp_def, unary, List.replicate_succ]

private theorem scanScopeIndices (n : Nat) (items : List Nat) (tail : Word) :
    readFrom (nextScope n items.length) (items.flatMap unary ++ tail) =
      (readFrom (.rows n 0) tail).map (fun (pre, rest) => (items.flatMap unary ++ pre, rest)) := by
  induction items with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, nextScope, List.nil_append]
    cases readFrom (.rows n 0) tail with
    | none => rfl
    | some pair => obtain ⟨pre, rest⟩ := pair; rfl
  | cons i items ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, nextScope]
    rw [parseUnary (fun _ => .scopeIndex n items.length) (fun _ => nextScope n items.length)
      true (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 0 i, ih]
    simp [Function.comp_def, Option.map_map]

private theorem scanRowValues (n r : Nat) (items : List Nat) (tail : Word) :
    readFrom (nextColumn n r items.length) (items.flatMap unary ++ tail) =
      readFrom (nextRow n r) tail := by
  induction items with
  | nil => simp [nextColumn]
  | cons i items ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, nextColumn]
    rw [parseUnary (fun _ => .rowValue n r items.length) (fun _ => nextColumn n r items.length)
      false (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 0 i, ih]
    cases readFrom (nextRow n r) tail with
    | none => rfl
    | some pair => obtain ⟨pre, rest⟩ := pair; rfl

private theorem scanRowList (n : Nat) (rows : List (List Nat)) (tail : Word) :
    readFrom (nextRow n rows.length) (rows.flatMap (writeList unary) ++ tail) =
      readFrom (nextTable n) tail := by
  induction rows with
  | nil => simp [nextRow]
  | cons row rows ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, nextRow, writeList]
    rw [parseUnary (.columnCount n rows.length) (nextColumn n rows.length)
      false (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      0 row.length, Nat.zero_add, scanRowValues, ih]
    cases readFrom (nextTable n) tail with
    | none => rfl
    | some pair => obtain ⟨pre, rest⟩ := pair; rfl

private theorem scanTable (n : Nat) (T : TableRecord) (tail : Word) :
    readFrom (.scopeCount n 0) (writeTable T ++ tail) =
      (readFrom (nextTable n) tail).map (fun (pre, rest) => (T.scope.flatMap unary ++ pre, rest)) := by
  simp only [writeTable, writeList, List.append_assoc]
  rw [parseUnary (.scopeCount n) (nextScope n)
    false (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    0 T.scope.length, Nat.zero_add, scanScopeIndices,
    parseUnary (.rows n) (nextRow n)
    false (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    0 T.rows.length, Nat.zero_add, scanRowList]
  cases readFrom (nextTable n) tail with
  | none => rfl
  | some pair => obtain ⟨pre, rest⟩ := pair; rfl

private theorem scanTables (tables : List TableRecord) (tail : Word) :
    readFrom (nextTable tables.length) (tables.flatMap writeTable ++ tail) =
      some (tables.flatMap (fun T => T.scope.flatMap unary), tail) := by
  induction tables with
  | nil => simp [nextTable, readFrom]
  | cons T tables ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, nextTable]
    rw [scanTable, ih]
    rfl

private theorem scanTableSection (tables : List TableRecord) (tail : Word) :
    readFrom (.tables 0) (writeList writeTable tables ++ tail) =
      some (tables.flatMap (fun T => T.scope.flatMap unary), tail) := by
  rw [writeList, List.append_assoc]
  rw [parseUnary .tables nextTable
    false (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    0 tables.length, Nat.zero_add, scanTables]
  rfl

private theorem scanDomainValues (n : Nat) (items : List Nat) (tail : Word) :
    readFrom (nextDomainValue n items.length) (items.flatMap unary ++ tail) =
      readFrom (nextDomain n) tail := by
  induction items with
  | nil => simp [nextDomainValue]
  | cons i items ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, nextDomainValue]
    rw [parseUnary (fun _ => .domainValue n items.length) (fun _ => nextDomainValue n items.length)
      false (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 0 i, ih]
    cases readFrom (nextDomain n) tail with
    | none => rfl
    | some pair => obtain ⟨pre, rest⟩ := pair; rfl

private theorem scanDomainList (domains : List (List Nat)) (tail : Word) :
    readFrom (nextDomain domains.length) (domains.flatMap (writeList unary) ++ tail) =
      readFrom (.tables 0) tail := by
  induction domains with
  | nil => simp [nextDomain]
  | cons d domains ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, nextDomain, writeList]
    rw [parseUnary (.domainSize domains.length) (nextDomainValue domains.length)
      false (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      0 d.length, Nat.zero_add, scanDomainValues, ih]
    cases readFrom (.tables 0) tail with
    | none => rfl
    | some pair => obtain ⟨pre, rest⟩ := pair; rfl

theorem collect_write (R : FrameRecord) :
    collect (writeRecord R) =
      unary R.domains.length ++ R.tables.flatMap (fun T => T.scope.flatMap unary) := by
  unfold collect writeRecord
  rw [show writeList (writeList unary) R.domains ++ writeList writeTable R.tables =
    unary R.domains.length ++ (R.domains.flatMap (writeList unary) ++ writeList writeTable R.tables) by
      simp [writeList, List.append_assoc]]
  rw [parseUnary .domainCount nextDomain
    true (fun _ h => ParseState.noConfusion h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    0 R.domains.length, Nat.zero_add, scanDomainList]
  rw [← List.append_nil (writeList writeTable R.tables), scanTableSection]
  rfl

private inductive Stack | input | buffer | tables | rows | values | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .buffer, .tables, .rows, .values, .output}, fun k => by cases k <;> simp⟩

private inductive Phase
  | domainCount | domainSize | domainValue
  | tables | scopeCount | scopeIndex | rows | columnCount | rowValue | done | copy | restore
  | discardTables | discardRows | discardValues | discardBuffer
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.domainCount, .domainSize, .domainValue, .tables, .scopeCount, .scopeIndex, .rows, .columnCount, .rowValue, .done, .copy, .restore,
    .discardTables, .discardRows, .discardValues, .discardBuffer}, fun p => by cases p <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false

private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)

private def keepBit (keep b : Bool) (next : Stmt) : Stmt :=
  if keep then push .buffer (fun _ => b) next else next

private def gotoDomain : Stmt := popBit .tables (jump .domainSize) (jump .tables)
private def gotoDomainValue : Stmt := popBit .values (jump .domainValue) gotoDomain

private def gotoTable : Stmt := popBit .tables (jump .scopeCount) (jump .done)
private def gotoScope : Stmt := popBit .values (jump .scopeIndex) (jump .rows)
private def gotoRow : Stmt := popBit .rows (jump .columnCount) gotoTable
private def gotoColumn : Stmt := popBit .values (jump .rowValue) gotoRow

private def parse (keep : Bool) (t f : Stmt) : Stmt :=
  popBit .input (branch bit (keepBit keep true t) (keepBit keep false f)) (jump .discardTables)

private def program : Phase → Stmt
  | .domainCount => parse true (push .tables (fun _ => true) (jump .domainCount)) gotoDomain
  | .domainSize => parse false (push .values (fun _ => true) (jump .domainSize)) gotoDomainValue
  | .domainValue => parse false (jump .domainValue) gotoDomainValue
  | .tables => parse false (push .tables (fun _ => true) (jump .tables)) gotoTable
  | .scopeCount => parse false (push .values (fun _ => true) (jump .scopeCount)) gotoScope
  | .scopeIndex => parse true (jump .scopeIndex) gotoScope
  | .rows => parse false (push .rows (fun _ => true) (jump .rows)) gotoRow
  | .columnCount => parse false (push .values (fun _ => true) (jump .columnCount)) gotoColumn
  | .rowValue => parse false (jump .rowValue) gotoColumn
  | .done => jump .copy
  | .copy => popBit .input (jump .copy) (jump .restore)
  | .restore => popBit .buffer (push .output bit (jump .restore)) finish
  | .discardTables => popBit .tables (jump .discardTables) (jump .discardRows)
  | .discardRows => popBit .rows (jump .discardRows) (jump .discardValues)
  | .discardValues => popBit .values (jump .discardValues) (jump .discardBuffer)
  | .discardBuffer => popBit .buffer (jump .discardBuffer) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .domainCount
  σ := Option Bool
  initialState := none
  m := program

private def words (i b t r v o : Word) : Stack → Word
  | .input => i
  | .buffer => b
  | .tables => t
  | .rows => r
  | .values => v
  | .output => o

@[simp] private theorem update_input (i b t r v o xs : Word) :
    Function.update (words i b t r v o) .input xs = words xs b t r v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_buffer (i b t r v o xs : Word) :
    Function.update (words i b t r v o) .buffer xs = words i xs t r v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_tables (i b t r v o xs : Word) :
    Function.update (words i b t r v o) .tables xs = words i b xs r v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_rows (i b t r v o xs : Word) :
    Function.update (words i b t r v o) .rows xs = words i b t xs v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_values (i b t r v o xs : Word) :
    Function.update (words i b t r v o) .values xs = words i b t r xs o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i b t r v o xs : Word) :
    Function.update (words i b t r v o) .output xs = words i b t r v xs := by
  funext k
  cases k <;> rfl

private def cfg (p : Option Phase) (input buffer tables rows values result : Word) : machine.Cfg :=
  ⟨p, none, words input buffer tables rows values result⟩

private abbrev atPhase (p : Phase) := cfg (some p)
private abbrev stopped := cfg none [] [] [] [] []

private def cfgParse (state : ParseState) (input buffer : Word) : machine.Cfg :=
  match state with
  | .domainCount t => atPhase .domainCount input buffer (List.replicate t true) [] [] []
  | .domainSize t v =>
    atPhase .domainSize input buffer (List.replicate t true) [] (List.replicate v true) []
  | .domainValue t v =>
    atPhase .domainValue input buffer (List.replicate t true) [] (List.replicate v true) []
  | .tables t => atPhase .tables input buffer (List.replicate t true) [] [] []
  | .scopeCount t v =>
    atPhase .scopeCount input buffer (List.replicate t true) [] (List.replicate v true) []
  | .scopeIndex t v =>
    atPhase .scopeIndex input buffer (List.replicate t true) [] (List.replicate v true) []
  | .rows t r => atPhase .rows input buffer (List.replicate t true) (List.replicate r true) [] []
  | .columnCount t r v =>
    atPhase .columnCount input buffer (List.replicate t true) (List.replicate r true)
      (List.replicate v true) []
  | .rowValue t r v => atPhase .rowValue input buffer (List.replicate t true)
      (List.replicate r true) (List.replicate v true) []
  | .done => atPhase .done input buffer [] [] [] []

private def pending : ParseState → Nat
  | .domainCount t | .tables t => t
  | .domainSize t v | .domainValue t v | .scopeCount t v | .scopeIndex t v => t + v
  | .rows t r => t + r
  | .columnCount t r v | .rowValue t r v => t + r + v
  | .done => 0

private theorem nextDomain_pending (n : Nat) : pending (nextDomain n) ≤ n := by
  cases n <;> simp [nextDomain, pending]

private theorem nextDomainValue_pending (n v : Nat) : pending (nextDomainValue n v) ≤ n + v := by
  cases v with
  | zero => simpa [nextDomainValue] using nextDomain_pending n
  | succ v => simp [nextDomainValue, pending]

private theorem nextTable_pending (n : Nat) : pending (nextTable n) ≤ n := by
  cases n <;> simp [nextTable, pending]

private theorem nextScope_pending (n v : Nat) : pending (nextScope n v) ≤ n + v := by
  cases v <;> simp [nextScope, pending]

private theorem nextRow_pending (n r : Nat) : pending (nextRow n r) ≤ n + r := by
  cases r with
  | zero => simpa [nextRow] using nextTable_pending n
  | succ r => simp [nextRow, pending]

private theorem nextColumn_pending (n r v : Nat) : pending (nextColumn n r v) ≤ n + r + v := by
  cases v with
  | zero => simpa [nextColumn] using nextRow_pending n r
  | succ v => simp [nextColumn, pending]

private theorem advance_pending (s : ParseState) (b : Bool) : pending (advance s b) ≤ pending s + 1 := by
  cases s with
  | done => simp [advance, pending]
  | domainCount n =>
    cases b
    · exact (nextDomain_pending n).trans (Nat.le_succ n)
    · simp [advance, pending]
  | domainSize n v | domainValue n v =>
    cases b
    · exact (nextDomainValue_pending n v).trans (Nat.le_succ _)
    · simp [advance, pending, Nat.add_assoc]
  | tables n =>
    cases b
    · exact (nextTable_pending n).trans (Nat.le_succ n)
    · simp [advance, pending]
  | scopeCount n v | scopeIndex n v =>
    cases b
    · exact (nextScope_pending n v).trans (Nat.le_succ _)
    · simp [advance, pending, Nat.add_assoc]
  | rows n r =>
    cases b
    · exact (nextRow_pending n r).trans (Nat.le_succ _)
    · simp [advance, pending, Nat.add_assoc]
  | columnCount n r v | rowValue n r v =>
    cases b
    · exact (nextColumn_pending n r v).trans (Nat.le_succ _)
    · simp [advance, pending, Nat.add_assoc]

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

local macro "domain_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, cfgParse, program, jump, popBit, parse,
    gotoDomain, gotoDomainValue, gotoTable, gotoScope, gotoRow, gotoColumn, keepBit, bit, finish,
    words, keeps, advance, nextDomain, nextDomainValue, nextTable, nextScope, nextRow, nextColumn,
    List.replicate_succ] <;> rfl)

private theorem discardBuffer (buffer : Word) :
    Within (atPhase .discardBuffer [] buffer [] [] [] []) (stopped []) (buffer.length + 1) := by
  induction buffer with
  | nil => exact one (by domain_step)
  | cons b buffer ih => exact next (by domain_step) ih (by simp; omega)

private theorem discardValues (v buffer : Word) :
    Within (atPhase .discardValues [] buffer [] [] v []) (stopped [])
      (v.length + buffer.length + 2) := by
  induction v with
  | nil => exact next (by domain_step) (discardBuffer buffer) (by simp; omega)
  | cons b v ih => exact next (by domain_step) ih (by simp; omega)

private theorem discardRows (r v buffer : Word) :
    Within (atPhase .discardRows [] buffer [] r v []) (stopped [])
      (r.length + v.length + buffer.length + 3) := by
  induction r with
  | nil => exact next (by domain_step) (discardValues v buffer) (by simp; omega)
  | cons b r ih => exact next (by domain_step) ih (by simp; omega)

private theorem discardTables (t r v buffer : Word) :
    Within (atPhase .discardTables [] buffer t r v []) (stopped [])
      (t.length + r.length + v.length + buffer.length + 4) := by
  induction t with
  | nil => exact next (by domain_step) (discardRows r v buffer) (by simp; omega)
  | cons b t ih => exact next (by domain_step) ih (by simp; omega)

private theorem restore (buffer result : Word) :
    Within (atPhase .restore [] buffer [] [] [] result) (stopped (buffer.reverse ++ result))
      (buffer.length + 1) := by
  induction buffer generalizing result with
  | nil => exact one (by domain_step)
  | cons b buffer ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact next (by domain_step) (ih (b :: result)) (by simp; omega)

private theorem copy (input buffer : Word) :
    Within (atPhase .copy input buffer [] [] [] []) (stopped buffer.reverse)
      (input.length + buffer.length + 2) := by
  induction input with
  | nil =>
    simpa using next (by domain_step :
      machine.step (atPhase .copy [] buffer [] [] [] []) = some (atPhase .restore [] buffer [] [] [] []))
        (restore buffer []) (by omega)
  | cons b input ih => exact next (by domain_step) ih (by simp; omega)

private def resultWith (buffer : Word) : Option (Word × Word) → Word
  | none => []
  | some (pre, _) => buffer.reverse ++ pre

private theorem resultWith_cons (buffer : Word) (b : Bool) (x : Option (Word × Word)) :
    resultWith buffer (x.map (fun (l, r) => (b :: l, r))) = resultWith (b :: buffer) x := by
  cases x with
  | none => rfl
  | some pair =>
    obtain ⟨l, r⟩ := pair
    simp [resultWith, List.reverse_cons, List.append_assoc]

private theorem parseBit (state : ParseState) (b : Bool) (tail buffer : Word)
    (notDone : state ≠ .done) :
    machine.step (cfgParse state (b :: tail) buffer) =
      some (cfgParse (advance state b) tail (if keeps state then b :: buffer else buffer)) := by
  cases state with
  | done => exact (notDone rfl).elim
  | domainCount t | tables t => cases b <;> cases t <;> domain_step
  | domainSize t v | domainValue t v => cases b <;> cases t <;> cases v <;> domain_step
  | scopeCount t v | scopeIndex t v => cases b <;> cases v <;> domain_step
  | rows t r => cases b <;> cases t <;> cases r <;> domain_step
  | columnCount t r v | rowValue t r v =>
    cases b <;> cases t <;> cases r <;> cases v <;> domain_step

private theorem parseEmpty (state : ParseState) (buffer : Word)
    (notDone : state ≠ .done) :
    Within (cfgParse state [] buffer) (stopped []) (pending state + buffer.length + 5) := by
  cases state with
  | done => exact (notDone rfl).elim
  | domainCount t | tables t =>
    exact next (by domain_step) (discardTables (List.replicate t true) [] [] buffer)
      (by simp [pending]; omega)
  | domainSize t v | domainValue t v | scopeCount t v | scopeIndex t v =>
    exact next (by domain_step) (discardTables (List.replicate t true) [] (List.replicate v true) buffer)
      (by simp [pending]; omega)
  | rows t r =>
    exact next (by domain_step) (discardTables (List.replicate t true) (List.replicate r true) [] buffer)
      (by simp [pending]; omega)
  | columnCount t r v | rowValue t r v =>
    exact next (by domain_step) (discardTables
      (List.replicate t true) (List.replicate r true) (List.replicate v true) buffer)
      (by simp [pending]; omega)

private theorem scan (input buffer : Word) (state : ParseState) :
    Within (cfgParse state input buffer) (stopped (resultWith buffer (readFrom state input)))
      (4 * input.length + pending state + buffer.length + 5) := by
  have ordered :
      (state = .done → Within (cfgParse state input buffer)
        (stopped (resultWith buffer (readFrom state input)))
        (4 * input.length + pending state + buffer.length + 5)) := by
    rintro rfl
    simp only [readFrom, resultWith, List.append_nil, pending, Nat.add_zero]
    exact next (by domain_step) (copy input buffer) (by omega)
  by_cases done : state = .done
  · exact ordered done
  · cases input with
    | nil =>
      rw [show readFrom state [] = none by cases state <;> simp_all [readFrom]]
      simpa [resultWith] using parseEmpty state buffer done
    | cons b tail =>
      have read : readFrom state (b :: tail) =
          (readFrom (advance state b) tail).map (if keeps state then fun (pre, rest) => (b :: pre, rest) else id) := by
        cases state <;> simp_all [readFrom, keeps]
      rw [read]
      have hp := advance_pending state b
      have step := parseBit state b tail buffer done
      cases tag : keeps state with
      | false =>
        simp only [tag, Bool.false_eq_true, ↓reduceIte, Option.map_id_fun] at step ⊢
        have recurse := scan tail buffer (advance state b)
        exact next step recurse (by simp only [List.length_cons]; omega)
      | true =>
        simp only [tag, ↓reduceIte] at step ⊢
        rw [resultWith_cons]
        exact next step (scan tail (b :: buffer) (advance state b))
          (by simp only [List.length_cons]; omega)
termination_by input.length

private theorem init_eq (input : Word) :
    initList machine input = cfgParse (.domainCount 0) input [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (result : Word) :
    haltList machine result = stopped result := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (collect input))
      (4 * input.length + 5) := by
  rw [init_eq, halt_eq]
  have out : resultWith [] (readFrom (.domainCount 0) input) = collect input := by
    unfold collect
    cases found : readFrom (.domainCount 0) input with
    | none => rfl
    | some pair => obtain ⟨l, r⟩ := pair; rfl
  rw [← out]
  simpa [pending] using scan input [] (.domainCount 0)

/-- Read the original domain section and preserve the exact table suffix.
All malformed or prematurely ended domain prefixfixes have certified linear
work as well. -/
noncomputable def routine : WordRoutine id id collect where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X + 5
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by simpa using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end FrameActivityInput

namespace FuelPrefix

open TimeModelSpec (Word unary)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

def withFuel (matrix : Word) : Word := unary (matrix.count true + 1) ++ matrix

private inductive Key | input | saved | count | output
  deriving DecidableEq

private inductive Phase | scan | replay | counter
  deriving DecidableEq

private instance : Fintype Key :=
  ⟨{.input, .saved, .count, .output}, by intro k; cases k <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.scan, .replay, .counter}, by intro p; cases p <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Key => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)

private def program : Phase → Stmt
  | .scan =>
    pop .input (fun _ b => b) (branch Option.isSome
      (push .saved (fun b => b.getD false)
        (branch (fun b => b.getD false) (push .count (fun _ => true) (jump .scan))
          (jump .scan)))
      (jump .replay))
  | .replay =>
    pop .saved (fun _ b => b) (branch Option.isSome
      (push .output (fun b => b.getD false) (jump .replay))
      (push .output (fun _ => false) (push .output (fun _ => true) (jump .counter))))
  | .counter =>
    pop .count (fun _ b => b) (branch Option.isSome
      (push .output (fun _ => true) (jump .counter))
      (load (fun _ => none) halt))

private abbrev tm : FinTM2 where
  K := Key
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .scan
  σ := Option Bool
  initialState := none
  m := program

private def slots (input saved count output : Word) : Key → Word
  | .input => input
  | .saved => saved
  | .count => count
  | .output => output

@[simp] private theorem update_input (i s c o bits : Word) :
    Function.update (slots i s c o) .input bits = slots bits s c o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_saved (i s c o bits : Word) :
    Function.update (slots i s c o) .saved bits = slots i bits c o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_count (i s c o bits : Word) :
    Function.update (slots i s c o) .count bits = slots i s bits o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i s c o bits : Word) :
    Function.update (slots i s c o) .output bits = slots i s c bits := by
  funext k
  cases k <;> rfl

private def cfg (p : Option Phase) (input saved count output : Word) : tm.Cfg :=
  ⟨p, none, slots input saved count output⟩

private theorem init_eq (matrix : Word) :
    initList tm matrix = cfg (some .scan) matrix [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem finish_eq (output : Word) :
    haltList tm output = cfg none [] [] [] output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

local macro "fuel_step" : tactic =>
  `(tactic| (simp [FinTM2.step, TM2.step, TM2.stepAux, tm, cfg, program, jump, slots] <;>
    congr 2 <;> funext k <;> cases k <;> rfl))

private theorem scanCons (b : Bool) (input saved count : Word) :
    tm.step (cfg (some .scan) (b :: input) saved count []) =
      some (cfg (some .scan) input (b :: saved) (if b then true :: count else count) []) := by
  cases b <;> fuel_step

private theorem scanStop (saved count : Word) :
    tm.step (cfg (some .scan) [] saved count []) =
      some (cfg (some .replay) [] saved count []) := by fuel_step

private theorem scanRun (input saved count : Word) :
    ExactRun tm.step (cfg (some .scan) input saved count [])
      (cfg (some .replay) [] (input.reverse ++ saved)
        (List.replicate (input.count true) true ++ count) []) (input.length + 1) := by
  induction input generalizing saved count with
  | nil => exact ExactRun.one (scanStop saved count)
  | cons b input ih =>
    cases b
    · simpa only [List.count_cons, BEq.beq, decide_false, Bool.false_eq_true, Nat.add_zero, ↓reduceIte,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        Nat.add_left_comm, Nat.add_comm] using
          (ExactRun.one (scanCons false input saved count)).append (ih (false :: saved) count)
    · simpa only [List.count_cons, BEq.beq, decide_true, ↓reduceIte,
        List.replicate_succ', List.append_assoc, List.singleton_append, List.reverse_cons,
        List.length_cons, Nat.add_left_comm, Nat.add_comm] using
          (ExactRun.one (scanCons true input saved count)).append (ih (true :: saved) (true :: count))

private theorem replayRun (saved count output : Word) :
    ExactRun tm.step (cfg (some .replay) [] saved count output)
      (cfg (some .counter) [] [] count (true :: false :: (saved.reverse ++ output)))
      (saved.length + 1) := by
  induction saved generalizing output with
  | nil => exact ExactRun.one (by fuel_step)
  | cons b saved ih =>
    have step : tm.step (cfg (some .replay) [] (b :: saved) count output) =
        some (cfg (some .replay) [] saved count (b :: output)) := by fuel_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm, Nat.add_comm] using (ExactRun.one step).append (ih (b :: output))

private theorem countRun (n : Nat) (output : Word) :
    ExactRun tm.step (cfg (some .counter) [] [] (List.replicate n true) output)
      (cfg none [] [] [] (List.replicate n true ++ output)) (n + 1) := by
  induction n generalizing output with
  | zero => exact ExactRun.one (by fuel_step)
  | succ n ih =>
    have step : tm.step (cfg (some .counter) [] [] (true :: List.replicate n true) output) =
        some (cfg (some .counter) [] [] (List.replicate n true) (true :: output)) := by fuel_step
    have next := (ExactRun.one step).append (ih (true :: output))
    have wrapped : List.replicate n true ++ true :: output =
        true :: (List.replicate n true ++ output) := by
      calc
        _ = List.replicate (n + 1) true ++ output := by
          rw [List.replicate_succ', List.append_assoc]
          rfl
        _ = _ := by rw [List.replicate_succ]; rfl
    rw [wrapped] at next
    simpa only [List.replicate_succ, List.cons_append, Nat.add_left_comm,
      Nat.add_comm] using next

private theorem run (matrix : Word) :
    ExactRun tm.step (initList tm matrix) (haltList tm (withFuel matrix))
      (matrix.length + 1 + (matrix.length + 1) + (matrix.count true + 1)) := by
  rw [init_eq, finish_eq]
  have scan := scanRun matrix [] []
  simp only [List.append_nil] at scan
  have replay := replayRun matrix.reverse (List.replicate (matrix.count true) true) []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at replay
  have counter := countRun (matrix.count true) (true :: false :: matrix)
  have all := (scan.append replay).append counter
  simpa only [withFuel, unary, List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append] using all

/-- Install the recipe's fuel counter while retaining the starting matrix.
Every counted cell and every copied matrix bit is visited in the native run. -/
noncomputable def routine : WordRoutine id id withFuel where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 3
    outputsFun := fun matrix => {
      steps := matrix.length + 1 + (matrix.length + 1) + (matrix.count true + 1)
      evals_in_steps := by
        change ExactRun tm.step (initList tm (matrix.map id))
          (haltList tm ((withFuel matrix).map id)) _
        rw [List.map_id, List.map_id]
        exact run matrix
      steps_le_m := by
        have h : matrix.count true ≤ matrix.length := List.count_le_length
        simp only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        omega
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end FuelPrefix

namespace ActiveMask

open TimeModelSpec (Word unary)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

private def scan (bits moved : Word) : Word → Word
  | [] => moved.reverse ++ bits
  | true :: tail =>
    match bits with
    | [] => scan [] moved tail
    | b :: rest => scan rest (b :: moved) tail
  | false :: tail => scan (moved.reverse ++ bits.set 0 true) [] tail

private def allocate (bits : Word) : Word → Word
  | [] => bits
  | false :: tail => scan bits [] tail
  | true :: tail => allocate (false :: bits) tail

/-- The input is a unary variable count followed by the concatenated unary
scope indices. Each index sets its positional activity bit. A trailing
unterminated token is ignored and out-of-range indices leave the mask unchanged. -/
def mask (input : Word) : Word := allocate [] input

private theorem scan_empty_token (i : Nat) (moved word : Word) :
    scan [] moved (unary i ++ word) = scan moved.reverse [] word := by
  induction i with
  | zero => simp [unary, scan]
  | succ i ih =>
    change scan [] moved (true :: (unary i ++ word)) = _
    exact ih

private theorem scan_token (i : Nat) (bits moved word : Word) :
    scan bits moved (unary i ++ word) = scan (moved.reverse ++ bits.set i true) [] word := by
  induction i generalizing bits moved with
  | zero => rfl
  | succ i ih =>
    cases bits with
    | nil => simpa using scan_empty_token (i + 1) moved word
    | cons b tail =>
      change scan tail (b :: moved) (unary i ++ word) = _
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

private def marked (n : Nat) (indices : List Nat) : Word :=
  (List.range n).map (fun j => indices.contains j)

private theorem marked_set (n i : Nat) (indices : List Nat) :
    (marked n indices).set i true = marked n (i :: indices) := by
  apply List.ext_get (by simp [marked])
  intro j h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_set, marked, List.getElem_map, List.getElem_range]
  by_cases eq : i = j
  · subst i
    simp
  · simp [eq, Ne.symm eq]

private theorem scan_indices (n : Nat) (indices seen : List Nat) :
    scan (marked n seen) [] (indices.flatMap unary) = marked n (indices.reverse ++ seen) := by
  induction indices generalizing seen with
  | nil => simp [scan]
  | cons i is ih =>
    rw [List.flatMap_cons, scan_token]
    simp only [List.reverse_nil, List.nil_append, marked_set, ih, List.reverse_cons,
      List.append_assoc, List.singleton_append]

private theorem allocate_unary (n : Nat) (bits word : Word) :
    allocate bits (unary n ++ word) = scan (List.replicate n false ++ bits) [] word := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    change allocate (false :: bits) (unary n ++ word) = _
    rw [ih, List.replicate_succ', List.append_assoc]
    rfl

theorem mask_write (n : Nat) (indices : List Nat) :
    mask (unary n ++ indices.flatMap unary) =
      (List.range n).map (fun j => indices.contains j) := by
  have empty : marked n [] = List.replicate n false := by
    simp [marked, List.map_const', List.length_range]
  rw [mask, allocate_unary, List.append_nil, ← empty, scan_indices, List.append_nil]
  simp [marked]

private inductive Stack | input | moved | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .moved, .output}, fun k => by cases k <;> simp⟩

private inductive Phase | allocate | scan | restore (stop : Bool)
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.allocate, .scan, .restore false, .restore true}, by intro p; cases p <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false
private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)

private def program : Phase → Stmt
  | .allocate =>
    popBit .input (branch bit (push .output (fun _ => false) (jump .allocate)) (jump .scan)) finish
  | .scan =>
    popBit .input
      (branch bit
        (popBit .output (push .moved bit (jump .scan)) (jump .scan))
        (popBit .output (push .output (fun _ => true) (jump (.restore false)))
          (jump (.restore false))))
      (jump (.restore true))
  | .restore stop =>
    popBit .moved (push .output bit (jump (.restore stop))) (if stop then finish else jump .scan)

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .allocate
  σ := Option Bool
  initialState := none
  m := program

private def words (input moved output : Word) : Stack → Word
  | .input => input
  | .moved => moved
  | .output => output

@[simp] private theorem update_input (i m o xs : Word) :
    Function.update (words i m o) .input xs = words xs m o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_moved (i m o xs : Word) :
    Function.update (words i m o) .moved xs = words i xs o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i m o xs : Word) :
    Function.update (words i m o) .output xs = words i m xs := by
  funext k
  cases k <;> rfl

private def cfg (phase : Option Phase) (input moved output : Word) : machine.Cfg :=
  ⟨phase, none, words input moved output⟩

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

private theorem append {a b c : machine.Cfg} {k m : Nat}
    (first : Within a b k) (last : Within b c m) : Within a c (k + m) := by
  obtain ⟨u, hu, step⟩ := first
  obtain ⟨v, hv, rest⟩ := last
  exact ⟨u + v, by omega, step.append rest⟩

local macro "active_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, popBit,
    bit, finish, words] <;> rfl)

private theorem restore (input moved bits : Word) (done : Bool) :
    Within (atPhase (.restore done) input moved bits)
      (cfg (if done then none else some .scan) input [] (moved.reverse ++ bits))
      (moved.length + 1) := by
  induction moved generalizing bits with
  | nil => cases done <;> exact one (by active_step)
  | cons b moved ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact next (by active_step) (ih (b :: bits)) (by simp; omega)

private theorem scanRun (input moved bits : Word) :
    Within (atPhase .scan input moved bits) (stopped (scan bits moved input))
      (2 * input.length + moved.length + 2) := by
  induction input generalizing moved bits with
  | nil => exact next (by active_step) (restore [] moved bits true) (by simp; omega)
  | cons b tail ih =>
    cases b with
    | false =>
      simp only [scan]
      have first := restore tail moved (bits.set 0 true) false
      have step : machine.step (atPhase .scan (false :: tail) moved bits) =
          some (atPhase (.restore false) tail moved (bits.set 0 true)) := by
        cases bits <;> active_step
      exact next step (append first (ih [] _)) (by simp; omega)
    | true =>
      cases bits with
      | nil => exact next (by active_step) (ih moved []) (by simp; omega)
      | cons v rest => exact next (by active_step) (ih (v :: moved) rest) (by simp; omega)

private theorem allocateRun (input bits : Word) :
    Within (atPhase .allocate input [] bits) (stopped (allocate bits input))
      (2 * input.length + 2) := by
  induction input generalizing bits with
  | nil =>
    have h := one (by active_step :
      machine.step (atPhase .allocate [] [] bits) = some (stopped bits))
    simpa [allocate] using (append h (show Within (stopped bits) (stopped bits) 1 from
      ⟨0, by simp, by rfl⟩))
  | cons b tail ih =>
    cases b
    · exact next (by active_step) (scanRun tail [] bits) (by simp; omega)
    · exact next (by active_step) (ih (false :: bits)) (by simp; omega)

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (mask input))
      (2 * input.length + 2) := by
  have start : initList machine input = atPhase .allocate input [] [] := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have halt (result : Word) : haltList machine result = stopped result := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  rw [start, halt]
  exact allocateRun input []

/-- Compute all variable activity bits in one linear scan. A position is
moved at most once in each unary token that advances past it, which pays
for restoring the output stack even on malformed data. -/
noncomputable def routine : WordRoutine id id mask where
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
      steps_le_m := by simpa using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end ActiveMask

open OracleDriver (WordRoutine)

/-- Compute the exact activity vector from the complete raw frame word,
with a total word function on arbitrary input. -/
def activeFromWord : Word → Word := ActiveMask.mask ∘ FrameActivityInput.collect

noncomputable def activeFromWordRoutine : WordRoutine id id activeFromWord :=
  RoutineComposition.compose FrameActivityInput.routine ActiveMask.routine

theorem activeFromWord_record (R : FrameRecord) :
    activeFromWord (writeRecord R) = (List.range R.domains.length).map (recordActive R) := by
  simp only [activeFromWord, Function.comp_apply, FrameActivityInput.collect_write]
  rw [← List.flatMap_assoc, ActiveMask.mask_write]
  apply List.map_congr_left
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_flatMap, recordActive, List.any_eq_true]

theorem activeFromWord_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    activeFromWord (frameWord number S) =
      S.vars.map (fun x => decide (x ∈ Recipe.activeVariables S.tables)) := by
  rw [frameWord, activeFromWord_record, recordVariables_exact, List.map_map]
  apply List.map_congr_left
  intro x _
  exact recordActive_exact number S x

namespace UnaryIteration

open TimeModelSpec (Word unary)
open OracleDriver Turing Turing.TM2.Stmt
open Function (update)
open private update_joinedWords monotone_nat_eval from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver

private inductive Key | word | fuel
  deriving DecidableEq

private inductive Phase | prefix | again | call
  deriving DecidableEq

private instance : Fintype Key :=
  ⟨{.word, .fuel}, fun k => by cases k <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.prefix, .again, .call}, fun p => by cases p <;> simp⟩

variable {step : Word → Word} (routine : WordRoutine id id step)

private def bank : Unit → Routine := fun _ => routine.bank

private def next (p : Phase) : Stmt (K := Key) (L := Phase) (bank routine) :=
  load (fun s => remember (bank routine) s none) (goto fun _ => .inl p)

private def driver : Phase → Stmt (K := Key) (L := Phase) (bank routine)
  | .prefix =>
    pop (wordStack (bank routine) .word) (remember (bank routine))
      (branch (fun s => s.1.getD false)
        (push (wordStack (bank routine) .fuel) (fun _ => true) (next routine .prefix))
        (next routine .again))
  | .again =>
    pop (wordStack (bank routine) .fuel) (remember (bank routine))
      (branch (fun s => s.1.isSome) (next routine .call)
        (load (fun s => remember (bank routine) s none) halt))
  | .call => enterCall (bank routine) .call () .word .word .again

private abbrev tm : FinTM2 := machine (bank routine) (driver routine) .word .word .prefix

private def slots (word fuel : Word) : Option Key → Word
  | some .word => word
  | some .fuel => fuel
  | none => []

@[simp] private theorem update_word (word fuel nextWord : Word) :
    update (slots word fuel) (some .word) nextWord = slots nextWord fuel := by
  funext key
  cases key with
  | none => rfl
  | some key => cases key <;> rfl

@[simp] private theorem update_fuel (word fuel nextFuel : Word) :
    update (slots word fuel) (some .fuel) nextFuel = slots word nextFuel := by
  funext key
  cases key with
  | none => rfl
  | some key => cases key <;> rfl

private abbrev cfg (p : Phase) (word fuel : Word) : (tm routine).Cfg :=
  quiet (bank routine) p (slots word fuel)

private theorem init_eq (word : Word) :
    initList (tm routine) word = cfg routine .prefix word [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl key =>
    cases key with
    | none => rfl
    | some key => cases key <;> rfl
  | inr key => rfl

private theorem halt_eq (word : Word) :
    haltList (tm routine) word =
      (⟨none, initialStore (bank routine), joinedWords (bank routine) (slots word [])⟩ :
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

private theorem prefix_cons (word fuel : Word) :
    (tm routine).step (cfg routine .prefix (true :: word) fuel) =
      some (cfg routine .prefix word (true :: fuel)) := by
  change some (⟨_, _, update (update (joinedWords (bank routine) (slots (true :: word) fuel))
    (.inl (some .word)) word) (.inl (some .fuel)) (true :: fuel)⟩ : (tm routine).Cfg) = _
  simp only [← update_joinedWords, update_word, update_fuel]
  rfl

private theorem prefix_stop (word fuel : Word) :
    (tm routine).step (cfg routine .prefix (false :: word) fuel) =
      some (cfg routine .again word fuel) := by
  change some (⟨_, _, update (joinedWords (bank routine) (slots (false :: word) fuel))
    (.inl (some .word)) word⟩ : (tm routine).Cfg) = _
  simp only [← update_joinedWords, update_word]
  rfl

private theorem again_cons (word fuel : Word) :
    (tm routine).step (cfg routine .again word (true :: fuel)) =
      some (cfg routine .call word fuel) := by
  change some (⟨_, _, update (joinedWords (bank routine) (slots word (true :: fuel)))
    (.inl (some .fuel)) fuel⟩ : (tm routine).Cfg) = _
  simp only [← update_joinedWords, update_fuel]
  rfl

private theorem again_stop (word : Word) :
    (tm routine).step (cfg routine .again word []) = some (haltList (tm routine) word) := by
  rw [halt_eq]
  change some (⟨_, _, update (joinedWords (bank routine) (slots word []))
    (.inl (some .fuel)) ([] : Word)⟩ : (tm routine).Cfg) = _
  simp only [← update_joinedWords, update_fuel]
  rfl

private theorem prefix_run (n : Nat) (word fuel : Word) :
    ExactRun (tm routine).step (cfg routine .prefix (unary n ++ word) fuel)
      (cfg routine .again word (List.replicate n true ++ fuel)) (n + 1) := by
  induction n generalizing fuel with
  | zero => exact ExactRun.one (prefix_stop routine word fuel)
  | succ n ih =>
    have first := ExactRun.one (prefix_cons routine (unary n ++ word) fuel)
    rw [List.replicate_succ'] 
    simpa only [unary, List.replicate_succ, List.cons_append, List.append_assoc, List.nil_append,
      Nat.add_right_comm, Nat.add_comm] using first.append (ih (true :: fuel))

private theorem call_run (word fuel : Word) :
    ExactRun (tm routine).step (cfg routine .call word fuel)
      (cfg routine .again (step word) fuel)
      (2 * (word.length + 1) + routine.work word + 2 * ((step word).length + 1)) := by
  have run := (routine.code.outputsFun word).evals_in_steps
  have h := call_exact (bank routine) (driver routine) () .word .word .call .again
    rfl (slots word fuel) rfl (step word) run
  change ExactRun (TM2.step (link (bank routine) (driver routine)))
    (quiet (bank routine) .call (slots word fuel))
    (quiet (bank routine) .again (slots (step word) fuel)) _
  simpa only [update_word, slots, List.append_nil, WordRoutine.work] using h

private def ticks : Nat → Word → Nat
  | 0, _ => 1
  | n+1, word =>
      1 + (2 * (word.length + 1) + routine.work word + 2 * ((step word).length + 1)) +
        ticks n (step word)

private theorem loop_run (n : Nat) (word : Word) :
    ExactRun (tm routine).step (cfg routine .again word (List.replicate n true))
      (haltList (tm routine) (step^[n] word)) (ticks routine n word) := by
  induction n generalizing word with
  | zero => exact ExactRun.one (again_stop routine word)
  | succ n ih =>
    simpa only [List.replicate_succ, Function.iterate_succ_apply, ticks] using
      ((ExactRun.one (again_cons routine word (List.replicate n true))).append
        (call_run routine word (List.replicate n true))).append (ih (step word))

private theorem ticks_le (n : Nat) (word : Word) (width : Nat)
    (bounded : ∀ i ≤ n, (step^[i] word).length ≤ width) :
    ticks routine n word ≤ n * (routine.code.time.eval width + 4 * width + 5) + 1 := by
  induction n generalizing word with
  | zero => simp [ticks]
  | succ n ih =>
    have start : word.length ≤ width := bounded 0 (Nat.zero_le _)
    have next : (step word).length ≤ width := bounded 1 (by omega)
    have charge := (routine.code.outputsFun word).steps_le_m
    change routine.work word ≤ routine.code.time.eval word.length at charge
    have charge' : routine.work word ≤ routine.code.time.eval width :=
      charge.trans (monotone_nat_eval _ start)
    have later := ih (step word) (fun i hi => by
      rw [← Function.iterate_succ_apply]
      exact bounded (i + 1) (Nat.succ_le_succ hi))
    simp only [ticks, Nat.add_mul, Nat.one_mul]
    omega

def argument (p : Nat × Word) : Word := unary p.1 ++ p.2

private theorem argument_length (p : Nat × Word) :
    (argument p).length = p.1 + 1 + p.2.length := by
  simp [argument, unary, Nat.add_left_comm, Nat.add_comm]

/-- Execute a fixed finite-alphabet word step as many times as specified by
a unary counter. The bound includes recoding every argument and result,
and is in the total length of the counter and starting word. -/
noncomputable def routineWithBound (size : Polynomial Nat)
    (bounded : ∀ (p : Nat × Word) i, i ≤ p.1 →
      (step^[i] p.2).length ≤ size.eval (argument p).length) :
    WordRoutine argument id (fun p : Nat × Word => step^[p.1] p.2) where
  code := {
    tm := tm routine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X *
      (routine.code.time.comp size + 4 * size + 5) + Polynomial.X + 2
    outputsFun := fun p => {
      steps := (p.1 + 1) + ticks routine p.1 p.2
      evals_in_steps := by
        change ExactRun (tm routine).step _ _ _
        have start := prefix_run routine p.1 p.2 []
        rw [List.append_nil] at start
        simpa only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some, argument, init_eq] using
          start.append (loop_run routine p.1 p.2)
      steps_le_m := by
        rcases p with ⟨fuel, word⟩
        let len := (argument (fuel, word)).length
        let width := size.eval len
        let cost := routine.code.time.eval width + 4 * width + 5
        have fuelLe : fuel ≤ len := by
          dsimp [len]
          rw [argument_length]
          omega
        have ht := ticks_le routine fuel word width (bounded (fuel, word))
        change ticks routine fuel word ≤ fuel * cost + 1 at ht
        have mulLe := Nat.mul_le_mul_right cost fuelLe
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_comp]
        change fuel + 1 + ticks routine fuel word ≤ len * cost + len + 2
        omega
    }
  }
  finiteAlphabet := Classical.choice
    (machine_finiteAlphabet (bank routine) (driver routine) .word .word .prefix)

end UnaryIteration

namespace ContextAdapter

open TimeModelSpec (Word separatePair)
open OracleDriver Turing Turing.TM2.Stmt
open Function (update)
open private update_joinedWords from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver

private abbrev tagged (bits tail : Word) : Word :=
  bits.flatMap (fun b => [true, b]) ++ tail

private theorem tagged_append (bits₁ bits₂ tail : Word) :
    tagged (bits₁ ++ bits₂) tail = tagged bits₁ (tagged bits₂ tail) := by
  simp [tagged, List.flatMap_append, List.append_assoc]

private theorem tagged_length (bits tail : Word) :
    (tagged bits tail).length = 2 * bits.length + tail.length := by
  induction bits with
  | nil => simp [tagged]
  | cons b bits ih =>
    simp only [tagged, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

private theorem field_split {input left right : Word} (h : MatrixLookup.field input = some (left, right)) :
    input = separatePair (left, right) := by
  match input with
  | [] => simp [MatrixLookup.field] at h
  | [true] => simp [MatrixLookup.field] at h
  | false :: rest =>
    simp only [MatrixLookup.field, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | true :: b :: rest =>
    simp only [MatrixLookup.field, Option.map_eq_some_iff] at h
    obtain ⟨⟨p, q⟩, hpq, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have eq := field_split hpq
    change true :: b :: rest = true :: b :: separatePair (p, q)
    rw [eq]
termination_by input.length

private theorem field_fail {input : Word} (h : MatrixLookup.field input = none) :
    ∃ bits last : Word, input = tagged bits last ∧ (last = [] ∨ last = [true]) := by
  match input with
  | [] => exact ⟨[], [], rfl, Or.inl rfl⟩
  | [true] => exact ⟨[], [true], rfl, Or.inr rfl⟩
  | false :: rest => simp [MatrixLookup.field] at h
  | true :: b :: rest =>
    have failure : MatrixLookup.field rest = none := by
      cases he : MatrixLookup.field rest <;> simp_all [MatrixLookup.field]
    obtain ⟨bits, last, eq, tail⟩ := field_fail failure
    exact ⟨b :: bits, last, by rw [eq]; rfl, tail⟩
termination_by input.length

def selectedPlan (second : Bool) (context : Word) : Word :=
  match MatrixLookup.field context with
  | none => []
  | some (left, right) => if second then right else left

@[simp] theorem selectedPlan_pair (second : Bool) (left right : Word) :
    selectedPlan second (separatePair (left, right)) = if second then right else left := by
  simp [selectedPlan, MatrixLookup.field_pair]

theorem selectedPlan_length (second : Bool) (context : Word) :
    (selectedPlan second context).length ≤ context.length := by
  simp only [selectedPlan]
  split
  · simp
  · rename_i left right h
    rw [field_split h, TopicsUA.CSP.separatePair_length]
    cases second <;> simp; omega

/-- Run a matrix-first service on the selected plan from the saved context. -/
def runWord (second retain : Bool) (f : Word → Word) (input : Word) : Word :=
  match MatrixLookup.field input with
  | none => []
  | some (context, matrix) =>
    let result := f (separatePair (matrix, selectedPlan second context))
    if retain then separatePair (context, result) else result

@[simp] theorem runWord_pair (second retain : Bool) (f : Word → Word) (context matrix : Word) :
    runWord second retain f (separatePair (context, matrix)) =
      let result := f (separatePair (matrix, selectedPlan second context))
      if retain then separatePair (context, result) else result := by
  simp [runWord, MatrixLookup.field_pair]

private inductive Key | main | saved | context | arg | temp
  deriving DecidableEq

private instance : Fintype Key :=
  ⟨{.main, .saved, .context, .arg, .temp}, fun k => by cases k <;> simp⟩

private inductive Phase
  | outer | contextRewind | pick | dropSecond | copySecond | invalidPlan | planRewind
  | separator | matrix | matrixRewind | call | afterCall | prepend | clearSaved | finish | clearContext
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.outer, .contextRewind, .pick, .dropSecond, .copySecond, .invalidPlan, .planRewind,
    .separator, .matrix, .matrixRewind, .call, .afterCall, .prepend, .clearSaved,
    .finish, .clearContext}, fun p => by cases p <;> simp⟩

variable {f : Word → Word} (service : WordRoutine id id f)
variable (second retain : Bool)

private def banks : Unit → Routine := fun _ => service.bank

private abbrev Stmt := OracleDriver.Stmt (K := Key) (L := Phase) (banks service)

private def go (next : Phase) : Stmt service :=
  load (fun s => remember (banks service) s none) (goto fun _ => .inl next)

private def pushBit (dst : Key) (b : Bool) (next : Stmt service) : Stmt service :=
  push (wordStack (banks service) dst) (fun _ => b) next

private def get (src : Key) (read : Bool → Stmt service) (eof : Stmt service) : Stmt service :=
  pop (wordStack (banks service) src) (remember (banks service))
    (branch (fun s => s.1.isSome) (branch (fun s => s.1.getD false) (read true) (read false)) eof)

private def transfer (src dst : Key) (here next : Phase) : Stmt service :=
  moveStmt (banks service) (wordStack (banks service) src)
    (wordStack (banks service) dst) id id (.inl here) (.inl next)

private def clear (src : Key) (here next : Phase) : Stmt service :=
  clearStmt (banks service) (wordStack (banks service) src) (.inl here) (.inl next)

private def driver : Phase → Stmt service
  | .outer => get service .main (fun tag =>
      if tag then get service .main (fun b =>
        pushBit service .saved b (pushBit service .context b (go service .outer))) (go service .clearContext)
      else go service .contextRewind) (go service .clearContext)
  | .contextRewind => transfer service .context .temp .contextRewind .pick
  | .pick => get service .temp (fun tag =>
      if tag then get service .temp (fun b =>
        if second then go service .pick else pushBit service .context b (go service .pick))
        (go service .invalidPlan)
      else go service (if second then .copySecond else .dropSecond)) (go service .invalidPlan)
  | .dropSecond => clear service .temp .dropSecond .planRewind
  | .copySecond => transfer service .temp .context .copySecond .planRewind
  | .invalidPlan => clear service .context .invalidPlan .planRewind
  | .planRewind => transfer service .context .arg .planRewind .separator
  | .separator => pushBit service .arg false (go service .matrix)
  | .matrix => get service .main (fun b =>
      pushBit service .temp true (pushBit service .temp b (go service .matrix))) (go service .matrixRewind)
  | .matrixRewind => transfer service .temp .arg .matrixRewind .call
  | .call => enterCall (banks service) .call () .arg .main .afterCall
  | .afterCall => if retain then pushBit service .main false (go service .prepend)
      else go service .clearSaved
  | .prepend => get service .saved (fun b =>
      pushBit service .main b (pushBit service .main true (go service .prepend))) (go service .finish)
  | .clearSaved => clear service .saved .clearSaved .finish
  | .finish => halt
  | .clearContext => clear service .context .clearContext .clearSaved

private abbrev tm : FinTM2 := machine (banks service) (driver service second retain) .main .main .outer

private def slots (main saved context arg temp : Word) : Option Key → Word
  | some .main => main
  | some .saved => saved
  | some .context => context
  | some .arg => arg
  | some .temp => temp
  | none => []

@[simp] private theorem update_main (m s c a t next : Word) :
    update (slots m s c a t) (some .main) next = slots next s c a t := by
  funext k; cases k with | none => rfl | some k => cases k <;> rfl

@[simp] private theorem update_saved (m s c a t next : Word) :
    update (slots m s c a t) (some .saved) next = slots m next c a t := by
  funext k; cases k with | none => rfl | some k => cases k <;> rfl

@[simp] private theorem update_context (m s c a t next : Word) :
    update (slots m s c a t) (some .context) next = slots m s next a t := by
  funext k; cases k with | none => rfl | some k => cases k <;> rfl

@[simp] private theorem update_arg (m s c a t next : Word) :
    update (slots m s c a t) (some .arg) next = slots m s c next t := by
  funext k; cases k with | none => rfl | some k => cases k <;> rfl

@[simp] private theorem update_temp (m s c a t next : Word) :
    update (slots m s c a t) (some .temp) next = slots m s c a next := by
  funext k; cases k with | none => rfl | some k => cases k <;> rfl

private abbrev cfg (phase : Phase) (main saved context arg temp : Word) : (tm service second retain).Cfg :=
  quiet (banks service) phase (slots main saved context arg temp)

private def Within (a b : (tm service second retain).Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun (tm service second retain).step a b ticks

private theorem Within.exact {a b : (tm service second retain).Cfg} {n : Nat}
    (run : ExactRun (tm service second retain).step a b n) : Within service second retain a b n :=
  ⟨n, Nat.le_refl n, run⟩

private theorem Within.append {a b c : (tm service second retain).Cfg} {m n : Nat}
    (left : Within service second retain a b m) (right : Within service second retain b c n) :
    Within service second retain a c (m+n) := by
  obtain ⟨s, hs, left⟩ := left
  obtain ⟨t, ht, right⟩ := right
  exact ⟨s+t, Nat.add_le_add hs ht, left.append right⟩

private theorem Within.mono {a b : (tm service second retain).Cfg} {m n : Nat}
    (run : Within service second retain a b m) (bound : m ≤ n) :
    Within service second retain a b n := by
  obtain ⟨ticks, ticks_le, exactRun⟩ := run
  exact ⟨ticks, ticks_le.trans bound, exactRun⟩

private theorem Within.next {a b c : (tm service second retain).Cfg} {m n : Nat}
    (step : (tm service second retain).step a = some b)
    (rest : Within service second retain b c m) (bound : 1 + m ≤ n) :
    Within service second retain a c n :=
  Within.mono service second retain
    (Within.append service second retain (Within.exact service second retain (ExactRun.one step)) rest) bound

local macro "adapter_step" : tactic =>
  `(tactic| simp [tm, FinTM2.step, machine, TM2.step, driver, link, TM2.stepAux, slots,
    wordStack, ← update_joinedWords, remember, cfg, quiet, initialStore, get, pushBit, go] <;> rfl)

private theorem init_eq (input : Word) :
    initList (tm service second retain) input = cfg service second retain .outer input [] [] [] [] := by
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
    haltList (tm service second retain) result =
      (⟨none, initialStore (banks service), joinedWords (banks service) (slots result [] [] [] [])⟩ :
        (tm service second retain).Cfg) := by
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
    (tm service second retain).step (cfg service second retain .finish result [] [] [] []) =
      some (haltList (tm service second retain) result) := by
  rw [halt_eq]
  rfl

private theorem transfer_run (src dst : Key) (distinct : src ≠ dst)
    (here next : Phase) (h : driver service second retain here = transfer service src dst here next)
    (words : Option Key → Word) :
    ExactRun (tm service second retain).step (quiet (banks service) here words)
      (quiet (banks service) next
        (update (update words (some src) []) (some dst) ((words (some src)).reverse ++ words (some dst))))
      ((words (some src)).length + 1) := by
  have move := move_exact (link (banks service) (driver service second retain))
    (wordStack (banks service) src) (wordStack (banks service) dst)
    (by simpa [wordStack] using distinct) id id (.inl here) (.inl next) h (initialStore (banks service))
    (joinedWords (banks service) words)
  simp only [wordStack, ← update_joinedWords, joinedWords_word, List.map_id_fun,
    Function.comp_id, id_eq] at move
  exact move

private theorem clear_step (src : Key) (here next : Phase)
    (h : driver service second retain here = clear service src here next) (words : Option Key → Word) :
    ExactRun (tm service second retain).step (quiet (banks service) here words)
      (quiet (banks service) next (update words (some src) [])) ((words (some src)).length + 1) := by
  have run := clear_exact (link (banks service) (driver service second retain))
    (wordStack (banks service) src) (.inl here) (.inl next) h
    (initialStore (banks service)) (joinedWords (banks service) words)
  simp only [wordStack, ← update_joinedWords, joinedWords_word] at run
  exact run

private theorem outer_prefix (prelude tail saved context : Word) :
    ExactRun (tm service second retain).step
      (cfg service second retain .outer (tagged prelude tail) saved context [] [])
      (cfg service second retain .outer tail (prelude.reverse ++ saved) (prelude.reverse ++ context) [] [])
      prelude.length := by
  induction prelude generalizing saved context with
  | nil => exact ExactRun.refl _
  | cons b pre ih =>
    have one : (tm service second retain).step
        (cfg service second retain .outer (true :: b :: tagged pre tail) saved context [] []) =
        some (cfg service second retain .outer (tagged pre tail) (b :: saved) (b :: context) [] []) := by
      cases b <;> adapter_step
    simpa [tagged, List.reverse_cons, List.append_assoc, Nat.add_comm] using
      (ExactRun.one one).append (ih (b :: saved) (b :: context))

private theorem pick_prefix (prelude tail matrix saved context : Word) :
    ExactRun (tm service second retain).step
      (cfg service second retain .pick matrix saved context [] (tagged prelude tail))
      (cfg service second retain .pick matrix saved
        ((if second then [] else prelude.reverse) ++ context) [] tail)
      prelude.length := by
  cases second
  · induction prelude generalizing context with
    | nil => exact ExactRun.refl _
    | cons b pre ih =>
      have one : (tm service false retain).step
          (cfg service false retain .pick matrix saved context [] (true :: b :: tagged pre tail)) =
          some (cfg service false retain .pick matrix saved (b :: context) [] (tagged pre tail)) := by
        cases b <;> adapter_step
      simpa [tagged, List.reverse_cons, List.append_assoc, Nat.add_comm] using
        (ExactRun.one one).append (ih (b :: context))
  · induction prelude with
    | nil => exact ExactRun.refl _
    | cons b pre ih =>
      have one : (tm service true retain).step
          (cfg service true retain .pick matrix saved context [] (true :: b :: tagged pre tail)) =
          some (cfg service true retain .pick matrix saved context [] (tagged pre tail)) := by
        cases b <;> adapter_step
      simpa [tagged, Nat.add_comm] using (ExactRun.one one).append ih

private theorem matrix_prefix (matrix saved arg temp : Word) :
    ExactRun (tm service second retain).step
      (cfg service second retain .matrix matrix saved [] arg temp)
      (cfg service second retain .matrixRewind [] saved []
        arg ((matrix.flatMap (fun b => [true, b])).reverse ++ temp))
      (matrix.length + 1) := by
  induction matrix generalizing temp with
  | nil => exact ExactRun.one (by adapter_step)
  | cons b tail ih =>
    have one : (tm service second retain).step (cfg service second retain .matrix (b :: tail) saved [] arg temp) =
        some (cfg service second retain .matrix tail saved [] arg (b :: true :: temp)) := by
      cases b <;> adapter_step
    simpa [List.reverse_append, List.flatMap_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      (ExactRun.one one).append (ih (b :: true :: temp))

private theorem prepend_run (result saved : Word) :
    ExactRun (tm service second retain).step
      (cfg service second retain .prepend result saved [] [] [])
      (cfg service second retain .finish (tagged saved.reverse result) [] [] [] []) (saved.length + 1) := by
  induction saved generalizing result with
  | nil => exact ExactRun.one (by adapter_step)
  | cons b tail ih =>
    have one : (tm service second retain).step
        (cfg service second retain .prepend result (b :: tail) [] [] []) =
        some (cfg service second retain .prepend (true :: b :: result) tail [] [] []) := by
      cases b <;> adapter_step
    simpa [List.reverse_cons, tagged_append, tagged, Nat.add_comm, Nat.add_left_comm] using
      (ExactRun.one one).append (ih (true :: b :: result))

private theorem plan_transfer (matrix saved planRev : Word) :
    ExactRun (tm service second retain).step
      (cfg service second retain .planRewind matrix saved planRev [] [])
      (cfg service second retain .separator matrix saved [] planRev.reverse [])
      (planRev.length + 1) := by
  simpa only [slots, update_context, update_arg, List.append_nil] using
    transfer_run service second retain .context .arg (by decide) .planRewind .separator rfl
      (slots matrix saved planRev [] [])

private theorem pick_run (matrix saved context : Word) :
    Within service second retain (cfg service second retain .pick matrix saved [] [] context)
      (cfg service second retain .separator matrix saved [] (selectedPlan second context) [])
      (2*context.length+4) := by
  cases h : MatrixLookup.field context with
  | none =>
    obtain ⟨pre, last, form, hlast⟩ := field_fail h
    have scan := pick_prefix service second retain pre last matrix saved []
    simp only [List.append_nil] at scan
    let moved := if second then [] else pre.reverse
    have fail : (tm service second retain).step (cfg service second retain .pick matrix saved moved [] last) =
        some (cfg service second retain .invalidPlan matrix saved moved [] []) := by
      rcases hlast with rfl | rfl <;> adapter_step
    have drop : ExactRun (tm service second retain).step
        (cfg service second retain .invalidPlan matrix saved moved [] [])
        (cfg service second retain .planRewind matrix saved [] [] []) (moved.length+1) := by
      simpa only [slots, update_context] using
        clear_step service second retain .context .invalidPlan .planRewind rfl (slots matrix saved moved [] [])
    have whole := ((scan.append (ExactRun.one fail)).append drop).append
      (plan_transfer service second retain matrix saved [])
    simp only [selectedPlan, h]
    rw [form]
    refine Within.mono service second retain (Within.exact service second retain whole) ?_
    rw [tagged_length]
    have hm : moved.length ≤ pre.length := by cases second <;> simp [moved]
    simp only [List.length_nil]
    omega
  | some p =>
    rcases p with ⟨left, right⟩
    have form := field_split h
    have size : context.length = 2*left.length+1+right.length :=
      (congrArg List.length form).trans (TopicsUA.CSP.separatePair_length _ _)
    have scan := pick_prefix service second retain left (false::right) matrix saved []
    change ExactRun _ (cfg service second retain .pick matrix saved [] [] (separatePair (left,right))) _ _ at scan
    rw [← form] at scan
    cases second
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at scan
      have exit : (tm service false retain).step
          (cfg service false retain .pick matrix saved left.reverse [] (false :: right)) =
          some (cfg service false retain .dropSecond matrix saved left.reverse [] right) := by adapter_step
      have skip : ExactRun (tm service false retain).step
          (cfg service false retain .dropSecond matrix saved left.reverse [] right)
          (cfg service false retain .planRewind matrix saved left.reverse [] []) (right.length + 1) := by
        simpa only [slots, update_temp] using clear_step service false retain .temp .dropSecond .planRewind
          rfl (slots matrix saved left.reverse [] right)
      have move := plan_transfer service false retain matrix saved left.reverse
      simp only [List.reverse_reverse, List.length_reverse] at move
      simp only [selectedPlan, h, Bool.false_eq_true, ↓reduceIte]
      exact Within.mono service false retain
        (Within.exact service false retain (((scan.append (ExactRun.one exit)).append skip).append move))
        (by omega)
    · simp only [↓reduceIte, List.nil_append] at scan
      have exit : (tm service true retain).step
          (cfg service true retain .pick matrix saved [] [] (false :: right)) =
          some (cfg service true retain .copySecond matrix saved [] [] right) := by adapter_step
      have copy : ExactRun (tm service true retain).step
          (cfg service true retain .copySecond matrix saved [] [] right)
          (cfg service true retain .planRewind matrix saved right.reverse [] []) (right.length + 1) := by
        simpa only [slots, update_temp, update_context, List.append_nil] using
          transfer_run service true retain .temp .context (by decide) .copySecond .planRewind
            rfl (slots matrix saved [] [] right)
      have move := plan_transfer service true retain matrix saved right.reverse
      simp only [List.reverse_reverse, List.length_reverse] at move
      simp only [selectedPlan, h, ↓reduceIte]
      exact Within.mono service true retain
        (Within.exact service true retain (((scan.append (ExactRun.one exit)).append copy).append move))
        (by omega)

private theorem afterCall_run (result saved : Word) :
    Within service second retain (cfg service second retain .afterCall result saved [] [] [])
      (haltList (tm service second retain)
        (if retain then separatePair (saved.reverse, result) else result))
      (saved.length + 3) := by
  cases retain
  · have start : (tm service second false).step
      (cfg service second false .afterCall result saved [] [] []) =
      some (cfg service second false .clearSaved result saved [] [] []) := by adapter_step
    have clear : ExactRun (tm service second false).step
        (cfg service second false .clearSaved result saved [] [] [])
        (cfg service second false .finish result [] [] [] []) (saved.length + 1) := by
      simpa only [slots, update_saved] using
        clear_step service second false .saved .clearSaved .finish rfl (slots result saved [] [] [])
    exact Within.mono service second false
      (Within.exact service second false
        (((ExactRun.one start).append clear).append (ExactRun.one (finish service second false result))))
      (by omega)
  · have start : (tm service second true).step
      (cfg service second true .afterCall result saved [] [] []) =
      some (cfg service second true .prepend (false :: result) saved [] [] []) := by adapter_step
    have put := prepend_run service second true (false :: result) saved
    exact Within.mono service second true
      (Within.exact service second true
        (((ExactRun.one start).append put).append
          (ExactRun.one (finish service second true (separatePair (saved.reverse, result))))))
      (by omega)

private theorem service_run (matrix saved plan : Word) :
    let input := separatePair (matrix, plan)
    let out := f input
    Within service second retain (cfg service second retain .separator matrix saved [] plan [])
      (haltList (tm service second retain)
        (if retain then separatePair (saved.reverse, out) else out))
      (8*matrix.length+2*plan.length+2*out.length+service.work input+saved.length+15) := by
  intro input out
  have start : (tm service second retain).step
      (cfg service second retain .separator matrix saved [] plan []) =
      some (cfg service second retain .matrix matrix saved [] (false :: plan) []) := by adapter_step
  let taggedMatrix := matrix.flatMap (fun b => [true, b])
  have ht : taggedMatrix.length = 2 * matrix.length := by simpa [tagged, taggedMatrix] using tagged_length matrix []
  have build := matrix_prefix service second retain matrix saved (false :: plan) []
  change ExactRun _ _ (cfg service second retain .matrixRewind [] saved [] (false :: plan)
    (taggedMatrix.reverse ++ [])) _ at build
  simp only [List.append_nil] at build
  have transfer := transfer_run service second retain .temp .arg (by decide) .matrixRewind .call rfl
    (slots [] saved [] (false :: plan) taggedMatrix.reverse)
  simp only [slots, update_temp, update_arg, List.reverse_reverse, List.length_reverse, ht] at transfer
  change ExactRun _ _ (cfg service second retain .call [] saved [] input []) _ at transfer
  have native := (service.code.outputsFun input).evals_in_steps
  change ExactRun ((banks service ()).tm.step)
    (initList (banks service ()).tm (input.map (banks service ()).inputAlphabet.symm))
    (haltList (banks service ()).tm (out.map (banks service ()).outputAlphabet.symm))
    (service.work input) at native
  have called := call_exact (banks service) (driver service second retain) () .arg .main
    .call .afterCall rfl (slots [] saved [] input []) rfl out native
  simp only [update_arg, update_main, slots, List.append_nil] at called
  have localRun := (((ExactRun.one start).append build).append transfer).append called
  have close := afterCall_run service second retain out saved
  refine Within.mono service second retain
    (Within.append service second retain (Within.exact service second retain localRun) close) ?_
  have hlen : input.length = 2*matrix.length+1+plan.length := TopicsUA.CSP.separatePair_length _ _
  omega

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

private theorem native_run (size : Polynomial Nat) (bound : ∀ input, (f input).length ≤ size.eval input.length)
    (input : Word) :
    Within service second retain
      (initList (tm service second retain) input) (haltList (tm service second retain) (runWord second retain f input))
      (20*input.length+30+2*size.eval (2*input.length+1)+service.code.time.eval (2*input.length+1)) := by
  rw [init_eq]
  cases h : MatrixLookup.field input with
  | none =>
    obtain ⟨pre, last, form, hlast⟩ := field_fail h
    have scan := outer_prefix service second retain pre last [] []
    simp only [List.append_nil] at scan
    have fail : (tm service second retain).step (cfg service second retain .outer last pre.reverse pre.reverse [] []) =
        some (cfg service second retain .clearContext [] pre.reverse pre.reverse [] []) := by
      rcases hlast with rfl | rfl <;> adapter_step
    have clearCtx : ExactRun (tm service second retain).step
        (cfg service second retain .clearContext [] pre.reverse pre.reverse [] [])
        (cfg service second retain .clearSaved [] pre.reverse [] [] []) (pre.length+1) := by
      simpa only [slots, update_context, List.length_reverse] using
        clear_step service second retain .context .clearContext .clearSaved rfl
          (slots [] pre.reverse pre.reverse [] [])
    have clearSaved : ExactRun (tm service second retain).step
        (cfg service second retain .clearSaved [] pre.reverse [] [] [])
        (cfg service second retain .finish [] [] [] [] []) (pre.length+1) := by
      simpa only [slots, update_saved, List.length_reverse] using
        clear_step service second retain .saved .clearSaved .finish rfl (slots [] pre.reverse [] [] [])
    have native := ((((scan.append (ExactRun.one fail)).append clearCtx).append clearSaved).append
      (ExactRun.one (finish service second retain [])))
    simp only [runWord, h]
    rw [form, tagged_length]
    exact Within.mono service second retain (Within.exact service second retain native) (by omega)
  | some p =>
    obtain ⟨context, matrix⟩ := p
    have form := field_split h
    have inLen : input.length = 2*context.length+1+matrix.length :=
      (congrArg List.length form).trans (TopicsUA.CSP.separatePair_length _ _)
    have scan := outer_prefix service second retain context (false :: matrix) [] []
    change ExactRun _ (cfg service second retain .outer (separatePair (context, matrix)) [] [] [] []) _ _ at scan
    rw [← form] at scan
    simp only [List.append_nil] at scan
    have parsed : (tm service second retain).step
        (cfg service second retain .outer (false :: matrix) context.reverse context.reverse [] []) =
        some (cfg service second retain .contextRewind matrix context.reverse context.reverse [] []) := by adapter_step
    have reverseCtx := transfer_run service second retain .context .temp (by decide) .contextRewind .pick rfl
      (slots matrix context.reverse context.reverse [] [])
    simp only [slots, update_context, update_temp, List.reverse_reverse, List.append_nil, List.length_reverse] at reverseCtx
    have opening := (scan.append (ExactRun.one parsed)).append reverseCtx
    let plan := selectedPlan second context
    have pick := pick_run service second retain matrix context.reverse context
    have execution := service_run service second retain matrix context.reverse plan
    simp only [List.reverse_reverse, List.length_reverse] at execution
    have whole := Within.append service second retain
      (Within.append service second retain (Within.exact service second retain opening) pick) execution
    let encoded := separatePair (matrix, plan)
    have planLen : plan.length ≤ context.length := selectedPlan_length second context
    have argLen : encoded.length ≤ 2*input.length+1 := by
      rw [show encoded.length = 2*matrix.length+1+plan.length from TopicsUA.CSP.separatePair_length _ _]
      omega
    have sizeBound : (f encoded).length ≤ size.eval (2*input.length+1) :=
      (bound encoded).trans (eval_mono size argLen)
    have timeBound : service.work encoded ≤ service.code.time.eval (2*input.length+1) :=
      (service.code.outputsFun encoded).steps_le_m.trans (eval_mono service.code.time argLen)
    simp only [runWord, h]
    exact Within.mono service second retain whole (by
      change _ + (8*matrix.length+2*plan.length+2*(f encoded).length+
        service.work encoded+context.length+15) ≤ _
      omega)

/-- Adapt a verified matrix-first service to a context-first state. The
selector picks the sweep or finish plan. A retaining call copies the
original context for the next iteration. -/
noncomputable def routine (size : Polynomial Nat)
    (bound : ∀ input, (f input).length ≤ size.eval input.length) :
    WordRoutine id id (runWord second retain f) where
  code := {
    tm := tm service second retain
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 20*Polynomial.X+30+2*size.comp (2*Polynomial.X+1)+service.code.time.comp (2*Polynomial.X+1)
    outputsFun := fun input => {
      steps := Classical.choose (native_run service second retain size bound input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (native_run service second retain size bound input)).2
      steps_le_m := by
        simpa only [id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_one] using
          (Classical.choose_spec (native_run service second retain size bound input)).1
    }
  }
  finiteAlphabet := Classical.choice (machine_finiteAlphabet (banks service)
    (driver service second retain) .main .main .outer)

def onPair (second : Bool) (f : Word → Word) (arg : Word × Word) : Word :=
  f (separatePair (arg.2, selectedPlan second arg.1))

noncomputable def pairRoutine (size : Polynomial Nat)
    (bound : ∀ input, (f input).length ≤ size.eval input.length) :
    WordRoutine separatePair id (onPair second f) where
  code := {
    (routine service second false size bound).code with
    outputsFun := fun input => by
      obtain ⟨context, matrix⟩ := input
      simpa only [id_eq, runWord_pair, Bool.false_eq_true, ↓reduceIte, onPair] using
        (routine service second false size bound).code.outputsFun (separatePair (context, matrix))
  }
  finiteAlphabet := (routine service second false size bound).finiteAlphabet

end ContextAdapter

section NativePrepared

open OracleDriver (WordRoutine)

def sweepPrepared : Word × Word → Word :=
  ContextAdapter.onPair false MatrixLookup.sweepWord

noncomputable def sweepPreparedRoutine : WordRoutine separatePair id sweepPrepared :=
  ContextAdapter.pairRoutine MatrixLookup.sweepRoutine false Polynomial.X
    (fun input => by simpa using MatrixLookup.sweepWord_length input)

def retainSweep : Word → Word :=
  ContextAdapter.runWord false true MatrixLookup.sweepWord

noncomputable def retainSweepRoutine : WordRoutine id id retainSweep :=
  ContextAdapter.routine MatrixLookup.sweepRoutine false true Polynomial.X
    (fun input => by simpa using MatrixLookup.sweepWord_length input)

private theorem sweepPlan_output_length (context matrix : Word) :
    (sweepPrepared (context, matrix)).length ≤ context.length := by
  unfold sweepPrepared ContextAdapter.onPair MatrixLookup.sweepWord
  simp only [MatrixLookup.runWord_pair]
  exact (PairSweepStream.sweepBits_length _).trans
    ((MatrixLookup.materialize_length _ _).trans (ContextAdapter.selectedPlan_length _ _))

theorem retainSweep_iterate (context matrix : Word) (fuel : Nat) :
    retainSweep^[fuel] (separatePair (context, matrix)) =
      separatePair (context, (fun values => sweepPrepared (context, values))^[fuel] matrix) := by
  induction fuel generalizing matrix with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [show retainSweep (separatePair (context, matrix)) =
      separatePair (context, sweepPrepared (context, matrix)) by
        simp [retainSweep, sweepPrepared, ContextAdapter.onPair]]
    exact ih _

theorem retainSweep_iterate_length (input : Word) (fuel : Nat) :
    (retainSweep^[fuel] input).length ≤ 2 * input.length + 1 := by
  cases fuel with
  | zero => simp; omega
  | succ fuel =>
    cases eq : MatrixLookup.field input with
    | none =>
      rw [Function.iterate_succ_apply, show retainSweep input = [] by
        simp only [retainSweep, ContextAdapter.runWord, eq]]
      have fixed : retainSweep [] = [] := rfl
      rw [Function.iterate_fixed fixed]
      simp
    | some p =>
      obtain ⟨context, matrix⟩ := p
      have packed := ContextAdapter.field_split eq
      rw [packed, retainSweep_iterate, Function.iterate_succ_apply', separatePair_length,
        separatePair_length]
      have bound := sweepPlan_output_length context
        ((fun values => sweepPrepared (context, values))^[fuel] matrix)
      omega

/-- When the static plans and starting matrix are supplied, every sweep
and the bounded loop are installed in the finite-alphabet model. -/
noncomputable def settlePreparedRoutine :
    WordRoutine UnaryIteration.argument id (fun p : Nat × Word => retainSweep^[p.1] p.2) :=
  UnaryIteration.routineWithBound retainSweepRoutine (2 * Polynomial.X + 1)
    (fun p fuel _ => by
      have width := retainSweep_iterate_length p.2 fuel
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, UnaryIteration.argument_length]
      omega)

end NativePrepared


namespace PreparedFormat

open TimeModelSpec (Word unary separatePair)
open OracleDriver (ExactRun WordRoutine)
open PairPropagationWordsSpec (Prepared preparedWord)
open Turing Turing.TM2.Stmt

def argument (p : Nat × Word) : Word := unary p.1 ++ p.2

def branchWord (out : Bool × (Nat × Word)) : Word :=
  if out.1 then true :: argument out.2 else [false, false]

def format (p : Prepared) : Bool × (Nat × Word) :=
  (!p.invalid, p.fuel, separatePair (p.context, p.initial))

theorem branchWord_format (p : Prepared) :
    branchWord (format p) =
      if p.invalid then [false, false]
      else true :: unary p.fuel ++ separatePair (p.context, p.initial) := by
  cases p
  rename_i invalid active initial fuel context
  cases invalid <;> rfl

private inductive Stack | input | initial | fuel | temp | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .initial, .fuel, .temp, .output}, fun k => by cases k <;> simp⟩

private inductive Phase
  | start | active | initial | fuel | context | restoreInitial | emitDelim
  | prependContext | prependFuel | clearReject | finish
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.start, .active, .initial, .fuel, .context, .restoreInitial, .emitDelim,
    .prependContext, .prependFuel, .clearReject, .finish}, fun p => by cases p <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)

private def get (src : Stack) (read : Bool → Stmt) (eof : Stmt) : Stmt :=
  pop src (fun _ b => b)
    (branch Option.isSome (branch (fun b => b.getD false) (read true) (read false)) eof)

private def put (dst : Stack) (b : Bool) (next : Stmt) : Stmt :=
  push dst (fun _ => b) next

private def scan (phase next : Phase) (dst : Option Stack) : Stmt :=
  get .input (fun tag =>
    if tag then get .input (fun b =>
      match dst with
      | some stack => put stack b (jump phase)
      | none => jump phase) (jump .finish)
    else jump next) (jump .finish)

private def program : Phase → Stmt
  | .start => get .input (fun invalid => jump (if invalid then .clearReject else .active))
      (jump .finish)
  | .active => scan .active .initial none
  | .initial => scan .initial .fuel (some .initial)
  | .fuel => scan .fuel .context (some .fuel)
  | .context => get .input (fun b => put .temp b (jump .context)) (jump .restoreInitial)
  | .restoreInitial => get .initial (fun b => put .output b (jump .restoreInitial)) (jump .emitDelim)
  | .emitDelim => put .output false (jump .prependContext)
  | .prependContext => get .temp
      (fun b => put .output b (put .output true (jump .prependContext))) (jump .prependFuel)
  | .prependFuel => get .fuel (fun b => put .output b (jump .prependFuel))
      (put .output true (jump .finish))
  | .clearReject => get .input (fun _ => jump .clearReject)
      (put .output false (put .output false (jump .finish)))
  | .finish => halt

private abbrev tm : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .start
  σ := Option Bool
  initialState := none
  m := program

private def words (input initial fuel temp output : Word) : Stack → Word
  | .input => input
  | .initial => initial
  | .fuel => fuel
  | .temp => temp
  | .output => output

@[simp] private theorem update_input (i a f t o x : Word) :
    Function.update (words i a f t o) Stack.input x = words x a f t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_initial (i a f t o x : Word) :
    Function.update (words i a f t o) Stack.initial x = words i x f t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_fuel (i a f t o x : Word) :
    Function.update (words i a f t o) Stack.fuel x = words i a x t o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_temp (i a f t o x : Word) :
    Function.update (words i a f t o) Stack.temp x = words i a f x o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i a f t o x : Word) :
    Function.update (words i a f t o) Stack.output x = words i a f t x := by
  funext k
  cases k <;> rfl

private def atCfg (phase : Option Phase) (input initial fuel temp output : Word) : tm.Cfg :=
  ⟨phase, none, words input initial fuel temp output⟩

private abbrev cfg (phase : Phase) (input initial fuel temp output : Word) : tm.Cfg :=
  atCfg (some phase) input initial fuel temp output

private theorem init_eq (input : Word) : initList tm input = cfg .start input [] [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (output : Word) : haltList tm output = atCfg none [] [] [] [] output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

local macro "format_step" : tactic =>
  `(tactic| simp [tm, FinTM2.step, TM2.step, TM2.stepAux, atCfg, cfg, program, get, put, scan, jump, words] <;> rfl)

private theorem finish (output : Word) :
    tm.step (cfg .finish [] [] [] [] output) = some (haltList tm output) := by
  rw [halt_eq]
  rfl

private theorem reject_run (input : Word) :
    ExactRun tm.step (cfg .clearReject input [] [] [] [])
      (haltList tm [false, false]) (input.length+2) := by
  induction input with
  | nil =>
    have he : tm.step (cfg .clearReject [] [] [] [] []) =
        some (cfg .finish [] [] [] [] [false, false]) := by format_step
    exact (ExactRun.one he).append (ExactRun.one (finish [false, false]))
  | cons b tail ih =>
    have step : tm.step (cfg .clearReject (b :: tail) [] [] [] []) =
        some (cfg .clearReject tail [] [] [] []) := by cases b <;> format_step
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (ExactRun.one step).append ih

private theorem separate_cons (b : Bool) (bits tail : Word) :
    separatePair (b :: bits, tail) = true :: b :: separatePair (bits, tail) := rfl

private theorem active_run (active tail : Word) :
    ExactRun tm.step (cfg .active (separatePair (active, tail)) [] [] [] [])
      (cfg .initial tail [] [] [] []) (active.length+1) := by
  induction active with
  | nil => exact ExactRun.one (by format_step)
  | cons b rest ih =>
    have step : tm.step (cfg .active (true :: b :: separatePair (rest, tail)) [] [] [] []) =
        some (cfg .active (separatePair (rest, tail)) [] [] [] []) := by cases b <;> format_step
    simpa only [separate_cons, List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (ExactRun.one step).append ih

private theorem initial_run (matrix tail saved : Word) :
    ExactRun tm.step (cfg .initial (separatePair (matrix, tail)) saved [] [] [])
      (cfg .fuel tail (matrix.reverse ++ saved) [] [] []) (matrix.length+1) := by
  induction matrix generalizing saved with
  | nil => exact ExactRun.one (by format_step)
  | cons b rest ih =>
    have step : tm.step (cfg .initial (true :: b :: separatePair (rest, tail)) saved [] [] []) =
        some (cfg .initial (separatePair (rest, tail)) (b :: saved) [] [] []) := by
      cases b <;> format_step
    simpa only [separate_cons, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (ExactRun.one step).append (ih (b :: saved))

private theorem fuel_run (initial fuel tail saved : Word) :
    ExactRun tm.step (cfg .fuel (separatePair (fuel, tail)) initial saved [] [])
      (cfg .context tail initial (fuel.reverse ++ saved) [] []) (fuel.length+1) := by
  induction fuel generalizing saved with
  | nil => exact ExactRun.one (by format_step)
  | cons b rest ih =>
    have step : tm.step (cfg .fuel (true :: b :: separatePair (rest, tail)) initial saved [] []) =
        some (cfg .fuel (separatePair (rest, tail)) initial (b :: saved) [] []) := by
      cases b <;> format_step
    simpa only [separate_cons, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (ExactRun.one step).append (ih (b :: saved))

private theorem context_run (initial fuel context temp : Word) :
    ExactRun tm.step (cfg .context context initial fuel temp [])
      (cfg .restoreInitial [] initial fuel (context.reverse ++ temp) []) (context.length+1) := by
  induction context generalizing temp with
  | nil => exact ExactRun.one (by format_step)
  | cons b rest ih =>
    have step : tm.step (cfg .context (b :: rest) initial fuel temp []) =
        some (cfg .context rest initial fuel (b :: temp) []) := by cases b <;> format_step
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (ExactRun.one step).append (ih (b :: temp))

private theorem restoreInitial_run (initial fuel context output : Word) :
    ExactRun tm.step (cfg .restoreInitial [] initial fuel context output)
      (cfg .emitDelim [] [] fuel context (initial.reverse ++ output)) (initial.length+1) := by
  induction initial generalizing output with
  | nil => exact ExactRun.one (by format_step)
  | cons b rest ih =>
    have step : tm.step (cfg .restoreInitial [] (b :: rest) fuel context output) =
        some (cfg .restoreInitial [] rest fuel context (b :: output)) := by cases b <;> format_step
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (ExactRun.one step).append (ih (b :: output))

private theorem prependContext_run (fuel context output : Word) :
    ExactRun tm.step (cfg .prependContext [] [] fuel context output)
      (cfg .prependFuel [] [] fuel [] (context.reverse.flatMap (fun b => [true,b]) ++ output))
      (context.length+1) := by
  induction context generalizing output with
  | nil => exact ExactRun.one (by format_step)
  | cons b rest ih =>
    have step : tm.step (cfg .prependContext [] [] fuel (b :: rest) output) =
        some (cfg .prependContext [] [] fuel rest (true :: b :: output)) := by cases b <;> format_step
    simpa only [List.length_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (ExactRun.one step).append (ih (true :: b :: output))

private theorem prependFuel_run (fuel output : Word) :
    ExactRun tm.step (cfg .prependFuel [] [] fuel [] output)
      (haltList tm (true :: (fuel.reverse ++ output))) (fuel.length+2) := by
  induction fuel generalizing output with
  | nil =>
    have he : tm.step (cfg .prependFuel [] [] [] [] output) =
        some (cfg .finish [] [] [] [] (true :: output)) := by format_step
    exact (ExactRun.one he).append (ExactRun.one (finish (true :: output)))
  | cons b rest ih =>
    have step : tm.step (cfg .prependFuel [] [] (b :: rest) [] output) =
        some (cfg .prependFuel [] [] rest [] (b :: output)) := by cases b <;> format_step
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (ExactRun.one step).append (ih (b :: output))

private theorem runs (p : Prepared) :
    ∃ ticks ≤ 4*(preparedWord p).length+15,
      ExactRun tm.step (initList tm (preparedWord p)) (haltList tm (branchWord (format p))) ticks := by
  obtain ⟨invalid, active, initial, fuel, context⟩ := p
  let tailFuel := separatePair (unary fuel, context)
  let tailInitial := separatePair (initial, tailFuel)
  let inc := separatePair (active, tailInitial)
  rw [init_eq, branchWord_format]
  cases invalid
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have start : tm.step (cfg .start (false :: inc) [] [] [] []) =
        some (cfg .active inc [] [] [] []) := by format_step
    have active := active_run active tailInitial
    have read := initial_run initial tailFuel []
    simp only [List.append_nil] at read
    have count := fuel_run initial.reverse (unary fuel) context []
    simp only [List.append_nil] at count
    have collect := context_run initial.reverse (unary fuel).reverse context []
    simp only [List.append_nil] at collect
    have restore := restoreInitial_run initial.reverse (unary fuel).reverse context.reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at restore
    have delimiter : tm.step (cfg .emitDelim [] [] (unary fuel).reverse context.reverse initial) =
        some (cfg .prependContext [] [] (unary fuel).reverse context.reverse (false :: initial)) := by
      format_step
    have prependCtx := prependContext_run (unary fuel).reverse context.reverse (false :: initial)
    simp only [List.reverse_reverse, List.length_reverse] at prependCtx
    have prependFuel := prependFuel_run (unary fuel).reverse (separatePair (context, initial))
    simp only [List.reverse_reverse, List.length_reverse] at prependFuel
    have prefixRun := (ExactRun.one start).append active
    have reading := (prefixRun.append read).append count
    have stacking := (reading.append collect).append restore
    have writing := (stacking.append (ExactRun.one delimiter)).append prependCtx
    have run := writing.append prependFuel
    refine ⟨_, ?_, run⟩
    simp only [preparedWord, List.length_cons, TopicsUA.CSP.separatePair_length]
    omega
  · simp only [ite_true]
    have start : tm.step (cfg .start (true :: inc) [] [] [] []) =
        some (cfg .clearReject inc [] [] [] []) := by format_step
    refine ⟨_, ?_, (ExactRun.one start).append (reject_run inc)⟩
    change _ ≤ 4*(true :: inc).length+15
    simp only [List.length_cons]
    omega

/-- Reformat every prepared record for the branch dispatcher and unary
iterator. The active bits are visited and skipped. -/
noncomputable def routine : WordRoutine preparedWord branchWord format where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4*Polynomial.X+15
    outputsFun := fun p => {
      steps := Classical.choose (runs p)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs p)).2
      steps_le_m := by simpa using (Classical.choose_spec (runs p)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end PreparedFormat

namespace PreparedFormat

open TimeModelSpec (Word)
open OracleDriver Turing Turing.TM2.Stmt
open Function (update)

def branchResult (f : Nat × Word → Word) (p : Bool × (Nat × Word)) : Word :=
  if p.1 then f p.2 else [false, false]

namespace BranchMachine

private inductive Phase | choose | run | reject | finish
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.choose, .run, .reject, .finish}, fun p => by cases p <;> simp⟩

variable {f : Nat × Word → Word} (service : WordRoutine argument id f)

private def banks : Unit → Routine := fun _ => service.bank

private def driver : Phase → OracleDriver.Stmt (K := Unit) (L := Phase) (banks service)
  | .choose => pop (wordStack (banks service) ()) (remember (banks service)) <|
      branch (fun st => st.1.getD false)
        (load (fun st => remember (banks service) st none) (goto fun _ => .inl .run))
        (load (fun st => remember (banks service) st none) (goto fun _ => .inl .reject))
  | .run => enterCall (banks service) .run () () () .finish
  | .reject => pop (wordStack (banks service) ()) (remember (banks service)) <|
      push (wordStack (banks service) ()) (fun _ => false) <|
      push (wordStack (banks service) ()) (fun _ => false) <|
      load (fun st => remember (banks service) st none) (goto fun _ => .inl .finish)
  | .finish => halt

private abbrev tm : FinTM2 :=
  machine (banks service) (driver service) () () .choose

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

private theorem change_word (a b : Word) :
    update (joinedWords (banks service) (words a)) (wordStack (banks service) ()) b =
      joinedWords (banks service) (words b) := by
  funext k
  cases k with
  | inl j =>
    cases j with
    | none => simp [joinedWords, words]
    | some a => cases a; simp [joinedWords, words]
  | inr j => simp [joinedWords]

private theorem init_eq (word : Word) :
    initList (tm service) word = quiet (banks service) .choose (words word) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k; rfl
  | inr k => rfl

private theorem halt_eq (word : Word) :
    haltList (tm service) word =
      (⟨none, initialStore (banks service), joinedWords (banks service) (words word)⟩ :
        (tm service).Cfg) := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => cases k with
    | none => rfl
    | some k => cases k; rfl
  | inr k => rfl

private theorem halt_step (word : Word) :
    (tm service).step (quiet (banks service) .finish (words word)) =
      some (haltList (tm service) word) := by
  rw [halt_eq]
  rfl

local macro "branch_step" : tactic =>
  `(tactic| simp [tm, FinTM2.step, machine, TM2.step, quiet, driver, link, TM2.stepAux,
    joinedWords_word, words, remember, change_word, initialStore] <;> rfl)

private theorem choose_true (payload : Word) :
    (tm service).step (quiet (banks service) .choose (words (true :: payload))) =
      some (quiet (banks service) .run (words payload)) := by
  branch_step

private theorem choose_false :
    (tm service).step (quiet (banks service) .choose (words [false, false])) =
      some (quiet (banks service) .reject (words [false])) := by
  branch_step

private theorem reject_step :
    (tm service).step (quiet (banks service) .reject (words [false])) =
      some (quiet (banks service) .finish (words [false, false])) := by
  branch_step

private theorem run_true (p : Nat × Word) :
    ExactRun (tm service).step (initList (tm service) (true :: argument p))
      (haltList (tm service) (f p))
      (OracleDriverSpec.callCost (argument p) (f p) (service.work p) + 2) := by
  have hr := (service.code.outputsFun p).evals_in_steps
  change ExactRun ((banks service ()).tm.step)
    (initList (banks service ()).tm ((argument p).map (banks service ()).inputAlphabet.symm))
    (haltList (banks service ()).tm ((f p).map (banks service ()).outputAlphabet.symm))
    (service.work p) at hr
  have called := call_exact (banks service) (driver service) () () () .run .finish
    rfl (words (argument p)) rfl (f p) hr
  rw [update_words] at called
  rw [init_eq]
  have run := ((ExactRun.one (choose_true service (argument p))).append called).append
    (ExactRun.one (halt_step service _))
  change ExactRun (tm service).step (quiet (banks service) .choose (words (true :: argument p)))
    (haltList (tm service) (f p))
    (1 + (2 * ((argument p).length + 1) + service.work p + 2 * ((f p).length + 1)) + 1) at run
  have eq : 1 + (2 * ((argument p).length + 1) + service.work p + 2 * ((f p).length + 1)) + 1 =
      OracleDriverSpec.callCost (argument p) (f p) (service.work p) + 2 := by
    simp only [OracleDriverSpec.callCost]
    omega
  rw [eq] at run
  exact run

private theorem run_false :
    ExactRun (tm service).step (initList (tm service) [false, false])
      (haltList (tm service) [false, false]) 3 := by
  rw [init_eq]
  exact ((ExactRun.one (choose_false service)).append (ExactRun.one (reject_step service))).append
    (ExactRun.one (halt_step service _))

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

/-- Run the installed settle-and-classify service on a valid prepared
record. On the bad-input branch, the encoded rejection is already complete. -/
noncomputable def branchRoutine (size : Polynomial Nat)
    (bounded : ∀ p, (f p).length ≤ size.eval (argument p).length) :
    WordRoutine branchWord id (branchResult f) where
  code := {
    tm := tm service
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + 2 * size + service.code.time + 9
    outputsFun := fun p => by
      obtain ⟨tag, payload⟩ := p
      cases tag
      · exact {
          steps := 3
          evals_in_steps := run_false service
          steps_le_m := by
            change 3 ≤ (2 * Polynomial.X + 2 * size + service.code.time + 9).eval 2
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
            omega
        }
      · exact {
          steps := OracleDriverSpec.callCost (argument payload) (f payload) (service.work payload) + 2
          evals_in_steps := by
            simp only [branchWord, branchResult, ↓reduceIte, Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
            exact run_true service payload
          steps_le_m := by
            let n := (argument payload).length
            have hs : (f payload).length ≤ size.eval (n+1) :=
              (bounded payload).trans (eval_mono size (Nat.le_succ n))
            have ht : service.work payload ≤ service.code.time.eval (n+1) :=
              (service.code.outputsFun payload).steps_le_m.trans
                (eval_mono service.code.time (Nat.le_succ n))
            change _ ≤ (2 * Polynomial.X + 2 * size + service.code.time + 9).eval (n+1)
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_ofNat, OracleDriverSpec.callCost]
            change 2*(n+1)+service.work payload+2*((f payload).length+1)+2 ≤ _
            omega
        }
    }
  finiteAlphabet :=
    Classical.choice (machine_finiteAlphabet (banks service) (driver service) () () .choose)

end BranchMachine
end PreparedFormat

section Reference

variable {A : Type u} [Fintype A] [LinearOrder A]
variable {m : Nat} {w : (Fin m → A) → A}

/-- Iteration uses the same simultaneous sweep at each step. Once the
recipe encounters a fixed point, all further sweeps give that relation. -/
theorem iterate_matrix (S : Frame.{u,0} w) (active : Finset S.Variable)
    (sweep : Word × Word → Word) (p : Prepared) (P : PairTable S.D)
    (initial : p.initial = matrixWord S P)
    (step : ∀ Q : PairTable S.D,
      sweep (p.context, matrixWord S Q) = matrixWord S (Recipe.sweep active Q))
    (i : Nat) :
    iterate sweep p i = matrixWord S ((Recipe.sweep active)^[i] P) := by
  unfold iterate
  rw [initial]
  clear initial
  induction i generalizing P with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step, ih]

/-- The invalid-input check is performed before using the settled relation. -/
theorem result_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (prepare : Word → Prepared) (sweep finish : Word × Word → Word)
    (p : Prepared) (prepared : prepare (FrameEncodingSpec.frameWord number S) = p)
    (invalid : p.invalid = decide (Recipe.badInput S.tables))
    (initial : p.initial = matrixWord S
      (Recipe.initial S.tables (Recipe.activeVariables S.tables)))
    (fuel : p.fuel = (Recipe.initial S.tables (Recipe.activeVariables S.tables)).card + 1)
    (steps : ∀ P : PairTable S.D,
      sweep (p.context, matrixWord S P) =
        matrixWord S (Recipe.sweep (Recipe.activeVariables S.tables) P))
    (finishExact : ∀ P : PairTable S.D,
      finish (p.context, matrixWord S P) = replyWord number S (classify S P)) :
    result prepare sweep finish (FrameEncodingSpec.frameWord number S) =
      replyWord number S (Recipe.test S.tables) := by
  unfold result Recipe.test
  rw [prepared]
  dsimp only
  rw [invalid]
  by_cases bad : Recipe.badInput S.tables
  · simp [bad, replyWord]
  · simp only [bad, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [iterate_matrix S _ sweep p _ initial steps, fuel,
      ← PairSweepStream.settle_fst_eq_iterate, finishExact]
    rfl

omit [Fintype A] in
/-- A nontrivial sweep deletes a cell, so the recipe's budget always
reaches a stable matrix. -/
theorem settle_fixed (S : Frame.{u,0} w) (active : Finset S.Variable)
    (fuel : Nat) (P : PairTable S.D) (enough : P.card < fuel) :
    Recipe.sweep active (Recipe.settle active fuel P).1 =
      (Recipe.settle active fuel P).1 := by
  induction fuel generalizing P with
  | zero => omega
  | succ fuel ih =>
    rw [Recipe.settle]
    by_cases fixed : Recipe.sweep active P = P
    · simpa only [ite_eq_left fixed] using fixed
    · simp only [ite_eq_right fixed]
      apply ih
      have sub : Recipe.sweep active P ⊆ P := Finset.filter_subset _ _
      have strict := Finset.card_lt_card (ssubset_of_subset_of_ne sub fixed)
      omega

end Reference

/-- One simultaneous sweep using the static index plan of a raw record. -/
def recordSweep (R : FrameRecord) (matrix : Word) : Word :=
  MatrixLookup.sweepWord (separatePair (matrix, MatrixLookup.recordSweepPlanWord R))

/-- Word-level reference for the full pair stage. The input parser and plan
builders are evaluated here as functions on words and finite lists. -/
def recordPairTest (R : FrameRecord) : Word :=
  if recordInvalid R then [false, false]
  else
    let initial := recordInitial R
    let fuel := initial.count true + 1
    recordClassify R ((recordSweep R)^[fuel] initial)

def rawPairTest (input : Word) : Word :=
  match readRecord input with
  | none => [false, false]
  | some R => recordPairTest R

namespace ClassificationStream

open TimeModelSpec (Word unary)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

def domainResult (changed : Bool) (buffer : Word) : Word :=
  if changed then true :: buffer.reverse else [false, true]

/-- The buffer and pending token list are reversed. The number of kept
values is tallied separately from the bits of their unary encodings. -/
def masks (mode : Option Bool) (changed : Bool) (count : Nat) (pending buffer : Word) :
    Word → Word
  | [] => domainResult changed buffer
  | bit :: rest =>
    match mode with
    | some keep =>
      let pending := if keep then bit :: pending else pending
      if bit then masks (some keep) changed count pending buffer rest
      else masks none changed (if keep then count+1 else count) pending buffer rest
    | none =>
      if bit then
        match rest with
        | [] => domainResult changed buffer
        | keep :: tail => masks (some keep) (changed || !keep) count pending buffer tail
      else masks none changed 0 [] (pending ++ (unary count).reverse ++ buffer) rest
termination_by input => input.length

def groupScan (good seen : Bool) (buffer : Word) : Word → Word
  | true :: bit :: rest => groupScan good (seen || bit) buffer rest
  | false :: true :: rest => groupScan (good && seen) false buffer rest
  | false :: false :: rest => if good then masks none false 0 [] buffer rest else [false, false]
  | _ => [false, false]

def headerScan (buffer : Word) : Word → Word
  | true :: rest => headerScan (true :: buffer) rest
  | false :: rest => groupScan true false (false :: buffer) rest
  | [] => [false, false]

def evaluate : Word → Word := headerScan []

private inductive Stack | input | count | pending | scratch | buffer | out
  deriving DecidableEq
private instance : Fintype Stack :=
  ⟨{.input, .count, .pending, .scratch, .buffer, .out}, fun x => by cases x <;> simp⟩
private inductive Result | reject | certify | restrict
  deriving DecidableEq
private instance : Fintype Result :=
  ⟨{.reject, .certify, .restrict}, fun x => by cases x <;> simp⟩
private inductive Phase
  | header
  | groups (good seen : Bool)
  | masks (mode : Option Bool) (changed : Bool)
  | flushCount (changed : Bool)
  | reversePending (changed : Bool)
  | movePending (changed : Bool)
  | clearInput (result : Result)
  | clearCount (result : Result)
  | clearPending (result : Result)
  | clearBuffer (result : Result)
  | output (result : Result)
  deriving DecidableEq, Fintype

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)

private def get (stack : Stack) (read : Bool → Stmt) (eof : Stmt) : Stmt :=
  pop stack (fun _ b => b)
    (branch Option.isSome (branch (fun b => b.getD false) (read true) (read false)) eof)

private def finish (changed : Bool) : Stmt :=
  jump (.clearInput (if changed then .restrict else .certify))

private def program : Phase → Stmt
  | .header => get .input
      (fun bit => push .buffer (fun _ => bit) (jump (if bit then .header else .groups true false)))
      (jump (.clearInput .reject))
  | .groups good seen =>
      let eof := jump (.clearInput .reject)
      get .input (fun fresh => get .input (fun bit =>
        if fresh then jump (.groups good (seen || bit))
        else if bit then jump (.groups (good && seen) false)
        else if good then jump (.masks none false) else eof) eof) eof
  | .masks none changed =>
      get .input (fun marker =>
        if marker then get .input (fun keep => jump (.masks (some keep) (changed || !keep))) (finish changed)
        else jump (.flushCount changed)) (finish changed)
  | .masks (some keep) changed =>
      get .input (fun bit =>
        let again := jump (.masks (if bit then some keep else none) changed)
        if keep then
          push .pending (fun _ => bit) (if bit then again else push .count (fun _ => true) again)
        else again) (finish changed)
  | .flushCount changed =>
      get .count (fun bit => push .buffer (fun _ => bit) (jump (.flushCount changed)))
        (push .buffer (fun _ => false) (jump (.reversePending changed)))
  | .reversePending changed =>
      get .pending (fun bit => push .scratch (fun _ => bit) (jump (.reversePending changed)))
        (jump (.movePending changed))
  | .movePending changed =>
      get .scratch (fun bit => push .buffer (fun _ => bit) (jump (.movePending changed)))
        (jump (.masks none changed))
  | .clearInput r => get .input (fun _ => jump (.clearInput r)) (jump (.clearCount r))
  | .clearCount r => get .count (fun _ => jump (.clearCount r)) (jump (.clearPending r))
  | .clearPending r => get .pending (fun _ => jump (.clearPending r))
      (jump (if r = .restrict then .output r else .clearBuffer r))
  | .clearBuffer r => get .buffer (fun _ => jump (.clearBuffer r)) (jump (.output r))
  | .output .reject => push .out (fun _ => false) (push .out (fun _ => false) (load (fun _ => none) halt))
  | .output .certify => push .out (fun _ => true) (push .out (fun _ => false) (load (fun _ => none) halt))
  | .output .restrict => get .buffer (fun bit => push .out (fun _ => bit) (jump (.output .restrict)))
      (push .out (fun _ => true) (load (fun _ => none) halt))

private abbrev tm : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .out
  Γ _ := Bool
  Λ := Phase
  main := .header
  σ := Option Bool
  initialState := none
  m := program

private def contents (input count pending scratch buffer out : Word) : Stack → Word
  | .input => input
  | .count => count
  | .pending => pending
  | .scratch => scratch
  | .buffer => buffer
  | .out => out

@[simp] private theorem update_input (i c p s b o x : Word) :
    Function.update (contents i c p s b o) Stack.input x = contents x c p s b o := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_count (i c p s b o x : Word) :
    Function.update (contents i c p s b o) Stack.count x = contents i x p s b o := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_pending (i c p s b o x : Word) :
    Function.update (contents i c p s b o) Stack.pending x = contents i c x s b o := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_scratch (i c p s b o x : Word) :
    Function.update (contents i c p s b o) Stack.scratch x = contents i c p x b o := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_buffer (i c p s b o x : Word) :
    Function.update (contents i c p s b o) Stack.buffer x = contents i c p s x o := by
  funext k
  cases k <;> rfl
@[simp] private theorem update_out (i c p s b o x : Word) :
    Function.update (contents i c p s b o) Stack.out x = contents i c p s b x := by
  funext k
  cases k <;> rfl

private def cfg (phase : Option Phase) (input count pending scratch buffer out : Word) : tm.Cfg :=
  ⟨phase, none, contents input count pending scratch buffer out⟩

private def atPhase (phase : Phase) (input count pending scratch buffer out : Word) : tm.Cfg :=
  cfg (some phase) input count pending scratch buffer out

private def done (out : Word) : tm.Cfg :=
  cfg none [] [] [] [] [] out

private theorem init_eq (input : Word) :
    initList tm input = atPhase .header input [] [] [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (output : Word) : haltList tm output = done output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

local macro "machine_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, atPhase, cfg, program, get, jump, finish, contents] <;> rfl)

private theorem output_restrict (buffer out : Word) :
    ExactRun tm.step (atPhase (.output .restrict) [] [] [] [] buffer out)
      (done (true :: (buffer.reverse ++ out))) (buffer.length + 1) := by
  induction buffer generalizing out with
  | nil => exact ExactRun.one (by machine_step)
  | cons bit rest ih =>
    have h : tm.step (atPhase (.output .restrict) [] [] [] [] (bit :: rest) out) =
        some (atPhase (.output .restrict) [] [] [] [] rest (bit :: out)) := by
      cases bit <;> machine_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using (ExactRun.one h).append (ih (bit :: out))

private def resultWord (r : Result) (buffer : Word) : Word :=
  match r with
  | .reject => [false, false]
  | .certify => [false, true]
  | .restrict => true :: buffer.reverse

private theorem clear_buffer (r : Result) (h : r ≠ .restrict) (buffer : Word) :
    ExactRun tm.step (atPhase (.clearBuffer r) [] [] [] [] buffer [])
      (done (resultWord r buffer)) (buffer.length + 2) := by
  induction buffer with
  | nil =>
    have step₁ : tm.step (atPhase (.clearBuffer r) [] [] [] [] [] []) =
        some (atPhase (.output r) [] [] [] [] [] []) := by machine_step
    have step₂ : tm.step (atPhase (.output r) [] [] [] [] [] []) = some (done (resultWord r [])) := by
      cases r <;> simp_all [done, resultWord] <;> machine_step
    exact (ExactRun.one step₁).append (ExactRun.one step₂)
  | cons bit rest ih =>
    have step : tm.step (atPhase (.clearBuffer r) [] [] [] [] (bit::rest) []) =
        some (atPhase (.clearBuffer r) [] [] [] [] rest []) := by cases bit <;> machine_step
    have eq : resultWord r (bit :: rest) = resultWord r rest := by cases r <;> simp_all [resultWord]
    simpa only [eq, List.length_cons, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using
      (ExactRun.one step).append ih

private theorem clear_pending (r : Result) (pending buffer : Word) :
    ∃ t ≤ pending.length + buffer.length + 3,
      ExactRun tm.step (atPhase (.clearPending r) [] [] pending [] buffer []) (done (resultWord r buffer)) t := by
  induction pending with
  | nil =>
    cases r with
    | reject =>
      refine ⟨1 + (buffer.length + 2), by simp; omega, ?_⟩
      exact (ExactRun.one (by machine_step)).append (clear_buffer .reject (by decide) buffer)
    | certify =>
      refine ⟨1 + (buffer.length + 2), by simp; omega, ?_⟩
      exact (ExactRun.one (by machine_step)).append (clear_buffer .certify (by decide) buffer)
    | restrict =>
      refine ⟨1 + (buffer.length + 1), by simp; omega, ?_⟩
      simpa [resultWord] using
        (ExactRun.one (by machine_step)).append (output_restrict buffer [])
  | cons bit rest ih =>
    have step : tm.step (atPhase (.clearPending r) [] [] (bit :: rest) [] buffer []) =
        some (atPhase (.clearPending r) [] [] rest [] buffer []) := by cases bit <;> machine_step
    obtain ⟨t, bound, run⟩ := ih
    exact ⟨1+t, by simp only [List.length_cons]; omega, (ExactRun.one step).append run⟩

private theorem clear_count (r : Result) (count pending buffer : Word) :
    ∃ t ≤ count.length + pending.length + buffer.length + 4,
      ExactRun tm.step (atPhase (.clearCount r) [] count pending [] buffer []) (done (resultWord r buffer)) t := by
  induction count with
  | nil =>
    have step : tm.step (atPhase (.clearCount r) [] [] pending [] buffer []) =
        some (atPhase (.clearPending r) [] [] pending [] buffer []) := by machine_step
    obtain ⟨t, bound, run⟩ := clear_pending r pending buffer
    exact ⟨1+t, by simp only [List.length_nil]; omega, (ExactRun.one step).append run⟩
  | cons bit rest ih =>
    have step : tm.step (atPhase (.clearCount r) [] (bit :: rest) pending [] buffer []) =
        some (atPhase (.clearCount r) [] rest pending [] buffer []) := by cases bit <;> machine_step
    obtain ⟨t, bound, run⟩ := ih
    exact ⟨1+t, by simp only [List.length_cons]; omega, (ExactRun.one step).append run⟩

private theorem clear_input (r : Result) (input count pending buffer : Word) :
    ∃ t ≤ input.length + count.length + pending.length + buffer.length + 5,
      ExactRun tm.step (atPhase (.clearInput r) input count pending [] buffer []) (done (resultWord r buffer)) t := by
  induction input with
  | nil =>
    have step : tm.step (atPhase (.clearInput r) [] count pending [] buffer []) =
        some (atPhase (.clearCount r) [] count pending [] buffer []) := by machine_step
    obtain ⟨t, bound, run⟩ := clear_count r count pending buffer
    exact ⟨1+t, by simp only [List.length_nil]; omega, (ExactRun.one step).append run⟩
  | cons bit rest ih =>
    have step : tm.step (atPhase (.clearInput r) (bit :: rest) count pending [] buffer []) =
        some (atPhase (.clearInput r) rest count pending [] buffer []) := by cases bit <;> machine_step
    obtain ⟨t, bound, run⟩ := ih
    exact ⟨1+t, by simp only [List.length_cons]; omega, (ExactRun.one step).append run⟩

private theorem move_pending (changed : Bool) (input scratch buffer : Word) :
    ExactRun tm.step (atPhase (.movePending changed) input [] [] scratch buffer [])
      (atPhase (.masks none changed) input [] [] [] (scratch.reverse ++ buffer) []) (scratch.length + 1) := by
  induction scratch generalizing buffer with
  | nil => exact ExactRun.one (by machine_step)
  | cons bit rest ih =>
    have step : tm.step (atPhase (.movePending changed) input [] [] (bit :: rest) buffer []) =
        some (atPhase (.movePending changed) input [] [] rest (bit :: buffer) []) := by
      cases bit <;> machine_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using (ExactRun.one step).append (ih (bit :: buffer))

private theorem reverse_pending (changed : Bool) (input pending scratch buffer : Word) :
    ExactRun tm.step (atPhase (.reversePending changed) input [] pending scratch buffer [])
      (atPhase (.movePending changed) input [] [] (pending.reverse ++ scratch) buffer []) (pending.length + 1) := by
  induction pending generalizing scratch with
  | nil => exact ExactRun.one (by machine_step)
  | cons bit rest ih =>
    have step : tm.step (atPhase (.reversePending changed) input [] (bit :: rest) scratch buffer []) =
        some (atPhase (.reversePending changed) input [] rest (bit :: scratch) buffer []) := by
      cases bit <;> machine_step
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using (ExactRun.one step).append (ih (bit :: scratch))

private theorem flush_count (changed : Bool) (input pending buffer : Word) (count : Nat) :
    ExactRun tm.step (atPhase (.flushCount changed) input (List.replicate count true) pending [] buffer [])
      (atPhase (.reversePending changed) input [] pending [] ((unary count).reverse ++ buffer) []) (count + 1) := by
  induction count generalizing buffer with
  | zero =>
    exact ExactRun.one (by change _ = some (atPhase _ _ [] _ [] (false :: buffer) []); machine_step)
  | succ n ih =>
    have step : tm.step (atPhase (.flushCount changed) input (List.replicate (n+1) true) pending [] buffer []) =
        some (atPhase (.flushCount changed) input (List.replicate n true) pending [] (true :: buffer) []) := by
      rw [List.replicate_succ]
      machine_step
    have eq : (unary (n+1)).reverse ++ buffer = (unary n).reverse ++ true :: buffer := by
      simp only [unary, List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc,
        List.nil_append]
    simpa only [eq, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using
      (ExactRun.one step).append (ih (true :: buffer))

private theorem flush_domain (changed : Bool) (input pending buffer : Word) (count : Nat) :
    ExactRun tm.step (atPhase (.flushCount changed) input (List.replicate count true) pending [] buffer [])
      (atPhase (.masks none changed) input [] [] [] (pending ++ (unary count).reverse ++ buffer) [])
      (count + 2 * pending.length + 3) := by
  have f := flush_count changed input pending buffer count
  have r := reverse_pending changed input pending [] ((unary count).reverse ++ buffer)
  rw [List.append_nil] at r
  have t := move_pending changed input pending.reverse ((unary count).reverse ++ buffer)
  rw [List.reverse_reverse, List.length_reverse] at t
  simpa only [List.append_assoc, show count + 1 + (pending.length + 1) + (pending.length + 1) =
    count + 2 * pending.length + 3 by omega] using (f.append r).append t

private theorem finished_from_mask (mode : Option Bool) (changed : Bool) (count : Nat)
    (pending buffer input : Word)
    (step : tm.step (atPhase (.masks mode changed) input (List.replicate count true) pending [] buffer []) =
        some (atPhase (.clearInput (if changed then .restrict else .certify))
          [] (List.replicate count true) pending [] buffer [])) :
    ∃ t ≤ count + pending.length + buffer.length + 6,
      ExactRun tm.step (atPhase (.masks mode changed) input (List.replicate count true) pending [] buffer [])
        (done (domainResult changed buffer)) t := by
  obtain ⟨t, bound, run⟩ := clear_input (if changed then .restrict else .certify) []
    (List.replicate count true) pending buffer
  have eq : resultWord (if changed then .restrict else .certify) buffer = domainResult changed buffer := by
    cases changed <;> rfl
  rw [eq] at run
  exact ⟨1+t, by simp only [List.length_nil, List.length_replicate] at bound; omega,
    (ExactRun.one step).append run⟩

private theorem mask_run (mode : Option Bool) (changed : Bool) (count : Nat)
    (pending buffer input : Word) :
    ∃ t ≤ 7 * input.length + 2 * count + 3 * pending.length + buffer.length + 6,
      ExactRun tm.step (atPhase (.masks mode changed) input (List.replicate count true) pending [] buffer [])
        (done (masks mode changed count pending buffer input)) t := by
  match input with
  | [] =>
    simp only [masks]
    have step : tm.step (atPhase (.masks mode changed) [] (List.replicate count true) pending [] buffer []) =
        some (atPhase (.clearInput (if changed then .restrict else .certify))
          [] (List.replicate count true) pending [] buffer []) := by
      cases mode <;> machine_step
    obtain ⟨t, bound, run⟩ := finished_from_mask mode changed count pending buffer [] step
    exact ⟨t, by omega, run⟩
  | bit :: rest =>
    cases mode with
    | some keep =>
      let nextPending := if keep then bit :: pending else pending
      let nextCount := if !bit && keep then count+1 else count
      let nextMode := if bit then some keep else none
      have step : tm.step (atPhase (.masks (some keep) changed)
          (bit :: rest) (List.replicate count true) pending [] buffer []) =
        some (atPhase (.masks nextMode changed) rest (List.replicate nextCount true) nextPending [] buffer []) := by
        cases bit <;> cases keep <;>
          simp only [nextPending, nextCount, nextMode] <;> machine_step
      obtain ⟨t, bound, run⟩ := mask_run nextMode changed nextCount nextPending buffer rest
      refine ⟨1+t, ?_, ?_⟩
      · cases bit <;> cases keep <;>
          simp only [nextPending, nextCount, Bool.not_false, Bool.not_true, Bool.true_and,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at bound ⊢ <;> omega
      · cases bit <;> cases keep <;>
          simpa [masks, nextPending, nextCount, nextMode] using (ExactRun.one step).append run
    | none =>
      cases bit with
      | false =>
        let nextBuffer := pending ++ (unary count).reverse ++ buffer
        have step : tm.step (atPhase (.masks none changed) (false :: rest) (List.replicate count true)
            pending [] buffer []) = some (atPhase (.flushCount changed)
              rest (List.replicate count true) pending [] buffer []) := by machine_step
        have flush := (ExactRun.one step).append (flush_domain changed rest pending buffer count)
        obtain ⟨t, bound, run⟩ := mask_run none changed 0 [] nextBuffer rest
        refine ⟨1 + (count + 2 * pending.length + 3) + t, ?_, ?_⟩
        · simp only [nextBuffer, List.length_append, List.length_reverse, unary, List.length_replicate,
            List.length_cons, List.length_nil] at bound ⊢
          omega
        · have eq : masks none changed count pending buffer (false :: rest) =
              masks none changed 0 [] nextBuffer rest := by cases rest <;> simp [masks, nextBuffer]
          rw [eq]
          exact flush.append run
      | true =>
        cases rest with
        | nil =>
          have step : tm.step (atPhase (.masks none changed) [true]
              (List.replicate count true) pending [] buffer []) =
              some (atPhase (.clearInput (if changed then .restrict else .certify))
                [] (List.replicate count true) pending [] buffer []) := by machine_step
          obtain ⟨t, bound, run⟩ := finished_from_mask none changed count pending buffer [true] step
          exact ⟨t, by omega, by simpa only [masks, ↓reduceIte] using run⟩
        | cons keep tail =>
          have step : tm.step (atPhase (.masks none changed) (true :: keep :: tail)
              (List.replicate count true) pending [] buffer []) =
            some (atPhase (.masks (some keep) (changed || !keep))
              tail (List.replicate count true) pending [] buffer []) := by
            cases keep <;> machine_step
          obtain ⟨t, bound, run⟩ := mask_run (some keep) (changed || !keep) count pending buffer tail
          exact ⟨1+t, by simp only [List.length_cons]; omega,
            by simpa only [masks, ↓reduceIte] using (ExactRun.one step).append run⟩
termination_by input.length

private theorem group_run (good seen : Bool) (buffer input : Word) :
    ∃ t ≤ 7 * input.length + buffer.length + 7,
      ExactRun tm.step (atPhase (.groups good seen) input [] [] [] buffer [])
        (done (groupScan good seen buffer input)) t := by
  match input with
  | true :: bit :: rest =>
    have step : tm.step (atPhase (.groups good seen) (true :: bit :: rest) [] [] [] buffer []) =
        some (atPhase (.groups good (seen || bit)) rest [] [] [] buffer []) := by
      cases bit <;> machine_step
    obtain ⟨t, bound, run⟩ := group_run good (seen || bit) buffer rest
    exact ⟨1+t, by simp only [List.length_cons]; omega, by simpa only [groupScan] using (ExactRun.one step).append run⟩
  | false :: true :: rest =>
    have step : tm.step (atPhase (.groups good seen) (false :: true :: rest) [] [] [] buffer []) =
        some (atPhase (.groups (good && seen) false) rest [] [] [] buffer []) := by machine_step
    obtain ⟨t, bound, run⟩ := group_run (good && seen) false buffer rest
    exact ⟨1+t, by simp only [List.length_cons]; omega, by simpa only [groupScan] using (ExactRun.one step).append run⟩
  | false :: false :: rest =>
    cases good with
    | true =>
      have step : tm.step (atPhase (.groups true seen) (false :: false :: rest) [] [] [] buffer []) =
          some (atPhase (.masks none false) rest [] [] [] buffer []) := by machine_step
      obtain ⟨t, bound, run⟩ := mask_run none false 0 [] buffer rest
      exact ⟨1+t, by simp only [List.length_cons, List.length_nil] at bound ⊢; omega,
        by simpa only [groupScan, ↓reduceIte] using (ExactRun.one step).append run⟩
    | false =>
      have step : tm.step (atPhase (.groups false seen) (false :: false :: rest) [] [] [] buffer []) =
          some (atPhase (.clearInput .reject) rest [] [] [] buffer []) := by machine_step
      obtain ⟨t, bound, run⟩ := clear_input .reject rest [] [] buffer
      exact ⟨1+t, by simp only [List.length_cons, List.length_nil] at bound ⊢; omega,
        by simpa only [groupScan, Bool.false_eq_true, ↓reduceIte, resultWord] using (ExactRun.one step).append run⟩
  | [] =>
    have step : tm.step (atPhase (.groups good seen) [] [] [] [] buffer []) =
        some (atPhase (.clearInput .reject) [] [] [] [] buffer []) := by machine_step
    obtain ⟨t, bound, run⟩ := clear_input .reject [] [] [] buffer
    exact ⟨1+t, by simp only [List.length_nil] at bound ⊢; omega,
      by simpa only [groupScan, resultWord] using (ExactRun.one step).append run⟩
  | [bit] =>
    have step : tm.step (atPhase (.groups good seen) [bit] [] [] [] buffer []) =
        some (atPhase (.clearInput .reject) [] [] [] [] buffer []) := by cases bit <;> machine_step
    obtain ⟨t, bound, run⟩ := clear_input .reject [] [] [] buffer
    exact ⟨1+t, by simp only [List.length_cons, List.length_nil] at bound ⊢; omega,
      by simpa only [groupScan, resultWord] using (ExactRun.one step).append run⟩
termination_by input.length

private theorem header_run (buffer input : Word) :
    ∃ t ≤ 7 * input.length + buffer.length + 8,
      ExactRun tm.step (atPhase .header input [] [] [] buffer []) (done (headerScan buffer input)) t := by
  induction input generalizing buffer with
  | nil =>
    have step : tm.step (atPhase .header [] [] [] [] buffer []) =
        some (atPhase (.clearInput .reject) [] [] [] [] buffer []) := by machine_step
    obtain ⟨t, bound, run⟩ := clear_input .reject [] [] [] buffer
    exact ⟨1+t, by simp only [List.length_nil] at bound ⊢; omega,
      by simpa only [headerScan, resultWord] using (ExactRun.one step).append run⟩
  | cons bit rest ih =>
    cases bit with
    | true =>
      have step : tm.step (atPhase .header (true :: rest) [] [] [] buffer []) =
          some (atPhase .header rest [] [] [] (true :: buffer) []) := by machine_step
      obtain ⟨t, bound, run⟩ := ih (true :: buffer)
      exact ⟨1+t, by simp only [List.length_cons] at bound ⊢; omega,
        by simpa only [headerScan] using (ExactRun.one step).append run⟩
    | false =>
      have step : tm.step (atPhase .header (false :: rest) [] [] [] buffer []) =
          some (atPhase (.groups true false) rest [] [] [] (false :: buffer) []) := by machine_step
      obtain ⟨t, bound, run⟩ := group_run true false (false :: buffer) rest
      exact ⟨1+t, by simp only [List.length_cons] at bound ⊢; omega,
        by simpa only [headerScan] using (ExactRun.one step).append run⟩

theorem evaluate_run (input : Word) : ∃ t ≤ 7 * input.length + 8,
    ExactRun tm.step (initList tm input) (haltList tm (evaluate input)) t := by
  simpa only [init_eq, halt_eq, evaluate, List.length_nil, Nat.add_zero] using header_run [] input

/-- Actual linear-time classification after the lookup plan has been materialized.
The specification handles every Boolean stream, including incomplete domains. -/
noncomputable def routine : WordRoutine id id evaluate where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 7 * Polynomial.X + 8
    outputsFun := fun input => {
      steps := Classical.choose (evaluate_run input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (evaluate_run input)).2
      steps_le_m := by simpa using (Classical.choose_spec (evaluate_run input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

open TimeModelSpec (Word unary)
open FrameEncodingSpec (writeList)

private theorem headerScan_unary (n : Nat) (buffer tail : Word) :
    headerScan buffer (unary n ++ tail) = groupScan true false ((unary n).reverse ++ buffer) tail := by
  induction n generalizing buffer with
  | zero => simp [unary, headerScan]
  | succ n ih =>
    have up : unary (n+1) = true :: unary n := by simp [unary, List.replicate_succ]
    rw [up, List.cons_append, headerScan, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

def witnessBits (xs : Word) : Word := xs.flatMap fun bit => [true, bit]

private theorem groupScan_witness (good seen : Bool) (buffer : Word) (xs tail : Word) :
    groupScan good seen buffer (witnessBits xs ++ tail) =
      groupScan good (seen || xs.any id) buffer tail := by
  induction xs generalizing seen with
  | nil => simp [witnessBits]
  | cons b bs ih =>
    simp only [witnessBits, List.flatMap_cons, List.cons_append, List.nil_append,
      List.any_cons, id_eq, groupScan] at ih ⊢
    rw [ih, Bool.or_assoc]

def groupBits (gs : List Word) : Word := gs.flatMap fun xs => witnessBits xs ++ [false, true]

private theorem groupScan_groups (good : Bool) (buffer : Word) (gs : List Word) (tail : Word) :
    groupScan good false buffer (groupBits gs ++ tail) =
      groupScan (good && gs.all (fun xs => xs.any id)) false buffer tail := by
  induction gs generalizing good with
  | nil => simp [groupBits]
  | cons g gs ih =>
    simp only [groupBits, List.flatMap_cons, List.append_assoc, groupScan_witness,
      Bool.false_or, List.cons_append, List.nil_append, groupScan, List.all_cons]
    change groupScan (good && g.any id) false buffer (groupBits gs ++ tail) = _
    rw [ih, Bool.and_assoc]

def valueBits (p : Nat × Bool) : Word := [true, p.2] ++ unary p.1

def domainBits (xs : List (Nat × Bool)) : Word := xs.flatMap valueBits ++ [false]

def kept (xs : List (Nat × Bool)) : List Nat := (xs.filter Prod.snd).map Prod.fst

private theorem masks_value (keep changed : Bool) (count n : Nat) (pending buffer tail : Word) :
    masks (some keep) changed count pending buffer (unary n ++ tail) =
      masks none changed (if keep then count+1 else count)
        (if keep then (unary n).reverse ++ pending else pending) buffer tail := by
  induction n generalizing pending with
  | zero =>
    cases keep <;> simp [unary, masks]
  | succ n ih =>
    have up : unary (n+1) = true :: unary n := by simp [unary, List.replicate_succ]
    rw [up, List.cons_append, masks]
    simp only [↓reduceIte]
    rw [ih]
    cases keep <;> simp [List.reverse_cons, List.append_assoc]

private theorem masks_domain (changed : Bool) (count : Nat) (pending buffer tail : Word)
    (xs : List (Nat × Bool)) :
    masks none changed count pending buffer (domainBits xs ++ tail) =
      masks none (changed || !(xs.all Prod.snd)) 0 []
        (((kept xs).flatMap unary).reverse ++ pending ++
          (unary (count + (kept xs).length)).reverse ++ buffer) tail := by
  induction xs generalizing changed count pending with
  | nil =>
    cases tail <;> simp [domainBits, kept, masks, List.append_assoc]
  | cons p ps ih =>
    obtain ⟨n, b⟩ := p
    have bits : domainBits ((n, b) :: ps) ++ tail =
        true :: b :: (unary n ++ (domainBits ps ++ tail)) := by
      simp [domainBits, valueBits, List.flatMap_cons, List.append_assoc]
    rw [bits, masks, ite_eq_left rfl, masks_value]
    cases b <;>
      simp [ih, kept, List.flatMap_cons, List.reverse_append, List.append_assoc, Nat.add_assoc, Nat.add_comm]

def domainsBits (ds : List (List (Nat × Bool))) : Word :=
  ds.flatMap domainBits

private theorem masks_domains (changed : Bool) (buffer : Word) (ds : List (List (Nat × Bool)))
    (tail : Word) :
    masks none changed 0 [] buffer (domainsBits ds ++ tail) =
      masks none (changed || !(ds.all (fun xs => xs.all Prod.snd))) 0 []
        (((ds.map kept).flatMap (writeList unary)).reverse ++ buffer) tail := by
  induction ds generalizing changed buffer with
  | nil => simp [domainsBits]
  | cons d ds ih =>
    simp only [domainsBits, List.flatMap_cons, List.append_assoc]
    rw [masks_domain]
    simp only [List.append_nil, Nat.zero_add]
    change masks none _ 0 [] _ (domainsBits ds ++ tail) = _
    rw [ih]
    simp [writeList, List.flatMap_cons, List.reverse_append, List.append_assoc, Bool.not_and, Bool.or_assoc]

def plannedInput (gs : List Word) (ds : List (List (Nat × Bool))) : Word :=
  unary ds.length ++ groupBits gs ++ [false, false] ++ domainsBits ds

theorem evaluate_plannedInput (gs : List Word) (ds : List (List (Nat × Bool))) :
    evaluate (plannedInput gs ds) =
      if gs.all (fun xs => xs.any id) then
        if ds.all (fun xs => xs.all Prod.snd) then [false, true]
        else true :: writeList (writeList unary) (ds.map kept)
      else [false, false] := by
  simp only [evaluate, plannedInput, List.append_assoc, headerScan_unary, List.cons_append,
    List.nil_append, groupScan_groups, Bool.true_and, groupScan]
  by_cases pass : gs.all (fun xs => xs.any id) = true
  · simp only [pass, ↓reduceIte, List.append_nil]
    have md := masks_domains false (unary ds.length).reverse ds []
    simp only [List.append_nil, Bool.false_or] at md
    rw [md]
    cases h : ds.all (fun xs => xs.all Prod.snd) <;> simp [masks, domainResult,
      writeList, List.reverse_append]
  · simp [pass]

open TimeModelSpec (Word unary)

private theorem domainResult_length_le (changed : Bool) (buffer : Word) :
    (domainResult changed buffer).length ≤ buffer.length + 2 := by
  cases changed <;> simp [domainResult]

private theorem masks_length_le (mode : Option Bool) (changed : Bool) (count : Nat)
    (pending buffer input : Word) :
    (masks mode changed count pending buffer input).length ≤
      2 * input.length + count + pending.length + buffer.length + 2 := by
  match input with
  | [] =>
    simp only [masks]
    have h := domainResult_length_le changed buffer
    omega
  | bit :: rest =>
    cases mode with
    | some keep =>
      let nextPending := if keep then bit :: pending else pending
      let nextCount := if !bit && keep then count+1 else count
      let nextMode := if bit then some keep else none
      have ih := masks_length_le nextMode changed nextCount nextPending buffer rest
      cases bit <;> cases keep <;>
        simp [masks, nextMode, nextPending, nextCount, List.length_cons] at ih ⊢ <;> omega
    | none =>
      cases bit with
      | false =>
        have eq : masks none changed count pending buffer (false :: rest) =
            masks none changed 0 [] (pending ++ (unary count).reverse ++ buffer) rest := by
          cases rest <;> simp [masks]
        rw [eq]
        have ih := masks_length_le none changed 0 [] (pending ++ (unary count).reverse ++ buffer) rest
        simp only [List.length_append, List.length_reverse, unary, List.length_replicate,
          List.length_cons, List.length_nil] at ih ⊢
        omega
      | true =>
        cases rest with
        | nil =>
          have h := domainResult_length_le changed buffer
          simp only [masks, ↓reduceIte]
          omega
        | cons keep tail =>
          have ih := masks_length_le (some keep) (changed || !keep) count pending buffer tail
          simp only [masks, ↓reduceIte, List.length_cons]
          omega
termination_by input.length

private theorem groupScan_length_le (good seen : Bool) (buffer input : Word) :
    (groupScan good seen buffer input).length ≤ 2 * input.length + buffer.length + 2 := by
  match input with
  | true :: bit :: rest =>
    have ih := groupScan_length_le good (seen || bit) buffer rest
    simp only [groupScan, List.length_cons]
    omega
  | false :: true :: rest =>
    have ih := groupScan_length_le (good && seen) false buffer rest
    simp only [groupScan, List.length_cons]
    omega
  | false :: false :: rest =>
    have ih := masks_length_le none false 0 [] buffer rest
    simp only [groupScan]
    split <;> simp only [List.length_cons, List.length_nil] at ih ⊢ <;> omega
  | [] => simp [groupScan]
  | [bit] => cases bit <;> simp [groupScan]
termination_by input.length

private theorem headerScan_length_le (buffer input : Word) :
    (headerScan buffer input).length ≤ 2 * input.length + buffer.length + 2 := by
  induction input generalizing buffer with
  | nil => simp [headerScan]
  | cons bit rest ih =>
    cases bit
    · have h := groupScan_length_le true false (false :: buffer) rest
      simp only [headerScan, List.length_cons] at h ⊢
      omega
    · have h := ih (true :: buffer)
      simp only [headerScan, List.length_cons] at h ⊢
      omega

theorem evaluate_length_le (input : Word) : (evaluate input).length ≤ 2 * input.length + 2 := by
  simpa only [evaluate, List.length_nil, Nat.add_zero] using headerScan_length_le [] input

open TimeModelSpec (Word unary separatePair)
open FrameEncodingSpec (FrameRecord writeList writeRecord)
open MatrixLookup (Probe recordMiddle recordCells)
open OracleDriver (WordRoutine)

def probeAt (R : FrameRecord) (p q : Nat × Nat) : Probe :=
  .lookup ((recordCells R).idxOf (p, q))

private def variablePairs (R : FrameRecord) : List (Nat × Nat) :=
  (recordMiddle R).product (recordMiddle R)

private def candidates (R : FrameRecord) (ij : Nat × Nat) : List (Nat × Nat) :=
  (R.domains[ij.1]?.getD []).product (R.domains[ij.2]?.getD [])

private def plansForPairs (R : FrameRecord) : List (List Probe) :=
  (variablePairs R).map fun ij =>
    (candidates R ij).map fun ab => probeAt R (ij.1, ab.1) (ij.2, ab.2)

private def keepProbe (R : FrameRecord) (i a : Nat) : Probe :=
  if recordActive R i then probeAt R (i, a) (i, a) else .literal true

private def plansForDomains (R : FrameRecord) : List (List (Nat × Probe)) :=
  (List.range R.domains.length).map fun i =>
    (R.domains[i]?.getD []).map fun a => (a, keepProbe R i a)

private def literalBits (w : Word) : List Probe := w.map Probe.literal

private def encodePlan (gs : List (List Probe)) (ds : List (List (Nat × Probe))) : List Probe :=
  literalBits (unary ds.length) ++
    gs.flatMap (fun ps => (ps.flatMap fun p => [.literal true, p]) ++ [.literal false, .literal true]) ++
    [.literal false, .literal false] ++
    ds.flatMap (fun qs => (qs.flatMap fun (token, p) => [.literal true, p] ++ literalBits (unary token)) ++
      [.literal false])

/-- The statically prepared instructions for reading the settled relation
and emitting the full ordered set of masks. -/
def finishPlan (R : FrameRecord) : List Probe :=
  encodePlan (plansForPairs R) (plansForDomains R)

def finishPlanWord (R : FrameRecord) : Word :=
  (finishPlan R).flatMap Probe.write

private theorem encodePlan_value (matrix : Word) (gs : List (List Probe)) (ds : List (List (Nat × Probe))) :
    (encodePlan gs ds).map (Probe.value matrix) =
      plannedInput (gs.map (List.map (Probe.value matrix)))
        (ds.map (List.map (Prod.map id (Probe.value matrix)))) := by
  simp [encodePlan, plannedInput, literalBits, Probe.value, groupBits, witnessBits, domainsBits,
    domainBits, valueBits, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

private def groups (R : FrameRecord) (matrix : Word) : List Word :=
  (variablePairs R).map fun ij =>
    (candidates R ij).map fun ab => recordMatrixBit R matrix (ij.1, ab.1) (ij.2, ab.2)

private def domains (R : FrameRecord) (matrix : Word) : List (List (Nat × Bool)) :=
  (List.range R.domains.length).map fun i =>
    (R.domains[i]?.getD []).map fun a => (a, recordKeeps R matrix (i, a))

private theorem keepProbe_value (R : FrameRecord) (matrix : Word) (i a : Nat) :
    (keepProbe R i a).value matrix = recordKeeps R matrix (i, a) := by
  simp only [keepProbe, recordKeeps]
  cases recordActive R i <;> simp [probeAt, recordMatrixBit, Probe.value]

theorem finishPlan_value (R : FrameRecord) (matrix : Word) :
    (finishPlan R).map (Probe.value matrix) = plannedInput (groups R matrix) (domains R matrix) := by
  rw [finishPlan, encodePlan_value]
  have read (p q : Nat × Nat) :
      (probeAt R p q).value matrix = recordMatrixBit R matrix p q := rfl
  simp only [plansForPairs, plansForDomains, groups, domains, List.map_map, Function.comp_def,
    Prod.map_apply, id_eq, read, keepProbe_value]

private theorem groups_pass (R : FrameRecord) (matrix : Word) :
    (groups R matrix).all (fun xs => xs.any id) = !(recordBadPair R matrix) := by
  have success (ij : Nat × Nat) :
      ((candidates R ij).map (fun ab => recordMatrixBit R matrix (ij.1, ab.1) (ij.2, ab.2))).any id =
        recordHasPair R matrix ij.1 ij.2 := by
    rcases ij with ⟨i, j⟩
    simp [candidates, recordHasPair, List.product, List.any_flatMap, List.any_map, Function.comp_def]
  have activeMem (i : Nat) :
      i ∈ recordMiddle R ↔ i ∈ List.range R.domains.length ∧ recordActive R i = true :=
    List.mem_filter
  apply Bool.eq_iff_iff.mpr
  simp only [groups, List.all_map, Function.comp_def, success, List.all_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, recordBadPair, List.any_eq_true, Bool.and_eq_true,
    variablePairs]
  constructor
  · rintro h ⟨i, hi, ha, j, hj, hb, empty⟩
    exact empty (h (i, j) (List.mem_product.mpr ⟨(activeMem i).mpr ⟨hi, ha⟩, (activeMem j).mpr ⟨hj, hb⟩⟩))
  · rintro h ⟨i, j⟩ hp
    have mem := List.mem_product.mp hp
    have hi := (activeMem i).mp mem.1
    have hj := (activeMem j).mp mem.2
    exact Decidable.byContradiction (fun absent => h ⟨i, hi.1, hi.2, j, hj.1, hj.2, absent⟩)

private theorem domains_pass (R : FrameRecord) (matrix : Word) :
    (domains R matrix).all (fun xs => xs.all Prod.snd) = (recordTags R).all (recordKeeps R matrix) := by
  simp [domains, recordTags, List.all_flatMap, List.all_map, Function.comp_def]

private theorem domains_kept (R : FrameRecord) (matrix : Word) :
    (domains R matrix).map kept = recordMasks R matrix := by
  simp [domains, recordMasks, kept, List.filter_map, List.map_map, Function.comp_def]

def classifier (input : Word) : Word := evaluate (MatrixLookup.runWord input)

theorem classifier_exact (R : FrameRecord) (matrix : Word) :
    classifier (separatePair (matrix, finishPlanWord R)) = recordClassify R matrix := by
  simp only [classifier, MatrixLookup.runWord_pair, finishPlanWord]
  rw [← List.append_nil ((finishPlan R).flatMap Probe.write), MatrixLookup.materialize_probes,
    show MatrixLookup.materialize matrix [] = [] by simp [MatrixLookup.materialize],
    List.append_nil, finishPlan_value, evaluate_plannedInput, groups_pass, domains_pass, domains_kept]
  cases h : recordBadPair R matrix <;> simp [recordClassify, h]

theorem classifier_length_le (input : Word) :
    (classifier input).length ≤ 2 * input.length + 2 :=
  (evaluate_length_le _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (MatrixLookup.runWord_length _)) _)

noncomputable def classifierRoutine : WordRoutine id id classifier :=
  RoutineComposition.composeWithBounds MatrixLookup.routine routine Polynomial.X (2 * Polynomial.X + 2)
    (fun input => by simpa using MatrixLookup.runWord_length input)
    (fun input => by simpa using evaluate_length_le input)

private theorem flatMap_length_le_mul {X Y : Type*} (xs : List X) (f : X → List Y) (limit : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ limit) :
    (xs.flatMap f).length ≤ xs.length * limit := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := bound x (by simp)
    have h₂ := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem probes_bounded (R : FrameRecord) (p : Probe) (present : p ∈ finishPlan R) :
    p.write.length ≤ (recordCells R).length + 2 := by
  have literal (b : Bool) : (Probe.literal b).write.length ≤ (recordCells R).length + 2 := by
    simp [Probe.write]
  have literals (w : Word) {p : Probe} (h : p ∈ literalBits w) :
      p.write.length ≤ (recordCells R).length + 2 := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact literal b
  have lookup (a b : Nat × Nat) : (probeAt R a b).write.length ≤ (recordCells R).length + 2 := by
    have i : (recordCells R).idxOf (a,b) ≤ (recordCells R).length := List.idxOf_le_length
    simp only [probeAt, Probe.write, unary, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil]
    omega
  simp only [finishPlan, encodePlan, List.mem_append, List.mem_flatMap] at present
  rcases present with ((h | h) | h) | h
  · exact literals _ h
  · obtain ⟨ps, hps, hmem | hmem⟩ := h
    · obtain ⟨p', p'In, here⟩ := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl
      · exact literal true
      · obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hps
        obtain ⟨ab, _, rfl⟩ := List.mem_map.mp p'In
        exact lookup _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> apply literal
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> apply literal
  · obtain ⟨qs, hqs, hmem | hmem⟩ := h
    · obtain ⟨⟨token, p'⟩, p'In, here⟩ := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with (rfl | rfl) | here
      · exact literal true
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hqs
        obtain ⟨a, _, eq⟩ := List.mem_map.mp p'In
        have eqProbe : keepProbe R i a = p := congrArg Prod.snd eq
        rw [← eqProbe]
        unfold keepProbe
        split
        · exact lookup _ _
        · exact literal true
      · exact literals _ here
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst p
      exact literal false

private theorem groups_length_le (R : FrameRecord) (matrix : Word) (n : Nat)
    (hvars : R.domains.length ≤ n) (hdom : ∀ i : Nat, (R.domains[i]?.getD []).length ≤ n) :
    (groupBits (groups R matrix)).length ≤ n^2 * (2 * n^2 + 2) := by
  have vars : (recordMiddle R).length ≤ n :=
    (List.length_filter_le _ _).trans (by simpa using hvars)
  have num : (groups R matrix).length ≤ n^2 := by
    simp only [groups, variablePairs, List.length_map, pow_two]
    exact (List.length_product _ _).le.trans (Nat.mul_le_mul vars vars)
  have groupLen (xs : Word) (hx : xs ∈ groups R matrix) :
      (witnessBits xs ++ [false,true]).length ≤ 2 * n^2 + 2 := by
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hx
    have count : (candidates R ij).length ≤ n^2 := by
      simp only [candidates, pow_two]
      exact (List.length_product _ _).le.trans (Nat.mul_le_mul (hdom _) (hdom _))
    have bound := flatMap_length_le_mul
      ((candidates R ij).map fun ab => recordMatrixBit R matrix (ij.1, ab.1) (ij.2, ab.2))
      (fun bit => [true, bit]) 2 (by simp)
    simp only [List.length_map] at bound
    simp only [List.length_append, List.length_cons, List.length_nil, witnessBits]
    have h := Nat.mul_le_mul_right 2 count
    omega
  exact (flatMap_length_le_mul _ _ _ groupLen).trans (Nat.mul_le_mul_right _ num)

private theorem domains_length_le (R : FrameRecord) (matrix : Word) (n : Nat)
    (hvars : R.domains.length ≤ n) (hdom : ∀ i : Nat, (R.domains[i]?.getD []).length ≤ n)
    (htoken : ∀ i a : Nat, a ∈ R.domains[i]?.getD [] → (unary a).length ≤ n) :
    (domainsBits (domains R matrix)).length ≤ n * (n * (n + 2) + 1) := by
  have num : (domains R matrix).length ≤ n := by simpa [domains] using hvars
  have domainLen (xs : List (Nat × Bool)) (hx : xs ∈ domains R matrix) :
      (domainBits xs).length ≤ n * (n + 2) + 1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have len (a : Nat × Bool)
        (ha : a ∈ (R.domains[i]?.getD []).map (fun t => (t, recordKeeps R matrix (i,t)))) :
        (valueBits a).length ≤ n+2 := by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      have h := htoken i t ht
      simp only [valueBits, List.length_append, List.length_cons, List.length_nil]
      omega
    have bound := flatMap_length_le_mul _ _ _ len
    have := bound.trans (Nat.mul_le_mul_right (n + 2)
      (show ((R.domains[i]?.getD []).map (fun t => (t, recordKeeps R matrix (i,t)))).length ≤ n by
        simpa only [List.length_map] using hdom i))
    simpa only [domainBits, List.length_append, List.length_cons, List.length_nil] using
      Nat.add_le_add_right this 1
  exact (flatMap_length_le_mul _ _ _ domainLen).trans (Nat.mul_le_mul_right _ num)

/-- The number of literal directives and the lengths of unary indices
are both bounded before any of the matrix probes is run. -/
theorem finishPlanWord_length_with (R : FrameRecord) (n : Nat)
    (hvars : R.domains.length ≤ n) (hdom : ∀ i : Nat, (R.domains[i]?.getD []).length ≤ n)
    (htoken : ∀ i a : Nat, a ∈ R.domains[i]?.getD [] → (unary a).length ≤ n)
    (hcell : (recordCells R).length ≤ n^2) :
    (finishPlanWord R).length ≤
      (n + 1 + n^2 * (2 * n^2 + 2) + 2 + n * (n * (n + 2) + 1)) * (n^2 + 2) := by
  have word := congrArg List.length (finishPlan_value R [])
  simp only [List.length_map] at word
  have count : (finishPlan R).length ≤
      n + 1 + n^2 * (2 * n^2 + 2) + 2 + n * (n * (n + 2) + 1) := by
    rw [word]
    have h₁ := groups_length_le R [] n hvars hdom
    have h₂ := domains_length_le R [] n hvars hdom htoken
    have size : (domains R []).length = R.domains.length := by simp [domains]
    simp only [plannedInput, List.length_append, unary, List.length_replicate, List.length_cons,
      List.length_nil, size]
    change R.domains.length + 1 + (groupBits (groups R [])).length + 2 + _ ≤ _
    omega
  apply (flatMap_length_le_mul _ _ _ (probes_bounded R)).trans
  exact Nat.mul_le_mul count (Nat.add_le_add_right hcell 2)

private theorem member_encoding_length_le {X Y : Type*} (xs : List X) (f : X → List Y)
    {x : X} (member : x ∈ xs) : (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at member
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp member with rfl | member
    · omega
    · exact (ih member).trans (Nat.le_add_left _ _)

theorem recordToken_length_le (R : FrameRecord) (i a : Nat)
    (ha : a ∈ R.domains[i]?.getD []) :
    (unary a).length ≤ (writeRecord R).length := by
  cases h : R.domains[i]? with
  | none => simp [h] at ha
  | some xs =>
    have hx : xs ∈ R.domains := List.mem_of_getElem? h
    have h₁ := member_encoding_length_le xs unary (show a ∈ xs by simpa [h] using ha)
    have h₂ := member_encoding_length_le R.domains (writeList unary) hx
    simp only [writeRecord, List.length_append, writeList] at h₂ ⊢
    omega

end ClassificationStream

/-- Every sweep writes one bit per cell, even when a caller supplies a
short or noncanonical matrix. -/
theorem recordSweep_length_le (R : FrameRecord) (matrix : Word) :
    (recordSweep R matrix).length ≤ (writeRecord R).length ^ 2 :=
  (MatrixLookup.recordSweep_length R matrix).le.trans (MatrixLookup.recordCells_length_le R)

theorem recordIterate_length_le (R : FrameRecord) (fuel : Nat) :
    ((recordSweep R)^[fuel] (recordInitial R)).length ≤ (writeRecord R).length ^ 2 := by
  cases fuel with
  | zero => exact recordInitial_length_le R
  | succ fuel =>
    rw [Function.iterate_succ_apply']
    exact recordSweep_length_le R _

section RawExactness

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem recordSweep_iterate_exact (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (fuel : Nat) (P : PairTable S.D) :
    (recordSweep (recordOf number S))^[fuel] (matrixWord S P) =
      matrixWord S (Recipe.settle (Recipe.activeVariables S.tables) fuel P).1 := by
  rw [PairSweepStream.settle_fst_eq_iterate]
  induction fuel generalizing P with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [show recordSweep (recordOf number S) (matrixWord S P) =
      matrixWord S (Recipe.sweep (Recipe.activeVariables S.tables) P) from
        MatrixLookup.recordSweepWord_exact number S P]
    exact ih _

theorem recordPairTest_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    recordPairTest (recordOf number S) = replyWord number S (Recipe.test S.tables) := by
  unfold recordPairTest
  rw [recordInvalid_exact]
  by_cases bad : Recipe.badInput S.tables
  · simp [bad, Recipe.test, replyWord]
  · simp only [bad, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [recordInitial_exact, matrixWord_count_true, recordSweep_iterate_exact, recordClassify_exact]
    simp only [classify, Recipe.test, bad, Recipe.propagate, ↓reduceIte]
    rfl

theorem rawPairTest_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    rawPairTest (frameWord number S) = replyWord number S (Recipe.test S.tables) := by
  simp only [rawPairTest, frameWord, roundTrip.1, recordPairTest_exact]

end RawExactness

/-- The result-size bound also holds for malformed words. -/
theorem rawPairTest_length_le (roundTrip : FrameEncodingSpec.RecordRoundTrip) (input : Word) :
    (rawPairTest input).length ≤ input.length + 2 := by
  unfold rawPairTest
  split
  · simp
  · next R parsed =>
    have exactInput := roundTrip.2 input R parsed
    unfold recordPairTest
    split
    · simp
    · have h := recordClassify_length_le R
        ((recordSweep R)^[(recordInitial R).count true + 1] (recordInitial R))
      rw [exactInput] at h
      dsimp only
      omega


section PreparedFinishing

open OracleDriver (WordRoutine)

def finishPrepared : Word × Word → Word :=
  ContextAdapter.onPair true ClassificationStream.classifier

noncomputable def finishPreparedRoutine : WordRoutine separatePair id finishPrepared :=
  ContextAdapter.pairRoutine ClassificationStream.classifierRoutine true (2 * Polynomial.X + 2)
    (fun input => by simpa using ClassificationStream.classifier_length_le input)

def finishState : Word → Word :=
  ContextAdapter.runWord true false ClassificationStream.classifier

noncomputable def finishStateRoutine : WordRoutine id id finishState :=
  ContextAdapter.routine ClassificationStream.classifierRoutine true false (2 * Polynomial.X + 2)
    (fun input => by simpa using ClassificationStream.classifier_length_le input)

def finishSettled (p : Nat × Word) : Word :=
  finishState (retainSweep^[p.1] p.2)

noncomputable def finishSettledRoutine : WordRoutine PreparedFormat.argument id finishSettled :=
  RoutineComposition.compose settlePreparedRoutine finishStateRoutine

/-- The packed static plans are shared throughout the sweep and finish phases. -/
def recordContext (R : FrameRecord) : Word :=
  separatePair (MatrixLookup.recordSweepPlanWord R, ClassificationStream.finishPlanWord R)

theorem sweepPrepared_record (R : FrameRecord) (matrix : Word) :
    sweepPrepared (recordContext R, matrix) = recordSweep R matrix := by
  simp [sweepPrepared, ContextAdapter.onPair, recordContext, recordSweep]

theorem finishPrepared_record (R : FrameRecord) (matrix : Word) :
    finishPrepared (recordContext R, matrix) = recordClassify R matrix := by
  simp [finishPrepared, ContextAdapter.onPair, recordContext, ClassificationStream.classifier_exact]

theorem result_prepareFromWord (input : Word) :
    result (prepareFromWord recordContext) sweepPrepared finishPrepared input =
      rawPairTest input := by
  unfold result prepareFromWord rawPairTest
  split
  · rfl
  · next R eq =>
    change (if recordInvalid R then [false, false]
      else finishPrepared (recordContext R, iterate sweepPrepared (prepareRecord recordContext R)
        ((recordInitial R).count true + 1))) = recordPairTest R
    unfold recordPairTest
    by_cases invalid : recordInvalid R = true
    · simp only [invalid, ↓reduceIte]
    · simp only [invalid, iterate, prepareRecord, finishPrepared_record]
      rw [show (fun matrix => sweepPrepared (recordContext R, matrix)) = recordSweep R from
        funext (sweepPrepared_record R)]

end PreparedFinishing


open OracleDriver (WordRoutine)

private noncomputable def contextSize : Polynomial Nat :=
  let X := Polynomial.X
  2 * (X ^ 2 * (10 + X * (3 * X + 2)) * (X ^ 2 + 2)) + 1 +
    (X + 1 + X ^ 2 * (2 * X ^ 2 + 2) + 2 + X * (X * (X + 2) + 1)) * (X ^ 2 + 2)

theorem recordContext_length_le (R : FrameRecord) :
    (recordContext R).length ≤ contextSize.eval (writeRecord R).length := by
  let n := (writeRecord R).length
  have sweep := MatrixLookup.recordSweepPlanWord_length_le R
  have domainCount : R.domains.length ≤ n := by
    simpa only [recordActiveWord, List.length_map, List.length_range] using
      recordActiveWord_length_le R
  have classify := ClassificationStream.finishPlanWord_length_with R n domainCount
    (MatrixLookup.recordDomain_length_le R) (ClassificationStream.recordToken_length_le R)
    (MatrixLookup.recordCells_length_le R)
  have total := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 sweep) 1) classify
  simpa only [recordContext, separatePair_length, contextSize, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_one] using total

noncomputable def pairStageSize : Polynomial Nat :=
  4 * contextSize + 5 * Polynomial.X ^ 2 + 5 * Polynomial.X + 12

theorem exposedWords_length_le (roundTrip : FrameEncodingSpec.RecordRoundTrip) (input : Word) :
    let p := prepareFromWord recordContext input
    (preparedWord p).length ≤ pairStageSize.eval input.length ∧
      (separatePair (input, result (prepareFromWord recordContext) sweepPrepared finishPrepared input)).length
        ≤ pairStageSize.eval input.length ∧
      (∀ i ≤ p.fuel, (separatePair (p.context, iterate sweepPrepared p i)).length ≤
        pairStageSize.eval input.length) := by
  have size : pairStageSize.eval input.length =
      4 * contextSize.eval input.length + 5 * input.length ^ 2 + 5 * input.length + 12 := by
    simp [pairStageSize]
  have out : (separatePair (input, rawPairTest input)).length ≤ pairStageSize.eval input.length := by
    rw [separatePair_length, size]
    have := rawPairTest_length_le roundTrip input
    omega
  rw [result_prepareFromWord]
  simp only [prepareFromWord]
  cases found : readRecord input with
  | none =>
    refine ⟨?_, out, ?_⟩
    · rw [size]
      change 6 ≤ _
      omega
    · intro i hi
      have zero : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      rw [size]
      change 1 ≤ _
      omega
  | some R =>
    have same := roundTrip.2 input R found
    have context := recordContext_length_le R
    rw [same] at context
    refine ⟨?_, out, ?_⟩
    · have prep := preparedWord_length_le recordContext R
      rw [same] at prep
      rw [size]
      exact prep.trans (by omega)
    · intro i _
      have matrix : (iterate sweepPrepared (prepareRecord recordContext R) i).length ≤
          input.length ^ 2 := by
        change ((fun bits => sweepPrepared (recordContext R, bits))^[i] (recordInitial R)).length ≤ _
        rw [show (fun bits => sweepPrepared (recordContext R, bits)) = recordSweep R from
          funext (sweepPrepared_record R)]
        simpa only [same] using recordIterate_length_le R i
      change (separatePair (recordContext R, iterate sweepPrepared
        (prepareRecord recordContext R) i)).length ≤ _
      rw [separatePair_length, size]
      omega

/-- Execute a fully prepared input in native code. The bad-input flag
selects an immediate negative reply. -/
def evaluatePrepared (p : Prepared) : Word :=
  PreparedFormat.branchResult finishSettled (PreparedFormat.format p)

noncomputable def evaluatePreparedRoutine : WordRoutine preparedWord id evaluatePrepared :=
  RoutineComposition.compose PreparedFormat.routine (PreparedFormat.BranchMachine.branchRoutine
    finishSettledRoutine (RoutineComposition.outputLengthBound finishSettledRoutine)
    (RoutineComposition.outputLength_le finishSettledRoutine))

theorem evaluatePrepared_exact (p : Prepared) :
    evaluatePrepared p = if p.invalid then [false, false]
      else finishPrepared (p.context, iterate sweepPrepared p p.fuel) := by
  cases h : p.invalid <;>
    simp [evaluatePrepared, PreparedFormat.branchResult, PreparedFormat.format, h, finishSettled,
      retainSweep_iterate, finishState, finishPrepared, ContextAdapter.onPair, iterate]

/-- Link a preparation machine to the already installed iteration and
classification stages. -/
noncomputable def rawPairTestRoutine_of_preparation
    (preparation : WordRoutine id preparedWord (prepareFromWord recordContext)) :
    WordRoutine id id rawPairTest := by
  refine Eq.mp ?_ (RoutineComposition.compose preparation evaluatePreparedRoutine)
  apply congrArg (fun f : Word → Word => WordRoutine id id f)
  funext input
  exact (evaluatePrepared_exact (prepareFromWord recordContext input)).trans
    (result_prepareFromWord input)

/-- The outstanding machine obligation is exactly the native construction of
the packed preparation. Given this machine, the existing link includes the
input copy and all required raw-word bounds. -/
theorem pairPropagationTime_of_preparation (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    (preparation : WordRoutine id preparedWord (prepareFromWord recordContext)) :
    PairPropagationTime.{u} := by
  intro A _ _ m w number k
  let run := rawPairTestRoutine_of_preparation preparation
  have retain : WordRoutine id id (fun input => separatePair
      (input, result (prepareFromWord recordContext) sweepPrepared finishPrepared input)) := by
    let native := RoutineRetain.withInputBound run (Polynomial.X + 2)
      (fun input => by simpa using rawPairTest_length_le roundTrip input)
    simpa only [result_prepareFromWord] using native
  refine ⟨prepareFromWord recordContext, sweepPrepared, finishPrepared, pairStageSize,
    ⟨preparation⟩, ⟨sweepPreparedRoutine⟩, ⟨finishPreparedRoutine⟩, ⟨retain⟩,
    exposedWords_length_le roundTrip, ?_⟩
  intro S _
  obtain ⟨invalid, active, initial, fuel, context⟩ :=
    prepareFromWord_exact roundTrip recordContext number S
  refine ⟨invalid, active, initial, fuel, ?_, ?_⟩
  · intro P
    rw [context, sweepPrepared_record, finishPrepared_record]
    exact ⟨MatrixLookup.recordSweepWord_exact number S P, recordClassify_exact number S P⟩
  · rw [result_prepareFromWord, rawPairTest_exact roundTrip]


/-- A syntactically rejected or otherwise malformed input can carry this
fixed preparation without starting any sweep. -/
def failedPreparation : Prepared := ⟨true, [], [], 0, []⟩

theorem failedPreparation_bounds (input : Word) :
    (preparedWord failedPreparation).length ≤ pairStageSize.eval input.length ∧
    (separatePair (input, [false, false])).length ≤ pairStageSize.eval input.length ∧
    (∀ i ≤ failedPreparation.fuel,
      (separatePair (failedPreparation.context, iterate sweepPrepared failedPreparation i)).length ≤
        pairStageSize.eval input.length) := by
  have size : pairStageSize.eval input.length =
      4 * contextSize.eval input.length + 5 * input.length ^ 2 + 5 * input.length + 12 := by
    simp [pairStageSize]
  have prep : (preparedWord failedPreparation).length = 6 := rfl
  have reply : (separatePair (input, [false, false])).length = 2 * input.length + 3 := by
    rw [separatePair_length]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [prep, size]
    omega
  · rw [reply, size]
    omega
  · intro i hi
    change i ≤ 0 at hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [size]
    change 1 ≤ _
    omega

/-- Preparation may check additional syntactic bounds and return a fixed
malformed-input result. The only required exact behavior is on the full
class of arity-bounded canonical frames. -/
theorem pairPropagationTime_of_guarded_preparation
    (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    (install : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
      (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      ∃ prepare : Word → Prepared, Nonempty (WordRoutine id preparedWord prepare) ∧
        (∀ (S : Frame.{u,0} w), arityBounded k S →
          prepare (frameWord number S) = prepareFromWord recordContext (frameWord number S)) ∧
        (∀ input, prepare input = prepareFromWord recordContext input ∨
          prepare input = failedPreparation)) :
    PairPropagationTime.{u} := by
  intro A _ _ m w number k
  obtain ⟨prepare, ⟨native⟩, canonical, behavior⟩ := install w number k
  have exactRun : ∀ input, (evaluatePrepared ∘ prepare) input =
      result prepare sweepPrepared finishPrepared input := by
    intro input
    exact evaluatePrepared_exact (prepare input)
  have outputBound : ∀ input, ((evaluatePrepared ∘ prepare) input).length ≤
      (Polynomial.X + 2 : Polynomial Nat).eval input.length := by
    intro input
    rw [exactRun]
    rcases behavior input with eq | fail
    · have eq' : result prepare sweepPrepared finishPrepared input = rawPairTest input := by
        unfold result
        rw [eq]
        exact result_prepareFromWord input
      rw [eq']
      simpa using rawPairTest_length_le roundTrip input
    · unfold result
      rw [fail]
      change 2 ≤ _
      simp
  let retained := RoutineRetain.withInputBound
    (RoutineComposition.compose native evaluatePreparedRoutine) (Polynomial.X + 2) outputBound
  have retainedRun : WordRoutine id id
      (fun input => separatePair (input, result prepare sweepPrepared finishPrepared input)) := by
    simpa only [exactRun] using retained
  refine ⟨prepare, sweepPrepared, finishPrepared, pairStageSize, ⟨native⟩,
    ⟨sweepPreparedRoutine⟩, ⟨finishPreparedRoutine⟩, ⟨retainedRun⟩, ?_, ?_⟩
  · intro input
    dsimp only
    unfold result
    rcases behavior input with eq | fail
    · rw [eq]
      exact exposedWords_length_le roundTrip input
    · rw [fail]
      exact failedPreparation_bounds input
  · intro S hk
    dsimp only
    have eq := canonical S hk
    unfold result
    rw [eq]
    obtain ⟨invalid, active, initial, fuel, context⟩ :=
      prepareFromWord_exact roundTrip recordContext number S
    refine ⟨invalid, active, initial, fuel, ?_, ?_⟩
    · intro P
      rw [context, sweepPrepared_record, finishPrepared_record]
      exact ⟨MatrixLookup.recordSweepWord_exact number S P, recordClassify_exact number S P⟩
    · change result (prepareFromWord recordContext) sweepPrepared finishPrepared
        (frameWord number S) = _
      rw [result_prepareFromWord, rawPairTest_exact roundTrip]



namespace RawRecord

open TimeModelSpec (polyTime)
open OracleDriver (WordRoutine)
open private FrameEncoding.RetainedPair.truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- A syntax failure has a false tag, and a parsed record retains its exact
input bits after a true tag. -/
def optionalWord : Option FrameRecord → Word
  | none => [false]
  | some R => true :: writeRecord R

theorem readTime : polyTime id optionalWord readRecord := by
  have hp := FrameEncoding.RetainedPair.fanout FrameEncoding.RetainedPair.truePrefixTime
    (FrameEncoding.RetainedPair.forget FrameEncoding.RecordSyntax.syntaxTime)
  have h := FrameWordScans.polyTime_comp hp FrameEncoding.RetainedPair.selectPayloadTime
  refine FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  change optionalWord (readRecord input) =
    FrameEncoding.RetainedPair.selectPayload (true :: input, [(readRecord input).isSome])
  cases hr : readRecord input with
  | none => rfl
  | some R =>
    have he := FrameEncoding.recordRoundTrip.2 input R hr
    simp [optionalWord, FrameEncoding.RetainedPair.selectPayload, he]

/-- Lift a machine on typed records to all raw words. The rejection branch
returns an empty word. -/
theorem mapTime {Y : Type} {e : Y → Word} {f : FrameRecord → Y}
    (hf : polyTime writeRecord e f) :
    polyTime id id (fun input => ((readRecord input).map (e ∘ f)).getD []) := by
  have hcall := FrameEncoding.RetainedPair.mapRightEncoded true optionalWord
    (id : Option FrameRecord → Option FrameRecord)
    (fun x => by cases x <;> rfl) hf
  have hdup : polyTime optionalWord
      (fun p : Word × Option FrameRecord => separatePair (p.1, optionalWord p.2))
      (fun p => (optionalWord p, p)) :=
    FrameEncoding.RetainedPair.reencode optionalWord (fun _ => rfl) (fun _ => rfl) FrameEncoding.RetainedPair.duplicateTime
  exact FrameWordScans.polyTime_comp readTime
    (FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hdup hcall)
      FrameEncoding.RetainedPair.secondTime)

/-- Run checked record preparation after the syntax check. The encoding of a
prepared state is always nonempty, so the empty reply selects the fallback. -/
theorem preparationTime
    (hf : polyTime writeRecord preparedWord (prepareRecord recordContext)) :
    PairPropagationTime.{u} := by
  let native := FrameWordScans.polyTime_comp (mapTime hf)
    (FrameEncoding.ControlSummary.replyOr_polyTime (preparedWord failedPreparation))
  have hfinal : polyTime id preparedWord (prepareFromWord recordContext) := by
    refine FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ native
    intro input
    cases hr : readRecord input with
    | none => simp [Function.comp_def, prepareFromWord, hr, FrameEncoding.ControlSummary.replyOr,
        failedPreparation]
    | some R => simp [Function.comp_def, prepareFromWord, hr, FrameEncoding.ControlSummary.replyOr,
        preparedWord]
  exact @pairPropagationTime_of_preparation.{u} FrameEncoding.recordRoundTrip
    (Classical.choice (WordRoutine.of_polyTime hfinal))


open TimeModelSpec (decisionBit unary)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Package the initial relation, its checked sweep budget, and the static
probe plans in the layout consumed by the native evaluator. -/
theorem packTime
    (invalid : polyTime writeRecord decisionBit recordInvalid)
    (active : polyTime writeRecord id recordActiveWord)
    (initial : polyTime writeRecord id recordInitial)
    (context : polyTime writeRecord id recordContext) :
    polyTime writeRecord preparedWord (prepareRecord recordContext) := by
  let fuel (matrix : Word) := unary (matrix.count true + 1)
  have hprefix : polyTime id id FuelPrefix.withFuel :=
    ⟨FuelPrefix.routine.code, ⟨FuelPrefix.routine.finiteAlphabet⟩⟩
  have hfuel : polyTime id id fuel := by
    have h := FrameWordScans.polyTime_comp hprefix FrameEncoding.DomainHeader.unaryPrefixTime
    apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro matrix
    have hr : TimeModelSpec.readUnary (FuelPrefix.withFuel matrix) =
        some (matrix.count true + 1, matrix) := readUnary_exact.mpr rfl
    simp [fuel, Function.comp_def, FrameEncoding.DomainHeader.unaryPrefix, hr]
  have hbudget := FrameWordScans.polyTime_comp initial hfuel
  have htail : polyTime writeRecord id
      (fun R => separatePair (fuel (recordInitial R), recordContext R)) :=
    FrameEncoding.RetainedPair.reencode (id : FrameRecord → FrameRecord)
      (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.RetainedPair.fanout hbudget context)
  have hmatrix : polyTime writeRecord id (fun R =>
      separatePair (recordInitial R, separatePair (fuel (recordInitial R), recordContext R))) :=
    FrameEncoding.RetainedPair.reencode (id : FrameRecord → FrameRecord)
      (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.RetainedPair.fanout initial htail)
  have hbody : polyTime writeRecord id (fun R =>
      separatePair (recordActiveWord R, separatePair (recordInitial R,
        separatePair (fuel (recordInitial R), recordContext R)))) :=
    FrameEncoding.RetainedPair.reencode (id : FrameRecord → FrameRecord)
      (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.RetainedPair.fanout active hmatrix)
  have h := FrameWordScans.polyTime_comp (FrameEncoding.RetainedPair.fanout invalid hbody)
    FrameEncoding.RetainedPair.concatTime
  refine FrameEncoding.RetainedPair.reencode (id : FrameRecord → FrameRecord)
    (fun _ => rfl) ?_ h
  intro R
  rfl

/-- Activity on a parsed record uses the original table scopes, including
those of empty tables. -/
theorem activityTime : polyTime writeRecord id recordActiveWord := by
  have h : polyTime id id activeFromWord :=
    ⟨activeFromWordRoutine.code, ⟨activeFromWordRoutine.finiteAlphabet⟩⟩
  exact FrameEncoding.RetainedPair.reencode (eb := (id : Word → Word)) (f := activeFromWord)
    writeRecord (fun _ => rfl)
    (fun R => (activeFromWord_record R).symm)
    h

end RawRecord

namespace OrderedTags

open TimeModelSpec (polyTime)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

set_option backward.isDefEq.respectTransparency false

def total (ds : List (List Nat)) : Nat := (ds.map List.length).sum

def values (j : Nat) : List Nat → Word
  | [] => []
  | a :: rest => unary j ++ unary a ++ values (j + 1) rest

def domains (i j : Nat) : List (List Nat) → Word
  | [] => []
  | d :: rest => unary i ++ unary d.length ++ values j d ++
      domains (i + 1) (j + d.length) rest

/-- Tag every input value with its ordinal in the concatenated domains.
The two counts give the total number of values and the number of domains. -/
def annotated (R : FrameRecord) : Word :=
  unary (total R.domains) ++ unary R.domains.length ++ domains 0 0 R.domains

private inductive Port | input | remainingDomains | remainingValues | variable | ordinal | buffer | reverse | output
  deriving DecidableEq, Fintype

private inductive Phase
  | domainCount | domainNext | valueCount | valueNext | copy (ordinal : Bool)
  | restore (ordinal : Bool) | token | clearInput | clearVariable | reverse | prefix
  deriving DecidableEq, Fintype

private abbrev Stmt := TM2.Stmt (fun _ : Port => Bool) Phase (Option Bool)
private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def haltClean : Stmt := load (fun _ => none) halt
private def get (k : Port) (f : Bool → Stmt) (eof : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome (branch (·.getD false) (f true) (f false)) eof)
private def put (k : Port) (b : Bool) (s : Stmt) : Stmt := push k (fun _ => b) s
private def counter (ord : Bool) : Port := if ord then .ordinal else .variable

private def readCount (p q : Phase) (k : Port) : Stmt :=
  get .input (fun b => put .reverse b (if b then put k true (jump p) else jump q)) haltClean

private def program : Phase → Stmt
  | .domainCount => readCount .domainCount .domainNext .remainingDomains
  | .valueCount => readCount .valueCount .valueNext .remainingValues
  | .domainNext => get .remainingDomains (fun _ => jump (.copy false)) (jump .clearInput)
  | .valueNext => get .remainingValues (fun _ => jump (.copy true)) (jump .domainNext)
  | .copy ord =>
    get (counter ord) (fun _ => put .buffer true (put .reverse true (jump (.copy ord))))
      (put .reverse false (jump (.restore ord)))
  | .restore ord =>
    get .buffer (fun _ => put (counter ord) true (jump (.restore ord)))
      (put (counter ord) true (jump (if ord then .token else .valueCount)))
  | .token => get .input (fun b => put .reverse b (jump (if b then .token else .valueNext))) haltClean
  | .clearInput => get .input (fun _ => jump .clearInput) (jump .clearVariable)
  | .clearVariable => get .variable (fun _ => jump .clearVariable) (jump .reverse)
  | .reverse => get .reverse (fun b => put .output b (jump .reverse))
      (put .output false (jump .prefix))
  | .prefix => get .ordinal (fun _ => put .output true (jump .prefix)) haltClean

private abbrev machine : FinTM2 where
  K := Port
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .domainCount
  σ := Option Bool
  initialState := none
  m := program

private def stock (input : Word) (d v i j c : Nat) (rev output : Word) : Port → Word
  | .input => input
  | .remainingDomains => List.replicate d true
  | .remainingValues => List.replicate v true
  | .variable => List.replicate i true
  | .ordinal => List.replicate j true
  | .buffer => List.replicate c true
  | .reverse => rev
  | .output => output

private def cfg (p : Option Phase) (input : Word) (d v i j c : Nat) (rev out : Word) :
    machine.Cfg := ⟨p, none, stock input d v i j c rev out⟩

private abbrev atPhase (p : Phase) := cfg (some p)
private abbrev stopped := cfg none [] 0 0 0 0 0 []

private def Within (a b : machine.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun machine.step a b ticks

private theorem one {a b : machine.Cfg} (h : machine.step a = some b) :
    Within a b 1 := ⟨1, le_rfl, ExactRun.one h⟩

private theorem append {a b c : machine.Cfg} {m n : Nat}
    (h₁ : Within a b m) (h₂ : Within b c n) : Within a c (m + n) := by
  obtain ⟨t₁, ht₁, h₁⟩ := h₁
  obtain ⟨t₂, ht₂, h₂⟩ := h₂
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, h₁.append h₂⟩

private theorem widen {a b : machine.Cfg} {m n : Nat}
    (h : Within a b m) (hle : m ≤ n) : Within a b n := by
  obtain ⟨t, ht, hr⟩ := h
  exact ⟨t, ht.trans hle, hr⟩

local macro "tag_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, put, get, readCount,
    counter, haltClean, stock, List.replicate_succ, unary] <;>
    first | (funext p; cases p <;> rfl) |
      (apply congrArg (TM2.Cfg.mk _ _); funext p; cases p <;> rfl))

private theorem countDomains (n d i j : Nat) (tail rev : Word) :
    Within (atPhase .domainCount (unary n ++ tail) d 0 i j 0 rev [])
      (atPhase .domainNext tail (d + n) 0 i j 0 ((unary n).reverse ++ rev) []) (n + 1) := by
  induction n generalizing d rev with
  | zero => exact one (by tag_step)
  | succ n ih =>
    have step : Within (atPhase .domainCount (unary (n + 1) ++ tail) d 0 i j 0 rev [])
        (atPhase .domainCount (unary n ++ tail) (d + 1) 0 i j 0 (true :: rev) []) 1 := by
      apply one
      simp only [unary, List.replicate_succ, List.cons_append]
      tag_step
    simpa [unary, List.replicate_succ, List.reverse_cons, List.append_assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using append step (ih (d + 1) (true :: rev))

private theorem countValues (n d v i j : Nat) (tail rev : Word) :
    Within (atPhase .valueCount (unary n ++ tail) d v i j 0 rev [])
      (atPhase .valueNext tail d (v + n) i j 0 ((unary n).reverse ++ rev) []) (n + 1) := by
  induction n generalizing v rev with
  | zero => exact one (by tag_step)
  | succ n ih =>
    have step : Within (atPhase .valueCount (unary (n + 1) ++ tail) d v i j 0 rev [])
        (atPhase .valueCount (unary n ++ tail) d (v + 1) i j 0 (true :: rev) []) 1 := by
      apply one
      simp only [unary, List.replicate_succ, List.cons_append]
      tag_step
    simpa [unary, List.replicate_succ, List.reverse_cons, List.append_assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using append step (ih (v + 1) (true :: rev))

private theorem readToken (n d v i j : Nat) (tail rev : Word) :
    Within (atPhase .token (unary n ++ tail) d v i j 0 rev [])
      (atPhase .valueNext tail d v i j 0 ((unary n).reverse ++ rev) []) (n + 1) := by
  induction n generalizing rev with
  | zero => exact one (by tag_step)
  | succ n ih =>
    have step : Within (atPhase .token (unary (n + 1) ++ tail) d v i j 0 rev [])
        (atPhase .token (unary n ++ tail) d v i j 0 (true :: rev) []) 1 := by
      apply one
      simp only [unary, List.replicate_succ, List.cons_append]
      tag_step
    simpa [unary, List.replicate_succ, List.reverse_cons, List.append_assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using append step (ih (true :: rev))

private def indexCfg (ord : Bool) (p : Phase) (input : Word) (d v fixed n c : Nat) (rev : Word) :=
  atPhase p input d v (if ord then fixed else n) (if ord then n else fixed) c rev []

private theorem restoreCounter (ord : Bool) (input rev : Word) (d v fixed n c : Nat) :
    Within (indexCfg ord (.restore ord) input d v fixed n c rev)
      (indexCfg ord (if ord then .token else .valueCount) input d v fixed (n + c + 1) 0 rev)
      (c + 1) := by
  induction c generalizing n with
  | zero =>
    exact one (by cases ord <;> unfold indexCfg <;> tag_step)
  | succ c ih =>
    have step : Within (indexCfg ord (.restore ord) input d v fixed n (c + 1) rev)
        (indexCfg ord (.restore ord) input d v fixed (n + 1) c rev) 1 :=
      one (by cases ord <;> unfold indexCfg <;> tag_step)
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using append step (ih (n + 1))

private theorem copyCounter (ord : Bool) (input rev : Word) (d v fixed n c : Nat) :
    Within (indexCfg ord (.copy ord) input d v fixed n c rev)
      (indexCfg ord (.restore ord) input d v fixed 0 (c + n) ((unary n).reverse ++ rev))
      (n + 1) := by
  induction n generalizing c rev with
  | zero => exact one (by cases ord <;> unfold indexCfg <;> tag_step)
  | succ n ih =>
    have step : Within (indexCfg ord (.copy ord) input d v fixed (n + 1) c rev)
        (indexCfg ord (.copy ord) input d v fixed n (c + 1) (true :: rev)) 1 :=
      one (by cases ord <;> unfold indexCfg <;> tag_step)
    simpa [unary, List.replicate_succ, List.reverse_cons, List.append_assoc, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using append step (ih (true :: rev) (c + 1))

private theorem emitCounter (ord : Bool) (input rev : Word) (d v fixed n : Nat) :
    Within (indexCfg ord (.copy ord) input d v fixed n 0 rev)
      (indexCfg ord (if ord then .token else .valueCount) input d v fixed (n + 1) 0
        ((unary n).reverse ++ rev)) (2 * (n + 1)) := by
  have h := append (copyCounter ord input rev d v fixed n 0)
    (by simpa using restoreCounter ord input ((unary n).reverse ++ rev) d v fixed 0 n)
  simpa [Nat.two_mul] using h


private def rate (lim : Nat) : Nat := 2 * lim + 7

private theorem rate_covers (lim x n : Nat) (hx : x ≤ lim) :
    2 * (x + 1) + 2 + (n + 1) ≤ rate lim * (n + 1) := by
  have hh := Nat.mul_le_mul_right (n + 1) (show 1 ≤ rate lim by unfold rate; omega)
  have hm : rate lim * (n + 1) = rate lim * n + rate lim := by rw [Nat.mul_succ]
  have hn := Nat.mul_le_mul_right n (show 1 ≤ rate lim by unfold rate; omega)
  simp only [Nat.one_mul] at hn
  unfold rate at *
  omega

private theorem scanValues (lim d i j : Nat) (as : List Nat) (suffix rev : Word)
    (hj : j + as.length ≤ lim) :
    Within (atPhase .valueNext (as.flatMap unary ++ suffix) d as.length i j 0 rev [])
      (atPhase .domainNext suffix d 0 i (j + as.length) 0 ((values j as).reverse ++ rev) [])
      (rate lim * (as.flatMap unary).length + 1) := by
  induction as generalizing j rev with
  | nil => simpa [values] using
      (one (by tag_step) : Within (atPhase .valueNext suffix d 0 i j 0 rev [])
        (atPhase .domainNext suffix d 0 i j 0 rev []) 1)
  | cons a as ih =>
    let tail := as.flatMap unary ++ suffix
    have h₁ : Within (atPhase .valueNext (unary a ++ tail) d (as.length + 1) i j 0 rev [])
        (atPhase (.copy true) (unary a ++ tail) d as.length i j 0 rev []) 1 := one (by tag_step)
    have h₂ := emitCounter true (unary a ++ tail) rev d as.length i j
    have h₃ := readToken a d as.length i (j + 1) tail ((unary j).reverse ++ rev)
    have h₄ := ih (j + 1) ((unary a).reverse ++ (unary j).reverse ++ rev)
      (by simp only [List.length_cons] at hj; omega)
    have hhead : 1 + 2 * (j + 1) + (a + 1) ≤ rate lim * (a + 1) := by
      have hj' : j ≤ lim := by omega
      have h := rate_covers lim j a hj'
      omega
    have h := append (append (append h₁ h₂) h₃)
      (by simpa only [List.append_assoc] using h₄)
    have hroom : 1 + 2 * (j + 1) + (a + 1) + (rate lim * (as.flatMap unary).length + 1)
        ≤ rate lim * ((a :: as).flatMap unary).length + 1 := by
      simp only [List.flatMap_cons, List.length_append, unary, List.length_replicate,
        List.length_singleton, Nat.mul_add]
      simp only [Nat.mul_add, Nat.mul_one] at hhead
      omega
    simpa only [List.flatMap_cons, List.append_assoc, tail, List.length_cons,
      Nat.add_right_comm, Nat.add_assoc, values, List.reverse_append] using widen h hroom

private theorem scanDomains (lim i j : Nat) (ds : List (List Nat)) (suffix rev : Word)
    (hi : i + ds.length ≤ lim) (hj : j + total ds ≤ lim) :
    Within (atPhase .domainNext (ds.flatMap (writeList unary) ++ suffix) ds.length 0 i j 0 rev [])
      (atPhase .clearInput suffix 0 0 (i + ds.length) (j + total ds) 0
        ((domains i j ds).reverse ++ rev) [])
      (rate lim * (ds.flatMap (writeList unary)).length + 1) := by
  induction ds generalizing i j rev with
  | nil => simpa [total, domains] using
      (one (by tag_step) : Within (atPhase .domainNext suffix 0 0 i j 0 rev [])
        (atPhase .clearInput suffix 0 0 i j 0 rev []) 1)
  | cons d ds ih =>
    let tail := ds.flatMap (writeList unary) ++ suffix
    let input := unary d.length ++ d.flatMap unary ++ tail
    have h₁ : Within (atPhase .domainNext input (ds.length + 1) 0 i j 0 rev [])
        (atPhase (.copy false) input ds.length 0 i j 0 rev []) 1 := one (by tag_step)
    have h₂ := emitCounter false input rev ds.length 0 j i
    have h₃ := countValues d.length ds.length 0 (i + 1) j (d.flatMap unary ++ tail)
      ((unary i).reverse ++ rev)
    have h₄ := scanValues lim ds.length (i + 1) j d tail
      ((unary d.length).reverse ++ (unary i).reverse ++ rev)
      (by simp only [total, List.map_cons, List.sum_cons] at hj; omega)
    have h₅ := ih (i + 1) (j + d.length)
      ((values j d).reverse ++ (unary d.length).reverse ++ (unary i).reverse ++ rev)
      (by simp only [List.length_cons] at hi; omega)
      (by simp only [total, List.map_cons, List.sum_cons] at hj ⊢; omega)
    have hhead : 1 + 2 * (i + 1) + (d.length + 1) + 1 ≤ rate lim * (d.length + 1) := by
      have hi' : i ≤ lim := by omega
      have hh := rate_covers lim i d.length hi'
      omega
    have h := append (append (append (append h₁ h₂)
      (by simpa only [indexCfg, Bool.false_eq_true, ite_false, input, List.append_assoc] using h₃))
      (by simpa only [Nat.zero_add, List.append_assoc] using h₄))
      (by simpa only [tail, List.append_assoc] using h₅)
    have hroom : 1 + 2 * (i + 1) + (d.length + 1) +
        (rate lim * (d.flatMap unary).length + 1) +
        (rate lim * (ds.flatMap (writeList unary)).length + 1)
        ≤ rate lim * ((d :: ds).flatMap (writeList unary)).length + 1 := by
      simp only [List.flatMap_cons, List.length_append, writeList, unary,
        List.length_replicate, List.length_singleton, Nat.mul_add]
      simp only [Nat.mul_add, Nat.mul_one] at hhead
      omega
    simpa only [List.flatMap_cons, List.append_assoc, tail, input, List.length_cons, writeList,
      Nat.add_right_comm, Nat.add_assoc, total, List.map_cons, List.sum_cons,
      domains, List.reverse_append] using widen h hroom

private theorem emitTotal (j : Nat) (out : Word) :
    Within (atPhase .prefix [] 0 0 0 j 0 [] out)
      (stopped (List.replicate j true ++ out)) (j + 1) := by
  induction j generalizing out with
  | zero => exact one (by tag_step)
  | succ j ih =>
    have step : Within (atPhase .prefix [] 0 0 0 (j + 1) 0 [] out)
        (atPhase .prefix [] 0 0 0 j 0 [] (true :: out)) 1 := one (by tag_step)
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (j + 1)] using append step (ih (true :: out))

private theorem reverse (j : Nat) (rev out : Word) :
    Within (atPhase .reverse [] 0 0 0 j 0 rev out)
      (stopped (unary j ++ rev.reverse ++ out)) (rev.length + j + 2) := by
  induction rev generalizing out with
  | nil =>
    have step : Within (atPhase .reverse [] 0 0 0 j 0 [] out)
        (atPhase .prefix [] 0 0 0 j 0 [] (false :: out)) 1 := one (by tag_step)
    simpa [unary, Nat.add_comm 1] using append step (emitTotal j (false :: out))
  | cons b rev ih =>
    have step : Within (atPhase .reverse [] 0 0 0 j 0 (b :: rev) out)
        (atPhase .reverse [] 0 0 0 j 0 rev (b :: out)) 1 := one (by cases b <;> tag_step)
    have h := append step (ih (b :: out))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply widen (by simpa only [List.append_assoc] using h)
    omega

private theorem clearVariable (i j : Nat) (rev : Word) :
    Within (atPhase .clearVariable [] 0 0 i j 0 rev [])
      (stopped (unary j ++ rev.reverse)) (i + rev.length + j + 3) := by
  induction i with
  | zero =>
    have step : Within (atPhase .clearVariable [] 0 0 0 j 0 rev [])
        (atPhase .reverse [] 0 0 0 j 0 rev []) 1 := one (by tag_step)
    exact widen (by simpa using append step (reverse j rev [])) (by omega)
  | succ i ih =>
    have step : Within (atPhase .clearVariable [] 0 0 (i + 1) j 0 rev [])
        (atPhase .clearVariable [] 0 0 i j 0 rev []) 1 := one (by tag_step)
    exact widen (append step ih) (by omega)

private theorem clearInput (suffix rev : Word) (i j : Nat) :
    Within (atPhase .clearInput suffix 0 0 i j 0 rev [])
      (stopped (unary j ++ rev.reverse)) (suffix.length + i + rev.length + j + 4) := by
  induction suffix with
  | nil =>
    have step : Within (atPhase .clearInput [] 0 0 i j 0 rev [])
        (atPhase .clearVariable [] 0 0 i j 0 rev []) 1 := one (by tag_step)
    exact widen (append step (clearVariable i j rev)) (by simp; omega)
  | cons b suffix ih =>
    have step : Within (atPhase .clearInput (b :: suffix) 0 0 i j 0 rev [])
        (atPhase .clearInput suffix 0 0 i j 0 rev []) 1 := one (by tag_step)
    exact widen (append step ih) (by simp; omega)


@[simp] private theorem unary_length (i : Nat) : (unary i).length = i + 1 := by
  simp [unary]

private theorem values_length (lim j : Nat) (as : List Nat) (h : j + as.length ≤ lim) :
    (values j as).length ≤ rate lim * (as.flatMap unary).length := by
  induction as generalizing j with
  | nil => simp [values]
  | cons a as ih =>
    have hrec := ih (j + 1) (by simp only [List.length_cons] at h; omega)
    have hpart := rate_covers lim j a (by omega)
    simp only [values, List.flatMap_cons, List.length_append, unary_length, Nat.mul_add,
      Nat.mul_one] at *
    omega

private theorem domains_length (lim i j : Nat) (ds : List (List Nat))
    (hi : i + ds.length ≤ lim) (hj : j + total ds ≤ lim) :
    (domains i j ds).length ≤ rate lim * (ds.flatMap (writeList unary)).length := by
  induction ds generalizing i j with
  | nil => simp [domains]
  | cons d ds ih =>
    have hrec := ih (i + 1) (j + d.length)
      (by simp only [List.length_cons] at hi; omega)
      (by simp only [total, List.map_cons, List.sum_cons] at hj ⊢; omega)
    have hv := values_length lim j d (by simp only [total, List.map_cons, List.sum_cons] at hj; omega)
    have hp := rate_covers lim i d.length (by omega)
    simp only [domains, List.flatMap_cons, List.length_append, writeList, unary_length,
      Nat.mul_add, Nat.mul_one] at *
    omega

private theorem total_le (ds : List (List Nat)) : total ds ≤ (ds.flatMap (writeList unary)).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, writeList, unary_length,
      total, List.map_cons, List.sum_cons] at *
    omega

private theorem runs (R : FrameRecord) :
    Within (initList machine (writeRecord R)) (haltList machine (annotated R))
      (4 * (writeRecord R).length ^ 2 + 20 * (writeRecord R).length + 10) := by
  let n := (writeRecord R).length
  let ds := R.domains
  let ts := writeList writeTable R.tables
  let head := unary ds.length
  let body := ds.flatMap (writeList unary)
  have hin : writeRecord R = head ++ body ++ ts := rfl
  have hinit : initList machine (writeRecord R) =
      atPhase .domainCount (writeRecord R) 0 0 0 0 0 [] [] := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    cases k <;> rfl
  have hhalt : haltList machine (annotated R) = stopped (annotated R) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    cases k <;> rfl
  have size : n = ds.length + 1 + body.length + ts.length := by
    simp only [n, hin, List.length_append, head, unary_length]
  have htotal : total ds ≤ n := by
    have hh : total ds ≤ body.length := total_le ds
    omega
  have hds : ds.length ≤ n := by omega
  have hbody : body.length ≤ n := by omega
  have h₁ := countDomains ds.length 0 0 0 (body ++ ts) []
  have h₂ := scanDomains n 0 0 ds ts head.reverse (by simpa using hds) (by simpa using htotal)
  have h₃ := clearInput ts ((domains 0 0 ds).reverse ++ head.reverse) ds.length (total ds)
  have h := append (append h₁ (by simpa only [body, head, List.append_nil, Nat.zero_add] using h₂))
    (by simpa only [Nat.zero_add] using h₃)
  have boundDom := domains_length n 0 0 ds (by simpa using hds) (by simpa using htotal)
  have hroom : ds.length + 1 + (rate n * body.length + 1) +
      (ts.length + ds.length + ((domains 0 0 ds).reverse ++ head.reverse).length + total ds + 4)
      ≤ 4 * n ^ 2 + 20 * n + 10 := by
    change (domains 0 0 ds).length ≤ rate n * body.length at boundDom
    simp only [List.length_append, List.length_reverse, head, unary_length]
    unfold rate at *
    have hn : (2 * n + 7) * n = 2 * n ^ 2 + 7 * n := by ring
    have hm := Nat.mul_le_mul_left (2 * n + 7) hbody
    rw [hn] at hm
    omega
  rw [hinit, hhalt]
  simpa only [annotated, n, hin, List.append_assoc, ds, head, List.reverse_append,
    List.reverse_reverse] using widen h hroom

/-- A quadratic finite-alphabet pass assigns the ordinals without
changing domain order or dropping empty domains. -/
noncomputable def routine : WordRoutine writeRecord id annotated where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X ^ 2 + 20 * Polynomial.X + 10
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by simpa using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem time : polyTime writeRecord id annotated :=
  ⟨routine.code, ⟨routine.finiteAlphabet⟩⟩

end OrderedTags

namespace RawInvalid

open FrameEncodingSpec (FrameRecord TableRecord readCounted readTable readRecord)
open FrameWordScansSpec (Instruction Config Runs Scans readThen unaryNext compile machine clearEntry clears)
open OracleDriver (WordRoutine)
open TimeModelSpec (Word readUnary readList)
open Function (update)
open Turing

private def checked {X : Type} (read : Word → Option (X × Word)) (accept : X → Bool) :
    Word → Option (X × Word) :=
  fun input => (read input).filter (fun p => accept p.1)

private def positive (input : Word) : Bool := input.head? == some true

private def positiveCounted {X : Type} (read : Word → Option (X × Word)) (input : Word) :
    Option (List X × Word) :=
  if positive input then readCounted read input else none

private theorem positiveCounted_eq {X : Type} (read : Word → Option (X × Word)) :
    positiveCounted read = checked (readCounted read) (fun xs => !xs.isEmpty) := by
  funext input
  cases input with
  | nil => rfl
  | cons b tail =>
    cases b with
    | false => rfl
    | true =>
      simp only [positiveCounted, positive, List.head?_cons, beq_self_eq_true, ite_true,
        readCounted, readUnary, checked, Option.bind_eq_bind]
      cases hr : readUnary tail with
      | none => rfl
      | some p =>
        obtain ⟨n, rest⟩ := p
        simp only [Option.map_some, Option.bind_some]
        rw [readList]
        simp only [Option.bind_eq_bind]
        cases read rest with
        | none => rfl
        | some p =>
          obtain ⟨a, ahead⟩ := p
          simp only [Option.bind_some]
          cases readList read n ahead <;> rfl

private theorem readList_checked {X : Type} (read : Word → Option (X × Word))
    (accept : X → Bool) (n : Nat) (input : Word) :
    readList (checked read accept) n input = checked (readList read n) (List.all · accept) input := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    simp only [readList, checked, Option.bind_eq_bind]
    cases h : read input with
    | none => rfl
    | some p =>
      obtain ⟨x, tail⟩ := p
      simp only [Option.bind_some, Option.filter_some]
      cases ha : accept x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_none]
        cases htail : readList read n tail <;> simp [Option.filter, ha]
      | true =>
        simp only [↓reduceIte, Option.bind_some]
        rw [ih]
        cases htail : readList read n tail with
        | none => simp [checked, htail]
        | some pair =>
          obtain ⟨xs, rest⟩ := pair
          cases hall : xs.all accept <;> simp [checked, htail, Option.filter, hall, ha]

private theorem readCounted_checked {X : Type} (read : Word → Option (X × Word))
    (accept : X → Bool) :
    readCounted (checked read accept) = checked (readCounted read) (List.all · accept) := by
  funext input
  simp only [readCounted, checked, Option.bind_eq_bind]
  cases h : readUnary input with
  | none => rfl
  | some p => exact readList_checked read accept p.1 p.2

private theorem readThen_checked {X Y Z : Type}
    (left : Word → Option (X × Word)) (right : Word → Option (Y × Word))
    (p : X → Bool) (q : Y → Bool) (good : Z → Bool) (combine : X → Y → Z)
    (hgood : ∀ x y, good (combine x y) = (p x && q y)) :
    readThen combine (checked left p) (checked right q) =
      checked (readThen combine left right) good := by
  funext input
  simp only [checked, readThen, Option.bind_eq_bind]
  cases h : left input with
  | none => rfl
  | some pair =>
    obtain ⟨x, tail⟩ := pair
    cases hr : right tail with
    | none =>
      cases hp : p x <;> simp [Option.filter, hp, hr]
    | some pair =>
      obtain ⟨y, rest⟩ := pair
      cases hp : p x <;> cases hq : q y <;> simp [Option.filter, hp, hq, hr, hgood]

private def tableGood (T : TableRecord) : Bool := !T.rows.isEmpty

private def readPositiveTable : Word → Option (TableRecord × Word) :=
  readThen TableRecord.mk (readCounted readUnary) (positiveCounted (readCounted readUnary))

private theorem readPositiveTable_eq : readPositiveTable = checked readTable tableGood := by
  unfold readPositiveTable
  rw [positiveCounted_eq]
  have all : checked (readCounted readUnary) (fun _ => true) = readCounted readUnary := by
    funext input
    unfold checked
    cases readCounted readUnary input <;> rfl
  nth_rw 1 [← all]
  rw [readThen_checked _ _ _ _ tableGood _ (fun _ _ => rfl)]
  rfl

private def domainGood (ds : List (List Nat)) : Bool := ds.all (fun xs => !xs.isEmpty)

private def frameGood (R : FrameRecord) : Bool :=
  domainGood R.domains && R.tables.all tableGood

private def readPositiveFrame : Word → Option (FrameRecord × Word) :=
  readThen FrameRecord.mk (readCounted (positiveCounted readUnary)) (readCounted readPositiveTable)

private theorem readPositiveFrame_eq :
    readPositiveFrame = checked
      (readThen FrameRecord.mk (readCounted (readCounted readUnary)) (readCounted readTable))
      frameGood := by
  unfold readPositiveFrame
  rw [positiveCounted_eq, readPositiveTable_eq, readCounted_checked, readCounted_checked]
  exact readThen_checked _ _ _ _ _ _ (fun _ _ => rfl)

private def parsedInvalid (input : Word) : Bool :=
  match readPositiveFrame input with
  | some (_, []) => false
  | _ => true

/-- Check the original domain counts and original table row counts.
Syntactically invalid records also give a negative flag. -/
def invalidFromWord (input : Word) : Bool :=
  ((readRecord input).map recordInvalid).getD true

private theorem parsedInvalid_eq (input : Word) : parsedInvalid input = invalidFromWord input := by
  have hform : ∀ R : FrameRecord, (!frameGood R) = recordInvalid R := by
    intro R
    simp only [frameGood, domainGood, tableGood, recordInvalid, Bool.not_and,
      List.all_eq_not_any_not, Bool.not_not]
  unfold parsedInvalid invalidFromWord readRecord
  rw [readPositiveFrame_eq]
  simp only [checked, readThen, Option.bind_eq_bind]
  cases hd : readCounted (readCounted readUnary) input with
  | none => rfl
  | some p =>
    obtain ⟨ds, tail⟩ := p
    simp only [Option.bind_some]
    cases ht : readCounted readTable tail with
    | none => rfl
    | some p =>
      obtain ⟨ts, rest⟩ := p
      cases rest with
      | nil =>
        have h := hform ⟨ds, ts⟩
        cases hg : frameGood ⟨ds, ts⟩ <;>
          simp [Option.filter, hg] at * <;> exact h
      | cons b rest =>
        simp only [Option.bind_some, Option.pure_def, Option.filter_some]
        cases frameGood ⟨ds, ts⟩ <;> simp

open FrameWordScansSpec (scans_unary scans_counted scans_then clear_runs words_polyTime_of_runs)
open FrameWordScansSpec.Runs

private theorem scans_positive {K Label X : Type} [DecidableEq K]
    (code : Label → Instruction K Label) (src : K) (scratch : Finset K)
    (check restore entry done malformed : Label)
    (reader : Word → Option (X × Word)) (rate : Nat)
    (hcheck : code check = .pop src (unaryNext restore malformed malformed))
    (hrestore : code restore = .push src true entry)
    (hscan : Scans code src scratch entry done malformed (readCounted reader) rate) :
    Scans code src scratch check done malformed (positiveCounted reader) (rate + 2) := by
  intro stk reg input hstk
  cases input with
  | nil =>
    have h : Runs code ⟨some check, reg, update stk src []⟩
        ⟨some malformed, none, update stk src []⟩ 1 := by
      apply Runs.one
      simp [compile, hcheck, Function.update_idem, unaryNext]
    change ∃ result : Config K Label, result.l = some malformed ∧ _ ∧ _
    refine ⟨_, rfl, ?_, h.mono (by simp)⟩
    intro k hk hnot
    exact Function.update_of_ne hk _ _
  | cons b tail =>
    cases b with
    | false =>
      have h : Runs code ⟨some check, reg, update stk src (false :: tail)⟩
          ⟨some malformed, some false, update stk src tail⟩ 1 := by
        apply Runs.one
        simp [compile, hcheck, Function.update_idem, unaryNext]
      change ∃ result : Config K Label, result.l = some malformed ∧ _ ∧ _
      refine ⟨_, rfl, ?_, h.mono (by simp only [List.length_cons, Nat.add_mul]; omega)⟩
      intro k hk hnot
      exact Function.update_of_ne hk _ _
    | true =>
      have h : Runs code ⟨some check, reg, update stk src (true :: tail)⟩
          ⟨some restore, some true, update stk src tail⟩ 1 := by
        apply Runs.one
        simp [compile, hcheck, Function.update_idem, unaryNext]
      have hr : Runs code ⟨some restore, some true, update stk src tail⟩
          ⟨some entry, some true, update stk src (true :: tail)⟩ 1 := by
        apply Runs.one
        simp [compile, hrestore, Function.update_idem]
      have hs := hscan stk (some true) (true :: tail) hstk
      simp only [positiveCounted, positive, List.head?_cons, beq_self_eq_true, ite_true]
      cases hparse : readCounted reader (true :: tail) with
      | none =>
        rw [hparse] at hs
        obtain ⟨result, hl, hkeep, hrun⟩ := hs
        exact ⟨result, hl, hkeep, ((h.append hr).append hrun).mono (by
          rw [Nat.add_mul]
          omega)⟩
      | some p =>
        obtain ⟨xs, rest⟩ := p
        rw [hparse] at hs
        obtain ⟨hlen, finalReg, hrun⟩ := hs
        exact ⟨hlen, finalReg, ((h.append hr).append hrun).mono (by
          rw [Nat.add_mul]
          omega)⟩

set_option backward.isDefEq.respectTransparency false in
private inductive Field where
  | domains | domain | tables | scope | rows | row
  deriving DecidableEq, Fintype

private inductive Port where
  | stream | ctr (field : Field) | output
  deriving DecidableEq, Fintype

private inductive Label where
  | check (field : Field)
  | restore (field : Field)
  | count (field : Field)
  | increment (field : Field)
  | loop (field : Field)
  | token (field : Field)
  | eof | malformed
  | clear (bit : Bool) (port : Port)
  | reply (bit : Bool)
  | halt
  deriving DecidableEq, Fintype

private def item : Field → Label
  | .domains => .check .domain
  | .domain => .token .domain
  | .tables => .count .scope
  | .scope => .token .scope
  | .rows => .count .row
  | .row => .token .row

private def nextField : Field → Label
  | .domains => .count .tables
  | .domain => .loop .domains
  | .tables => .eof
  | .scope => .check .rows
  | .rows => .loop .tables
  | .row => .loop .rows

private def nextClear (bit : Bool) : Port → Label
  | .stream => .clear bit (.ctr .domains)
  | .ctr .domains => .clear bit (.ctr .domain)
  | .ctr .domain => .clear bit (.ctr .tables)
  | .ctr .tables => .clear bit (.ctr .scope)
  | .ctr .scope => .clear bit (.ctr .rows)
  | .ctr .rows => .clear bit (.ctr .row)
  | .ctr .row | .output => .reply bit

private def code : Label → Instruction Port Label
  | .check f => .pop .stream (unaryNext (.restore f) .malformed .malformed)
  | .restore f => .push .stream true (.count f)
  | .count f => .pop .stream (unaryNext (.increment f) (.loop f) .malformed)
  | .increment f => .push (.ctr f) true (.count f)
  | .loop f => .pop (.ctr f) (fun b => if b.isSome then item f else nextField f)
  | .token f => .pop .stream (unaryNext (.token f) (.loop f) .malformed)
  | .eof => .pop .stream (fun b => .clear b.isSome .stream)
  | .malformed => .go (.clear true .stream)
  | .clear bit p => .discard p (nextClear bit p)
  | .reply bit => .push .output bit .halt
  | .halt => .stop

private theorem scans_list (f : Field) (hf : item f = .token f) :
    Scans code .stream {.ctr f} (.count f) (nextField f) .malformed
      (readCounted readUnary) 4 := by
  have hs := scans_unary code Port.stream (Label.token f) (Label.loop f) Label.malformed rfl
  exact scans_counted code .stream (.ctr f) (by intro h; cases h)
    ∅ (by simp) (.count f) (.increment f) (.loop f) (.token f) (nextField f) .malformed
    readUnary 1 rfl rfl (by rw [code, hf]) hs

private theorem scans_domains :
    Scans code .stream {.ctr .domains, .ctr .domain} (.count .domains) (.count .tables)
      .malformed (readCounted (positiveCounted readUnary)) 9 := by
  have hd := scans_positive code .stream {.ctr .domain} (.check .domain) (.restore .domain)
    (.count .domain) (.loop .domains) .malformed readUnary 4 rfl rfl (scans_list .domain rfl)
  exact scans_counted code .stream (.ctr .domains) (by decide) {.ctr .domain} (by decide)
    (.count .domains) (.increment .domains) (.loop .domains) (.check .domain) (.count .tables)
    .malformed (positiveCounted readUnary) 6 rfl rfl rfl hd

private theorem scans_rows :
    Scans code .stream {.ctr .rows, .ctr .row} (.check .rows) (.loop .tables)
      .malformed (positiveCounted (readCounted readUnary)) 9 := by
  have hr := scans_counted code .stream (.ctr .rows) (by decide) {.ctr .row} (by decide)
    (.count .rows) (.increment .rows) (.loop .rows) (.count .row) (.loop .tables)
    .malformed (readCounted readUnary) 4 rfl rfl rfl (scans_list .row rfl)
  exact scans_positive code .stream {.ctr .rows, .ctr .row} (.check .rows) (.restore .rows)
    (.count .rows) (.loop .tables) .malformed (readCounted readUnary) 7 rfl rfl hr

private theorem scans_table :
    Scans code .stream ({.ctr .scope} ∪ {.ctr .rows, .ctr .row})
      (.count .scope) (.loop .tables) .malformed readPositiveTable 13 :=
  scans_then code .stream _ _ (.count .scope) (.check .rows) (.loop .tables)
    .malformed TableRecord.mk _ _ 4 9 (scans_list .scope rfl) scans_rows

private theorem scans_tables :
    Scans code .stream (insert (.ctr .tables)
      ({.ctr .scope} ∪ {.ctr .rows, .ctr .row}))
      (.count .tables) .eof .malformed (readCounted readPositiveTable) 16 :=
  scans_counted code .stream (.ctr .tables) (by decide)
    _ (by decide) (.count .tables) (.increment .tables) (.loop .tables)
    (.count .scope) .eof .malformed readPositiveTable 13 rfl rfl rfl scans_table

private theorem scans_frame :
    Scans code .stream
      ({.ctr .domains, .ctr .domain} ∪ insert (.ctr .tables)
        ({.ctr .scope} ∪ {.ctr .rows, .ctr .row}))
      (.count .domains) .eof .malformed readPositiveFrame 25 :=
  scans_then code .stream _ _ (.count .domains) (.count .tables) .eof
    .malformed FrameRecord.mk _ _ 9 16 scans_domains scans_tables

private def cleanup (bit : Bool) : List (Label × Port) :=
  [(.clear bit .stream, .stream),
    (.clear bit (.ctr .domains), .ctr .domains),
    (.clear bit (.ctr .domain), .ctr .domain),
    (.clear bit (.ctr .tables), .ctr .tables),
    (.clear bit (.ctr .scope), .ctr .scope),
    (.clear bit (.ctr .rows), .ctr .rows),
    (.clear bit (.ctr .row), .ctr .row)]

private theorem cleanup_code (bit : Bool) : clears code (.reply bit) (cleanup bit) := by
  simp [cleanup, clears, clearEntry, code, nextClear]

private abbrev tm := machine code Port.stream Port.output (Label.count .domains)

private theorem finish (stk : Port → Word) (reg : Option Bool) (bit : Bool) (n : Nat)
    (hsize : ∀ p, (stk p).length ≤ n) (hout : stk .output = []) :
    Runs code ⟨some (.clear bit .stream), reg, stk⟩ (haltList tm [bit])
      (7 * (n + 1) + 2) := by
  obtain ⟨finalReg, hr⟩ := clear_runs code (.reply bit) (cleanup bit) (cleanup_code bit) stk reg n hsize
  have hempty : (fun p => if p ∈ (cleanup bit).map Prod.snd then ([] : Word) else stk p) =
      fun (_ : Port) => [] := by
    funext p
    cases p with
    | stream => simp [cleanup]
    | ctr f => cases f <;> simp [cleanup]
    | output => simp [cleanup, hout]
  change Runs code ⟨some (.clear bit .stream), reg, stk⟩
      ⟨some (.reply bit), finalReg, _⟩ (7 * (n + 1)) at hr
  rw [hempty] at hr
  have push : Runs code ⟨some (.reply bit), finalReg, fun _ => []⟩
      ⟨some .halt, finalReg, update (fun _ => []) .output [bit]⟩ 1 := by
    apply Runs.one
    rfl
  have stop : Runs code ⟨some .halt, finalReg, update (fun _ => []) .output [bit]⟩
      (haltList tm [bit]) 1 := by
    apply Runs.one
    change some (⟨none, none, update (fun _ => []) Port.output [bit]⟩ : Config Port Label) = _
    congr 2
    funext p
    cases p <;> rfl
  simpa only [Nat.add_assoc] using (hr.append push).append stop

def flagWord (input : Word) : Word := [invalidFromWord input]

private theorem runs (input : Word) :
    Runs code (initList tm input) (haltList tm (flagWord input))
      (400 * (input.length + 1)) := by
  have init_eq : initList tm input =
      ⟨some (.count .domains), none, update (fun _ => []) Port.stream input⟩ := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  rw [init_eq]
  change Runs code _ (haltList tm [invalidFromWord input]) _
  rw [← parsedInvalid_eq]
  let stk : Port → Word := fun _ => []
  have hs := scans_frame stk none input (fun _ _ => rfl)
  unfold parsedInvalid
  cases hp : readPositiveFrame input with
  | none =>
    rw [hp] at hs
    obtain ⟨res, label, keep, scan⟩ := hs
    have finishStep : Runs code res ⟨some (.clear true .stream), res.var, res.stk⟩ 1 := by
      apply Runs.one
      cases res
      simp_all [compile, code]
    have bound (p : Port) : (res.stk p).length ≤ 51 * (input.length + 1) := by
      have h := scan.stackLength_le p
      have hstart : (update stk Port.stream input p).length ≤ input.length := by
        by_cases h : p = .stream <;> simp [stk, h, Function.update_of_ne]
      change _ ≤ (update stk Port.stream input p).length + _ at h
      omega
    have empty : res.stk .output = [] := keep Port.output (by decide) (by decide)
    have hfinish := finish res.stk res.var true (51 * (input.length + 1)) bound empty
    exact ((scan.append finishStep).append hfinish).mono (by omega)
  | some p =>
    obtain ⟨R, rest⟩ := p
    rw [hp] at hs
    obtain ⟨short, reg, scan⟩ := hs
    let bit := !rest.isEmpty
    have outEq : (match some (R, rest) with
        | some (_, []) => false
        | _ => true) = bit := by
      cases rest <;> rfl
    rw [outEq]
    have finishStep : Runs code ⟨some .eof, reg, update stk .stream rest⟩
        ⟨some (.clear bit .stream), rest.head?, update stk .stream rest.tail⟩ 1 := by
      apply Runs.one
      cases rest <;> simp [compile, code, bit, Function.update_idem]
    have bound (p : Port) : (update stk .stream rest.tail p).length ≤ input.length := by
      by_cases h : p = .stream
      · subst p
        simp only [Function.update_self]
        cases rest with
        | nil => simp
        | cons b tail => simp only [List.tail_cons, List.length_cons] at *; omega
      · simp [stk, Function.update_of_ne h]
    have empty : update stk .stream rest.tail .output = [] :=
      Function.update_of_ne (by decide) _ _
    have hfinish := finish (update stk .stream rest.tail) rest.head? bit input.length bound empty
    exact ((scan.append finishStep).append hfinish).mono (by omega)

/-- Scan domain and table counts and reject malformed words, with a uniform
linear bound on the native scan and cleanup. -/
noncomputable def routine : WordRoutine id id flagWord :=
  Classical.choice (OracleDriver.WordRoutine.of_polyTime
    (words_polyTime_of_runs code .stream .output (.count .domains) (400 * Polynomial.X + 400)
      flagWord (fun input => by simpa [Nat.mul_add] using runs input)))

theorem invalidFromWord_prepared (context : FrameRecord → Word) (input : Word) :
    invalidFromWord input = (prepareFromWord context input).invalid := by
  unfold invalidFromWord prepareFromWord
  cases readRecord input <;> rfl

theorem flagWord_length (input : Word) : (flagWord input).length = 1 := rfl

end RawInvalid

namespace OrderedScan

open FrameEncoding
open TimeModelSpec (Word unary readList pairWords separatePair optionalPair polyTime)
open Polynomial (C X)
open private polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

private theorem outputSize (readOne : Word → Word → Option (Word × Word)) (bound : Polynomial Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ bound.eval (store.length + input.length))
    (store : Word) (n : Nat) (input : Word) (reports : List Word) (tail : Word)
    (h : readList (readOne store) n input = some (reports, tail)) :
    tail.length ≤ input.length ∧
      (FrameWordScans.recordStream reports).length ≤
        n * (2 * bound.eval (store.length + input.length) + 1) := by
  induction n generalizing input reports tail with
  | zero =>
    cases h
    simp [FrameWordScans.recordStream]
  | succ n ih =>
    change ((readOne store input).bind fun p =>
      (readList (readOne store) n p.2).bind fun q => some (p.1 :: q.1, q.2)) = some (reports, tail) at h
    obtain ⟨⟨report, rest⟩, hfirst, hmore⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out, ending⟩, hn, he⟩ := Option.bind_eq_some_iff.mp hmore
    have he := Option.some.inj he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    obtain ⟨hrest, hreport⟩ := hbound store input report rest hfirst
    obtain ⟨htail, hout⟩ := ih rest out ending hn
    refine ⟨htail.trans hrest, ?_⟩
    simp only [FrameWordScans.recordStream, List.flatMap_cons, List.length_append,
      TopicsUA.CSP.pairWords_length, List.length_nil, Nat.add_zero] at hout ⊢
    rw [Nat.succ_mul n]
    have hm : bound.eval (store.length + rest.length) ≤ bound.eval (store.length + input.length) :=
      polynomial_eval_mono bound (Nat.add_le_add_left hrest store.length)
    have hmul := Nat.mul_le_mul_left n (show 2 * bound.eval (store.length + rest.length) + 1 ≤
      2 * bound.eval (store.length + input.length) + 1 by omega)
    omega

/-- Apply a checked local reader in the order of a counted list. Its
polynomial output bound includes the accumulated length-delimited replies
in the space and work charged to the native loop. -/
theorem collectTime
    (readOne : Word → Word → Option (Word × Word)) (bound : Polynomial Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ bound.eval (store.length + input.length))
    (hOne : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2)) :
    polyTime optionalPair optionalPair (TableScan.collect readOne) := by
  let size : Polynomial Nat := X + C 2 * X * (C 2 * bound + C 1)
  have hsize : ∀ (n : Nat) (value : TableScan.ScanState) i, i ≤ n →
      (TableScan.encodeState ((TableScan.stepState readOne)^[i] value)).length ≤
        size.eval (CountedWordLoop.encodeWith TableScan.encodeState (n, value)).length := by
    intro n value i hi
    rw [TableScan.iteratedState_agrees]
    cases value with
    | none =>
      change ((TableScan.step readOne)^[i] []).length ≤ _
      rw [Function.iterate_fixed (TableScan.step_empty readOne)]
      exact Nat.zero_le _
    | some v =>
      obtain ⟨store, written, remaining⟩ := v
      let s := (CountedWordLoop.encodeWith TableScan.encodeState (n, some (store, written, remaining))).length
      change ((TableScan.step readOne)^[i] (TableScan.state store written remaining)).length ≤ size.eval s
      rw [TableScan.iterate_state]
      have hraw : 2 * store.length + 2 * written.length + remaining.length + 3 ≤ s := by
        simp only [s, CountedWordLoop.encodeWith, TableScan.encodeState, List.length_append, TableScan.state_length]
        omega
      have hn : n ≤ s := by simp [s, CountedWordLoop.encodeWith, unary]
      have hs : size.eval s = s + 2 * (s * (2 * bound.eval s + 1)) := by
        simp [size, Nat.mul_assoc]
      rw [hs]
      cases h : readList (readOne store) i remaining with
      | none => exact Nat.zero_le _
      | some q =>
        obtain ⟨reports, tail⟩ := q
        simp only [Option.map_some, Option.getD_some, TableScan.state_length, List.length_append]
        obtain ⟨htail, hout⟩ := outputSize readOne bound hbound store i remaining reports tail h
        have hlocal : bound.eval (store.length + remaining.length) ≤ bound.eval s :=
          polynomial_eval_mono bound (show store.length + remaining.length ≤ s by omega)
        have hper : 2 * bound.eval (store.length + remaining.length) + 1 ≤ 2 * bound.eval s + 1 := by omega
        have hall := Nat.mul_le_mul_right (2 * bound.eval s + 1) (hi.trans hn)
        have hmul := Nat.mul_le_mul_left i hper
        change (reports.flatMap (fun report => pairWords report [])).length ≤ _ at hout
        have hacc := hout.trans (hmul.trans hall)
        omega
  have hprepare : polyTime optionalPair (CountedWordLoop.encodeWith TableScan.encodeState)
      TableScan.prepareState :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun _ => rfl) (fun input => by
        unfold CountedWordLoop.encodeWith CountedWordLoop.encode
        change unary (TableScan.prepare input).1 ++ TableScan.encodeState (TableScan.prepareState input).2 =
          unary (TableScan.prepare input).1 ++ (TableScan.prepare input).2
        rw [TableScan.prepareState_enc]) TableScan.prepareTime
  have hfinish : polyTime TableScan.encodeState optionalPair (TableScan.finish ∘ TableScan.encodeState) :=
    RetainedPair.reencode TableScan.encodeState (fun _ => rfl) (fun _ => rfl) TableScan.finishTime
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprepare
    (CountedWordLoop.iterateEncodedTime (TableScan.stepStateTime readOne hOne) size hsize)) hfinish
  convert h using 1
  funext input
  simp only [Function.comp_apply, TableScan.iteratedState_agrees, TableScan.prepareState_enc]
  exact (TableScan.collect_agrees readOne input).symm

end OrderedScan

namespace PlanAddress

open TimeModelSpec (Word unary)
open OracleDriver (ExactRun WordRoutine)
open Turing TM2.Stmt

private theorem idxOf_map_injective {α β : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] {f : α → β} (hf : Function.Injective f)
    (xs : List α) (x : α) : (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = x
    · subst a
      simp
    · simp [h, hf.eq_iff, ih]

/-- The offset of a pair in the row-major product of the ordered value tags.
The formula uses the first occurrence of each tag and also holds for lists
with duplicates. -/
theorem product_idxOf {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ ys) :
    (xs.product ys).idxOf (x, y) = xs.idxOf x * ys.length + ys.idxOf y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    change ((ys.map (a, ·)) ++ xs.product ys).idxOf (x, y) = _
    by_cases he : a = x
    · subst a
      rw [List.idxOf_append_of_mem (a := (x, y)) (by simpa using hy), List.idxOf_cons_self]
      simpa using (idxOf_map_injective (f := (x, ·)) (by
        intro b c h
        exact congrArg Prod.snd h) ys y)
    · have hm : (x, y) ∉ ys.map (a, ·) := by
        simp [he]
      rw [List.idxOf_append_of_notMem hm, List.length_map, List.idxOf_cons_ne _ he]
      have hxs : x ∈ xs := by simpa [Ne.symm he] using hx
      rw [ih hxs, Nat.succ_mul]
      omega

def encode (p : Nat × Nat × Nat) : Word :=
  unary p.1 ++ unary p.2.1 ++ unary p.2.2

def address (p : Nat × Nat × Nat) : Word :=
  true :: unary (p.1 * p.2.1 + p.2.2)

private inductive Stack | input | left | width | scratch | count | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .left, .width, .scratch, .count, .output}, fun x => by cases x <;> simp⟩

private inductive Phase | left | width | right | multiply | copyWidth | restoreWidth | clearWidth | emit
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.left, .width, .right, .multiply, .copyWidth, .restoreWidth, .clearWidth, .emit},
    fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def gotoPhase (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def stop : Stmt := load (fun _ => none) halt

private def unaryStep (dst : Stack) (here next : Phase) : Stmt :=
  pop .input (fun _ b => b)
    (branch (fun x => x.getD false) (push dst (fun _ => true) (gotoPhase here)) (gotoPhase next))

private def program : Phase → Stmt
  | .left => unaryStep .left .left .width
  | .width => unaryStep .width .width .right
  | .right => unaryStep .count .right .multiply
  | .multiply =>
    pop .left (fun _ b => b) (branch Option.isSome (gotoPhase .copyWidth) (gotoPhase .clearWidth))
  | .copyWidth =>
    pop .width (fun _ b => b)
      (branch Option.isSome (push .scratch (fun _ => true)
        (push .count (fun _ => true) (gotoPhase .copyWidth))) (gotoPhase .restoreWidth))
  | .restoreWidth =>
    pop .scratch (fun _ b => b)
      (branch Option.isSome (push .width (fun _ => true) (gotoPhase .restoreWidth))
        (gotoPhase .multiply))
  | .clearWidth =>
    pop .width (fun _ b => b) (branch Option.isSome (gotoPhase .clearWidth)
      (push .output (fun _ => false) (gotoPhase .emit)))
  | .emit =>
    pop .count (fun _ b => b) (branch Option.isSome (push .output (fun _ => true) (gotoPhase .emit))
      (push .output (fun _ => true) stop))

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .left
  σ := Option Bool
  initialState := none
  m := program

private def ones (n : Nat) : Word := List.replicate n true

private def words (input : Word) (left width scratch count : Nat) (output : Word) : Stack → Word
  | .input => input
  | .left => ones left
  | .width => ones width
  | .scratch => ones scratch
  | .count => ones count
  | .output => output

private def cfg (p : Option Phase) (input : Word) (left width scratch count : Nat) (output : Word) :
    machine.Cfg :=
  ⟨p, none, words input left width scratch count output⟩

private abbrev atPhase (p : Phase) := cfg (some p)
private abbrev stopped := cfg none [] 0 0 0 0

private theorem unary_zero : unary 0 = [false] := rfl

private theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := rfl

local macro "address_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, unaryStep,
    gotoPhase, stop, unary_zero, words, ones, Function.update] <;>
    (apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext key; cases key <;>
      simp [Function.update, words, ones, List.replicate_succ]))

private theorem parseLeft (n a : Nat) (tail : Word) :
    ExactRun machine.step (atPhase .left (unary n ++ tail) a 0 0 0 [])
      (atPhase .width tail (a + n) 0 0 0 []) (n + 1) := by
  induction n generalizing a with
  | zero => exact ExactRun.one (by address_step)
  | succ n ih =>
    rw [unary_succ, List.cons_append]
    have first : machine.step (atPhase .left (true :: (unary n ++ tail)) a 0 0 0 []) =
        some (atPhase .left (unary n ++ tail) (a + 1) 0 0 0 []) := by address_step
    simpa only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using
      (ExactRun.one first).append (ih (a + 1))

private theorem parseWidth (n a b : Nat) (tail : Word) :
    ExactRun machine.step (atPhase .width (unary n ++ tail) a b 0 0 [])
      (atPhase .right tail a (b + n) 0 0 []) (n + 1) := by
  induction n generalizing b with
  | zero => exact ExactRun.one (by address_step)
  | succ n ih =>
    rw [unary_succ, List.cons_append]
    have first : machine.step (atPhase .width (true :: (unary n ++ tail)) a b 0 0 []) =
        some (atPhase .width (unary n ++ tail) a (b + 1) 0 0 []) := by address_step
    simpa only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using
      (ExactRun.one first).append (ih (b + 1))

private theorem parseRight (n a b c : Nat) :
    ExactRun machine.step (atPhase .right (unary n) a b 0 c [])
      (atPhase .multiply [] a b 0 (c + n) []) (n + 1) := by
  induction n generalizing c with
  | zero => exact ExactRun.one (by address_step)
  | succ n ih =>
    rw [unary_succ]
    have first : machine.step (atPhase .right (true :: unary n) a b 0 c []) =
        some (atPhase .right (unary n) a b 0 (c + 1) []) := by address_step
    simpa only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using
      (ExactRun.one first).append (ih (c + 1))

private theorem copyWidth (n a s c : Nat) :
    ExactRun machine.step (atPhase .copyWidth [] a n s c [])
      (atPhase .restoreWidth [] a 0 (s + n) (c + n) []) (n + 1) := by
  induction n generalizing s c with
  | zero => exact ExactRun.one (by address_step)
  | succ n ih =>
    have first : machine.step (atPhase .copyWidth [] a (n + 1) s c []) =
        some (atPhase .copyWidth [] a n (s + 1) (c + 1) []) := by address_step
    simpa only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using
      (ExactRun.one first).append (ih (s + 1) (c + 1))

private theorem restoreWidth (n a b c : Nat) :
    ExactRun machine.step (atPhase .restoreWidth [] a b n c [])
      (atPhase .multiply [] a (b + n) 0 c []) (n + 1) := by
  induction n generalizing b with
  | zero => exact ExactRun.one (by address_step)
  | succ n ih =>
    have first : machine.step (atPhase .restoreWidth [] a b (n + 1) c []) =
        some (atPhase .restoreWidth [] a (b + 1) n c []) := by address_step
    simpa only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using
      (ExactRun.one first).append (ih (b + 1))

private theorem multiply (a b c : Nat) :
    ExactRun machine.step (atPhase .multiply [] a b 0 c [])
      (atPhase .clearWidth [] 0 b 0 (a * b + c) []) (a * (2 * b + 3) + 1) := by
  induction a generalizing c with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    exact ExactRun.one (by address_step)
  | succ a ih =>
    have first : machine.step (atPhase .multiply [] (a + 1) b 0 c []) =
        some (atPhase .copyWidth [] a b 0 c []) := by address_step
    have pass := (((ExactRun.one first).append (copyWidth b a 0 c)).append
      (show ExactRun machine.step (atPhase .restoreWidth [] a 0 (0 + b) (c + b) [])
        (atPhase .multiply [] a b 0 (c + b) []) (b + 1) from by
          simpa only [Nat.zero_add] using restoreWidth b a 0 (c + b))).append (ih (c + b))
    have out : (a + 1) * b + c = a * b + (c + b) := by rw [Nat.add_mul]; omega
    have ticks : (a + 1) * (2 * b + 3) + 1 =
        1 + (b + 1) + (b + 1) + (a * (2 * b + 3) + 1) := by rw [Nat.add_mul]; omega
    rw [out, ticks]
    exact pass

private theorem clearWidth (b c : Nat) :
    ExactRun machine.step (atPhase .clearWidth [] 0 b 0 c [])
      (atPhase .emit [] 0 0 0 c [false]) (b + 1) := by
  induction b with
  | zero => exact ExactRun.one (by address_step)
  | succ b ih =>
    have first : machine.step (atPhase .clearWidth [] 0 (b + 1) 0 c []) =
        some (atPhase .clearWidth [] 0 b 0 c []) := by address_step
    simpa only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using (ExactRun.one first).append ih

private theorem emit (n : Nat) (out : Word) :
    ExactRun machine.step (atPhase .emit [] 0 0 0 n out)
      (stopped (true :: (ones n ++ out))) (n + 1) := by
  induction n generalizing out with
  | zero => exact ExactRun.one (by address_step)
  | succ n ih =>
    have first : machine.step (atPhase .emit [] 0 0 0 (n + 1) out) =
        some (atPhase .emit [] 0 0 0 n (true :: out)) := by address_step
    have outEq : ones (n + 1) ++ out = ones n ++ true :: out := by
      change List.replicate (n + 1) true ++ out = _
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [outEq]
    simpa only [Nat.succ_eq_add_one, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using
      (ExactRun.one first).append (ih (true :: out))

private theorem init_eq (input : Word) :
    initList machine input = atPhase .left input 0 0 0 0 [] := by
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

private def charge (a b c : Nat) : Nat :=
  (a + 1) + (b + 1) + (c + 1) + (a * (2 * b + 3) + 1) + (b + 1) + (a * b + c + 1)

private theorem runs (a b c : Nat) :
    ExactRun machine.step (initList machine (encode (a, b, c)))
      (haltList machine (address (a, b, c))) (charge a b c) := by
  rw [init_eq, halt_eq]
  have start := parseLeft a 0 (unary b ++ unary c)
  have width := parseWidth b a 0 (unary c)
  have right := parseRight c a b 0
  simp only [Nat.zero_add] at start width right
  simpa only [encode, address, List.append_assoc, charge, ones, unary] using
    (((((start.append width).append right).append (multiply a b c)).append
      (clearWidth b (a * b + c))).append (emit (a * b + c) [false]))

private theorem charge_bound (a b c : Nat) :
    charge a b c ≤ (4 * Polynomial.X ^ 2 + 9 * Polynomial.X + 8 : Polynomial Nat).eval
      (encode (a, b, c)).length := by
  let L := (encode (a, b, c)).length
  have len : L = a + b + c + 3 := by
    simp [L, encode, unary]
    omega
  have hm : a * b ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X]
  change charge a b c ≤ 4 * L ^ 2 + 9 * L + 8
  simp only [charge, Nat.mul_add, pow_two]
  have mul : a * (2 * b) = 2 * (a * b) := by ac_rfl
  rw [mul]
  omega

/-- Finite-alphabet construction of a unary lookup directive. The multiplication
copies the width once for every unit of the left ordinal. -/
noncomputable def routine : WordRoutine encode id address where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X ^ 2 + 9 * Polynomial.X + 8
    outputsFun := fun p => {
      steps := charge p.1 p.2.1 p.2.2
      evals_in_steps := by
        rcases p with ⟨a, b, c⟩
        change ExactRun machine.step _ _ (charge a b c)
        simpa only [Equiv.refl, List.map_id_fun, id_eq] using runs a b c
      steps_le_m := charge_bound p.1 p.2.1 p.2.2
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end PlanAddress

namespace PlanStream

open TimeModelSpec (Word unary)
open OracleDriver Turing TM2.Stmt
open Function (update)
open private update_joinedWords monotone_nat_eval from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver

/-- A lookup uses the two value ordinals and the total number of values.
A literal is emitted directly as a constant probe. -/
inductive Directive where
  | bit (value : Bool)
  | cell (left width right : Nat)

def Directive.encode : Directive → Word
  | .bit b => [false, b]
  | .cell a n b => true :: PlanAddress.encode (a, n, b)

def Directive.probe : Directive → MatrixLookup.Probe
  | .bit b => .literal b
  | .cell a n b => .lookup (a * n + b)

def encode (ds : List Directive) : Word := ds.flatMap Directive.encode

def write (ds : List Directive) : Word := ds.flatMap (MatrixLookup.Probe.write ∘ Directive.probe)

private inductive Key | input | argument | serial | written | output
  deriving DecidableEq

private instance : Fintype Key :=
  ⟨{.input, .argument, .serial, .written, .output}, fun x => by cases x <;> simp⟩

private inductive Phase | begin | literal | field1 | field2 | field3 | argument | call | emit | finish | stop
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.begin, .literal, .field1, .field2, .field3, .argument, .call, .emit, .finish, .stop},
    fun x => by cases x <;> simp⟩

private noncomputable def bank : Unit → Routine := fun _ => PlanAddress.routine.bank

private abbrev Driver := Stmt (K := Key) (L := Phase) bank

private noncomputable def jump (p : Phase) : Driver :=
  load (fun s => remember bank s none) (goto fun _ => .inl p)

private noncomputable def pushBit (k : Key) (b : Bool) (next : Driver) : Driver :=
  push (wordStack bank k) (fun _ => b) next

private noncomputable def read (onBit : Bool → Driver) (eof : Driver) : Driver :=
  pop (wordStack bank .input) (remember bank)
    (branch (fun s => s.1.isSome)
      (branch (fun s => s.1.getD false) (onBit true) (onBit false)) eof)

private noncomputable def field (here next : Phase) : Driver :=
  read (fun b => pushBit .serial b (jump (if b then here else next))) (jump next)

private noncomputable def move (src dst : Key) (here next : Phase) : Driver :=
  moveStmt bank (wordStack bank src) (wordStack bank dst) id id (.inl here) (.inl next)

private noncomputable def driver : Phase → Driver
  | .begin => read (fun b => jump (if b then .field1 else .literal)) (jump .finish)
  | .literal => read (fun b => pushBit .written false (pushBit .written b (jump .begin))) (jump .finish)
  | .field1 => field .field1 .field2
  | .field2 => field .field2 .field3
  | .field3 => field .field3 .argument
  | .argument => move .serial .argument .argument .call
  | .call => enterCall bank .call () .argument .argument .emit
  | .emit => move .argument .written .emit .begin
  | .finish => move .written .output .finish .stop
  | .stop => load (fun _ => initialStore bank) halt

private noncomputable abbrev tm : FinTM2 := machine bank driver .input .output .begin

private def slots (input argument serial written output : Word) : Option Key → Word
  | some .input => input
  | some .argument => argument
  | some .serial => serial
  | some .written => written
  | some .output => output
  | none => []

private theorem set_input (i a s w o p : Word) :
    update (slots i a s w o) (some .input) p = slots p a s w o := by
  funext k
  rcases k with _ | k
  · rfl
  cases k <;> rfl

private theorem set_argument (i a s w o p : Word) :
    update (slots i a s w o) (some .argument) p = slots i p s w o := by
  funext k
  rcases k with _ | k
  · rfl
  cases k <;> rfl

private theorem set_serial (i a s w o p : Word) :
    update (slots i a s w o) (some .serial) p = slots i a p w o := by
  funext k
  rcases k with _ | k
  · rfl
  cases k <;> rfl

private theorem set_written (i a s w o p : Word) :
    update (slots i a s w o) (some .written) p = slots i a s p o := by
  funext k
  rcases k with _ | k
  · rfl
  cases k <;> rfl

private theorem set_output (i a s w o p : Word) :
    update (slots i a s w o) (some .output) p = slots i a s w p := by
  funext k
  rcases k with _ | k
  · rfl
  cases k <;> rfl

private noncomputable abbrev cfg (p : Phase) (i a s w o : Word) : tm.Cfg :=
  quiet bank p (slots i a s w o)

private noncomputable def stopped (o : Word) : tm.Cfg :=
  ⟨none, initialStore bank, joinedWords bank (slots [] [] [] [] o)⟩

private theorem init_eq (input : Word) :
    initList tm input = cfg .begin input [] [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k =>
    cases k with
    | none => rfl
    | some k => cases k <;> rfl
  | inr k => rfl

private theorem halt_eq (out : Word) :
    haltList tm out = stopped out := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k =>
    cases k with
    | none => rfl
    | some k => cases k <;> rfl
  | inr k => rfl

private theorem beginCell (tail written : Word) :
    ExactRun tm.step (cfg .begin (true :: tail) [] [] written [])
      (cfg .field1 tail [] [] written []) 1 := by
  apply ExactRun.one
  change some (⟨_, _, update (joinedWords bank (slots (true :: tail) [] [] written []))
      (.inl (some .input)) tail⟩ : tm.Cfg) = _
  simp only [← update_joinedWords, set_input]
  rfl

private theorem literal (b : Bool) (tail written : Word) :
    ExactRun tm.step (cfg .begin (false :: b :: tail) [] [] written [])
      (cfg .begin tail [] [] (b :: false :: written) []) 2 := by
  have first : tm.step (cfg .begin (false :: b :: tail) [] [] written []) =
      some (cfg .literal (b :: tail) [] [] written []) := by
    change some (⟨_, _, update (joinedWords bank (slots (false :: b :: tail) [] [] written []))
      (.inl (some .input)) (b :: tail)⟩ : tm.Cfg) = _
    simp only [← update_joinedWords, set_input]
    rfl
  have next : tm.step (cfg .literal (b :: tail) [] [] written []) =
      some (cfg .begin tail [] [] (b :: false :: written) []) := by
    cases b <;>
      change some (⟨_, _, update (update (update (joinedWords bank
        (slots (_ :: tail) [] [] written [])) (.inl (some .input)) tail)
        (.inl (some .written)) (false :: written)) (.inl (some .written)) (_ :: false :: written)⟩ : tm.Cfg) = _ <;>
      simp only [← update_joinedWords, set_input, set_written] <;> rfl
  exact (ExactRun.one first).append (ExactRun.one next)

private theorem field_run (here next : Phase) (eq : driver here = field here next)
    (n : Nat) (tail serial written : Word) :
    ExactRun tm.step (cfg here (unary n ++ tail) [] serial written [])
      (cfg next tail [] ((unary n).reverse ++ serial) written []) (n + 1) := by
  induction n generalizing serial with
  | zero =>
    apply ExactRun.one
    change some (TM2.stepAux (link bank driver (.inl here)) (initialStore bank)
      (joinedWords bank (slots (false :: tail) [] serial written []))) = _
    rw [link, eq]
    change some (⟨_, _, update (update (joinedWords bank
      (slots (false :: tail) [] serial written [])) (.inl (some .input)) tail)
      (.inl (some .serial)) (false :: serial)⟩ : tm.Cfg) = _
    simp only [← update_joinedWords, set_input, set_serial]
    rfl
  | succ n ih =>
    have first : tm.step (cfg here (true :: (unary n ++ tail)) [] serial written []) =
        some (cfg here (unary n ++ tail) [] (true :: serial) written []) := by
      change some (TM2.stepAux (link bank driver (.inl here)) (initialStore bank)
        (joinedWords bank (slots (true :: (unary n ++ tail)) [] serial written []))) = _
      rw [link, eq]
      change some (⟨_, _, update (update (joinedWords bank
        (slots (true :: (unary n ++ tail)) [] serial written [])) (.inl (some .input)) (unary n ++ tail))
        (.inl (some .serial)) (true :: serial)⟩ : tm.Cfg) = _
      simp only [← update_joinedWords, set_input, set_serial]
      rfl
    have hunary : unary (n + 1) = true :: unary n := rfl
    simpa only [hunary, Nat.succ_eq_add_one, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, Nat.add_comm 1] using (ExactRun.one first).append (ih (true :: serial))

private theorem moveToArgument (input serial written : Word) :
    ExactRun tm.step (cfg .argument input [] serial written [])
      (cfg .call input serial.reverse [] written []) (serial.length + 1) := by
  have h := move_exact (link bank driver) (wordStack bank .serial) (wordStack bank .argument)
    (by decide) id id (.inl .argument) (.inl .call) rfl (initialStore bank)
    (joinedWords bank (slots input [] serial written []))
  change ExactRun tm.step _ ⟨_, _, update (update _ (.inl (some .serial)) [])
    (.inl (some .argument)) ((serial.reverse.map (id ∘ id)) ++ [])⟩ _ at h
  simp only [← update_joinedWords, set_serial, set_argument, List.append_nil, Function.comp_id,
    List.map_id_fun, id_eq] at h
  exact h

private theorem callAddress (input written : Word) (p : Nat × Nat × Nat) :
    ExactRun tm.step (cfg .call input (PlanAddress.encode p) [] written [])
      (cfg .emit input (PlanAddress.address p) [] written [])
      (2 * ((PlanAddress.encode p).length + 1) + PlanAddress.routine.work p +
        2 * ((PlanAddress.address p).length + 1)) := by
  have h := call_exact bank driver () .argument .argument .call .emit rfl
    (slots input (PlanAddress.encode p) [] written []) rfl (PlanAddress.address p)
    (PlanAddress.routine.code.outputsFun p).evals_in_steps
  simp only [set_argument, List.append_nil, slots] at h
  exact h

private theorem emitAddress (input arg written : Word) :
    ExactRun tm.step (cfg .emit input arg [] written [])
      (cfg .begin input [] [] (arg.reverse ++ written) []) (arg.length + 1) := by
  have h := move_exact (link bank driver) (wordStack bank .argument) (wordStack bank .written)
    (by decide) id id (.inl .emit) (.inl .begin) rfl (initialStore bank)
    (joinedWords bank (slots input arg [] written []))
  change ExactRun tm.step _ ⟨_, _, update (update _ (.inl (some .argument)) [])
    (.inl (some .written)) ((arg.reverse.map (id ∘ id)) ++ written)⟩ _ at h
  simp only [← update_joinedWords, set_argument, set_written, Function.comp_id, List.map_id_fun,
    id_eq] at h
  exact h

private theorem finish (written : Word) :
    ExactRun tm.step (cfg .begin [] [] [] written [])
      (stopped written.reverse) (written.length + 3) := by
  have first : tm.step (cfg .begin [] [] [] written []) = some (cfg .finish [] [] [] written []) := by
    change some (⟨_, _, update (joinedWords bank (slots [] [] [] written []))
      (.inl (some .input)) []⟩ : tm.Cfg) = _
    simp only [← update_joinedWords, set_input]
    rfl
  have middle : ExactRun tm.step (cfg .finish [] [] [] written [])
      (cfg .stop [] [] [] [] written.reverse) (written.length + 1) := by
    have h := move_exact (link bank driver) (wordStack bank .written) (wordStack bank .output)
      (by decide) id id (.inl .finish) (.inl .stop) rfl (initialStore bank)
      (joinedWords bank (slots [] [] [] written []))
    change ExactRun tm.step _ ⟨_, _, update (update _ (.inl (some .written)) [])
      (.inl (some .output)) ((written.reverse.map (id ∘ id)) ++ [])⟩ _ at h
    simp only [← update_joinedWords, set_written, set_output, List.append_nil, Function.comp_id,
      List.map_id_fun, id_eq] at h
    exact h
  have last : tm.step (cfg .stop [] [] [] [] written.reverse) = some (stopped written.reverse) := rfl
  have ticks : written.length + 3 = 1 + (written.length + 1) + 1 := by omega
  rw [ticks]
  exact ((ExactRun.one first).append middle).append (ExactRun.one last)

private noncomputable def addressCost (p : Nat × Nat × Nat) : Nat :=
  1 + (p.1 + 1) + (p.2.1 + 1) + (p.2.2 + 1) + ((PlanAddress.encode p).length + 1) +
    (2 * ((PlanAddress.encode p).length + 1) + PlanAddress.routine.work p +
      2 * ((PlanAddress.address p).length + 1)) + ((PlanAddress.address p).length + 1)

private theorem cell (p : Nat × Nat × Nat) (tail written : Word) :
    ExactRun tm.step (cfg .begin (true :: (PlanAddress.encode p ++ tail)) [] [] written [])
      (cfg .begin tail [] [] ((PlanAddress.address p).reverse ++ written) []) (addressCost p) := by
  obtain ⟨a, n, b⟩ := p
  have first := beginCell (PlanAddress.encode (a, n, b) ++ tail) written
  have p1 := field_run .field1 .field2 rfl a (unary n ++ unary b ++ tail) [] written
  have p2 := field_run .field2 .field3 rfl n (unary b ++ tail) (unary a).reverse written
  have p3 := field_run .field3 .argument rfl b tail ((unary n).reverse ++ (unary a).reverse) written
  have h1 : (unary b).reverse ++ ((unary n).reverse ++ (unary a).reverse) =
      (PlanAddress.encode (a, n, b)).reverse := by
    simp [PlanAddress.encode, List.reverse_append, List.append_assoc]
  have moved := moveToArgument tail (PlanAddress.encode (a, n, b)).reverse written
  simp only [List.reverse_reverse, List.length_reverse] at moved
  simp only [List.append_nil, PlanAddress.encode, List.append_assoc] at first p1
  rw [h1] at p3
  simpa only [PlanAddress.encode, List.append_assoc, addressCost] using
    ((((((first.append p1).append p2).append p3).append moved).append
      (callAddress tail written (a, n, b))).append
        (emitAddress tail (PlanAddress.address (a, n, b)) written))

private noncomputable def ticks : List Directive → Nat
  | [] => 0
  | .bit _ :: ds => 2 + ticks ds
  | .cell a n b :: ds => addressCost (a, n, b) + ticks ds

private theorem scan (ds : List Directive) (written : Word) :
    ExactRun tm.step (cfg .begin (encode ds) [] [] written [])
      (cfg .begin [] [] [] ((write ds).reverse ++ written) []) (ticks ds) := by
  induction ds generalizing written with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | bit b =>
      simpa only [encode, write, Directive.encode, Directive.probe, List.flatMap_cons,
        List.cons_append, List.nil_append, MatrixLookup.Probe.write, Function.comp_apply, List.reverse_append,
        List.append_assoc, List.reverse_cons, List.reverse_nil, List.singleton_append, ticks] using
        (literal b (encode ds) written).append (ih (b :: false :: written))
    | cell a n b =>
      change ExactRun tm.step
        (cfg .begin (true :: (PlanAddress.encode (a, n, b) ++ encode ds)) [] [] written [])
        (cfg .begin [] [] []
          ((PlanAddress.address (a, n, b) ++ write ds).reverse ++ written) []) _
      rw [List.reverse_append, List.append_assoc, ticks]
      exact (cell (a, n, b) (encode ds) written).append
        (ih ((PlanAddress.address (a, n, b)).reverse ++ written))

private theorem runs (ds : List Directive) :
    ExactRun tm.step (initList tm (encode ds)) (haltList tm (write ds))
      (ticks ds + (write ds).length + 3) := by
  rw [init_eq, halt_eq]
  have before := scan ds []
  rw [List.append_nil] at before
  simpa only [List.reverse_reverse, List.length_reverse, Nat.add_assoc] using
    before.append (finish (write ds).reverse)

private theorem address_length (p : Nat × Nat × Nat) :
    (PlanAddress.address p).length ≤ (PlanAddress.encode p).length ^ 2 + 1 := by
  rcases p with ⟨a, b, c⟩
  let len := (PlanAddress.encode (a, b, c)).length
  have hl : len = a + b + c + 3 := by
    simp [len, PlanAddress.encode, unary]
    omega
  have h : a * b ≤ len * (len - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hmul : len * (len - 1) + len = len * len := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  change (true :: unary (a * b + c)).length ≤ len ^ 2 + 1
  simp only [List.length_cons, unary, List.length_append, List.length_replicate, List.length_nil, pow_two]
  omega

private theorem per_address (p : Nat × Nat × Nat) :
    addressCost p + (PlanAddress.address p).length ≤
      (8 * Polynomial.X ^ 2 + 14 * Polynomial.X + 20 : Polynomial Nat).eval
        (Directive.encode (.cell p.1 p.2.1 p.2.2)).length := by
  rcases p with ⟨a, b, c⟩
  let len := (PlanAddress.encode (a, b, c)).length
  have hl : len = a + b + c + 3 := by
    simp [len, PlanAddress.encode, unary]
    omega
  have time := (PlanAddress.routine.code.outputsFun (a, b, c)).steps_le_m
  change PlanAddress.routine.work (a, b, c) ≤
    (4 * Polynomial.X ^ 2 + 9 * Polynomial.X + 8 : Polynomial Nat).eval len at time
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X] at time ⊢
  have hout : (PlanAddress.address (a, b, c)).length ≤ len ^ 2 + 1 := address_length _
  change addressCost (a, b, c) + (PlanAddress.address (a, b, c)).length ≤
    8 * (len + 1) ^ 2 + 14 * (len + 1) + 20
  change 1 + (a + 1) + (b + 1) + (c + 1) + (len + 1) +
    (2 * (len + 1) + PlanAddress.routine.work (a, b, c) +
      2 * ((PlanAddress.address (a, b, c)).length + 1)) +
    ((PlanAddress.address (a, b, c)).length + 1) + (PlanAddress.address (a, b, c)).length ≤ _
  have hpow : len ^ 2 ≤ (len + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

private noncomputable def per : Polynomial Nat := 8 * Polynomial.X ^ 2 + 14 * Polynomial.X + 20

private theorem charge_bound (ds : List Directive) (n : Nat) (small : (encode ds).length ≤ n) :
    ticks ds + (write ds).length ≤ ds.length * per.eval n := by
  induction ds with
  | nil => simp [ticks, write]
  | cons d ds ih =>
    have ht : (encode ds).length ≤ n := by
      change (d.encode ++ encode ds).length ≤ n at small
      simp only [List.length_append] at small
      omega
    have hd : d.encode.length ≤ n := by
      change (d.encode ++ encode ds).length ≤ n at small
      simp only [List.length_append] at small
      omega
    specialize ih ht
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hmono : per.eval d.encode.length ≤ per.eval n := monotone_nat_eval per hd
    cases d with
    | bit b =>
      have hlit : 4 ≤ per.eval (Directive.encode (.bit b)).length := by
        norm_num [per, Directive.encode]
      rw [ticks]
      change 2 + ticks ds + ([false, b] ++ write ds).length ≤ _
      rw [List.length_append]
      change 2 + ticks ds + (2 + (write ds).length) ≤ _
      omega
    | cell a b c =>
      have hc := per_address (a, b, c)
      change addressCost (a, b, c) + (PlanAddress.address (a, b, c)).length ≤
        per.eval (Directive.encode (.cell a b c)).length at hc
      simp only [ticks, write, Directive.probe, List.flatMap_cons, MatrixLookup.Probe.write,
        Function.comp_apply, List.length_append]
      change addressCost (a, b, c) + ticks ds + ((PlanAddress.address (a, b, c)).length +
        (write ds).length) ≤ _
      omega

private theorem count_le (ds : List Directive) : ds.length ≤ (encode ds).length := by
  induction ds with
  | nil => simp [encode]
  | cons d ds ih =>
    change ds.length + 1 ≤ (d.encode ++ encode ds).length
    cases d <;> simp only [Directive.encode, List.length_append, List.length_cons,
      List.length_nil] <;> omega

/-- Expand the lookup directives and copy each literal into the plan.
All argument and result transfers are included in the polynomial bound. -/
noncomputable def routine : WordRoutine encode id write where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X * per + 3
    outputsFun := fun ds => {
      steps := ticks ds + (write ds).length + 3
      evals_in_steps := by
        change ExactRun tm.step _ _ _
        simpa only [Equiv.refl, List.map_id_fun, id_eq] using runs ds
      steps_le_m := by
        let n := (encode ds).length
        have main := charge_bound ds n le_rfl
        have hc := Nat.mul_le_mul_right (per.eval n) (count_le ds)
        change ds.length * per.eval n ≤ n * per.eval n at hc
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
        change ticks ds + (write ds).length + 3 ≤ n * per.eval n + 3
        omega
    }
  }
  finiteAlphabet := Classical.choice (machine_finiteAlphabet bank driver .input .output .begin)

end PlanStream

namespace InitialSupport

open TimeModelSpec (Word unary readUnary separatePair optionalPair decisionBit polyTime)
open FrameEncodingSpec (TableRecord writeList writeTable readCounted)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameEncoding.RetainedPair (fanout reencode concatTime runOptional forget)
open FrameWordScans (polyTime_comp)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readValueLists_exact readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

def dropToken (input : Word) : Word :=
  ((readUnary input).map Prod.snd).getD []

def takeToken (input : Word) : Word :=
  ((readUnary input).map (unary ∘ Prod.fst)).getD []

theorem dropTokenTime : polyTime id id dropToken := by
  have hu : polyTime id UnaryField.output readUnary :=
    ⟨UnaryField.routine.code, ⟨UnaryField.routine.finiteAlphabet⟩⟩
  have hd := runOptional (pairSecond unary (id : Word → Word))
  refine polyTime_comp hu (reencode (id : Option (Nat × Word) → Option (Nat × Word))
    (eb := (id : Word → Word)) ?_ (fun _ => rfl) hd)
  intro x
  cases x <;> rfl

theorem takeTokenTime : polyTime id id takeToken := by
  have hu : polyTime id UnaryField.output readUnary :=
    ⟨UnaryField.routine.code, ⟨UnaryField.routine.finiteAlphabet⟩⟩
  have ht := runOptional (pairFirst unary (id : Word → Word))
  refine polyTime_comp hu (reencode (id : Option (Nat × Word) → Option (Nat × Word))
    (eb := (id : Word → Word)) ?_ (fun _ => rfl) ht)
  intro x
  cases x <;> rfl

theorem dropToken_unary (i : Nat) (input : Word) :
    dropToken (unary i ++ input) = input := by
  simp [dropToken, readUnary_exact.mpr rfl]

theorem takeToken_unary (i : Nat) (input : Word) :
    takeToken (unary i ++ input) = unary i := by
  simp [takeToken, readUnary_exact.mpr rfl]

def scopeField (i : Nat) (scope : List Nat) : Word :=
  takeToken (dropToken^[i + 1] (writeList unary scope))

theorem scopeFieldTime (i : Nat) : polyTime (writeList unary) id (scopeField i) := by
  have step (n : Nat) : polyTime id id (fun w => takeToken (dropToken^[n] w)) := by
    induction n with
    | zero => exact takeTokenTime
    | succ n ih =>
      simpa only [Function.comp_def, Function.iterate_succ_apply] using polyTime_comp dropTokenTime ih
  exact reencode (writeList unary) (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl) (step (i + 1))

theorem scopeField_exact (i : Nat) (scope : List Nat) :
    scopeField i scope = (scope[i]?.map unary).getD [] := by
  unfold scopeField
  rw [writeList, Function.iterate_succ_apply, dropToken_unary]
  induction i generalizing scope with
  | zero =>
    cases scope with
    | nil => rfl
    | cons x scope => simp only [Function.iterate_zero, id_eq, List.flatMap_cons,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, takeToken_unary]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases scope with
    | nil =>
      simp only [List.flatMap_nil, show dropToken [] = [] from rfl]
      simpa only [List.flatMap_nil, List.getElem?_nil, Option.map_none, Option.getD_none] using
        ih []
    | cons x scope =>
      simpa only [List.flatMap_cons, dropToken_unary, List.getElem?_cons_succ] using ih scope

def scopeQueryWord (p : Nat × List Nat) : Word :=
  separatePair (unary p.1, writeList unary p.2)

def scopeMatches (i : Nat) (p : Nat × List Nat) : Bool :=
  p.2[i]? == some p.1

private def compareReply (input : Word) : Bool := input == [true, false, true]

private theorem compareReplyTime : polyTime id decisionBit compareReply := by
  refine reencode (id : Word → Word) (eb := (id : Word → Word))
    (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.RankSummary.finiteBitPolyTime 3 compareReply false ?_)
  intro input ht
  apply beq_eq_false_iff_ne.mpr
  intro h
  subst input
  simp at ht

def identifiersEqual : Word → Bool := compareReply ∘ FrameWordScansSpec.compareIdentifiers

theorem identifiersEqualTime : polyTime id decisionBit identifiersEqual :=
  polyTime_comp (forget FrameWordScans.compareIdentifiersTime) compareReplyTime

def rawScopeQueryWord (p : Word × List Nat) : Word :=
  separatePair (p.1, writeList unary p.2)

def rawScopeMatches (i : Nat) (p : Word × List Nat) : Bool :=
  identifiersEqual (p.1 ++ scopeField i p.2)

theorem rawScopeMatchesTime (i : Nat) :
    polyTime rawScopeQueryWord decisionBit (rawScopeMatches i) := by
  have hf := pairFirst (id : Word → Word) (writeList unary)
  have hg := polyTime_comp (pairSecond (id : Word → Word) (writeList unary)) (scopeFieldTime i)
  exact polyTime_comp (polyTime_comp (fanout hf hg) concatTime) identifiersEqualTime

theorem rawScopeMatches_unary (i x : Nat) (scope : List Nat) :
    rawScopeMatches i (unary x, scope) = scopeMatches i (x, scope) := by
  symm
  unfold rawScopeMatches
  have hc (rest : Word) : readUnary (unary x ++ rest) = some (x, rest) := readUnary_exact.mpr rfl
  rw [scopeField_exact]
  change (scope[i]? == some x) =
    compareReply (FrameWordScansSpec.compareIdentifiers (unary x ++ (scope[i]?.map unary).getD []))
  unfold FrameWordScansSpec.compareIdentifiers compareReply
  cases h : scope[i]? with
  | none =>
    have hx : readUnary (unary x) = some (x, []) := readUnary_exact.mpr (List.append_nil _).symm
    simp [h, hx, readUnary, FrameWordScansSpec.reply, Option.bind_eq_bind]
  | some y =>
    have hy : readUnary (unary y) = some (y, []) := readUnary_exact.mpr (List.append_nil _).symm
    simp only [h, Option.map_some, Option.getD_some, hc, Option.bind_eq_bind, Option.bind_some, hy]
    cases hc : compare x y with
    | lt =>
      have hne : y ≠ x := by intro he; subst y; simp at hc
      simp [FrameWordScansSpec.orderCode, FrameWordScansSpec.reply, hc, beq_eq_false_iff_ne.mpr hne]
    | eq =>
      have he : x = y := Nat.compare_eq_eq.mp hc
      simp [FrameWordScansSpec.orderCode, FrameWordScansSpec.reply, hc, he]
    | gt =>
      have hne : y ≠ x := by intro he; subst y; simp at hc
      simp [FrameWordScansSpec.orderCode, FrameWordScansSpec.reply, hc, beq_eq_false_iff_ne.mpr hne]


theorem scopeMatchesTime (i : Nat) : polyTime scopeQueryWord decisionBit (scopeMatches i) := by
  exact reencode (fun p : Nat × List Nat => (unary p.1, p.2)) (fun _ => rfl)
    (fun p => congrArg decisionBit (rawScopeMatches_unary i p.1 p.2).symm) (rawScopeMatchesTime i)

abbrev Cell := (Nat × Nat) × (Nat × Nat)

def tagWord (p : Nat × Nat) : Word := unary p.1 ++ unary p.2

def cellWord (p : Cell) : Word := separatePair (tagWord p.1, tagWord p.2)

def rowWord (rows : List (List Nat)) : Word := writeList (writeList unary) rows

def queryWord (p : Cell × TableRecord) : Word := separatePair (cellWord p.1, writeTable p.2)

private theorem pairTime {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : α → γ} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (fun p => separatePair (eb p.1, ec p.2)) (fun a => (f a, g a)) :=
  reencode (id : α → α) (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (fanout hf hg)

private theorem boolPairTime (op : Bool → Bool → Bool) :
    polyTime (fun p : Bool × Bool => separatePair (decisionBit p.1, decisionBit p.2))
      decisionBit (fun p => op p.1 p.2) := by
  let decode : Word → Bool
    | [true, a, false, b] => op a b
    | _ => false
  refine reencode (fun p : Bool × Bool => separatePair (decisionBit p.1, decisionBit p.2))
    (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.RankSummary.finiteBitPolyTime 4 decode false ?_)
  intro input h
  match input with
  | a :: _ :: c :: _ :: _ :: _ => cases a <;> cases c <;> rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at h

private theorem combineTime {α : Type} {ea : α → Word} {f g : α → Bool}
    (op : Bool → Bool → Bool) (hf : polyTime ea decisionBit f)
    (hg : polyTime ea decisionBit g) :
    polyTime ea decisionBit (fun x => op (f x) (g x)) :=
  polyTime_comp (pairTime hf hg) (boolPairTime op)

private theorem notTime : polyTime decisionBit decisionBit Bool.not := by
  let test := fun w : Word => w == [false]
  refine reencode decisionBit (eb := (id : Word → Word)) (fun _ => rfl) ?_
    (FrameEncoding.RankSummary.finiteBitPolyTime 1 test false ?_)
  · intro b
    cases b <;> rfl
  · intro w h
    apply beq_eq_false_iff_ne.mpr
    intro eq
    subst w
    simp at h

private theorem constantBitTime {α : Type} (ea : α → Word) (b : Bool) :
    polyTime ea decisionBit (fun _ => b) :=
  reencode ea (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.RankSummary.finiteBitPolyTime 0 (fun _ => b) b (fun _ _ => rfl))

private theorem allTime {α β : Type} (ea : α → Word) (xs : List β) (f : β → α → Bool)
    (hf : ∀ b ∈ xs, polyTime ea decisionBit (f b)) :
    polyTime ea decisionBit (fun x => xs.all (fun b => f b x)) := by
  induction xs with
  | nil => exact constantBitTime ea true
  | cons b xs ih =>
    exact combineTime Bool.and (hf b (by simp)) (ih (fun c hc => hf c (by simp [hc])))

private theorem firstTagTime : polyTime tagWord unary (Prod.fst : Nat × Nat → Nat) :=
  reencode tagWord (eb := (id : Word → Word)) (f := takeToken) (fun _ => rfl)
    (fun p => (takeToken_unary p.1 (unary p.2)).symm) takeTokenTime

private theorem secondTagTime : polyTime tagWord unary (Prod.snd : Nat × Nat → Nat) :=
  reencode tagWord (eb := (id : Word → Word)) (f := dropToken) (fun _ => rfl)
    (fun p => (dropToken_unary p.1 (unary p.2)).symm) dropTokenTime

private theorem splitFieldsTime :
    polyTime writeTable (fun p : List Nat × List (List Nat) => separatePair
      (writeList unary p.1, rowWord p.2)) (fun T => (T.scope, T.rows)) := by
  have htyped : polyTime writeTable
      (fun T : TableRecord => true :: separatePair (writeList unary T.scope, rowWord T.rows)) id := by
    apply reencode writeTable (eb := optionalPair) (fun _ => rfl) ?_ FrameEncoding.TablePrefix.splitScopeTime
    intro T
    have hv : readCounted readUnary (writeTable T) = some (T.scope, rowWord T.rows) :=
      (readValues_exact _ _ _).mpr rfl
    rw [FrameEncoding.TablePrefix.splitScope, hv]
    rfl
  have hstrip : polyTime
      (fun T : TableRecord => true :: separatePair (writeList unary T.scope, rowWord T.rows))
      (fun p : List Nat × List (List Nat) => separatePair (writeList unary p.1, rowWord p.2))
      (fun T => (T.scope, T.rows)) :=
    reencode (fun T : TableRecord => true :: separatePair (writeList unary T.scope, rowWord T.rows))
      (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      FrameEncoding.QueryDispatch.stripTime
  exact polyTime_comp htyped hstrip

private theorem scopeTime : polyTime writeTable (writeList unary) TableRecord.scope :=
  show polyTime writeTable (writeList unary) (Prod.fst ∘ fun T => (T.scope, T.rows)) from
    polyTime_comp splitFieldsTime (pairFirst (writeList unary) rowWord)

private theorem rowsTime : polyTime writeTable rowWord TableRecord.rows :=
  show polyTime writeTable rowWord (Prod.snd ∘ fun T => (T.scope, T.rows)) from
    polyTime_comp splitFieldsTime (pairSecond (writeList unary) rowWord)

private def firstScopeMatch (i : Nat) (p : Nat × List Nat) : Bool :=
  scopeMatches i p && (List.range i).all (fun j => !scopeMatches j p)

private theorem firstScopeMatchTime (i : Nat) :
    polyTime scopeQueryWord decisionBit (firstScopeMatch i) :=
  combineTime Bool.and (scopeMatchesTime i) (allTime scopeQueryWord (List.range i)
    (fun j p => !(scopeMatches j p)) (fun j _ => polyTime_comp (scopeMatchesTime j) notTime))

private theorem firstScopeMatch_eq_true (i : Nat) (p : Nat × List Nat) :
    firstScopeMatch i p = true ↔ p.2.idxOf? p.1 = some i := by
  rw [List.idxOf?_eq_some_iff]
  simp only [firstScopeMatch, scopeMatches, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hi, hj⟩
    obtain ⟨bound, atI⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨bound, atI, fun j hj' eq => ?_⟩
    exact hj j hj' (List.getElem?_eq_some_iff.mpr ⟨hj'.trans bound, eq⟩)
  · rintro ⟨bound, atI, hj⟩
    exact ⟨List.getElem?_eq_some_iff.mpr ⟨bound, atI⟩,
      fun j hj' h => hj j hj' (by
        simpa [List.getElem?_eq_getElem (hj'.trans bound)] using h)⟩

private theorem sourceScopeTime (i : Nat) :
    polyTime queryWord decisionBit (fun p => firstScopeMatch i (p.1.1.1, p.2.scope)) :=
  polyTime_comp
    (pairTime
      (polyTime_comp (pairFirst cellWord writeTable) (polyTime_comp (pairFirst tagWord tagWord) firstTagTime))
      (polyTime_comp (pairSecond cellWord writeTable) scopeTime))
    (firstScopeMatchTime i)

private theorem targetScopeTime (j : Nat) :
    polyTime queryWord decisionBit (fun p => firstScopeMatch j (p.1.2.1, p.2.scope)) :=
  polyTime_comp
    (pairTime
      (polyTime_comp (pairFirst cellWord writeTable) (polyTime_comp (pairSecond tagWord tagWord) firstTagTime))
      (polyTime_comp (pairSecond cellWord writeTable) scopeTime))
    (firstScopeMatchTime j)

def rowHasValues (i j a b : Nat) (rows : List (List Nat)) : Bool :=
  rows.any (fun row => row[i]? == some a && row[j]? == some b)

private def rowTest (bound i j : Nat) (word : Word) : Bool :=
  if word.length ≤ bound then
    ((do
      let (a, afterA) ← readUnary word
      let (b, rowBits) ← readUnary afterA
      let (rows, []) ← readCounted (readCounted readUnary) rowBits | none
      pure (rowHasValues i j a b rows)) : Option Bool).getD false
  else false

private theorem rowTestTime (bound i j : Nat) :
    polyTime id decisionBit (rowTest bound i j) := by
  refine reencode (id : Word → Word) (eb := (id : Word → Word)) (fun _ => rfl)
    (fun _ => rfl) (FrameEncoding.RankSummary.finiteBitPolyTime bound (rowTest bound i j) false ?_)
  intro word h
  simp [rowTest, Nat.not_le_of_gt h]

private theorem rowTest_exact (bound i j a b : Nat) (rows : List (List Nat))
    (h : (unary a ++ unary b ++ rowWord rows).length ≤ bound) :
    rowTest bound i j (unary a ++ unary b ++ rowWord rows) = rowHasValues i j a b rows := by
  have hr : readCounted (readCounted readUnary) (rowWord rows) = some (rows, []) :=
    (readValueLists_exact _ _ _).mpr (List.append_nil _).symm
  have ha : readUnary (unary a ++ (unary b ++ rowWord rows)) = some (a, unary b ++ rowWord rows) :=
    readUnary_exact.mpr rfl
  have hb : readUnary (unary b ++ rowWord rows) = some (b, rowWord rows) := readUnary_exact.mpr rfl
  rw [rowTest, if_pos h, List.append_assoc, ha]
  simp [Option.bind_eq_bind, hb, hr]

private theorem rowsQueryTime :
    polyTime queryWord id (fun p => unary p.1.1.2 ++ unary p.1.2.2 ++ rowWord p.2.rows) := by
  have hfirst := polyTime_comp (pairFirst cellWord writeTable)
    (polyTime_comp (pairFirst tagWord tagWord) secondTagTime)
  have hsecond := polyTime_comp (pairFirst cellWord writeTable)
    (polyTime_comp (pairSecond tagWord tagWord) secondTagTime)
  have hrow := polyTime_comp (pairSecond cellWord writeTable) rowsTime
  exact polyTime_comp (fanout (polyTime_comp (fanout hfirst hsecond) concatTime) hrow) concatTime

private def checkCellAt (bound : Nat) (i j : Nat) (p : Cell × TableRecord) : Bool :=
  !(firstScopeMatch i (p.1.1.1, p.2.scope) && firstScopeMatch j (p.1.2.1, p.2.scope)) ||
    rowTest bound i j (unary p.1.1.2 ++ unary p.1.2.2 ++ rowWord p.2.rows)

private theorem checkCellAtTime (bound i j : Nat) :
    polyTime queryWord decisionBit (checkCellAt bound i j) :=
  combineTime (fun both support => !both || support)
    (combineTime Bool.and (sourceScopeTime i) (targetScopeTime j))
    (polyTime_comp rowsQueryTime (rowTestTime bound i j))

/-- Check the intersection condition for one original table. Scope identifiers
are compared in unary. Only the row block and two carrier tokens have a fixed
bound. Each matched coordinate is the first occurrence. -/
def boundedFits (arity bound : Nat) (p : Cell × TableRecord) : Bool :=
  (List.range arity).all (fun i => (List.range arity).all (fun j => checkCellAt bound i j p))

theorem boundedFitsTime (arity bound : Nat) : polyTime queryWord decisionBit (boundedFits arity bound) :=
  allTime queryWord (List.range arity) _ (fun i _ =>
    allTime queryWord (List.range arity) _ (fun j _ => checkCellAtTime bound i j))

theorem boundedFits_exact (arity bound : Nat) (x a y b : Nat) (T : TableRecord)
    (hscope : T.scope.length ≤ arity)
    (hrows : (unary a ++ unary b ++ rowWord T.rows).length ≤ bound) :
    boundedFits arity bound (((x, a), (y, b)), T) = recordFits T x a y b := by
  apply Bool.eq_iff_iff.mpr
  simp only [boundedFits, checkCellAt, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_imp, Bool.eq_false_iff, firstScopeMatch_eq_true,
    Prod.fst, Prod.snd,
    recordFits, edgeRows, Option.bind_eq_bind]
  cases hx : T.scope.idxOf? x with
  | none => simp [hx, firstScopeMatch_eq_true]
  | some ix =>
    cases hy : T.scope.idxOf? y with
    | none => simp [hx, hy, firstScopeMatch_eq_true]
    | some iy =>
      simp only [hx, hy, Option.bind_some, Option.pure_def, Option.all_some]
      have hix := (List.idxOf?_eq_some_iff.mp hx).1.trans_le hscope
      have hiy := (List.idxOf?_eq_some_iff.mp hy).1.trans_le hscope
      have hr : rowHasValues ix iy a b T.rows = true ↔
          (T.rows.filterMap (fun r => do
            let aa ← r[ix]?
            let bb ← r[iy]?
            pure (aa, bb))).contains (a, b) = true := by
        simp only [rowHasValues, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          List.contains_iff_mem, List.mem_filterMap, Option.bind_eq_bind]
        apply exists_congr
        intro row
        cases ha : row[ix]? <;> cases hb : row[iy]? <;> simp [ha, hb]
      constructor
      · intro h
        apply hr.mp
        simpa [hx, hy, firstScopeMatch_eq_true, ← List.append_assoc, rowTest_exact bound ix iy a b T.rows hrows] using h ix hix iy hiy
      · intro h i hi j hj
        by_cases hi : i = ix
        · subst i
          by_cases hj : j = iy
          · subst j
            simp [hx, hy, firstScopeMatch_eq_true, ← List.append_assoc, rowTest_exact bound ix iy a b T.rows hrows, hr.mpr h]
          · simp [hy, firstScopeMatch_eq_true, Ne.symm hj]
        · simp [hx, firstScopeMatch_eq_true, Ne.symm hi]

end InitialSupport


namespace OrderedScan

open FrameEncoding
open TimeModelSpec (Word unary readUnary readList pairWords separatePair optionalPair polyTime)
open Polynomial (C X)
open private polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameEncoding.TableScan.reportStage FrameEncoding.TableScan.stagedTime
  FrameEncoding.TableScan.leftProjection FrameEncoding.TableScan.storeAfter from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

variable {Store : Type}

def encodePair (encodeStore : Store → Word) (p : Store × Word) : Word :=
  separatePair (encodeStore p.1, p.2)

def encodeOptional (encodeStore : Store → Word) (input : Option (Store × Word)) : Word :=
  optionalPair (input.map fun p => (encodeStore p.1, p.2))

private abbrev StoreState (Store : Type) := Option (Store × Word × Word)

private def encodeState (encodeStore : Store → Word) : StoreState Store → Word
  | none => []
  | some (store, written, remaining) => TableScan.state (encodeStore store) written remaining

private def stepState (readOne : Store → Word → Option (Word × Word)) :
    StoreState Store → StoreState Store
  | none => none
  | some (store, written, remaining) =>
    (readOne store remaining).map fun (report, tail) => (store, written ++ pairWords report [], tail)

private theorem stepStoreTime (encodeStore : Store → Word)
    (readOne : Store → Word → Option (Word × Word))
    (hOne : polyTime (encodePair encodeStore) optionalPair (fun p => readOne p.1 p.2)) :
    polyTime (encodeState encodeStore) (encodeState encodeStore) (stepState readOne) := by
  let active (p : Store × Word × Word) := separatePair (encodeStore p.1, separatePair p.2)
  let viewRaw (p : Store × Word × Word) := (encodeStore p.1, p.2)
  have hkeep : polyTime active separatePair (fun p : Store × Word × Word => (encodeStore p.1, p.2.1)) :=
    RetainedPair.reencode viewRaw (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) FrameEncoding.TableScan.leftProjection)
  have hsubmit : polyTime active (encodePair encodeStore) (fun p : Store × Word × Word => (p.1, p.2.2)) :=
    RetainedPair.reencode viewRaw (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) RetainedPair.secondTime)
  have hfan := RetainedPair.fanout (eb := separatePair) (ec := optionalPair) hkeep
    (FrameWordScans.polyTime_comp hsubmit hOne)
  let view (p : Store × Word × Word) := ((encodeStore p.1, p.2.1), readOne p.1 p.2.2)
  have hview : polyTime active FrameEncoding.TableScan.reportStage view :=
    RetainedPair.reencode (id : Store × Word × Word → Store × Word × Word) (eb := separatePair)
      (f := fun p => (separatePair (encodeStore p.1, p.2.1), optionalPair (readOne p.1 p.2.2)))
      (fun _ => rfl) (fun _ => rfl) hfan
  have h := RetainedPair.runOptional (FrameWordScans.polyTime_comp hview FrameEncoding.TableScan.stagedTime)
  apply RetainedPair.reencode (id : StoreState Store → StoreState Store) (eb := (id : Word → Word))
    ?_ ?_ h
  · intro p
    cases p with
    | none => rfl
    | some p => obtain ⟨store, written, remaining⟩ := p; rfl
  · intro p
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨store, written, remaining⟩ := p
      simp only [stepState, FrameEncoding.TableScan.storeAfter, view, Function.comp_def,
        Option.map_some, Option.getD_some, id_eq]
      cases readOne store remaining with
      | none => rfl
      | some p => cases p; rfl

private theorem iterate_none (readOne : Store → Word → Option (Word × Word)) (i : Nat) :
    (stepState readOne)^[i] none = none :=
  Function.iterate_fixed (rfl : stepState readOne none = none) i

private theorem iterate_some (readOne : Store → Word → Option (Word × Word)) (n : Nat)
    (store : Store) (written remaining : Word) :
    (stepState readOne)^[n] (some (store, written, remaining)) =
      (readList (readOne store) n remaining).map (fun (reports, tail) =>
        (store, written ++ FrameWordScans.recordStream reports, tail)) := by
  induction n generalizing written remaining with
  | zero => simp [readList, FrameWordScans.recordStream]
  | succ n ih =>
    rw [Function.iterate_succ_apply, stepState]
    cases hp : readOne store remaining with
    | none => simp [readList, hp, iterate_none]
    | some p =>
      obtain ⟨report, tail⟩ := p
      simp only [Option.map_some]
      rw [ih]
      cases ht : readList (readOne store) n tail with
      | none => simp [readList, hp, ht]
      | some q =>
        obtain ⟨reports, rest⟩ := q
        simp [readList, hp, ht, FrameWordScans.recordStream, List.append_assoc]

private def prepareState (input : Option (Store × Word)) : Nat × StoreState Store :=
  ((do
    let (store, count) ← input
    let (n, tail) ← readUnary count
    some (n, some (store, [], tail))) : Option (Nat × StoreState Store)).getD (0, none)

private def finishState : StoreState Store → Option (Store × Word)
  | none => none
  | some (store, written, tail) => if tail.isEmpty then some (store, written) else none

/-- Scan a raw counted list using a typed immutable store. The store is
carried in its original encoding throughout the finite-alphabet loop. -/
def collectWithStore (readOne : Store → Word → Option (Word × Word))
    (input : Option (Store × Word)) : Option (Store × Word) := do
  let (store, items) ← input
  let (n, unread) ← readUnary items
  let (reports, []) ← readList (readOne store) n unread | none
  some (store, FrameWordScans.recordStream reports)

private theorem collect_agrees (readOne : Store → Word → Option (Word × Word))
    (input : Option (Store × Word)) :
    finishState ((stepState readOne)^[(prepareState input).1] (prepareState input).2) =
      collectWithStore readOne input := by
  cases input with
  | none => rfl
  | some p =>
    obtain ⟨store, items⟩ := p
    simp only [prepareState, collectWithStore, Option.bind_eq_bind, Option.bind_some]
    cases h : readUnary items with
    | none => rfl
    | some q =>
      obtain ⟨n, tail⟩ := q
      simp only [Option.bind_some, Option.getD_some]
      rw [iterate_some]
      cases hread : readList (readOne store) n tail with
      | none => rfl
      | some x =>
        obtain ⟨out, rest⟩ := x
        cases rest <;> rfl

theorem collectWithStoreTime (encodeStore : Store → Word)
    (readOne : Store → Word → Option (Word × Word)) (bound : Polynomial Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ bound.eval ((encodeStore store).length + input.length))
    (hOne : polyTime (encodePair encodeStore) optionalPair (fun p => readOne p.1 p.2)) :
    polyTime (encodeOptional encodeStore) (encodeOptional encodeStore) (collectWithStore readOne) := by
  let size : Polynomial Nat := X + C 2 * X * (C 2 * bound + C 1)
  have hsize : ∀ (n : Nat) (value : StoreState Store) i, i ≤ n →
      (encodeState encodeStore ((stepState readOne)^[i] value)).length ≤
        size.eval (CountedWordLoop.encodeWith (encodeState encodeStore) (n, value)).length := by
    intro n value i hi
    cases value with
    | none =>
      rw [iterate_none]
      exact Nat.zero_le _
    | some v =>
      obtain ⟨store, written, remaining⟩ := v
      let s := (CountedWordLoop.encodeWith (encodeState encodeStore) (n, some (store, written, remaining))).length
      change (encodeState encodeStore ((stepState readOne)^[i] (some (store, written, remaining)))).length
        ≤ size.eval s
      rw [iterate_some]
      have hraw : 2 * (encodeStore store).length + 2 * written.length + remaining.length + 3 ≤ s := by
        simp only [s, CountedWordLoop.encodeWith, encodeState, List.length_append, TableScan.state_length]
        omega
      have hn : n ≤ s := by simp [s, CountedWordLoop.encodeWith, unary]
      have hs : size.eval s = s + 2 * (s * (2 * bound.eval s + 1)) := by
        simp [size, Nat.mul_assoc]
      rw [hs]
      cases h : readList (readOne store) i remaining with
      | none => exact Nat.zero_le _
      | some q =>
        obtain ⟨reports, tail⟩ := q
        simp only [Option.map_some, encodeState, TableScan.state_length, List.length_append]
        let read (raw : Word) (input : Word) : Option (Word × Word) :=
          if raw = encodeStore store then readOne store input else none
        have same : read (encodeStore store) = readOne store := by
          funext input
          simp [read]
        have hread : readList (read (encodeStore store)) i remaining = some (reports, tail) := by
          simpa only [same] using h
        have check (raw input report tail : Word) (hs : read raw input = some (report, tail)) :
            tail.length ≤ input.length ∧ report.length ≤ bound.eval (raw.length + input.length) := by
          unfold read at hs
          split at hs
          · next he => subst raw; exact hbound store input report tail hs
          · contradiction
        obtain ⟨htail, hout⟩ := outputSize read bound check (encodeStore store) i remaining reports tail hread
        have hlocal : bound.eval ((encodeStore store).length + remaining.length) ≤ bound.eval s :=
          polynomial_eval_mono bound (show (encodeStore store).length + remaining.length ≤ s by omega)
        have hper : 2 * bound.eval ((encodeStore store).length + remaining.length) + 1 ≤
            2 * bound.eval s + 1 := by omega
        have hall := Nat.mul_le_mul_right (2 * bound.eval s + 1) (hi.trans hn)
        have hmul := Nat.mul_le_mul_left i hper
        have hacc := hout.trans (hmul.trans hall)
        omega
  let raw (p : Option (Store × Word)) := p.map fun q => (encodeStore q.1, q.2)
  have hprepare : polyTime (encodeOptional encodeStore)
      (CountedWordLoop.encodeWith (encodeState encodeStore)) prepareState := by
    apply RetainedPair.reencode raw (fun _ => rfl) ?_ TableScan.prepareTime
    intro p
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨store, items⟩ := p
      simp only [raw, Option.map_some, prepareState, TableScan.prepare, Option.bind_eq_bind, Option.bind_some]
      cases hp : readUnary items with
      | none => rfl
      | some q => cases q; rfl
  have hfinish : polyTime (encodeState encodeStore) (encodeOptional encodeStore) finishState := by
    apply RetainedPair.reencode (encodeState encodeStore) (fun _ => rfl) ?_ TableScan.finishTime
    intro p
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨store, written, tail⟩ := p
      change encodeOptional encodeStore (finishState (some (store, written, tail))) =
        optionalPair (TableScan.finish (TableScan.state (encodeStore store) written tail))
      cases tail <;> simp [encodeOptional, finishState, TableScan.finish_state]
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprepare
    (CountedWordLoop.iterateEncodedTime (stepStoreTime encodeStore readOne hOne) size hsize)) hfinish
  convert h using 1
  funext input
  exact (collect_agrees readOne input).symm

end OrderedScan

namespace OrderedScan

open FrameEncoding
open TimeModelSpec (Word unary readUnary readList pairWords unpairWords separatePair optionalPair polyTime)
open FrameEncodingSpec (writeList)
open FrameWordScansSpec (writeCounted)
open FrameWordScans (recordStream polyTime_comp)
open Polynomial (X)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
open private recordStream_length_ge cons_recordStream from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameEncoding.RetainedPair.truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

variable {Store Item : Type}

private def mapReader (read : Word → Option (Item × Word)) (f : Store × Item → Word)
    (store : Store) (input : Word) : Option (Word × Word) :=
  (read input).map fun (item, tail) => (f (store, item), tail)

/-- Time one parsed record transformation while preserving the immutable
typed store and the unread raw suffix. -/
private theorem mapReaderTime
    (enc : Store → Word) (item : Item → Word)
    (read : Word → Option (Item × Word)) (f : Store × Item → Word)
    (hread : polyTime id (encodeOptional item) read)
    (hf : polyTime (fun p : Store × Item => separatePair (enc p.1, item p.2)) id f) :
    polyTime (encodePair enc) optionalPair (fun p : Store × Word => mapReader read f p.1 p.2) := by
  let stage (p : Store × Item × Word) := separatePair (enc p.1, encodePair item p.2)
  let staged (p : Option (Store × Item × Word)) :=
    (p.map fun a => true :: stage a).getD []
  let parsed (p : Store × Word) := (p.1, read p.2)
  let parsedEnc (p : Store × Option (Item × Word)) := separatePair (enc p.1, encodeOptional item p.2)
  have hparsed : polyTime (encodePair enc) parsedEnc parsed := by
    have h := RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl) hread
    exact RetainedPair.reencode (fun p : Store × Word => (enc p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) h
  have hstage : polyTime parsedEnc staged
      (fun p : Store × Option (Item × Word) => p.2.map fun x => (p.1, x)) := by
    apply RetainedPair.reencode (fun p : Store × Option (Item × Word) =>
      (enc p.1, p.2.map fun (x, tail) => (item x, tail))) ?_ ?_ RetainedPair.promoteOptionalTime
    · rintro ⟨s, _ | ⟨x, t⟩⟩ <;> rfl
    · rintro ⟨s, _ | ⟨x, t⟩⟩ <;> rfl
  have hs : polyTime stage enc (Prod.fst : Store × Item × Word → Store) :=
    ScopeMask.pairFirst enc (encodePair item)
  have hp : polyTime stage (encodePair item) (Prod.snd : Store × Item × Word → Item × Word) :=
    ScopeMask.pairSecond enc (encodePair item)
  have hi : polyTime stage item (fun p : Store × Item × Word => p.2.1) :=
    polyTime_comp hp (ScopeMask.pairFirst item id)
  have ht : polyTime stage id (fun p : Store × Item × Word => p.2.2) :=
    polyTime_comp hp (ScopeMask.pairSecond item id)
  have harg : polyTime stage (fun p : Store × Item => separatePair (enc p.1, item p.2))
      (fun p : Store × Item × Word => (p.1, p.2.1)) :=
    RetainedPair.reencode (id : Store × Item × Word → Store × Item × Word)
      (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hs hi)
  have hpair : polyTime stage separatePair
      (fun p : Store × Item × Word => (f (p.1, p.2.1), p.2.2)) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      (polyTime_comp harg hf) ht
  have hpairOptional := RetainedPair.mapOptionalTime hpair
  have hfinal : polyTime staged optionalPair
      (fun p : Option (Store × Item × Word) => p.map fun x => (f (x.1, x.2.1), x.2.2)) := by
    apply RetainedPair.reencode (id : Option (Store × Item × Word) → Option (Store × Item × Word))
      (fun _ => rfl) ?_ hpairOptional
    intro p
    cases p <;> rfl
  have h := polyTime_comp (polyTime_comp hparsed hstage) hfinal
  apply RetainedPair.reencode (id : Store × Word → Store × Word) (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  cases h : read input <;> simp [mapReader, parsed, Function.comp_def, h]

def itemInput (enc : Store → Word) (write : Item → Word) (p : Store × List Item) : Word :=
  separatePair (enc p.1, writeList write p.2)

private theorem readList_mapReader (read : Word → Option (Item × Word))
    (f : Store × Item → Word) (write : Item → Word)
    (hparse : ∀ x tail, read (write x ++ tail) = some (x, tail))
    (store : Store) (xs : List Item) (tail : Word) :
    readList (mapReader read f store) xs.length (xs.flatMap write ++ tail) =
      some (xs.map (fun x => f (store, x)), tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [readList, List.append_assoc, mapReader, hparse, ih]

private theorem collect_mapReader (read : Word → Option (Item × Word))
    (f : Store × Item → Word) (write : Item → Word)
    (hparse : ∀ x tail, read (write x ++ tail) = some (x, tail))
    (store : Store) (xs : List Item) :
    collectWithStore (mapReader read f) (some (store, writeList write xs)) =
      some (store, recordStream (xs.map fun x => f (store, x))) := by
  have hlen : readUnary (writeList write xs) = some (xs.length, xs.flatMap write) :=
    readUnary_exact.mpr rfl
  have ht := readList_mapReader read f write hparse store xs []
  simp only [List.append_nil] at ht
  simp [collectWithStore, hlen, ht]

/-- Convert a list to ordered length-marked outputs using any checkable raw
record decoder. The typed store remains available to every output routine. -/
theorem mapReadStreamTime (enc : Store → Word) (item write : Item → Word)
    (read : Word → Option (Item × Word)) (f : Store × Item → Word) (bound : Polynomial Nat)
    (hread : polyTime id (encodeOptional item) read)
    (hparse : ∀ x tail, read (write x ++ tail) = some (x, tail))
    (hshrink : ∀ input x tail, read input = some (x, tail) →
      tail.length ≤ input.length ∧ (item x).length ≤ input.length)
    (hsize : ∀ p, (f p).length ≤ bound.eval ((enc p.1).length + (item p.2).length))
    (hf : polyTime (fun p : Store × Item => separatePair (enc p.1, item p.2)) id f) :
    polyTime (itemInput enc write) recordStream (fun p => p.2.map (fun x => f (p.1, x))) := by
  let reader := mapReader read f
  have hbound (store : Store) (input report tail : Word)
      (h : reader store input = some (report, tail)) :
      tail.length ≤ input.length ∧ report.length ≤ bound.eval ((enc store).length + input.length) := by
    obtain ⟨⟨x, rest⟩, hread, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (f (store, x), rest) = (report, tail) from he)
    obtain ⟨ht, hx⟩ := hshrink input x rest hread
    exact ⟨ht, (hsize (store, x)).trans (polynomial_eval_mono bound (Nat.add_le_add_left hx _))⟩
  let start (p : Store × List Item) := some (p.1, writeList write p.2)
  have hstart : polyTime (itemInput enc write) (encodeOptional enc) start :=
    RetainedPair.reencode (itemInput enc write) (fun _ => rfl) (fun _ => rfl) FrameEncoding.RetainedPair.truePrefixTime
  have hscan := collectWithStoreTime enc reader bound hbound (mapReaderTime enc item read f hread hf)
  have hfinish : polyTime (encodeOptional enc) id
      (fun p : Option (Store × Word) => (p.map Prod.snd).getD []) := by
    have h := RetainedPair.runOptional (ScopeMask.pairSecond enc (id : Word → Word))
    apply RetainedPair.reencode (id : Option (Store × Word) → Option (Store × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) h
  have hwork := polyTime_comp (polyTime_comp hstart hscan) hfinish
  apply RetainedPair.reencode (id : Store × List Item → Store × List Item) (fun _ => rfl) ?_ hwork
  rintro ⟨store, xs⟩
  simp [Function.comp_def, start, reader, collect_mapReader read f write hparse]

private theorem readStream_recordStream (xs : List Word) (n : Nat) (h : xs.length ≤ n) :
    readStream n (recordStream xs) = some xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have hp : unpairWords (recordStream (x :: xs)) = some (x, recordStream xs) :=
        (unpairWords_exact _ _ _).mpr (cons_recordStream x xs).symm
      have hn : recordStream (x :: xs) ≠ [] := by
        intro he
        have hn : unpairWords [] = none := rfl
        rw [he, hn] at hp
        contradiction
      have ht := ih n (by simpa using h)
      cases hb : recordStream (x :: xs) with
      | nil => exact (hn hb).elim
      | cons b bits =>
        rw [hb] at hp
        simp [readStream, hp, ht]

/-- Add the actual count of the reports to their length-marked stream. -/
theorem repackTime : polyTime recordStream writeCounted (id : List Word → List Word) := by
  have h := polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime
  refine RetainedPair.reencode recordStream (fun _ => rfl) ?_ h
  intro xs
  have hr := readStream_recordStream xs (recordStream xs).length (recordStream_length_ge xs)
  simp [FrameWordScansSpec.emit, hr, FrameWordScansSpec.reply, QueryDispatch.strip,
    RetainedPair.nextArgument]

/-- Concatenate the payloads of a parsed stream in its original order. -/
theorem flattenStreamTime : polyTime recordStream id (List.flatten : List Word → Word) := by
  let hflat := polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime
  let pureEnc (xs : List Word) := CountedWordLoop.encodeWith (id : Word → Word)
    (xs.length, xs.flatten)
  have hflatten : polyTime writeCounted pureEnc (id : List Word → List Word) := by
    apply RetainedPair.reencode writeCounted (fun _ => rfl) ?_ hflat
    intro xs
    simp [CountedRecords.flatten_writeCounted, pureEnc, CountedWordLoop.encodeWith,
      QueryDispatch.strip, RetainedPair.nextArgument]
  have hid : polyTime (id : Word → Word) id (id : Word → Word) :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hsize (n : Nat) (bits : Word) (i : Nat) (_ : i ≤ n) :
      (id^[i] bits).length ≤ (X : Polynomial Nat).eval (CountedWordLoop.encode (n, bits)).length := by
    simp [CountedWordLoop.encode, CountedWordLoop.encodeWith]
  have hdrop := CountedWordLoop.iterateTime hid X hsize
  have htail : polyTime pureEnc id (List.flatten : List Word → Word) :=
    RetainedPair.reencode (fun xs : List Word => (xs.length, xs.flatten))
      (fun _ => rfl) (fun _ => by simp) hdrop
  exact polyTime_comp (polyTime_comp repackTime hflatten) htail

/-- With the counted word encoding, encode each transformed payload as an
individual length-marked record. -/
def packedInput (enc : Store → Word) (p : Store × List Word) : Word :=
  separatePair (enc p.1, writeCounted p.2)

private theorem packedStreamTime (enc : Store → Word) (f : Store × Word → Word)
    (bound : Polynomial Nat)
    (hsize : ∀ p, (f p).length ≤ bound.eval ((enc p.1).length + p.2.length))
    (hf : polyTime (encodePair enc) id f) :
    polyTime (packedInput enc) recordStream (fun p => p.2.map (fun x => f (p.1, x))) := by
  let one (w : Word) := pairWords w []
  have hr : polyTime id (encodeOptional (id : Word → Word)) unpairWords := by
    apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ TopicsUA.CSP.unpairWords_polyTime
    intro w
    change encodeOptional (id : Word → Word) (unpairWords w) = optionalPair (unpairWords w)
    cases unpairWords w <;> rfl
  have hparse (w tail : Word) : unpairWords (one w ++ tail) = some (w, tail) :=
    (unpairWords_exact _ _ _).mpr (by unfold one; simp only [TimeModelSpec.pairWords, List.append_nil, List.append_assoc])
  have hsize' (w x tail : Word) (h : unpairWords w = some (x, tail)) :
      tail.length ≤ w.length ∧ (id x).length ≤ w.length := by
    rw [← (unpairWords_exact _ _ _).mp h, TopicsUA.CSP.pairWords_length]
    simp only [id_eq]
    omega
  have h := mapReadStreamTime enc id one unpairWords f bound hr hparse hsize' hsize hf
  exact RetainedPair.reencode (id : Store × List Word → Store × List Word)
    (fun _ => rfl) (fun _ => rfl) h

theorem mapPackedTime (enc : Store → Word) (f : Store × Word → Word)
    (bound : Polynomial Nat)
    (hsize : ∀ p, (f p).length ≤ bound.eval ((enc p.1).length + p.2.length))
    (hf : polyTime (encodePair enc) id f) :
    polyTime (packedInput enc) writeCounted (fun p => p.2.map (fun x => f (p.1, x))) :=
  polyTime_comp (packedStreamTime enc f bound hsize hf) repackTime

theorem flatMapPackedTime (enc : Store → Word) (f : Store × Word → Word)
    (bound : Polynomial Nat)
    (hsize : ∀ p, (f p).length ≤ bound.eval ((enc p.1).length + p.2.length))
    (hf : polyTime (encodePair enc) id f) :
    polyTime (packedInput enc) id (fun p => p.2.flatMap (fun x => f (p.1, x))) := by
  have h := polyTime_comp (packedStreamTime enc f bound hsize hf) flattenStreamTime
  simpa [Function.comp_def, List.flatMap_def] using h

end OrderedScan

namespace Cartesian

open TimeModelSpec (Word polyTime separatePair)
open FrameWordScansSpec (writeCounted)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (fanout reencode)
open FrameEncoding.ScopeMask (pairFirst pairSecond)

def fields {S : Type} (encode : S → Word) (input : (S × Word) × Word) : Word :=
  separatePair (separatePair (encode input.1.1, input.1.2), input.2)

def rows {S : Type} (encode : S → Word) (input : (S × List Word) × List Word) : Word :=
  separatePair (separatePair (encode input.1.1, writeCounted input.1.2), writeCounted input.2)

def mapRows {S : Type} (f : S → Word → Word → Word) (input : (S × List Word) × List Word) : Word :=
  input.2.flatMap (fun x => input.1.2.flatMap (f input.1.1 x))

private theorem rearrangeTime {S A B : Type} (es : S → Word) (ea : A → Word) (eb : B → Word) :
    polyTime (fun p : (S × A) × B => separatePair (separatePair (es p.1.1, ea p.1.2), eb p.2))
      (fun p : (S × B) × A => separatePair (separatePair (es p.1.1, eb p.1.2), ea p.2))
      (fun p => ((p.1.1, p.2), p.1.2)) := by
  let encode (p : S × A) := separatePair (es p.1, ea p.2)
  have h₁ := pairFirst encode eb
  have h₂ := pairSecond encode eb
  have hs := polyTime_comp h₁ (pairFirst es ea)
  have ha := polyTime_comp h₁ (pairSecond es ea)
  have hleft : polyTime (fun p : (S × A) × B => separatePair (encode p.1, eb p.2))
      id (fun p => separatePair (es p.1.1, eb p.2)) := by
    refine reencode (id : (S × A) × B → (S × A) × B) (fun _ => rfl) ?_ (fanout hs h₂)
    intro p
    rfl
  refine reencode (id : (S × A) × B → (S × A) × B) (fun _ => rfl) ?_ (fanout hleft ha)
  intro p
  rfl

/-- Compose two ordered scans for a row-major product. The inner axis
is preserved while the outer axis is traversed. -/
theorem mapTimeOfScan
    (flatMapTime : ∀ {S : Type} (encode : S → Word) (f : S → Word → Word),
      polyTime (fun p : S × Word => separatePair (encode p.1, p.2)) id (fun p => f p.1 p.2) →
      polyTime (fun p : S × List Word => separatePair (encode p.1, writeCounted p.2))
        id (fun p => p.2.flatMap (f p.1)))
    {S : Type} (encode : S → Word) (f : S → Word → Word → Word)
    (h : polyTime (fields encode) id (fun p => f p.1.1 p.1.2 p.2)) :
    polyTime (rows encode) id (mapRows f) := by
  have hrow := flatMapTime (fun p : S × Word => separatePair (encode p.1, p.2))
    (fun p => f p.1 p.2) h
  have hstep := polyTime_comp (rearrangeTime encode writeCounted (id : Word → Word)) hrow
  exact flatMapTime (fun p : S × List Word => separatePair (encode p.1, writeCounted p.2))
    (fun p x => p.2.flatMap (f p.1 x)) hstep

end Cartesian

namespace CanonicalRecord

open FiniteDecisionSpec PairPropagationWordsSpec
open FrameEncodingSpec (FrameRecord readRecord writeRecord restore frameWord recordOf)
open TimeModelSpec (Word polyTime optionalPair separatePair)
open FrameEncoding.RetainedPair (reencode)
open OracleDriver (WordRoutine)
open private FrameEncoding.restore_shape FrameEncoding.restore_recordOf
  FrameEncoding.RetainedPair.truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

/-- Syntactically and semantically valid records, preserving closed empty
domains, empty tables, and the complete original table order. -/
abbrev Checked := {R : FrameRecord // (restore number w k R).isSome}

def encode : Checked number w k → Word := writeRecord ∘ Subtype.val

def read (input : Word) : Option (Checked number w k) := do
  let R ← readRecord input
  if h : (restore number w k R).isSome then some ⟨R, h⟩ else none

def encodeOptional : Option (Checked number w k) → Word
  | none => [false]
  | some R => true :: encode number w k R

theorem represents (R : Checked number w k) :
    ∃ S : Frame.{u,0} w, recordOf number S = R.val ∧ arityBounded k S := by
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp R.property
  exact ⟨S, FrameEncoding.restore_shape number k R.val S hS⟩

theorem read_frame (S : Frame.{u,0} w) (hs : arityBounded k S) :
    ∃ R : Checked number w k, read number w k (frameWord number S) = some R ∧
      R.val = recordOf number S := by
  obtain ⟨T, hT, _⟩ := FrameEncoding.restore_recordOf number k S hs
  have h : (restore number w k (recordOf number S)).isSome := by simp [hT]
  refine ⟨⟨recordOf number S, h⟩, ?_, rfl⟩
  simp [read, frameWord, FrameEncoding.recordRoundTrip.1, h]

theorem read_agrees {input : Word} {R : Checked number w k}
    (h : read number w k input = some R) : readRecord input = some R.val := by
  unfold read at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    exact hr
  · contradiction

theorem readTime : polyTime id (encodeOptional number w k) (read number w k) := by
  let checked := FrameEncoding.RecordNormalization.collectControl number w k
  have hp : polyTime id id (fun word : Word => [!word.isEmpty]) :=
    FrameEncoding.RankSummary.finiteBitPolyTime 0 (fun word => !word.isEmpty) true (by
      intro input h
      cases input <;> simp_all)
  have hs : polyTime id id (fun input => [(checked input).isSome]) := by
    have he : polyTime optionalPair id (fun p : Option (Word × Word) => [!(optionalPair p).isEmpty]) :=
      reencode optionalPair (fun _ => rfl) (fun _ => rfl) hp
    have h := FrameWordScans.polyTime_comp
      (FrameEncoding.RecordNormalization.collectControlTime number w k) he
    refine reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro input
    change [(checked input).isSome] = [!(optionalPair (checked input)).isEmpty]
    cases checked input <;> rfl
  have hs' := FrameEncoding.RetainedPair.fanout FrameEncoding.RetainedPair.truePrefixTime hs
  have ht := FrameWordScans.polyTime_comp hs' FrameEncoding.RetainedPair.selectPayloadTime
  refine reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro input
  change encodeOptional number w k (read number w k input) =
    FrameEncoding.RetainedPair.selectPayload (true :: input, [(checked input).isSome])
  simp only [checked, FrameEncoding.RecordNormalization.collectControl_exact, read]
  cases hr : readRecord input with
  | none => rfl
  | some R =>
    simp only [Bind.bind, Option.bind_some, Option.isSome_map]
    have hvalid := FrameEncoding.RecordNormalization.inspectRecord_valid (w := w) number k R
    by_cases h : (restore number w k R).isSome
    · have hai := hvalid.mpr h
      rw [dite_eq_left h]
      simp [encodeOptional, encode, FrameEncoding.RetainedPair.selectPayload, hai,
        FrameEncoding.recordRoundTrip.2 input R hr]
    · have hai : ¬ (FrameEncoding.RecordNormalization.inspectRecord number w k R).isSome :=
        mt hvalid.mp h
      rw [dite_eq_right h]
      simp [encodeOptional, FrameEncoding.RetainedPair.selectPayload, hai]

theorem mapTime {Y : Type} {ef : Y → Word} {f : Checked number w k → Y}
    (hf : polyTime (encode number w k) ef f) :
    polyTime id id (fun input => ((read number w k input).map (ef ∘ f)).getD []) := by
  let eo := encodeOptional number w k
  have hcall := FrameEncoding.RetainedPair.mapRightEncoded true eo
    (id : Option (Checked number w k) → Option (Checked number w k))
    (fun x => by cases x <;> rfl) hf
  have hdup : polyTime eo
      (fun p : Word × Option (Checked number w k) => separatePair (p.1, eo p.2))
      (fun p => (eo p, p)) :=
    reencode eo (fun _ => rfl) (fun _ => rfl) FrameEncoding.RetainedPair.duplicateTime
  exact FrameWordScans.polyTime_comp (readTime number w k)
    (FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hdup hcall)
      FrameEncoding.RetainedPair.secondTime)

def prepare (input : Word) : Prepared :=
  match read number w k input with
  | none => failedPreparation
  | some R => prepareRecord recordContext R.val

theorem prepareTime
    (h : polyTime (encode number w k) preparedWord
      (prepareRecord recordContext ∘ Subtype.val)) :
    polyTime id preparedWord (prepare number w k) := by
  have hnative := FrameWordScans.polyTime_comp (mapTime number w k h)
    (FrameEncoding.ControlSummary.replyOr_polyTime (preparedWord failedPreparation))
  refine reencode (id : Word → Word) (fun _ => rfl) ?_ hnative
  intro input
  change preparedWord (prepare number w k input) =
    FrameEncoding.ControlSummary.replyOr (preparedWord failedPreparation)
      (((read number w k input).map fun R => preparedWord (prepareRecord recordContext R.val)).getD [])
  cases hr : read number w k input with
  | none => simp [prepare, hr, FrameEncoding.ControlSummary.replyOr]
  | some R => simp [prepare, hr, FrameEncoding.ControlSummary.replyOr, preparedWord]

theorem prepare_frame (S : Frame.{u,0} w) (hs : arityBounded k S) :
    prepare number w k (frameWord number S) =
      prepareFromWord recordContext (frameWord number S) := by
  obtain ⟨R, hr, he⟩ := read_frame number w k S hs
  simp [prepare, prepareFromWord, hr, read_agrees number w k hr]

theorem prepare_cases (input : Word) :
    prepare number w k input = prepareFromWord recordContext input ∨
      prepare number w k input = failedPreparation := by
  cases h : read number w k input with
  | none => exact Or.inr (by simp [prepare, h] )
  | some R => exact Or.inl (by simp [prepare, h, prepareFromWord, read_agrees number w k h] )

end CanonicalRecord

namespace PlanLayout

open FrameEncodingSpec (FrameRecord)
open TimeModelSpec (Word unary)
open MatrixLookup (Probe recordCells recordMiddle recordSweepPlanWord)
open ClassificationStream (finishPlanWord)
open PlanStream (Directive)
open MatrixLookup (witnessPlan oldCellPlan groupDelimiter cellDelimiter)
open ClassificationStream (variablePairs candidates plansForPairs keepProbe plansForDomains literalBits encodePlan)

abbrev Domain := Nat × List (Nat × Nat)

/-- Grouped ordered values retain their original token and their contiguous
matrix ordinal even when some of the domains are empty. -/
def domainsFrom (i j : Nat) : List (List Nat) → List Domain
  | [] => []
  | xs :: ds => (i, xs.zipIdx j) :: domainsFrom (i + 1) (j + xs.length) ds

def domains (R : FrameRecord) : List Domain := domainsFrom 0 0 R.domains

def projectTags (groups : List Domain) : List ((Nat × Nat) × Nat) :=
  groups.flatMap fun (i, xs) => xs.map fun (a, rank) => ((i, a), rank)

private def unrankedFrom (i : Nat) : List (List Nat) → List (Nat × List Nat)
  | [] => []
  | xs :: ds => (i, xs) :: unrankedFrom (i + 1) ds

private theorem unrankedFrom_eq (i : Nat) (ds : List (List Nat)) :
    unrankedFrom i ds = (List.range ds.length).map fun j => (i + j, ds[j]?.getD []) := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    simp only [unrankedFrom, List.length_cons, List.range_succ_eq_map, List.map_cons,
      Nat.add_zero, List.getElem?_cons_zero, Option.getD_some, ih, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [Nat.add_right_comm, Nat.add_assoc]

private theorem zip_append {α : Type*} (xs ys : List α) (i : Nat) :
    (xs ++ ys).zipIdx i = xs.zipIdx i ++ ys.zipIdx (i + xs.length) := by
  exact List.zipIdx_eq_append_iff.mpr ⟨xs, ys, rfl, rfl, rfl⟩

private theorem projectTags_eq (i j : Nat) (ds : List (List Nat)) :
    projectTags (domainsFrom i j ds) =
      ((unrankedFrom i ds).flatMap fun (id, xs) => xs.map (id, ·)).zipIdx j := by
  induction ds generalizing i j with
  | nil => rfl
  | cons d ds ih =>
    simp only [domainsFrom, unrankedFrom, projectTags, List.flatMap_cons, zip_append,
      List.length_map, List.zipIdx_map]
    rw [← ih (i + 1) (j + d.length)]
    rfl

private theorem asUnranked (i j : Nat) (ds : List (List Nat)) :
    (domainsFrom i j ds).map (fun (id, xs) => (id, xs.map Prod.fst)) =
      unrankedFrom i ds := by
  induction ds generalizing i j with
  | nil => rfl
  | cons d ds ih =>
    simp only [domainsFrom, unrankedFrom, List.map_cons, List.zipIdx_map_fst, ih]

theorem projectTags_record (R : FrameRecord) :
    projectTags (domains R) = (recordTags R).zipIdx 0 := by
  rw [domains, projectTags_eq, unrankedFrom_eq]
  simp [recordTags, List.flatMap_map]

def encodeValue (value : Nat × Nat) : Word :=
  unary value.2 ++ unary value.1

def encodeGroup (group : Domain) : Word :=
  unary group.1 ++ unary group.2.length ++ group.2.flatMap encodeValue

def encodeGroups (groups : List Domain) : Word :=
  groups.flatMap encodeGroup

private theorem encodeValues_exact (offset : Nat) (xs : List Nat) :
    (xs.zipIdx offset).flatMap encodeValue = OrderedTags.values offset xs := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, encodeValue, ih, OrderedTags.values,
      List.append_assoc]

private theorem encodeGroups_exact (i j : Nat) (ds : List (List Nat)) :
    encodeGroups (domainsFrom i j ds) = OrderedTags.domains i j ds := by
  induction ds generalizing i j with
  | nil => rfl
  | cons xs ds ih =>
    change encodeGroup (i, xs.zipIdx j) ++ encodeGroups (domainsFrom (i + 1) (j + xs.length) ds) = _
    simp only [encodeGroup, List.length_zipIdx, encodeValues_exact, ih, OrderedTags.domains]

private theorem tagCount (i j : Nat) (ds : List (List Nat)) :
    (projectTags (domainsFrom i j ds)).length = OrderedTags.total ds := by
  induction ds generalizing i j with
  | nil => rfl
  | cons xs ds ih =>
    change (List.map (fun p : Nat × Nat => ((i, p.1), p.2)) (xs.zipIdx j) ++
      projectTags (domainsFrom (i + 1) (j + xs.length) ds)).length = _
    simp only [List.length_append, List.length_map, List.length_zipIdx, ih, OrderedTags.total,
      List.map_cons, List.sum_cons]

theorem total_eq (R : FrameRecord) :
    OrderedTags.total R.domains = (recordTags R).length := by
  rw [← List.length_zipIdx (i := 0), ← projectTags_record]
  exact (tagCount 0 0 R.domains).symm

private theorem groups_count (i j : Nat) (ds : List (List Nat)) :
    (domainsFrom i j ds).length = ds.length := by
  induction ds generalizing i j with
  | nil => rfl
  | cons xs ds ih => simp only [domainsFrom, List.length_cons, ih]

theorem annotated_eq (R : FrameRecord) :
    OrderedTags.annotated R = unary (recordTags R).length ++ unary (domains R).length ++
      encodeGroups (domains R) := by
  rw [OrderedTags.annotated, total_eq, domains, groups_count, encodeGroups_exact]

theorem recordActivity_bit (R : FrameRecord) (i : Nat) (h : i < R.domains.length) :
    (recordActiveWord R)[i]?.getD false = recordActive R i := by
  have hr : i < (List.range R.domains.length).length := by simpa using h
  simp only [recordActiveWord, List.getElem?_map, List.getElem?_eq_getElem hr,
    List.getElem_range, Option.map_some, Option.getD_some]

theorem canonical_nodup {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (enum : A ≃ Fin (Fintype.card A))
    (S : FiniteDecisionSpec.Frame w) :
    (recordTags (FrameEncodingSpec.recordOf enum S)).Nodup := by
  rw [recordTags_exact]
  exact (valueTags_nodup S).map (encodeValueTag_injective enum S)

private theorem idxOf_of_rank {α : Type*} [BEq α] [LawfulBEq α] {xs : List α}
    (nd : xs.Nodup) {x : α} {i : Nat} (h : (x, i) ∈ xs.zipIdx 0) :
    xs.idxOf x = i := by
  obtain ⟨j, hj, hit⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zipIdx] at hit
  have hx : xs[j]'(by simpa using hj) = x := congrArg Prod.fst hit
  have hi : j = i := by simpa only [Nat.zero_add] using congrArg Prod.snd hit
  rw [← hi, ← hx]
  exact nd.idxOf_getElem _ _

private theorem mapRanks (groups : List Domain) (f : Nat → Nat → Nat)
    (agree : ∀ g ∈ groups, ∀ v ∈ g.2, v.2 = f g.1 v.1) :
    groups = (groups.map fun (id, xs) => (id, xs.map Prod.fst)).map
      fun (id, xs) => (id, xs.map fun a => (a, f id a)) := by
  rw [List.map_map]
  conv_lhs => rw [← List.map_id groups]
  apply List.map_congr_left
  intro ⟨id, xs⟩ hg
  simp only [id_eq, Function.comp_apply, List.map_map, Prod.mk.injEq, true_and]
  conv_lhs => rw [← List.map_id xs]
  apply List.map_congr_left
  intro v hv
  have eq := agree (id, xs) hg v hv
  exact Prod.ext rfl eq

private def withOrdinals (R : FrameRecord) (i : Nat) : Domain :=
  (i, (R.domains[i]?.getD []).map fun a => (a, (recordTags R).idxOf (i, a)))

private theorem domains_eq (R : FrameRecord) (nd : (recordTags R).Nodup) :
    domains R = (List.range R.domains.length).map (withOrdinals R) := by
  have h := mapRanks (domains R) (fun i a => (recordTags R).idxOf (i, a)) (by
    intro g hg v hv
    have mem : ((g.1, v.1), v.2) ∈ projectTags (domains R) := by
      apply List.mem_flatMap.mpr
      exact ⟨g, hg, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
    rw [projectTags_record] at mem
    exact (idxOf_of_rank nd mem).symm)
  rw [domains, asUnranked, unrankedFrom_eq, List.map_map] at h
  change domainsFrom 0 0 R.domains =
    (List.range R.domains.length).map (fun x =>
      (x, (R.domains[x]?.getD []).map (fun a => (a, (recordTags R).idxOf (x, a)))))
  simpa only [Nat.zero_add, Function.comp_def] using h

private theorem domainRanks_eq_range (xs : List (Nat × Nat)) (nd : xs.Nodup) :
    (xs.map xs.idxOf) = List.range xs.length := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp
    apply nd.idxOf_getElem

private theorem mem_tag_of_domain {R : FrameRecord} {i a : Nat}
    (hi : i ∈ List.range R.domains.length) (ha : a ∈ (R.domains[i]?.getD [])) :
    (i, a) ∈ recordTags R := by
  exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

def activeGroups (R : FrameRecord) : List Domain :=
  (domains R).filter (fun x => recordActive R x.1)

private theorem activeGroups_eq (R : FrameRecord) (nd : (recordTags R).Nodup) :
    activeGroups R = (recordMiddle R).map (withOrdinals R) := by
  rw [activeGroups, domains_eq R nd, List.filter_map]
  rfl

def oldCell (p n q : Nat) : List Directive :=
  [.bit true, .cell p n q, .bit true, .bit false, .bit true]

def witness (p n q z : Nat) : List Directive :=
  [.bit true, .cell p n z, .cell z n q]

def closeGroup : List Directive := [.bit false, .bit true]

def closeCell : List Directive := [.bit true, .bit true, .bit true, .bit false, .bit false]

def sweepOf (n : Nat) (activeDomains : List Domain) : List Directive :=
  (List.range n).flatMap fun p =>
    (List.range n).flatMap fun q =>
      oldCell p n q ++
        activeDomains.flatMap (fun g =>
          (g.2.flatMap fun a => witness p n q a.2) ++ closeGroup) ++ closeCell

def sweep (R : FrameRecord) : List Directive :=
  sweepOf (recordTags R).length (activeGroups R)

private theorem middle_mem (R : FrameRecord) {i : Nat} (hi : i ∈ recordMiddle R) :
    i ∈ List.range R.domains.length :=
  (List.mem_filter.mp hi).1

private theorem sweep_probes (R : FrameRecord) (nd : (recordTags R).Nodup) :
    (sweep R).map Directive.probe = MatrixLookup.recordSweepPlan R := by
  unfold sweep sweepOf MatrixLookup.recordSweepPlan
  dsimp only
  rw [activeGroups_eq R nd, ← domainRanks_eq_range (recordTags R) nd]
  simp only [recordCells, List.product, List.flatMap_map, List.map_flatMap, List.map_append,
    List.flatMap_assoc]
  apply List.flatMap_congr
  intro p hp
  apply List.flatMap_congr
  intro q hq
  have sameCell : (oldCell ((recordTags R).idxOf p) (recordTags R).length ((recordTags R).idxOf q)).map
      Directive.probe = oldCellPlan ((recordCells R).idxOf (p,q)) := by
    rw [recordCells, PlanAddress.product_idxOf _ _ hp hq]
    rfl
  rw [sameCell]
  congr 2
  · apply List.flatMap_congr
    intro i hi
    simp only [withOrdinals, List.flatMap_map, closeGroup, Directive.probe, List.map_cons,
      List.map_nil]
    congr 1
    apply List.flatMap_congr
    intro a ha
    have hTag := mem_tag_of_domain (middle_mem R hi) ha
    symm
    change witnessPlan ((recordCells R).idxOf (p, (i,a))) ((recordCells R).idxOf ((i,a), q)) = _
    rw [recordCells, PlanAddress.product_idxOf _ _ hp hTag, PlanAddress.product_idxOf _ _ hTag hq]
    rfl

theorem sweep_exact (R : FrameRecord) (nd : (recordTags R).Nodup) :
    PlanStream.write (sweep R) = recordSweepPlanWord R := by
  simpa only [PlanStream.write, recordSweepPlanWord, List.flatMap_map, Function.comp_def] using
    congrArg (List.flatMap Probe.write) (sweep_probes R nd)

def classifyPairs (n : Nat) (groups : List Domain) : List Directive :=
  groups.flatMap fun p =>
    groups.flatMap fun q =>
      p.2.flatMap (fun a => q.2.flatMap fun b => [.bit true, .cell a.2 n b.2]) ++ closeGroup

def classifyDomains (n : Nat) (active : Nat → Bool) (groups : List Domain) : List Directive :=
  groups.flatMap fun (i, xs) =>
    xs.flatMap (fun (a, rank) =>
      [.bit true, if active i then .cell rank n rank else .bit true] ++
        (unary a).map Directive.bit) ++ [.bit false]

def classify (R : FrameRecord) : List Directive :=
  let n := (recordTags R).length
  (unary R.domains.length).map Directive.bit ++ classifyPairs n (activeGroups R) ++
    [.bit false, .bit false] ++ classifyDomains n (recordActive R) (domains R)

private theorem classifyPairs_eq (R : FrameRecord) (nd : (recordTags R).Nodup) :
    (classifyPairs (recordTags R).length (activeGroups R)).map Directive.probe =
      (plansForPairs R).flatMap
        (fun ps => ps.flatMap (fun p => [.literal true, p]) ++ [.literal false, .literal true]) := by
  rw [activeGroups_eq R nd]
  simp only [classifyPairs, plansForPairs, variablePairs, List.product, List.flatMap_map,
    List.map_flatMap, List.map_append, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  apply List.flatMap_congr
  intro j hj
  congr 1
  · unfold candidates
    simp only [withOrdinals, List.product, List.flatMap_map, List.flatMap_assoc]
    apply List.flatMap_congr
    intro a ha
    apply List.flatMap_congr
    intro b hb
    unfold ClassificationStream.probeAt
    rw [recordCells, PlanAddress.product_idxOf _ _ (mem_tag_of_domain (middle_mem R hi) ha)
      (mem_tag_of_domain (middle_mem R hj) hb)]
    rfl

private theorem classifyDomains_eq (R : FrameRecord) (nd : (recordTags R).Nodup) :
    (classifyDomains (recordTags R).length (recordActive R) (domains R)).map Directive.probe =
      (plansForDomains R).flatMap
        (fun qs => qs.flatMap (fun (token, p) => [.literal true, p] ++ literalBits (unary token)) ++
          [.literal false]) := by
  rw [domains_eq R nd]
  simp only [classifyDomains, plansForDomains, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  simp only [withOrdinals, List.map_append, List.flatMap_map, List.map_flatMap]
  congr 1
  · apply List.flatMap_congr
    intro a ha
    have hm := mem_tag_of_domain hi ha
    simp only [keepProbe, ClassificationStream.probeAt, recordCells,
      PlanAddress.product_idxOf _ _ hm hm]
    by_cases h : recordActive R i = true <;>
      simp [h, Directive.probe, literalBits, Function.comp_def]

private theorem classify_probes (R : FrameRecord) (nd : (recordTags R).Nodup) :
    (classify R).map Directive.probe = ClassificationStream.finishPlan R := by
  unfold ClassificationStream.finishPlan
  simp only [classify, encodePlan, List.map_append, classifyPairs_eq R nd, classifyDomains_eq R nd,
    List.map_map, Function.comp_def, Directive.probe, literalBits, List.map_cons, List.map_nil,
    List.append_assoc, plansForDomains, List.length_map, List.length_range]

theorem classify_exact (R : FrameRecord) (nd : (recordTags R).Nodup) :
    PlanStream.write (classify R) = finishPlanWord R := by
  simpa only [PlanStream.write, finishPlanWord, List.flatMap_map, Function.comp_def] using
    congrArg (List.flatMap Probe.write) (classify_probes R nd)

end PlanLayout


namespace Cartesian

open TimeModelSpec (Word polyTime separatePair)
open FrameEncodingSpec (writeList)
open FrameWordScansSpec (writeCounted)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open OracleDriver (WordRoutine)
open private polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

/-- Every checked cell routine supplies an output-size bound in the sum of
the two input field lengths, with the pair escaping included. -/
theorem pairedOutputBound {S A : Type} (es : S → Word) (ea : A → Word)
    (f : S × A → Word)
    (hf : polyTime (fun p : S × A => separatePair (es p.1, ea p.2)) id f) :
    ∃ P : Polynomial Nat, ∀ p, (f p).length ≤ P.eval ((es p.1).length + (ea p.2).length) := by
  obtain ⟨routine⟩ := WordRoutine.of_polyTime hf
  let P := RoutineComposition.outputLengthBound routine
  refine ⟨P.comp (2 * Polynomial.X + 1), ?_⟩
  intro p
  have hw := RoutineComposition.outputLength_le routine p
  apply hw.trans
  simp only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  apply polynomial_eval_mono
  rw [separatePair_length]
  omega

theorem mapTime {S : Type} (encode : S → Word) (f : S → Word → Word → Word)
    (h : polyTime (fields encode) id (fun p => f p.1.1 p.1.2 p.2)) :
    polyTime (rows encode) id (mapRows f) := by
  apply mapTimeOfScan ?_ encode f h
  intro S enc step hs
  obtain ⟨P, hP⟩ := pairedOutputBound enc (id : Word → Word) _ hs
  exact OrderedScan.flatMapPackedTime enc (fun p => step p.1 p.2) P hP hs

/-- Data for one checked field parser and the proof that it leaves the exact
suffix after an encoded field. -/
structure Reader (A : Type) where
  encode : A → Word
  parse : Word → Option (A × Word)
  time : polyTime id (OrderedScan.encodeOptional encode) parse
  exact : ∀ a tail, parse (encode a ++ tail) = some (a, tail)
  size : ∀ input a tail, parse input = some (a, tail) →
    tail.length ≤ input.length ∧ (encode a).length ≤ input.length

theorem Reader.flatMapTime {S A : Type} (r : Reader A) (es : S → Word)
    (f : S × A → Word)
    (hf : polyTime (fun p : S × A => separatePair (es p.1, r.encode p.2)) id f) :
    polyTime (OrderedScan.itemInput es r.encode) id (fun p => p.2.flatMap (fun a => f (p.1, a))) := by
  obtain ⟨P, hP⟩ := pairedOutputBound es r.encode f hf
  have h := OrderedScan.mapReadStreamTime es r.encode r.encode r.parse f P r.time r.exact r.size hP hf
  simpa [Function.comp_def, List.flatMap_def] using polyTime_comp h OrderedScan.flattenStreamTime

theorem Reader.mapTime {S A : Type} (r : Reader A) (es : S → Word)
    (f : S × A → Word)
    (hf : polyTime (fun p : S × A => separatePair (es p.1, r.encode p.2)) id f) :
    polyTime (OrderedScan.itemInput es r.encode) writeCounted (fun p => p.2.map (fun a => f (p.1, a))) := by
  obtain ⟨P, hP⟩ := pairedOutputBound es r.encode f hf
  have h := OrderedScan.mapReadStreamTime es r.encode r.encode r.parse f P r.time r.exact r.size hP hf
  exact polyTime_comp h OrderedScan.repackTime

/-- Run the ordered Cartesian loop with the two lists of self-delimiting
fields provided in their original typed encodings. -/
theorem typedTime {S A B : Type} (ra : Reader A) (rb : Reader B) (es : S → Word)
    (f : S → A → B → Word)
    (hf : polyTime (fun p : (S × A) × B =>
      separatePair (separatePair (es p.1.1, ra.encode p.1.2), rb.encode p.2))
      id (fun p => f p.1.1 p.1.2 p.2)) :
    polyTime (fun p : (S × List B) × List A =>
      separatePair (separatePair (es p.1.1, writeList rb.encode p.1.2), writeList ra.encode p.2))
      id (fun p => p.2.flatMap (fun a => p.1.2.flatMap (f p.1.1 a))) := by
  let left (p : S × A) := separatePair (es p.1, ra.encode p.2)
  let store (p : S × List B) := separatePair (es p.1, writeList rb.encode p.2)
  have hrow := rb.flatMapTime left (fun p => f p.1.1 p.1.2 p.2) hf
  have hr := Cartesian.rearrangeTime es (writeList rb.encode) ra.encode
  have hstep := polyTime_comp hr hrow
  exact ra.flatMapTime store (fun p => p.1.2.flatMap (f p.1.1 p.2)) hstep

end Cartesian

namespace OrderedScan

open FrameEncoding
open TimeModelSpec (Word unary separatePair pairWords polyTime)
open FrameWordScans (recordStream polyTime_comp)
open FrameWordScansSpec (writeCounted)
open Polynomial (C X)
open private FrameEncoding.RetainedPair.truePrefixTime
  FrameEncoding.TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def rangeEnc (p : Nat × Word) : Word :=
  separatePair (unary p.1, p.2)

private def rangeStep (p : Nat × Word) : Nat × Word :=
  (p.1 + 1, p.2 ++ pairWords (unary p.1) [])

private theorem rangeStepTime : polyTime rangeEnc rangeEnc rangeStep := by
  have hfirst : polyTime rangeEnc unary (Prod.fst : Nat × Word → Nat) :=
    ScopeMask.pairFirst unary id
  have hsecond : polyTime rangeEnc id (Prod.snd : Nat × Word → Word) :=
    ScopeMask.pairSecond unary id
  have hs : polyTime unary unary (fun n : Nat => n + 1) := by
    apply RetainedPair.reencode unary (fun _ => rfl) ?_ FrameEncoding.RetainedPair.truePrefixTime
    intro n
    simp [unary, List.replicate_succ]
  have hemit : polyTime unary id (fun n : Nat => pairWords (unary n) []) :=
    RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl) RetainedPair.frameReportTime
  have happ := polyTime_comp
    (RetainedPair.fanout hsecond (polyTime_comp hfirst hemit)) RetainedPair.concatTime
  have h := RetainedPair.fanout (polyTime_comp hfirst hs) happ
  apply RetainedPair.reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) ?_ h
  intro p
  rfl

private theorem range_iterate (n current : Nat) (written : Word) :
    rangeStep^[n] (current, written) =
      (current + n, written ++ recordStream ((List.range' current n).map unary)) := by
  induction n generalizing current written with
  | zero => simp [recordStream]
  | succ n ih =>
    rw [Function.iterate_succ_apply, rangeStep, ih, List.range'_succ]
    simp [recordStream, Nat.add_assoc, Nat.add_left_comm, List.append_assoc]; omega

private theorem rangeStreamSize (s n : Nat) :
    (recordStream ((List.range' s n).map unary)).length ≤ n * (2 * (s + n + 1) + 1) := by
  rw [recordStream, List.flatMap_map, List.length_flatMap]
  let l := List.range' s n
  have h := List.sum_le_length_nsmul
    (l.map (fun x => (pairWords (unary x) []).length)) (2 * (s + n + 1) + 1) (by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
      simp only [TopicsUA.CSP.pairWords_length, unary, List.length_append, List.length_replicate,
        List.length_singleton, List.length_nil, Nat.add_zero, Nat.one_mul]
      omega)
  have hh : (l.map (fun x => (pairWords (unary x) []).length)).sum ≤
      l.length * (2 * (s + n + 1) + 1) := by
    simpa only [List.length_map, nsmul_eq_mul, Nat.cast_id] using h
  simpa only [l, List.length_range'] using hh

private theorem range_size (n : Nat) (p : Nat × Word) (i : Nat) (hi : i ≤ n) :
    (rangeEnc (rangeStep^[i] p)).length ≤
      (C 8 * (X + 1) * (X + 1) : Polynomial Nat).eval
        (CountedWordLoop.encodeWith rangeEnc (n, p)).length := by
  obtain ⟨current, written⟩ := p
  let len := (CountedWordLoop.encodeWith rangeEnc (n, (current, written))).length
  change (rangeEnc (rangeStep^[i] (current, written))).length ≤ _
  rw [range_iterate]
  change (rangeEnc (current + i, written ++ recordStream ((List.range' current i).map unary))).length ≤
    (C 8 * (X + 1) * (X + 1) : Polynomial Nat).eval len
  have hl : len = n + 1 + (2 * (current + 1) + 1 + written.length) := by
    simp [len, CountedWordLoop.encodeWith, unary, rangeEnc, TopicsUA.CSP.separatePair_length, Nat.add_assoc]
    omega
  have hc : 2 * (current + i + 1) + 1 ≤ 2 * (len + 1) + 1 := by omega
  have hs := (rangeStreamSize current i).trans ((Nat.mul_le_mul_left i hc).trans
    (Nat.mul_le_mul_right (2 * (len + 1) + 1) (show i ≤ len + 1 by omega)))
  have hlin : 2 * (current + i + 1) + 1 + written.length ≤ 2 * (len + 1) := by omega
  have hlin' : 2 * (len + 1) ≤ 2 * ((len + 1) * (len + 1)) := by
    have h := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (len + 1) (show 1 ≤ len + 1 by omega))
    rw [Nat.mul_one] at h
    exact h
  have hsq : (len + 1) * (2 * (len + 1) + 1) ≤ (len + 1) * (3 * (len + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, rangeEnc, TopicsUA.CSP.separatePair_length, unary, List.length_append,
    List.length_replicate, List.length_singleton]
  have heq : (len + 1) * (3 * (len + 1)) = 3 * ((len + 1) * (len + 1)) := by ac_rfl
  have hfinal := hs.trans hsq
  rw [heq] at hfinal
  rw [Nat.mul_assoc]
  omega

private theorem rangeStartTime : polyTime unary (CountedWordLoop.encodeWith rangeEnc)
    (fun n : Nat => (n, (0, ([] : Word)))) := by
  have hkeep : polyTime unary unary (id : Nat → Nat) :=
    RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
  have hfixed : polyTime unary id (fun _ : Nat => rangeEnc (0, [])) :=
    RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.constantTime (rangeEnc (0, [])))
  have h := polyTime_comp (RetainedPair.fanout hkeep hfixed) RetainedPair.concatTime
  exact RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) (fun _ => rfl) h

/-- Enumerate the unary ordinal records in increasing order, starting from a
unary input count. Each accumulator copy and emitted length frame is charged. -/
theorem rangeStreamTime : polyTime unary recordStream (fun n => (List.range n).map unary) := by
  let bound : Polynomial Nat := C 8 * (X + 1) * (X + 1)
  have hloop := CountedWordLoop.iterateEncodedTime rangeStepTime bound range_size
  have hproject : polyTime rangeEnc id (Prod.snd : Nat × Word → Word) :=
    ScopeMask.pairSecond unary id
  have h := polyTime_comp (polyTime_comp rangeStartTime hloop) hproject
  apply RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) ?_ h
  intro n
  simp [Function.comp_def, range_iterate, List.range_eq_range']

theorem rangePackedTime : polyTime unary writeCounted (fun n => (List.range n).map unary) :=
  polyTime_comp (g := id) rangeStreamTime repackTime

theorem rangeUnaryListTime : polyTime unary (FrameEncodingSpec.writeList unary) List.range := by
  have hflat : polyTime writeCounted id (CountedRecords.flatten ∘ writeCounted) :=
    RetainedPair.reencode writeCounted (fun _ => rfl) (fun _ => rfl) CountedRecords.flattenTime
  have h := polyTime_comp rangePackedTime hflat
  have h' := polyTime_comp h QueryDispatch.stripTime
  apply RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) ?_ h'
  intro n
  simp [Function.comp_def, CountedRecords.flatten_writeCounted, FrameEncodingSpec.writeList,
    QueryDispatch.strip, RetainedPair.nextArgument, List.flatMap_def]

end OrderedScan

namespace PlanReader

open TimeModelSpec (Word unary readUnary readList optionalPair separatePair polyTime)
open private TopicsUA.CSP.readUnary_exact TopicsUA.CSP.readList_exact TopicsUA.CSP.readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open OracleDriver (ExactRun WordRoutine)
open Turing TM2.Stmt

private inductive Scan
  | start (domain : Bool) | count (n : Nat) | ordinal (pending : Nat)
  | token (pending : Nat) | last | done

private def nextOrdinal : Nat → Scan
  | 0 => .done
  | n + 1 => .ordinal n

private def advance : Scan → Bool → Scan
  | .start domain, true => .start domain
  | .start domain, false => if domain then .count 0 else .last
  | .count n, true => .count (n + 1)
  | .count n, false => nextOrdinal n
  | .ordinal n, true => .ordinal n
  | .ordinal n, false => .token n
  | .token n, true => .token n
  | .token n, false => nextOrdinal n
  | .last, true => .last
  | .last, false => .done
  | .done, _ => .done

private def readFrom (s : Scan) (input : Word) : Option (Word × Word) :=
  match s with
  | .done => some ([], input)
  | .start _ | .count _ | .ordinal _ | .token _ | .last =>
    match input with
    | [] => none
    | b :: tail => (readFrom (advance s b) tail).map fun (front, suffix) => (b :: front, suffix)
termination_by input.length

def readValue (input : Word) : Option (Word × Word) := readFrom (.start false) input

def readGroup (input : Word) : Option (Word × Word) := readFrom (.start true) input

private theorem readFrom_cons (s : Scan) (notDone : s ≠ .done) (b : Bool) (tail : Word) :
    readFrom s (b :: tail) =
      (readFrom (advance s b) tail).map (fun (l, r) => (b :: l, r)) := by
  cases s <;> simp_all [readFrom]

private theorem readFrom_nil (s : Scan) (notDone : s ≠ .done) : readFrom s [] = none := by
  cases s <;> simp_all [readFrom]

private theorem readFrom_exact {s : Scan} {input front tail : Word}
    (h : readFrom s input = some (front, tail)) : input = front ++ tail := by
  induction input generalizing s front tail with
  | nil =>
    cases s <;> simp_all [readFrom]
  | cons b input ih =>
    by_cases isDone : s = .done
    · subst s
      simp only [readFrom, Option.some.injEq, Prod.mk.injEq] at h
      simp [← h.1, ← h.2]
    · rw [readFrom_cons s isDone b input] at h
      obtain ⟨⟨f, t⟩, hread, he⟩ := Option.map_eq_some_iff.mp h
      change (b :: f, t) = (front, tail) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp only [List.cons_append, List.cons.injEq, true_and]
      exact ih hread

theorem readGroup_exact {input front tail : Word}
    (h : readGroup input = some (front, tail)) : input = front ++ tail :=
  readFrom_exact h

theorem readValue_exact {input front tail : Word}
    (h : readValue input = some (front, tail)) : input = front ++ tail :=
  readFrom_exact h

private theorem steadyUnary (s : Scan) (hs : s ≠ .done) (ht : advance s true = s)
    (n : Nat) (tail : Word) :
    readFrom s (unary n ++ tail) =
      (readFrom (advance s false) tail).map fun (front, rest) => (unary n ++ front, rest) := by
  induction n with
  | zero => simpa only [show unary 0 = [false] from rfl, List.singleton_append] using
      readFrom_cons s hs false tail
  | succ n ih =>
    simp only [show unary (n + 1) = true :: unary n from rfl, List.cons_append]
    rw [readFrom_cons s hs true, ht, ih, Option.map_map]
    rfl

private theorem readCount (n m : Nat) (tail : Word) :
    readFrom (.count n) (unary m ++ tail) =
      (readFrom (nextOrdinal (n + m)) tail).map fun (front, rest) => (unary m ++ front, rest) := by
  induction m generalizing n with
  | zero => simpa only [show unary 0 = [false] from rfl, List.singleton_append, Nat.add_zero,
      advance] using readFrom_cons (.count n) (by intro h; cases h) false tail
  | succ m ih =>
    simp only [show unary (m + 1) = true :: unary m from rfl, List.cons_append]
    rw [readFrom_cons _ (by intro h; cases h), advance, ih, Option.map_map]
    rw [show n + 1 + m = n + (m + 1) by omega]
    rfl

private theorem readPairs (xs : List (Nat × Nat)) (tail : Word) :
    readFrom (nextOrdinal xs.length) (xs.flatMap PlanLayout.encodeValue ++ tail) =
      some (xs.flatMap PlanLayout.encodeValue, tail) := by
  induction xs with
  | nil => simp [nextOrdinal, readFrom]
  | cons value xs ih =>
    obtain ⟨a, j⟩ := value
    simp only [List.length_cons, nextOrdinal, List.flatMap_cons, PlanLayout.encodeValue,
      List.append_assoc]
    rw [steadyUnary (.ordinal xs.length) (by intro h; cases h) rfl,
      show advance (.ordinal xs.length) false = .token xs.length from rfl,
      steadyUnary (.token xs.length) (by intro h; cases h) rfl,
      show advance (.token xs.length) false = nextOrdinal xs.length from rfl, ih]
    rfl

theorem readValue_write (value : Nat × Nat) (tail : Word) :
    readValue (PlanLayout.encodeValue value ++ tail) =
      some (PlanLayout.encodeValue value, tail) := by
  obtain ⟨a, j⟩ := value
  simp only [PlanLayout.encodeValue, readValue, List.append_assoc]
  rw [steadyUnary (.start false) (by intro h; cases h) rfl,
    show advance (.start false) false = .last from rfl,
    steadyUnary .last (by intro h; cases h) rfl]
  simp [advance, readFrom]

theorem readGroup_write (group : PlanLayout.Domain) (tail : Word) :
    readGroup (PlanLayout.encodeGroup group ++ tail) =
      some (PlanLayout.encodeGroup group, tail) := by
  obtain ⟨i, xs⟩ := group
  simp only [PlanLayout.encodeGroup, readGroup, List.append_assoc]
  rw [steadyUnary (.start true) (by intro h; cases h) rfl,
    show advance (.start true) false = .count 0 from rfl, readCount, Nat.zero_add, readPairs]
  rfl

private theorem decodeSteady (s : Scan) (hs : s ≠ .done) (ht : advance s true = s)
    (input : Word) :
    readFrom s input = (readUnary input).bind fun (n, tail) =>
      (readFrom (advance s false) tail).map fun (front, rest) => (unary n ++ front, rest) := by
  induction input with
  | nil => simp [readFrom_nil s hs, readUnary]
  | cons b tail ih =>
    rw [readFrom_cons s hs]
    cases b
    · rw [readUnary]
      rfl
    · rw [ht, ih, readUnary]
      cases h : readUnary tail with
      | none => rfl
      | some p =>
        obtain ⟨n, rest⟩ := p
        simp only [Option.bind_some, Option.map_some, Option.map_map,
          show unary (n + 1) = true :: unary n from rfl, List.cons_append]
        rfl

private theorem decodeCount (offset : Nat) (input : Word) :
    readFrom (.count offset) input = (readUnary input).bind fun (n, tail) =>
      (readFrom (nextOrdinal (offset + n)) tail).map fun (front, rest) =>
        (unary n ++ front, rest) := by
  induction input generalizing offset with
  | nil => simp [readFrom, readUnary]
  | cons b tail ih =>
    rw [readFrom_cons _ (by intro h; cases h)]
    cases b
    · simp only [readUnary, Option.bind_some, advance, Nat.add_zero]
      rfl
    · rw [advance, ih, readUnary]
      cases h : readUnary tail with
      | none => rfl
      | some p =>
        obtain ⟨n, rest⟩ := p
        simp only [Option.bind_some, Option.map_some, Option.map_map,
          show unary (n + 1) = true :: unary n from rfl, List.cons_append]
        rw [show offset + 1 + n = offset + (n + 1) by omega]
        rfl

def decodeValue (input : Word) : Option ((Nat × Nat) × Word) := do
  let (ordinal, rest) ← readUnary input
  let (token, tail) ← readUnary rest
  some ((token, ordinal), tail)

def decodeGroup (input : Word) : Option (PlanLayout.Domain × Word) := do
  let (var, afterVar) ← readUnary input
  let (n, afterCount) ← readUnary afterVar
  let (values, tail) ← readList decodeValue n afterCount
  some ((var, values), tail)

theorem decodeValue_exact {input tail : Word} {value : Nat × Nat} :
    decodeValue input = some (value, tail) ↔ input = PlanLayout.encodeValue value ++ tail := by
  rcases value with ⟨token, ordinal⟩
  constructor
  · intro h
    unfold decodeValue at h
    obtain ⟨⟨rank, rest⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a, after⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    have hp := Option.some.inj h
    rcases Prod.mk.inj hp with ⟨pc, rfl⟩
    rcases Prod.mk.inj pc with ⟨rfl, rfl⟩
    rw [TopicsUA.CSP.readUnary_exact.mp h₁, TopicsUA.CSP.readUnary_exact.mp h₂]
    simp only [PlanLayout.encodeValue, List.append_assoc]
  · rintro rfl
    have h₁ : readUnary (unary ordinal ++ (unary token ++ tail)) =
        some (ordinal, unary token ++ tail) := TopicsUA.CSP.readUnary_exact.mpr rfl
    have h₂ : readUnary (unary token ++ tail) = some (token, tail) := TopicsUA.CSP.readUnary_exact.mpr rfl
    simp [PlanLayout.encodeValue, List.append_assoc, decodeValue, h₁, h₂]

theorem decodeGroup_write (group : PlanLayout.Domain) (tail : Word) :
    decodeGroup (PlanLayout.encodeGroup group ++ tail) = some (group, tail) := by
  obtain ⟨i, xs⟩ := group
  have hv := (TopicsUA.CSP.readList_exact (read := decodeValue) (fun {w a rest} =>
    decodeValue_exact (input := w) (value := a) (tail := rest)) xs (xs.flatMap PlanLayout.encodeValue ++ tail) tail).mpr rfl
  have hn : readUnary (unary xs.length ++ (xs.flatMap PlanLayout.encodeValue ++ tail)) =
      some (xs.length, xs.flatMap PlanLayout.encodeValue ++ tail) := TopicsUA.CSP.readUnary_exact.mpr rfl
  have hi : readUnary (unary i ++ (unary xs.length ++ (xs.flatMap PlanLayout.encodeValue ++ tail))) =
      some (i, unary xs.length ++ (xs.flatMap PlanLayout.encodeValue ++ tail)) := TopicsUA.CSP.readUnary_exact.mpr rfl
  simp [PlanLayout.encodeGroup, List.append_assoc, decodeGroup, hi, hn, hv]

private theorem readPairs_decode (n : Nat) (input : Word) :
    readFrom (nextOrdinal n) input =
      (readList decodeValue n input).map fun (xs, tail) => (xs.flatMap PlanLayout.encodeValue, tail) := by
  induction n generalizing input with
  | zero => simp [nextOrdinal, readFrom, readList]
  | succ n ih =>
    rw [nextOrdinal, decodeSteady (.ordinal n) (by intro h; cases h) rfl]
    unfold readList
    cases h₁ : readUnary input with
    | none => simp [decodeValue, h₁]
    | some left =>
      obtain ⟨rank, rest⟩ := left
      simp only [Option.bind_some, decodeValue, h₁]
      rw [show advance (.ordinal n) false = .token n from rfl,
        decodeSteady (.token n) (by intro h; cases h) rfl]
      cases h₂ : readUnary rest with
      | none => simp [h₂]
      | some right =>
        obtain ⟨token, tail⟩ := right
        simp only [Option.bind_some, show advance (.token n) false = nextOrdinal n from rfl]
        rw [ih]
        cases h₃ : readList decodeValue n tail with
        | none => simp [h₂, h₃]
        | some p =>
          obtain ⟨xs, extra⟩ := p
          simp [h₂, h₃, List.append_assoc, PlanLayout.encodeValue]

theorem readValue_decode (input : Word) :
    readValue input = (decodeValue input).map
      (fun (value, tail) => (PlanLayout.encodeValue value, tail)) := by
  unfold readValue decodeValue
  rw [decodeSteady (.start false) (by intro h; cases h) rfl]
  cases h₁ : readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨n, tail⟩ := p
    simp only [Option.bind_some, show advance (.start false) false = .last from rfl]
    rw [decodeSteady .last (by intro h; cases h) rfl]
    cases h₂ : readUnary tail with
    | none => simp [h₂]
    | some q =>
      obtain ⟨j, rest⟩ := q
      simp [h₂, advance, readFrom, PlanLayout.encodeValue]

private theorem readList_count {α : Type} (reader : Word → Option (α × Word)) (n : Nat)
    {input tail : Word} {xs : List α}
    (result : readList reader n input = some (xs, tail)) :
    xs.length = n :=
  TopicsUA.CSP.readList_length reader result

theorem readGroup_decode (input : Word) :
    readGroup input = (decodeGroup input).map
      (fun (group, tail) => (PlanLayout.encodeGroup group, tail)) := by
  unfold readGroup decodeGroup
  rw [decodeSteady (.start true) (by intro h; cases h) rfl]
  cases h₁ : readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨var, rest⟩ := p
    simp only [Option.bind_some, show advance (.start true) false = .count 0 from rfl]
    rw [decodeCount]
    cases h₂ : readUnary rest with
    | none => simp [h₂]
    | some q =>
      obtain ⟨n, values⟩ := q
      simp only [Option.bind_some, Nat.zero_add]
      rw [readPairs_decode]
      cases h₃ : readList decodeValue n values with
      | none => simp [h₂, h₃]
      | some result =>
        obtain ⟨xs, tail⟩ := result
        have len := readList_count decodeValue n h₃
        simp [h₂, h₃, PlanLayout.encodeGroup, len, List.append_assoc]

private inductive Stack | input | pending | buffer | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .pending, .buffer, .output}, fun p => by cases p <;> simp⟩

private inductive Phase | start (domain : Bool) | count | ordinal | token | last | done
  | copy | restore | clearPending | clearBuffer
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.start false, .start true, .count, .ordinal, .token, .last, .done,
    .copy, .restore, .clearPending, .clearBuffer}, fun p => by
      cases p with
      | start d => cases d <;> simp
      | _ => simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def put (k : Stack) (b : Bool) (s : Stmt) : Stmt := push k (fun _ => b) s
private def get (k : Stack) (action : Bool → Stmt) (eof : Stmt) : Stmt :=
  pop k (fun _ b => b)
    (branch Option.isSome (branch (·.getD false) (action true) (action false)) eof)

private def read (onTrue onFalse : Stmt) : Stmt :=
  get .input (fun b => put .buffer true (put .buffer b (if b then onTrue else onFalse)))
    (jump .clearPending)

private def nextPair : Stmt :=
  get .pending (fun _ => jump .ordinal) (jump .done)

private def program : Phase → Stmt
  | .start domain => read (jump (.start domain)) (jump (if domain then .count else .last))
  | .count => read (put .pending true (jump .count)) nextPair
  | .ordinal => read (jump .ordinal) (jump .token)
  | .token => read (jump .token) nextPair
  | .last => read (jump .last) (jump .done)
  | .done => put .buffer false (jump .copy)
  | .copy => get .input (fun b => put .buffer b (jump .copy)) (jump .restore)
  | .restore => get .buffer (fun b => put .output b (jump .restore)) (put .output true finish)
  | .clearPending => get .pending (fun _ => jump .clearPending) (jump .clearBuffer)
  | .clearBuffer => get .buffer (fun _ => jump .clearBuffer) finish

private abbrev machine (group : Bool) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .start group
  σ := Option Bool
  initialState := none
  m := program

private def stock (input : Word) (pending : Nat) (buffer output : Word) : Stack → Word
  | .input => input
  | .pending => List.replicate pending true
  | .buffer => buffer
  | .output => output

private def cfg (p : Option Phase) (input : Word) (pending : Nat) (buffer output : Word) :
    (machine false).Cfg :=
  ⟨p, none, stock input pending buffer output⟩

private abbrev phase (p : Phase) := cfg (some p)
private abbrev stopped := cfg none [] 0 []

private def phaseOf : Scan → Phase
  | .start d => .start d
  | .count _ => .count
  | .ordinal _ => .ordinal
  | .token _ => .token
  | .last => .last
  | .done => .done

private def pending : Scan → Nat
  | .count n | .ordinal n | .token n => n
  | .start _ | .last | .done => 0

private abbrev parsing (s : Scan) (input buffer : Word) :=
  phase (phaseOf s) input (pending s) buffer []

private def Within (a b : (machine false).Cfg) (cost : Nat) : Prop :=
  ∃ ticks ≤ cost, ExactRun (machine false).step a b ticks

private theorem one {a b : (machine false).Cfg} (h : (machine false).step a = some b) :
    Within a b 1 := ⟨1, le_rfl, ExactRun.one h⟩

private theorem stepThen {a b c : (machine false).Cfg} {m n : Nat}
    (h : (machine false).step a = some b) (rest : Within b c m) (cost : 1 + m ≤ n) :
    Within a c n := by
  obtain ⟨ticks, ht, hr⟩ := rest
  exact ⟨1 + ticks, by omega, (ExactRun.one h).append hr⟩

local macro "reader_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, phaseOf, pending, advance, nextOrdinal,
    program, stock, jump, get, put, read, nextPair, finish, List.replicate_succ] <;>
    first
    | (funext k; cases k <;> rfl)
    | (apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext k; cases k <;> rfl))

private theorem readStep (s : Scan) (notDone : s ≠ .done) (b : Bool) (input buffer : Word) :
    (machine false).step (parsing s (b :: input) buffer) =
      some (parsing (advance s b) input (b :: true :: buffer)) := by
  cases s with
  | start d => cases d <;> cases b <;> reader_step
  | count n => cases n <;> cases b <;> reader_step
  | ordinal n => cases b <;> reader_step
  | token n => cases n <;> cases b <;> reader_step
  | last => cases b <;> reader_step
  | done => exact (notDone rfl).elim

private theorem noInput (s : Scan) (notDone : s ≠ .done) (buffer : Word) :
    (machine false).step (parsing s [] buffer) =
      some (phase .clearPending [] (pending s) buffer []) := by
  cases s with
  | done => exact (notDone rfl).elim
  | _ => reader_step

private theorem pending_next (s : Scan) (b : Bool) : pending (advance s b) ≤ pending s + 1 := by
  cases s with
  | count n => cases n <;> cases b <;> simp [advance, pending, nextOrdinal, Nat.add_assoc]
  | token n => cases n <;> cases b <;> simp [advance, pending, nextOrdinal, Nat.add_assoc]
  | start d => cases d <;> cases b <;> simp [advance, pending]
  | _ => cases b <;> simp [advance, pending]

private theorem clearBuffer (buffer : Word) :
    Within (phase .clearBuffer [] 0 buffer []) (stopped []) (buffer.length + 1) := by
  induction buffer with
  | nil => exact one (by reader_step)
  | cons b buffer ih =>
    have first : (machine false).step (phase .clearBuffer [] 0 (b :: buffer) []) =
        some (phase .clearBuffer [] 0 buffer []) := by cases b <;> reader_step
    exact stepThen first ih (by simp; omega)

private theorem clearPending (n : Nat) (buffer : Word) :
    Within (phase .clearPending [] n buffer []) (stopped []) (n + buffer.length + 2) := by
  induction n with
  | zero => exact stepThen (by reader_step) (clearBuffer buffer) (by omega)
  | succ n ih => exact stepThen (by reader_step) ih (by omega)

private theorem restore (buffer out : Word) :
    Within (phase .restore [] 0 buffer out) (stopped (true :: (buffer.reverse ++ out)))
      (buffer.length + 1) := by
  induction buffer generalizing out with
  | nil => exact one (by reader_step)
  | cons b buffer ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have first : (machine false).step (phase .restore [] 0 (b :: buffer) out) =
        some (phase .restore [] 0 buffer (b :: out)) := by cases b <;> reader_step
    exact stepThen first (ih _) (by simp; omega)

private theorem copy (input buffer : Word) :
    Within (phase .copy input 0 buffer []) (stopped (true :: (buffer.reverse ++ input)))
      (2 * input.length + buffer.length + 2) := by
  induction input generalizing buffer with
  | nil =>
    simpa using stepThen (by reader_step :
      (machine false).step (phase .copy [] 0 buffer []) = some (phase .restore [] 0 buffer []))
        (restore buffer []) (by omega)
  | cons b tail ih =>
    rw [show buffer.reverse ++ b :: tail = (b :: buffer).reverse ++ tail by
      simp [List.reverse_cons, List.append_assoc]]
    have first : (machine false).step (phase .copy (b :: tail) 0 buffer []) =
        some (phase .copy tail 0 (b :: buffer) []) := by cases b <;> reader_step
    exact stepThen first (ih _) (by simp; omega)

private def resultWith (buffer : Word) : Option (Word × Word) → Word
  | none => []
  | some (pre, tail) => true :: (buffer.reverse ++ separatePair (pre, tail))

private theorem resultWith_cons (buffer : Word) (b : Bool) (result : Option (Word × Word)) :
    resultWith buffer (result.map fun (l, r) => (b :: l, r)) =
      resultWith (b :: true :: buffer) result := by
  cases result with
  | none => rfl
  | some p => cases p; simp [resultWith, separatePair, List.reverse_cons, List.append_assoc]

private theorem scan (s : Scan) (input buffer : Word) :
    Within (parsing s input buffer) (stopped (resultWith buffer (readFrom s input)))
      (4 * input.length + pending s + buffer.length + 4) := by
  by_cases done : s = .done
  · subst s
    simp only [readFrom, resultWith, show TimeModelSpec.separatePair (([] : Word), input) =
      false :: input from rfl, pending, Nat.add_zero]
    rw [show buffer.reverse ++ false :: input = (false :: buffer).reverse ++ input by
      simp [List.reverse_cons, List.append_assoc]]
    exact stepThen (by reader_step) (copy input (false :: buffer)) (by simp; omega)
  · cases input with
    | nil =>
      rw [readFrom_nil s done]
      exact stepThen (noInput s done buffer) (clearPending (pending s) buffer) (by simp; omega)
    | cons b tail =>
      rw [readFrom_cons s done, resultWith_cons]
      have h := pending_next s b
      exact stepThen (readStep s done b tail buffer) (scan (advance s b) tail (b :: true :: buffer))
        (by simp only [List.length_cons]; omega)
termination_by input.length

private theorem init_eq (d : Bool) (input : Word) :
    initList (machine d) input = parsing (.start d) input [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (d : Bool) (out : Word) :
    haltList (machine d) out = stopped out := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem runs (d : Bool) (input : Word) :
    ∃ ticks ≤ 4 * input.length + 4, ExactRun (machine d).step
      (initList (machine d) input) (haltList (machine d) (optionalPair (readFrom (.start d) input))) ticks := by
  rw [init_eq, halt_eq]
  have out : resultWith [] (readFrom (.start d) input) = optionalPair (readFrom (.start d) input) := by
    cases h : readFrom (.start d) input with
    | none => rfl
    | some p => cases p; rfl
  rw [← out]
  change Within (parsing (.start d) input []) (stopped (resultWith [] (readFrom (.start d) input))) _
  simpa only [pending, List.length_nil, Nat.add_zero] using scan (.start d) input []

private noncomputable def routine (d : Bool) : WordRoutine id optionalPair (readFrom (.start d)) where
  code := {
    tm := machine d
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X + 4
    outputsFun := fun input => {
      steps := Classical.choose (runs d input)
      evals_in_steps := by
        change ExactRun (machine d).step _ _ _
        simpa only [Equiv.refl, List.map_id_fun, id_eq] using (Classical.choose_spec (runs d input)).2
      steps_le_m := by simpa using (Classical.choose_spec (runs d input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

/-- Isolate the two unary fields of one value tag. -/
noncomputable def valueRoutine : WordRoutine id optionalPair readValue := routine false

/-- Isolate one variable identifier, the number of tags and the complete
counted sequence of value tags. -/
noncomputable def groupRoutine : WordRoutine id optionalPair readGroup := routine true


/-- The raw parser returns the encoding of the typed decoded value. -/
theorem valueTime : polyTime id (OrderedScan.encodeOptional PlanLayout.encodeValue) decodeValue := by
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    ⟨valueRoutine.code, ⟨valueRoutine.finiteAlphabet⟩⟩
  intro input
  rw [readValue_decode]
  rfl

/-- The raw parser returns the encoding of the typed decoded domain. -/
theorem groupTime : polyTime id (OrderedScan.encodeOptional PlanLayout.encodeGroup) decodeGroup := by
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    ⟨groupRoutine.code, ⟨groupRoutine.finiteAlphabet⟩⟩
  intro input
  rw [readGroup_decode]
  rfl

theorem valueSize {input : Word} {value : Nat × Nat} {tail : Word}
    (h : decodeValue input = some (value, tail)) :
    tail.length ≤ input.length ∧ (PlanLayout.encodeValue value).length ≤ input.length := by
  rw [decodeValue_exact.mp h, List.length_append]
  omega

theorem groupSize {input : Word} {group : PlanLayout.Domain} {tail : Word}
    (h : decodeGroup input = some (group, tail)) :
    tail.length ≤ input.length ∧ (PlanLayout.encodeGroup group).length ≤ input.length := by
  have he : readGroup input = some (PlanLayout.encodeGroup group, tail) := by
    rw [readGroup_decode, h]
    rfl
  rw [readGroup_exact he, List.length_append]
  omega


def value : Cartesian.Reader (Nat × Nat) where
  encode := PlanLayout.encodeValue
  parse := decodeValue
  time := valueTime
  exact _ _ := decodeValue_exact.mpr rfl
  size _ _ _ := valueSize

def group : Cartesian.Reader PlanLayout.Domain where
  encode := PlanLayout.encodeGroup
  parse := decodeGroup
  time := groupTime
  exact := decodeGroup_write
  size _ _ _ := groupSize

end PlanReader

namespace InitialSupport.ReportReduce

open TimeModelSpec (Word unary pairWords decisionBit polyTime)
open OracleDriver (ExactRun WordRoutine)
open Turing Turing.TM2.Stmt

private inductive Field
  | header | delimiter | value
  deriving DecidableEq

private instance : Fintype Field :=
  ⟨{.header, .delimiter, .value}, fun f => by cases f <;> simp⟩

private def advance : Field → Field
  | .header => .delimiter
  | .delimiter => .value
  | .value => .header

private def keep (op : Bool → Bool → Bool) (field : Field) (acc bit : Bool) : Bool :=
  match field with
  | .value => op acc bit
  | _ => acc

private def reduce (op : Bool → Bool → Bool) (field : Field) (acc : Bool) : Word → Bool
  | [] => acc
  | bit :: tail => reduce op (advance field) (keep op field acc bit) tail

/-- Apply a Boolean fold to the payload bit of each one-bit report.
Each report written by the table scanner has two framing bits. -/
def fold (op : Bool → Bool → Bool) (acc : Bool) : Word → Bool := reduce op .header acc

theorem fold_recordStream (op : Bool → Bool → Bool) (acc : Bool) (bits : Word) :
    fold op acc (FrameWordScans.recordStream (bits.map fun b => [b])) =
      bits.foldl op acc := by
  induction bits generalizing acc with
  | nil => rfl
  | cons bit tail ih =>
    change fold op (op acc bit) (FrameWordScans.recordStream (tail.map fun b => [b])) = _
    exact ih _

theorem and_recordStream (bits : Word) :
    fold Bool.and true (FrameWordScans.recordStream (bits.map fun b => [b])) =
      bits.all id := by
  rw [fold_recordStream]
  have h (b : Bool) : bits.foldl Bool.and b = (b && bits.all id) := by
    induction bits generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  simp [h]

private abbrev State := Bool × Option Bool
private abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Field State

private def code (op : Bool → Bool → Bool) (initial : Bool) (f : Field) : Stmt :=
  pop false (fun s b => (s.1, b))
    (branch (fun s => s.2.isSome)
      (load (fun s => (keep op f s.1 (s.2.getD false), none)) (goto fun _ => advance f))
      (push true Prod.fst (load (fun _ => (initial, none)) halt)))

private abbrev machine (op : Bool → Bool → Bool) (initial : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Field
  main := .header
  σ := State
  initialState := (initial, none)
  m := code op initial

private def stackContents (i o : Word) : Bool → Word
  | false => i
  | true => o

@[simp] private theorem update_source (input output new : Word) :
    Function.update (stackContents input output) false new = stackContents new output := by
  funext b
  cases b <;> rfl

@[simp] private theorem update_output (input output new : Word) :
    Function.update (stackContents input output) true new = stackContents input new := by
  funext b
  cases b <;> rfl

private def cfg (field : Option Field) (acc : Bool) (input output : Word) :
    TM2.Cfg (fun _ : Bool => Bool) Field State :=
  ⟨field, (acc, none), stackContents input output⟩

private theorem read_step (op : Bool → Bool → Bool) (initial : Bool) (field : Field)
    (acc bit : Bool) (tail : Word) :
    TM2.step (code op initial) (cfg (some field) acc (bit :: tail) []) =
      some (cfg (some (advance field)) (keep op field acc bit) tail []) := by
  simp [cfg, code, stackContents]

private theorem stop_step (op : Bool → Bool → Bool) (initial : Bool) (field : Field) (acc : Bool) :
    TM2.step (code op initial) (cfg (some field) acc [] []) =
      some (cfg none initial [] [acc]) := by
  simp [cfg, code, stackContents]

private theorem runs (op : Bool → Bool → Bool) (initial : Bool) (field : Field)
    (acc : Bool) (input : Word) :
    ExactRun (machine op initial).step (cfg (some field) acc input [])
      (cfg none initial [] [reduce op field acc input]) (input.length + 1) := by
  induction input generalizing field acc with
  | nil => exact stop_step op initial field acc
  | cons bit tail ih =>
    rw [List.length_cons, show tail.length + 1 + 1 = 1 + (tail.length + 1) by omega]
    exact (ExactRun.one (read_step op initial field acc bit tail)).append
      (ih (advance field) (keep op field acc bit))

noncomputable def routine (op : Bool → Bool → Bool) (initial : Bool) :
    WordRoutine id decisionBit (fold op initial) := by
  let tm := machine op initial
  have start (i : Word) : initList tm i = cfg (some .header) initial i [] := by
    unfold initList cfg
    congr 1
    funext b
    cases b <;> rfl
  have stop (b : Bool) : haltList tm (decisionBit b) = cfg none initial [] [b] := by
    unfold haltList cfg
    congr 1
    funext p
    cases p <;> rfl
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun input => ?_ }, fun _ => Bool.fintype⟩
  refine { steps := input.length + 1, evals_in_steps := ?_, steps_le_m := ?_ }
  · simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
    rw [start, stop]
    exact runs op initial .header initial input
  · simp

theorem foldTime (op : Bool → Bool → Bool) (initial : Bool) :
    polyTime id decisionBit (fold op initial) :=
  ⟨(routine op initial).code, ⟨(routine op initial).finiteAlphabet⟩⟩

end InitialSupport.ReportReduce

namespace InitialSupport

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair decisionBit polyTime)
open FrameEncodingSpec (FrameRecord TableRecord writeRecord writeList writeTable readTable)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameEncoding.RetainedPair (fanout reencode concatTime runOptional mapOptionalTime)
open FrameWordScans (polyTime_comp recordStream)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readTable_exact FrameEncoding.RetainedPair.truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Read the next original table, compute its contribution to the requested
cell, and preserve the unread suffix. -/
def readFit (arity bound : Nat) (cell : Cell) (input : Word) : Option (Word × Word) :=
  (readTable input).map fun (T, tail) => (decisionBit (boundedFits arity bound (cell, T)), tail)

theorem readFitTime (arity bound : Nat) :
    polyTime (OrderedScan.encodePair cellWord) optionalPair
      (fun p => readFit arity bound p.1 p.2) := by
  let tableTail (p : TableRecord × Word) := separatePair (writeTable p.1, p.2)
  let splitEncoding (p : Option (TableRecord × Word)) := (p.map fun t => true :: tableTail t).getD []
  let joined (p : Cell × TableRecord × Word) := separatePair (cellWord p.1, tableTail p.2)
  let optJoined (p : Option (Cell × TableRecord × Word)) :=
    (p.map fun q => true :: joined q).getD []
  let stage (p : Cell × Option (TableRecord × Word)) := separatePair (cellWord p.1, splitEncoding p.2)
  have hsplit : polyTime id splitEncoding readTable := by
    refine reencode (id : Word → Word) (eb := optionalPair) (fun _ => rfl) ?_
      FrameEncoding.TablePrefix.splitTime
    intro input
    cases h : readTable input with
    | none => simp [FrameEncoding.TablePrefix.split, h, splitEncoding, TimeModelSpec.optionalPair]
    | some p => cases p; simp [FrameEncoding.TablePrefix.split, h, splitEncoding, tableTail,
        TimeModelSpec.optionalPair]
  have hmapped : polyTime (OrderedScan.encodePair cellWord) stage
      (fun p => (p.1, readTable p.2)) := by
    exact reencode (fun p : Cell × Word => (cellWord p.1, p.2)) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.RetainedPair.mapRightEncoded false id some (fun _ => rfl) hsplit)
  have hjoin : polyTime stage optJoined (fun p => p.2.map fun t => (p.1, t)) := by
    refine reencode (fun p : Cell × Option (TableRecord × Word) =>
      (cellWord p.1, p.2.map fun (t, w) => (writeTable t, w))) ?_ ?_
      FrameEncoding.RetainedPair.promoteOptionalTime
    · rintro ⟨cell, _ | ⟨table, tail⟩⟩ <;> rfl
    · rintro ⟨cell, _ | ⟨table, tail⟩⟩ <;> rfl
  have hcell := pairFirst cellWord tableTail
  have htable := polyTime_comp (pairSecond cellWord tableTail) (pairFirst writeTable (id : Word → Word))
  have htail := polyTime_comp (pairSecond cellWord tableTail) (pairSecond writeTable (id : Word → Word))
  have hquery : polyTime joined queryWord (fun p : Cell × TableRecord × Word => (p.1, p.2.1)) :=
    reencode (id : Cell × TableRecord × Word → Cell × TableRecord × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (fanout hcell htable)
  have hreport := fanout (polyTime_comp hquery (boundedFitsTime arity bound)) htail
  have hOne : polyTime joined separatePair
      (fun p : Cell × TableRecord × Word => (decisionBit (boundedFits arity bound (p.1, p.2.1)), p.2.2)) :=
    hreport
  have hopt : polyTime optJoined optionalPair
      (fun p => p.map fun q => (decisionBit (boundedFits arity bound (q.1, q.2.1)), q.2.2)) := by
    refine reencode (id : Option (Cell × TableRecord × Word) → Option (Cell × TableRecord × Word))
      (fun _ => rfl) ?_ (mapOptionalTime hOne)
    intro p
    cases p <;> rfl
  convert polyTime_comp (polyTime_comp hmapped hjoin) hopt using 1
  funext p
  cases hp : readTable p.2 with
  | none => simp [readFit, Function.comp_def, hp]
  | some q =>
    obtain ⟨T, tail⟩ := q
    simp [readFit, Function.comp_def, hp]

private theorem readFit_bound (arity bound : Nat) (cell : Cell) (input report tail : Word)
    (h : readFit arity bound cell input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 := by
  unfold readFit at h
  obtain ⟨⟨T, rest⟩, hread, heq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rw [readTable_exact.mp hread]
  simp [TimeModelSpec.decisionBit]

private theorem readFit_list (arity bound : Nat) (cell : Cell)
    (tables : List TableRecord) (tail : Word) :
    readList (readFit arity bound cell) tables.length (tables.flatMap writeTable ++ tail) =
      some (tables.map (fun t => decisionBit (boundedFits arity bound (cell, t))), tail) := by
  induction tables with
  | nil => simp [readList]
  | cons T Ts ih =>
    rw [List.length_cons, List.flatMap_cons, List.append_assoc]
    have ht : readTable (writeTable T ++ (Ts.flatMap writeTable ++ tail)) =
        some (T, Ts.flatMap writeTable ++ tail) := readTable_exact.mpr rfl
    have hf : readFit arity bound cell (writeTable T ++ (Ts.flatMap writeTable ++ tail)) =
        some (decisionBit (boundedFits arity bound (cell, T)), Ts.flatMap writeTable ++ tail) := by
      simp [readFit, ht]
    simp [readList, hf, ih]

def tableInput (p : Cell × List TableRecord) : Word :=
  separatePair (cellWord p.1, writeList writeTable p.2)

def allFits (arity bound : Nat) (p : Cell × List TableRecord) : Bool :=
  p.2.all (fun t => boundedFits arity bound (p.1, t))

theorem allFitsTime (arity bound : Nat) :
    polyTime tableInput decisionBit (allFits arity bound) := by
  have hc := OrderedScan.collectWithStoreTime cellWord (readFit arity bound)
    (Polynomial.C 1) (fun cell input report tail h => by
      simpa using readFit_bound arity bound cell input report tail h) (readFitTime arity bound)
  have hPrefix : polyTime tableInput (OrderedScan.encodeOptional cellWord)
      (fun p : Cell × List TableRecord => some (p.1, writeList writeTable p.2)) := by
    exact reencode tableInput (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      FrameEncoding.RetainedPair.truePrefixTime
  let hOutput := runOptional (pairSecond cellWord (id : Word → Word))
  have hProject : polyTime (OrderedScan.encodeOptional cellWord) id
      (fun p => (p.map Prod.snd).getD ([] : Word)) := by
    refine reencode (id : Option (Cell × Word) → Option (Cell × Word)) (eb := (id : Word → Word))
      ?_ (fun _ => rfl) hOutput
    intro p
    cases p <;> rfl
  have hf := polyTime_comp (polyTime_comp hPrefix hc)
    (polyTime_comp hProject (ReportReduce.foldTime Bool.and true))
  refine reencode (id : Cell × List TableRecord → Cell × List TableRecord)
    (fun _ => rfl) ?_ hf
  rintro ⟨cell, tables⟩
  have hc : OrderedScan.collectWithStore (readFit arity bound)
      (some (cell, writeList writeTable tables)) =
      some (cell, recordStream (tables.map fun t => decisionBit (boundedFits arity bound (cell, t)))) := by
    have hu : readUnary (writeList writeTable tables) =
        some (tables.length, tables.flatMap writeTable) := readUnary_exact.mpr rfl
    have hr := readFit_list arity bound cell tables []
    simp only [List.append_nil] at hr
    rw [OrderedScan.collectWithStore]
    simp [Option.bind_eq_bind, hu, hr]
  simp only [Function.comp_apply, id_eq, hc, Option.map_some, Option.getD_some, allFits]
  rw [show (tables.map fun t => decisionBit (boundedFits arity bound (cell, t))) =
    (tables.map fun t => boundedFits arity bound (cell, t)).map (fun b => [b]) by
      simp [TimeModelSpec.decisionBit, List.map_map, Function.comp_def]]
  rw [ReportReduce.and_recordStream]
  simp [Function.comp_def]

theorem allFits_exact (arity bound : Nat) (x a y b : Nat) (tables : List TableRecord)
    (hs : ∀ t ∈ tables, t.scope.length ≤ arity)
    (hr : ∀ t ∈ tables, (unary a ++ unary b ++ rowWord t.rows).length ≤ bound) :
    allFits arity bound (((x, a), (y, b)), tables) = tables.all (fun t => recordFits t x a y b) := by
  unfold allFits
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h t ht
    rw [← boundedFits_exact arity bound x a y b t (hs t ht) (hr t ht)]
    exact h t ht
  · intro h t ht
    rw [boundedFits_exact arity bound x a y b t (hs t ht) (hr t ht)]
    exact h t ht


def frameInput (p : Cell × FrameRecord) : Word := separatePair (cellWord p.1, writeRecord p.2)

private theorem frameTablesTime : polyTime writeRecord (writeList writeTable) FrameRecord.tables := by
  let domainWire (R : FrameRecord) := writeList (writeList unary) R.domains
  have h : polyTime id optionalPair DomainSection.readDomains :=
    ⟨DomainSection.routine.code, ⟨DomainSection.routine.finiteAlphabet⟩⟩
  have hd : polyTime writeRecord
      (fun R => true :: separatePair (domainWire R, writeList writeTable R.tables)) id := by
    refine reencode writeRecord (eb := optionalPair) (fun _ => rfl) ?_ h
    intro R
    rw [DomainSection.readDomains_record]
    rfl
  have ht : polyTime
      (fun R => true :: separatePair (domainWire R, writeList writeTable R.tables))
      (writeList writeTable) FrameRecord.tables := by
    let view (R : FrameRecord) : Option (Word × List TableRecord) := some (domainWire R, R.tables)
    exact reencode view (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      (runOptional (pairSecond (id : Word → Word) (writeList writeTable)))
  exact polyTime_comp hd ht

theorem allFitsFrameTime (arity bound : Nat) :
    polyTime frameInput decisionBit (fun p => allFits arity bound (p.1, p.2.tables)) := by
  have hf := fanout (pairFirst cellWord writeRecord)
    (polyTime_comp (pairSecond cellWord writeRecord) frameTablesTime)
  have ht : polyTime frameInput tableInput (fun p => (p.1, p.2.tables)) :=
    reencode (id : Cell × FrameRecord → Cell × FrameRecord)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) hf
  exact polyTime_comp ht (allFitsTime arity bound)

def readActivity (p : Nat × Word) : Bool := p.2[p.1]?.getD false

private theorem readActivityTime :
    polyTime (fun p : Nat × Word => separatePair (unary p.1, p.2))
      decisionBit readActivity := by
  let inputWire (p : Nat × Word) := separatePair (p.2, true :: unary p.1)
  have hprefix : polyTime unary (fun n => true :: unary n) (id : Nat → Nat) :=
    reencode unary (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      FrameEncoding.RetainedPair.truePrefixTime
  have hf := fanout (pairSecond unary (id : Word → Word))
    (polyTime_comp (pairFirst unary (id : Word → Word)) hprefix)
  have ht : polyTime (fun p : Nat × Word => separatePair (unary p.1, p.2)) inputWire id :=
    reencode (id : Nat × Word → Nat × Word) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl) hf
  have hm : polyTime id id MatrixLookup.runWord :=
    ⟨MatrixLookup.routine.code, ⟨MatrixLookup.routine.finiteAlphabet⟩⟩
  have hread : polyTime inputWire decisionBit readActivity := by
    refine reencode inputWire (eb := (id : Word → Word)) (fun _ => rfl) ?_ hm
    rintro ⟨i, bits⟩
    have h := MatrixLookup.materialize_probes bits [.lookup i] []
    simpa [MatrixLookup.runWord_pair, MatrixLookup.Probe.write, MatrixLookup.Probe.value,
      MatrixLookup.materialize, inputWire, TimeModelSpec.decisionBit, readActivity] using h.symm
  exact polyTime_comp ht hread

private def variableFromCell (second : Bool) (p : Cell) : Nat :=
  if second then p.2.1 else p.1.1

private theorem variableFromCellTime (second : Bool) :
    polyTime cellWord unary (variableFromCell second) := by
  have htag : polyTime tagWord unary (Prod.fst : Nat × Nat → Nat) :=
    reencode tagWord (eb := (id : Word → Word)) (f := takeToken) (fun _ => rfl)
      (fun p => (takeToken_unary p.1 (unary p.2)).symm) takeTokenTime
  cases second
  · exact polyTime_comp (pairFirst tagWord tagWord) htag
  · exact polyTime_comp (pairSecond tagWord tagWord) htag

def activityFlag (second : Bool) (p : Cell × FrameRecord) : Bool :=
  readActivity (variableFromCell second p.1, recordActiveWord p.2)

theorem activityFlagTime (second : Bool) :
    polyTime frameInput decisionBit (activityFlag second) := by
  let wire (p : Nat × Word) := separatePair (unary p.1, p.2)
  have hf := fanout
    (polyTime_comp (pairFirst cellWord writeRecord) (variableFromCellTime second))
    (polyTime_comp (pairSecond cellWord writeRecord) RawRecord.activityTime)
  have ht : polyTime frameInput wire
      (fun p => (variableFromCell second p.1, recordActiveWord p.2)) :=
    reencode (id : Cell × FrameRecord → Cell × FrameRecord) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl) hf
  exact polyTime_comp ht readActivityTime

theorem readActivity_record (R : FrameRecord) (i : Nat) (hi : i < R.domains.length) :
    readActivity (i, recordActiveWord R) = recordActive R i := by
  simp [readActivity, recordActiveWord, List.getElem?_range, hi]

private theorem tagComponentTime (isToken : Bool) :
    polyTime tagWord unary (fun p : Nat × Nat => if isToken then p.2 else p.1) := by
  cases isToken
  · exact reencode tagWord (eb := (id : Word → Word)) (f := takeToken) (fun _ => rfl)
      (fun p => (takeToken_unary p.1 (unary p.2)).symm) takeTokenTime
  · exact reencode tagWord (eb := (id : Word → Word)) (f := dropToken) (fun _ => rfl)
      (fun p => (dropToken_unary p.1 (unary p.2)).symm) dropTokenTime

private theorem identifiersEqual_unary (x y : Nat) :
    identifiersEqual (unary x ++ unary y) = (x == y) := by
  have h := rawScopeMatches_unary 0 x [y]
  have hy := scopeField_exact 0 [y]
  simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hy
  simp only [rawScopeMatches, scopeMatches, hy, List.getElem?_cons_zero] at h
  rw [h, BEq.comm]
  rfl

private def eqTags (isToken : Bool) (p : Cell) : Bool :=
  let f := fun q : Nat × Nat => if isToken then q.2 else q.1
  f p.1 == f p.2

private theorem eqTagsTime (isToken : Bool) :
    polyTime cellWord decisionBit (eqTags isToken) := by
  have hf := fanout
    (polyTime_comp (pairFirst tagWord tagWord) (tagComponentTime isToken))
    (polyTime_comp (pairSecond tagWord tagWord) (tagComponentTime isToken))
  refine reencode (id : Cell → Cell) (fun _ => rfl) ?_
    (polyTime_comp (polyTime_comp hf concatTime) identifiersEqualTime)
  intro p
  exact congrArg decisionBit (identifiersEqual_unary _ _).symm

private theorem boolJoinTime (op : Bool → Bool → Bool) :
    polyTime (fun p : Bool × Bool => separatePair (decisionBit p.1, decisionBit p.2))
      decisionBit (fun p => op p.1 p.2) := by
  let decode : Word → Bool
    | [true, a, false, b] => op a b
    | _ => false
  refine reencode (fun p : Bool × Bool => separatePair (decisionBit p.1, decisionBit p.2))
    (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.RankSummary.finiteBitPolyTime 4 decode false ?_)
  intro input h
  match input with
  | a :: _ :: c :: _ :: _ :: _ => cases a <;> cases c <;> rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at h

private theorem joinFlagsTime {α : Type} {ea : α → Word} {f g : α → Bool}
    (op : Bool → Bool → Bool) (hf : polyTime ea decisionBit f)
    (hg : polyTime ea decisionBit g) :
    polyTime ea decisionBit (fun x => op (f x) (g x)) := by
  have ht : polyTime ea (fun p : Bool × Bool => separatePair (decisionBit p.1, decisionBit p.2))
      (fun x => (f x, g x)) :=
    reencode (id : α → α) (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (fanout hf hg)
  exact polyTime_comp ht (boolJoinTime op)

/-- One bit of the initial relation, computed on the original table stream. -/
def initialCell (arity bound : Nat) (p : Cell × FrameRecord) : Bool :=
  activityFlag false p && activityFlag true p &&
    (!eqTags false p.1 || eqTags true p.1) &&
    allFits arity bound (p.1, p.2.tables)

theorem initialCellTime (arity bound : Nat) :
    polyTime frameInput decisionBit (initialCell arity bound) := by
  have hdiag := joinFlagsTime (fun x y => !x || y)
    (polyTime_comp (pairFirst cellWord writeRecord) (eqTagsTime false))
    (polyTime_comp (pairFirst cellWord writeRecord) (eqTagsTime true))
  have hactive := joinFlagsTime Bool.and (activityFlagTime false) (activityFlagTime true)
  exact joinFlagsTime Bool.and (joinFlagsTime Bool.and hactive hdiag) (allFitsFrameTime arity bound)

theorem initialCell_exact (arity bound : Nat) (x a y b : Nat) (R : FrameRecord)
    (hx : x < R.domains.length) (hy : y < R.domains.length)
    (hs : ∀ t ∈ R.tables, t.scope.length ≤ arity)
    (hr : ∀ t ∈ R.tables, (unary a ++ unary b ++ rowWord t.rows).length ≤ bound) :
    initialCell arity bound (((x, a), (y, b)), R) = recordInitialBit R ((x, a), (y, b)) := by
  simp [initialCell, activityFlag, variableFromCell, eqTags, readActivity_record, hx, hy,
    allFits_exact arity bound x a y b R.tables hs hr, recordInitialBit, bne]


open FiniteDecisionSpec FrameEncodingSpec
open private FrameEncoding.tableRecord from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- The bound includes the two queried carrier tokens and the original
counted rows, with no bound on the global variable identifiers. -/
def rowQueryBound (d k : Nat) : Nat := 2 * d + FrameLocalTablesSpec.rawBound d k

private theorem tag_bounds {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (p : Nat × Nat) (hp : p ∈ recordTags (recordOf number S)) :
    p.1 < (recordOf number S).domains.length ∧ (unary p.2).length ≤ Fintype.card A := by
  rw [recordTags_exact number S] at hp
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
  have hindex : S.vars.idxOf v.1 < S.vars.length := List.idxOf_lt_length_of_mem (vars_mem S v.1)
  have htoken := (number v.2.val).isLt
  constructor
  · simpa [recordOf, encodeValueTag] using hindex
  · simpa [encodeValueTag, unary] using Nat.succ_le_of_lt htoken

private theorem canonicalTable_bounds {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (k : Nat) (hS : arityBounded k S) (T : TableRecord) (hT : T ∈ (recordOf number S).tables) :
    T.scope.length ≤ k ∧ (rowWord T.rows).length ≤ FrameLocalTablesSpec.rawBound (Fintype.card A) k := by
  change T ∈ S.tables.map (PairPropagationWords.recordTable number) at hT
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hT
  have hpk := hS P hP
  constructor
  · simpa [PairPropagationWords.recordTable] using hpk
  · have hinspect := FrameEncoding.RecordNormalization.inspectTable_recordOf number S P k hpk
    have hgood : (FrameEncoding.RecordNormalization.inspectTable number w k
      (recordOf number S).domains (FrameEncoding.tableRecord number S P)).isSome := by
      rw [hinspect]
      rfl
    exact FrameEncoding.TablePrefix.inspectedRows_bound number w k
      (recordOf number S).domains (FrameEncoding.tableRecord number S P) hgood

theorem initialCell_recordOf {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (k : Nat) (hS : arityBounded k S) (p : Cell)
    (hx : p.1 ∈ recordTags (recordOf number S)) (hy : p.2 ∈ recordTags (recordOf number S)) :
    initialCell k (rowQueryBound (Fintype.card A) k) (p, recordOf number S) =
      recordInitialBit (recordOf number S) p := by
  rcases p with ⟨⟨x,a⟩,⟨y,b⟩⟩
  obtain ⟨hx, ha⟩ := tag_bounds number S (x,a) hx
  obtain ⟨hy, hb⟩ := tag_bounds number S (y,b) hy
  apply initialCell_exact _ _ _ _ _ _ _ hx hy
  · exact fun T hT => (canonicalTable_bounds number S k hS T hT).1
  · intro T hT
    have hrows := (canonicalTable_bounds number S k hS T hT).2
    simp only [rowQueryBound, List.length_append]
    change (unary a).length ≤ _ at ha
    change (unary b).length ≤ _ at hb
    omega

end InitialSupport

namespace PlanTiming

open TimeModelSpec (Word polyTime unary separatePair decisionBit)
open FrameEncoding.RetainedPair (reencode fanout concatTime selectPayload selectPayloadTime)
open FrameWordScans (polyTime_comp)
open PlanStream (Directive)
open private FrameEncoding.RetainedPair.truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

theorem idTime : polyTime (id : Word → Word) id id :=
  polyTime_comp FrameEncoding.RetainedPair.duplicateTime FrameEncoding.RetainedPair.secondTime

theorem constantTime {S : Type} (e : S → Word) (out : Word) :
    polyTime e id (fun _ => out) := by
  have h := FrameEncoding.ControlSummary.boundedLookup 0 (fun _ => out) out
    (fun _ _ => rfl) (fun _ => by cases out <;> simp)
  exact reencode e (fun _ => rfl) (fun _ => rfl) h

theorem appendTime {S : Type} {e : S → Word} {f g : S → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun s => f s ++ g s) :=
  polyTime_comp (fanout hf hg) concatTime

theorem prefixTrueTime {S : Type} {e : S → Word} {f : S → Word}
    (hf : polyTime e id f) : polyTime e id (fun s => true :: f s) :=
  polyTime_comp hf FrameEncoding.RetainedPair.truePrefixTime

theorem keepIfTime {S : Type} {e : S → Word} {f : S → Word} {b : S → Bool}
    (hf : polyTime e id f) (hb : polyTime e decisionBit b) :
    polyTime e id (fun s => if b s then f s else []) := by
  have h₁ := fanout (prefixTrueTime hf) hb
  have h₂ := polyTime_comp (polyTime_comp h₁ selectPayloadTime)
    FrameEncoding.QueryDispatch.stripTime
  refine reencode (id : S → S) (fun _ => rfl) ?_ h₂
  intro s
  cases hb : b s <;> simp [Function.comp_def, hb, TimeModelSpec.decisionBit, selectPayload,
    FrameEncoding.QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument]

theorem accessTime :
    polyTime (fun p : Word × Nat => separatePair (p.1, unary p.2))
      decisionBit (fun p => p.1[p.2]?.getD false) := by
  have hp := FrameEncoding.RetainedPair.mapRight false FrameEncoding.RetainedPair.truePrefixTime
  have h₁ : polyTime (fun p : Word × Nat => separatePair (p.1, unary p.2)) id
      (fun p => separatePair (p.1, true :: unary p.2)) := by
    refine reencode (fun p : Word × Nat => (p.1, unary p.2)) (fun _ => rfl) ?_ hp
    intro p
    rfl
  have hn : polyTime id id MatrixLookup.runWord :=
    ⟨MatrixLookup.routine.code, ⟨MatrixLookup.routine.finiteAlphabet⟩⟩
  have h₂ := polyTime_comp h₁ hn
  refine reencode (id : Word × Nat → Word × Nat) (fun _ => rfl) ?_ h₂
  rintro ⟨bits, i⟩
  rw [Function.comp_apply, MatrixLookup.runWord_pair]
  have he := MatrixLookup.materialize_probes bits [.lookup i] []
  simpa [MatrixLookup.Probe.write, MatrixLookup.Probe.value,
    MatrixLookup.materialize, TimeModelSpec.decisionBit] using he.symm

theorem directiveTime {S : Type} {e : S → Word} {p n q : S → Nat}
    (hp : polyTime e unary p) (hn : polyTime e unary n) (hq : polyTime e unary q) :
    polyTime e id (fun s => (Directive.cell (p s) (n s) (q s)).encode) := by
  have h₁ : polyTime e id (fun s => unary (p s)) :=
    reencode (id : S → S) (fun _ => rfl) (fun _ => rfl) hp
  have h₂ : polyTime e id (fun s => unary (n s)) :=
    reencode (id : S → S) (fun _ => rfl) (fun _ => rfl) hn
  have h₃ : polyTime e id (fun s => unary (q s)) :=
    reencode (id : S → S) (fun _ => rfl) (fun _ => rfl) hq
  exact prefixTrueTime (appendTime (appendTime h₁ h₂) h₃)

end PlanTiming


namespace InitialMatrix

open TimeModelSpec (Word unary separatePair polyTime decisionBit)
open FrameEncodingSpec (FrameRecord writeRecord writeList recordOf)
open PlanLayout (Domain domains encodeGroup encodeValue)
open InitialSupport (tagWord cellWord frameInput takeToken takeTokenTime takeToken_unary
  dropToken dropTokenTime dropToken_unary initialCell initialCellTime rowQueryBound initialCell_recordOf)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (fanout reencode concatTime)
open FrameEncoding.ScopeMask (pairFirst pairSecond)

private theorem pairTime {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : α → γ} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (fun p => separatePair (eb p.1, ec p.2)) (fun a => (f a, g a)) :=
  reencode (id : α → α) (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (fanout hf hg)

private theorem groupIdentifierTime : polyTime encodeGroup unary (Prod.fst : Domain → Nat) :=
  reencode encodeGroup (eb := (id : Word → Word)) (f := takeToken) (fun _ => rfl)
    (fun g => by
      simp only [encodeGroup, List.append_assoc, takeToken_unary, id_eq]) takeTokenTime

private theorem groupValuesTime : polyTime encodeGroup (writeList encodeValue)
    (Prod.snd : Domain → List (Nat × Nat)) :=
  reencode encodeGroup (eb := (id : Word → Word)) (f := dropToken) (fun _ => rfl)
    (fun g => by
      simp only [encodeGroup, writeList, List.append_assoc, dropToken_unary, id_eq]) dropTokenTime

private theorem valueTokenTime : polyTime encodeValue unary (Prod.fst : Nat × Nat → Nat) :=
  reencode encodeValue (eb := (id : Word → Word)) (f := dropToken) (fun _ => rfl)
    (fun q => (dropToken_unary q.2 (unary q.1)).symm) dropTokenTime

def tags (groups : List Domain) : List (Nat × Nat) :=
  groups.flatMap fun (i, vs) => vs.map fun p => (i, p.1)

theorem tags_record (R : FrameRecord) : tags (domains R) = recordTags R := by
  have ht := congrArg (List.map Prod.fst) (PlanLayout.projectTags_record R)
  simpa [PlanLayout.projectTags, tags, List.map_flatMap, List.map_map, Function.comp_def] using ht

private theorem scanTagsTime {S : Type}
    (rg : Cartesian.Reader Domain) (rv : Cartesian.Reader (Nat × Nat))
    (hg : rg.encode = encodeGroup) (hv : rv.encode = encodeValue)
    (es : S → Word) (f : S × (Nat × Nat) → Word)
    (hf : polyTime (fun p => separatePair (es p.1, tagWord p.2)) id f) :
    polyTime (OrderedScan.itemInput es encodeGroup) id
      (fun p => (tags p.2).flatMap fun a => f (p.1, a)) := by
  let eVar (p : S × Nat) := separatePair (es p.1, unary p.2)
  let eGroup (p : S × Domain) := separatePair (es p.1, encodeGroup p.2)
  let eStep (p : (S × Nat) × (Nat × Nat)) := separatePair (eVar p.1, encodeValue p.2)
  let step (p : (S × Nat) × (Nat × Nat)) := f (p.1.1, (p.1.2, p.2.1))
  have hLeft := pairFirst eVar encodeValue
  have hRight := pairSecond eVar encodeValue
  have hs := polyTime_comp hLeft (pairFirst es unary)
  have hi := polyTime_comp hLeft (pairSecond es unary)
  have ha := polyTime_comp hRight valueTokenTime
  have htag := polyTime_comp (fanout hi ha) concatTime
  have hstep : polyTime eStep id step := by
    have harg : polyTime eStep (fun p : S × (Nat × Nat) => separatePair (es p.1, tagWord p.2))
        (fun p => (p.1.1, (p.1.2, p.2.1))) :=
      reencode (id : (S × Nat) × (Nat × Nat) → (S × Nat) × (Nat × Nat))
        (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (fanout hs htag)
    exact polyTime_comp harg hf
  have hVs : polyTime (OrderedScan.itemInput eVar encodeValue) id
      (fun p => p.2.flatMap (fun v => step (p.1, v))) := by
    rw [← hv]
    apply rv.flatMapTime
    simpa only [hv] using hstep
  have hV := polyTime_comp (pairSecond es encodeGroup) groupIdentifierTime
  have hVals := polyTime_comp (pairSecond es encodeGroup) groupValuesTime
  have hStore : polyTime eGroup eVar (fun p => (p.1, p.2.1)) :=
    pairTime (pairFirst es encodeGroup) hV
  have hArg : polyTime eGroup (OrderedScan.itemInput eVar encodeValue)
      (fun p => ((p.1, p.2.1), p.2.2)) :=
    pairTime hStore hVals
  have hG := polyTime_comp hArg hVs
  let each (p : S × Domain) := p.2.2.flatMap (fun value => f (p.1, (p.2.1, value.1)))
  have hEach : polyTime eGroup id each := hG
  have h := rg.flatMapTime es each (by simpa only [hg] using hEach)
  simpa [hg, tags, List.flatMap_assoc, List.flatMap_map, each] using h

private theorem groupsTime :
    polyTime writeRecord (writeList encodeGroup) domains := by
  have h := polyTime_comp OrderedTags.time dropTokenTime
  refine reencode (id : FrameRecord → FrameRecord) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  intro R
  change writeList encodeGroup (domains R) = dropToken (OrderedTags.annotated R)
  rw [PlanLayout.annotated_eq, List.append_assoc, dropToken_unary]
  rfl

private theorem cellTime (arity bound : Nat) :
    polyTime (fun p : (FrameRecord × (Nat × Nat)) × (Nat × Nat) =>
      separatePair (separatePair (writeRecord p.1.1, tagWord p.1.2), tagWord p.2))
      id (fun p => decisionBit (initialCell arity bound ((p.1.2, p.2), p.1.1))) := by
  let eState (p : FrameRecord × (Nat × Nat)) := separatePair (writeRecord p.1, tagWord p.2)
  have hfirst := pairFirst eState tagWord
  have hsecond := pairSecond eState tagWord
  have hleft := polyTime_comp hfirst (pairSecond writeRecord tagWord)
  have hrecord := polyTime_comp hfirst (pairFirst writeRecord tagWord)
  have hc : polyTime (fun p : (FrameRecord × (Nat × Nat)) × (Nat × Nat) =>
      separatePair (eState p.1, tagWord p.2)) cellWord (fun p => (p.1.2, p.2)) :=
    pairTime hleft hsecond
  have hin : polyTime (fun p : (FrameRecord × (Nat × Nat)) × (Nat × Nat) =>
      separatePair (eState p.1, tagWord p.2)) frameInput (fun p => ((p.1.2, p.2), p.1.1)) :=
    pairTime hc hrecord
  exact reencode (id : (FrameRecord × (Nat × Nat)) × (Nat × Nat) →
      (FrameRecord × (Nat × Nat)) × (Nat × Nat))
    (fun _ => rfl) (fun _ => rfl) (polyTime_comp hin (initialCellTime arity bound))

/-- Compute the complete ordered square on the original actual value tags. -/
def bits (arity bound : Nat) (R : FrameRecord) : Word :=
  let tags := tags (domains R)
  tags.flatMap fun x => tags.map fun y => initialCell arity bound ((x, y), R)

theorem bitsTime (rg : Cartesian.Reader Domain) (rv : Cartesian.Reader (Nat × Nat))
    (hg : rg.encode = encodeGroup) (hv : rv.encode = encodeValue) (arity bound : Nat) :
    polyTime writeRecord id (bits arity bound) := by
  let eState (p : FrameRecord × (Nat × Nat)) := separatePair (writeRecord p.1, tagWord p.2)
  let eKeep (p : FrameRecord × List Domain) := separatePair (writeRecord p.1, writeList encodeGroup p.2)
  let f (p : (FrameRecord × (Nat × Nat)) × (Nat × Nat)) :=
    decisionBit (initialCell arity bound ((p.1.2, p.2), p.1.1))
  let row (p : (FrameRecord × List Domain) × (Nat × Nat)) :=
    (tags p.1.2).flatMap fun y => f ((p.1.1,p.2),y)
  have hInside := scanTagsTime rg rv hg hv eState f (cellTime arity bound)
  have hState := pairTime
    (polyTime_comp (pairFirst eKeep tagWord) (pairFirst writeRecord (writeList encodeGroup)))
    (pairSecond eKeep tagWord)
  have hgroups := polyTime_comp (pairFirst eKeep tagWord) (pairSecond writeRecord (writeList encodeGroup))
  have hReorder : polyTime (fun p : (FrameRecord × List Domain) × (Nat × Nat) =>
      separatePair (eKeep p.1, tagWord p.2)) (OrderedScan.itemInput eState encodeGroup)
      (fun p => ((p.1.1,p.2),p.1.2)) :=
    pairTime hState hgroups
  have hRow : polyTime (fun p : (FrameRecord × List Domain) × (Nat × Nat) =>
      separatePair (eKeep p.1, tagWord p.2)) id row :=
    by
      have h := polyTime_comp hReorder hInside
      exact h
  have hOutside := scanTagsTime rg rv hg hv eKeep row hRow
  have hid : polyTime writeRecord writeRecord (id : FrameRecord → FrameRecord) :=
    reencode writeRecord (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp FrameEncoding.RetainedPair.duplicateTime FrameEncoding.RetainedPair.secondTime)
  have hInput : polyTime writeRecord (OrderedScan.itemInput eKeep encodeGroup)
      (fun R => ((R, domains R), domains R)) :=
    pairTime (pairTime hid groupsTime) groupsTime
  have h := polyTime_comp hInput hOutside
  refine reencode (id : FrameRecord → FrameRecord) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  intro R
  simp [bits, row, f, TimeModelSpec.decisionBit, ← List.map_eq_flatMap]

open FiniteDecisionSpec

theorem bits_recordOf {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (k : Nat) (hS : arityBounded k S) :
    bits k (rowQueryBound (Fintype.card A) k) (recordOf number S) =
      recordInitial (recordOf number S) := by
  simp only [bits, tags_record, recordInitial, List.product, List.map_flatMap, List.map_map,
    Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  apply List.map_congr_left
  intro y hy
  exact initialCell_recordOf number S k hS (x,y) hx hy


/-- On the checked record type, the machine returns the exact matrix used by
the ordered recipe. The raw parser supplies the malformed-input fallback. -/
theorem timeOnChecked {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (rg : Cartesian.Reader Domain) (rv : Cartesian.Reader (Nat × Nat))
    (hg : rg.encode = encodeGroup) (hv : rv.encode = encodeValue) :
    polyTime (CanonicalRecord.encode number w k) id
      (fun R => recordInitial R.val) := by
  refine reencode (fun R : CanonicalRecord.Checked number w k => R.val)
    (eb := (id : Word → Word)) (fun _ => rfl) ?_
    (bitsTime rg rv hg hv k (rowQueryBound (Fintype.card A) k))
  intro R
  change recordInitial R.val = bits k (rowQueryBound (Fintype.card A) k) R.val
  obtain ⟨S, hR, hS⟩ := CanonicalRecord.represents number w k R
  rw [← hR, bits_recordOf number S k hS]

end InitialMatrix

section CanonicalAssembly

open FiniteDecisionSpec PairPropagationWordsSpec
open FrameEncodingSpec (FrameRecord writeRecord readRecord)
open TimeModelSpec (Word unary separatePair decisionBit polyTime)
open FrameEncoding.RetainedPair (reencode fanout concatTime)
open FrameWordScans (polyTime_comp)
open OracleDriver (WordRoutine)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel


namespace RawInvalid

/-- Test the original domain and table counts of a serialized record. -/
theorem invalidTime : polyTime writeRecord decisionBit recordInvalid := by
  have h : polyTime id id flagWord := ⟨routine.code, ⟨routine.finiteAlphabet⟩⟩
  apply reencode writeRecord (fun _ => rfl) ?_ h
  intro R
  simp [flagWord, invalidFromWord, TimeModelSpec.decisionBit, FrameEncoding.recordRoundTrip.1]

end RawInvalid

namespace RawRecord

private theorem pairTime {X : Type} {encode : X → Word} {f g : X → Word}
    (hf : polyTime encode id f) (hg : polyTime encode id g) :
    polyTime encode id (fun x => separatePair (f x, g x)) :=
  reencode (id : X → X) (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (fanout hf hg)

/-- Pack the checked fields, initial matrix, and counted successful-cell
budget in the format accepted by the sweep driver. -/
theorem packFieldsTime {X : Type} {encode : X → Word} {invalid : X → Bool}
    {active initial context : X → Word}
    (hi : polyTime encode decisionBit invalid)
    (ha : polyTime encode id active)
    (hm : polyTime encode id initial)
    (hc : polyTime encode id context) :
    polyTime encode preparedWord
      (fun x => ⟨invalid x, active x, initial x, (initial x).count true + 1, context x⟩) := by
  let fuel (matrix : Word) := unary (matrix.count true + 1)
  have hprefix : polyTime id id FuelPrefix.withFuel :=
    ⟨FuelPrefix.routine.code, ⟨FuelPrefix.routine.finiteAlphabet⟩⟩
  have hfuel : polyTime id id fuel := by
    have h := polyTime_comp hprefix FrameEncoding.DomainHeader.unaryPrefixTime
    apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro matrix
    have hr : TimeModelSpec.readUnary (FuelPrefix.withFuel matrix) =
      some (matrix.count true + 1, matrix) := readUnary_exact.mpr rfl
    simp [fuel, Function.comp_def, FrameEncoding.DomainHeader.unaryPrefix, hr]
  let allFields := pairTime ha (pairTime hm (pairTime (polyTime_comp hm hfuel) hc))
  exact reencode (id : X → X) (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp (fanout hi allFields) concatTime)

/-- The preparation can use machines that compute the initial matrix and
plans on a subtype of records, preserving its existing raw serialization. -/
theorem packFromTime {X : Type} (project : X → FrameRecord)
    (initial : polyTime (writeRecord ∘ project) id (recordInitial ∘ project))
    (context : polyTime (writeRecord ∘ project) id (recordContext ∘ project)) :
    polyTime (writeRecord ∘ project) preparedWord (prepareRecord recordContext ∘ project) := by
  have hi : polyTime (writeRecord ∘ project) decisionBit (recordInvalid ∘ project) :=
    reencode project (fun _ => rfl) (fun _ => rfl) RawInvalid.invalidTime
  have ha : polyTime (writeRecord ∘ project) id (recordActiveWord ∘ project) :=
    reencode project (fun _ => rfl) (fun _ => rfl) activityTime
  exact packFieldsTime hi ha initial context

end RawRecord

namespace CanonicalRecord

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

/-- Install raw preparation by sending canonical frames to the two checked
builders and malformed words to the fixed rejecting preparation. -/
theorem assembleTime
    (initial : polyTime (encode number w k) id (recordInitial ∘ Subtype.val))
    (context : polyTime (encode number w k) id (recordContext ∘ Subtype.val)) :
    polyTime id preparedWord (prepare number w k) :=
  prepareTime number w k (RawRecord.packFromTime Subtype.val initial context)

end CanonicalRecord

/-- Link the two canonical builders to the verified sweep and classifier.
The guarded raw parser and the source-frame equivalence discharge the
runtime and correctness obligations for the complete pair test. -/
theorem pairPropagationTime_of_canonical_builders
    (initial : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
      (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      polyTime (CanonicalRecord.encode number w k) id (recordInitial ∘ Subtype.val))
    (context : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} (w : (Fin m → A) → A)
      (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      polyTime (CanonicalRecord.encode number w k) id (recordContext ∘ Subtype.val)) :
    PairPropagationTime.{u} := by
  apply pairPropagationTime_of_guarded_preparation FrameEncoding.recordRoundTrip
  intro A _ _ m w number k
  exact ⟨CanonicalRecord.prepare number w k,
    WordRoutine.of_polyTime (CanonicalRecord.assembleTime number w k
      (initial w number k) (context w number k)),
    CanonicalRecord.prepare_frame number w k, CanonicalRecord.prepare_cases number w k⟩

end CanonicalAssembly



namespace PlanTiming

set_option backward.isDefEq.respectTransparency false

open TimeModelSpec (Word polyTime unary readUnary separatePair decisionBit)
open FrameEncodingSpec (writeList)
open FrameEncoding.RetainedPair (reencode fanout concatTime)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp)
open PlanLayout (Domain encodeGroup encodeValue)
open PlanStream (Directive)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

def unaryReader : Cartesian.Reader Nat where
  encode := unary
  parse := readUnary
  time := by
    have h : polyTime id UnaryField.output readUnary :=
      ⟨UnaryField.routine.code, ⟨UnaryField.routine.finiteAlphabet⟩⟩
    refine reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro input
    change OrderedScan.encodeOptional unary (readUnary input) = UnaryField.output (readUnary input)
    cases readUnary input <;> rfl
  exact n tail := readUnary_exact.mpr rfl
  size input a tail h := by
    rw [readUnary_exact.mp h, List.length_append]
    exact ⟨Nat.le_add_left _ _, Nat.le_add_right _ _⟩

theorem takeUnaryTime {A : Type} (f : A → Nat) (tail : A → Word) :
    polyTime (fun a => unary (f a) ++ tail a) unary f :=
  reencode (fun a => unary (f a) ++ tail a) (fun _ => rfl)
    (fun _ => (InitialSupport.takeToken_unary _ _).symm) InitialSupport.takeTokenTime

theorem dropUnaryTime {A : Type} (f : A → Nat) (tail : A → Word) :
    polyTime (fun a => unary (f a) ++ tail a) id tail :=
  reencode (fun a => unary (f a) ++ tail a) (fun _ => rfl)
    (fun _ => (InitialSupport.dropToken_unary _ _).symm) InitialSupport.dropTokenTime

def groupMask (p : Word × Domain) : Bool := p.1[p.2.1]?.getD false

theorem groupMaskTime :
    polyTime (fun p : Word × Domain => separatePair (p.1, encodeGroup p.2)) decisionBit groupMask := by
  have h₁ := pairFirst (id : Word → Word) encodeGroup
  have hg : polyTime encodeGroup unary (Prod.fst : Domain → Nat) := by
    unfold encodeGroup
    simpa only [writeList, List.append_assoc] using
      takeUnaryTime (Prod.fst : Domain → Nat) (fun g => writeList encodeValue g.2)
  have h₂ := polyTime_comp (pairSecond (id : Word → Word) encodeGroup) hg
  have hpair : polyTime (fun p : Word × Domain => separatePair (p.1, encodeGroup p.2))
      (fun p : Word × Nat => separatePair (p.1, unary p.2)) (fun p => (p.1, p.2.1)) := by
    refine reencode (id : Word × Domain → Word × Domain) (fun _ => rfl) ?_ (fanout h₁ h₂)
    intro p
    rfl
  have h := polyTime_comp hpair accessTime
  refine reencode (id : Word × Domain → Word × Domain) (fun _ => rfl) ?_ h
  intro p
  rfl

/-- Keep the entire group or omit it according to that variable's original
activity bit. Empty domains still have a nonempty encoding. -/
theorem activeGroupsTime (rg : Cartesian.Reader Domain) (he : rg.encode = encodeGroup) :
    polyTime (fun p : Word × List Domain => separatePair (p.1, writeList encodeGroup p.2))
      (writeList encodeGroup) (fun p => p.2.filter (fun g => groupMask (p.1, g))) := by
  let enc (p : Word × Domain) := separatePair (p.1, encodeGroup p.2)
  let f (p : Word × Domain) := if groupMask p then encodeGroup p.2 else []
  have hOne : polyTime enc id f := by
    have hp : polyTime enc (id : Word → Word) (fun p => encodeGroup p.2) :=
      reencode (id : Word × Domain → Word × Domain) (fun _ => rfl) (fun _ => rfl)
        (pairSecond (id : Word → Word) encodeGroup)
    exact keepIfTime hp groupMaskTime
  obtain ⟨P, hP⟩ := Cartesian.pairedOutputBound (id : Word → Word) encodeGroup f hOne
  have hstream : polyTime (OrderedScan.itemInput (id : Word → Word) encodeGroup)
      FrameWordScans.recordStream (fun p => p.2.map (fun g => f (p.1, g))) := by
    have hr : polyTime id (OrderedScan.encodeOptional encodeGroup) rg.parse := he ▸ rg.time
    have hx : ∀ a tail, rg.parse (encodeGroup a ++ tail) = some (a, tail) := he ▸ rg.exact
    have hs : ∀ input a tail, rg.parse input = some (a, tail) →
        tail.length ≤ input.length ∧ (encodeGroup a).length ≤ input.length := he ▸ rg.size
    exact OrderedScan.mapReadStreamTime id encodeGroup encodeGroup rg.parse f P hr hx hs hP hOne
  have hcompact := polyTime_comp FrameEncoding.CountedRecords.dropEmptyTime
    FrameEncoding.QueryDispatch.stripTime
  have hflatten := polyTime_comp FrameEncoding.CountedRecords.flattenTime
    FrameEncoding.QueryDispatch.stripTime
  have hpost := polyTime_comp hcompact hflatten
  have h := polyTime_comp hstream
    (reencode FrameWordScans.recordStream (fun _ => rfl) (fun _ => rfl) hpost)
  refine reencode (id : Word × List Domain → Word × List Domain) (fun _ => rfl) ?_ h
  rintro ⟨mask, gs⟩
  let kept := gs.filter (fun g => groupMask (mask, g))
  have hkeep : (gs.map (fun g => f (mask, g))).filter (fun w => !w.isEmpty) =
      kept.map encodeGroup := by
    dsimp only [kept]
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have gn : (encodeGroup g).isEmpty = false := by simp [encodeGroup, unary]
      cases hg : groupMask (mask, g) <;> simp [f, hg, ih, gn]
  change writeList encodeGroup kept =
    FrameEncoding.QueryDispatch.strip (FrameEncoding.CountedRecords.flatten
      (FrameEncoding.QueryDispatch.strip
        (FrameEncoding.CountedRecords.dropEmpty (FrameWordScans.recordStream
          (gs.map fun g => f (mask, g))))))
  rw [FrameEncoding.CountedRecords.dropEmpty_recordStream, hkeep]
  simp [FrameEncoding.QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument,
    FrameEncoding.CountedRecords.flatten_writeCounted, writeList, List.flatMap_def]



theorem groupIndex_lt (R : FrameEncodingSpec.FrameRecord) {g : Domain}
    (hg : g ∈ PlanLayout.domains R) : g.1 < R.domains.length := by
  have h := congrArg (List.map (Prod.fst : Nat × List Nat → Nat))
    (PlanLayout.asUnranked 0 0 R.domains)
  have hids : (PlanLayout.domains R).map Prod.fst = List.range R.domains.length := by
    simpa [PlanLayout.domains, PlanLayout.unrankedFrom_eq, List.map_map, Function.comp_def] using h
  exact List.mem_range.mp (hids ▸ List.mem_map_of_mem hg)

theorem groupMask_record (R : FrameEncodingSpec.FrameRecord) {g : Domain}
    (hg : g ∈ PlanLayout.domains R) :
    groupMask (recordActiveWord R, g) = recordActive R g.1 :=
  PlanLayout.recordActivity_bit R g.1 (groupIndex_lt R hg)

end PlanTiming

namespace PlanInputs

open TimeModelSpec (Word polyTime unary separatePair)
open FrameEncodingSpec (FrameRecord writeList writeRecord)
open FrameEncoding.RetainedPair (reencode fanout)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp)
open PlanLayout (Domain encodeGroup)

abbrev Fields := Nat × Word × List Domain × List Domain

def groupWord : List Domain → Word := writeList encodeGroup

def encode (p : Fields) : Word :=
  separatePair (unary p.1, separatePair (p.2.1, separatePair
    (groupWord p.2.2.1, groupWord p.2.2.2)))

def ofRecord (R : FrameRecord) : Fields :=
  ((recordTags R).length, recordActiveWord R, PlanLayout.domains R, PlanLayout.activeGroups R)

private theorem annotateTime : polyTime writeRecord OrderedTags.annotated (id : FrameRecord → FrameRecord) := by
  refine reencode (id : FrameRecord → FrameRecord) (fun _ => rfl) ?_ OrderedTags.time
  intro R
  rfl

private theorem tagsCount :
    polyTime writeRecord unary (fun R => (recordTags R).length) := by
  have h := PlanTiming.takeUnaryTime (fun R : FrameRecord => (recordTags R).length)
    (fun R => groupWord (PlanLayout.domains R))
  have h' : polyTime OrderedTags.annotated unary (fun R => (recordTags R).length) := by
    apply reencode (id : FrameRecord → FrameRecord) ?_ (fun _ => rfl) h
    intro R
    simp [PlanLayout.annotated_eq, groupWord, writeList, PlanLayout.encodeGroups, List.append_assoc]
  simpa only [Function.comp_id] using polyTime_comp annotateTime h'

private theorem tagsGroups :
    polyTime writeRecord groupWord PlanLayout.domains := by
  have h := PlanTiming.dropUnaryTime (fun R : FrameRecord => (recordTags R).length)
    (fun R => groupWord (PlanLayout.domains R))
  have h' : polyTime OrderedTags.annotated groupWord PlanLayout.domains := by
    refine reencode (id : FrameRecord → FrameRecord) ?_ ?_ h
    · intro R
      simp [PlanLayout.annotated_eq, groupWord, writeList, PlanLayout.encodeGroups, List.append_assoc]
    · intro R
      rfl
  simpa only [Function.comp_id] using polyTime_comp annotateTime h'

private theorem tagsActive :
    polyTime writeRecord groupWord PlanLayout.activeGroups := by
  have hfields : polyTime writeRecord
      (fun p : Word × List Domain => separatePair (p.1, groupWord p.2))
      (fun R => (recordActiveWord R, PlanLayout.domains R)) := by
    refine reencode (id : FrameRecord → FrameRecord) (fun _ => rfl) ?_
      (fanout RawRecord.activityTime tagsGroups)
    intro R
    rfl
  have h := polyTime_comp hfields (PlanTiming.activeGroupsTime PlanReader.group rfl)
  refine reencode (id : FrameRecord → FrameRecord) (fun _ => rfl) ?_ h
  intro R
  change groupWord (PlanLayout.activeGroups R) =
    groupWord ((PlanLayout.domains R).filter fun g => PlanTiming.groupMask (recordActiveWord R, g))
  unfold PlanLayout.activeGroups
  congr 1
  apply List.filter_congr
  intro g hg
  exact (PlanTiming.groupMask_record R hg).symm

/-- Extract the ordered tagged domain groups and the original activity mask
from the unmodified frame record. -/
theorem time : polyTime writeRecord encode ofRecord := by
  have hg : polyTime writeRecord id (fun R => separatePair
      (groupWord (PlanLayout.domains R), groupWord (PlanLayout.activeGroups R))) := by
    refine reencode (id : FrameRecord → FrameRecord) (fun _ => rfl) ?_
      (fanout tagsGroups tagsActive)
    intro R
    rfl
  have hm : polyTime writeRecord id (fun R => separatePair
      (recordActiveWord R, separatePair
        (groupWord (PlanLayout.domains R), groupWord (PlanLayout.activeGroups R)))) := by
    refine reencode (id : FrameRecord → FrameRecord) (fun _ => rfl) ?_ (fanout RawRecord.activityTime hg)
    intro R
    rfl
  refine reencode (id : FrameRecord → FrameRecord) (fun _ => rfl) ?_ (fanout tagsCount hm)
  intro R
  rfl

theorem sweepFieldsTime :
    polyTime encode (fun p : Nat × List Domain => separatePair (unary p.1, groupWord p.2))
      (fun p => (p.1, p.2.2.2)) := by
  let eg (p : List Domain × List Domain) := separatePair (groupWord p.1, groupWord p.2)
  let em (p : Word × List Domain × List Domain) := separatePair (p.1, eg p.2)
  have hn := pairFirst unary em
  have hrest := pairSecond unary em
  have hgs := polyTime_comp (polyTime_comp hrest (pairSecond (id : Word → Word) eg))
    (pairSecond groupWord groupWord)
  refine reencode (id : Fields → Fields) (fun _ => rfl) ?_ (fanout hn hgs)
  intro p
  rfl

end PlanInputs

namespace PlanTiming

open TimeModelSpec (Word polyTime unary separatePair)
open FrameEncodingSpec (writeList)
open FrameEncoding.RetainedPair (reencode fanout)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp)
open PlanLayout (Domain encodeGroup encodeValue)
open PlanStream (Directive)

namespace Sweep

abbrev Coordinates := Nat × Nat × Nat
abbrev DomainValues := List (Nat × Nat)

def coordinates (p : Coordinates) : Word :=
  separatePair (unary p.1, separatePair (unary p.2.1, unary p.2.2))

def values (xs : DomainValues) : Word := writeList encodeValue xs
def groups (gs : List Domain) : Word := writeList encodeGroup gs
def state (p : Nat × List Domain) : Word := separatePair (unary p.1, groups p.2)

private theorem leftTime : polyTime coordinates unary (Prod.fst : Coordinates → Nat) :=
  pairFirst unary (fun q : Nat × Nat => separatePair (unary q.1, unary q.2))

private theorem middleTime : polyTime coordinates unary (fun p => p.2.1) :=
  polyTime_comp (pairSecond unary (fun q : Nat × Nat => separatePair (unary q.1, unary q.2)))
    (pairFirst unary unary)

private theorem rightTime : polyTime coordinates unary (fun p => p.2.2) :=
  polyTime_comp (pairSecond unary (fun q : Nat × Nat => separatePair (unary q.1, unary q.2)))
    (pairSecond unary unary)

private theorem oldCellTime :
    polyTime coordinates id (fun p => PlanStream.encode (PlanLayout.oldCell p.1 p.2.1 p.2.2)) := by
  have h := appendTime (constantTime coordinates [false, true])
    (appendTime (directiveTime leftTime middleTime rightTime)
      (constantTime coordinates [false, true, false, false, false, true]))
  exact h

private theorem witnessTime :
    polyTime (fun p : Coordinates × (Nat × Nat) => separatePair (coordinates p.1, encodeValue p.2))
      id (fun p => PlanStream.encode (PlanLayout.witness p.1.1 p.1.2.1 p.1.2.2 p.2.2)) := by
  let e (p : Coordinates × (Nat × Nat)) := separatePair (coordinates p.1, encodeValue p.2)
  have hcoords := pairFirst coordinates encodeValue
  have ha := polyTime_comp hcoords leftTime
  have hb := polyTime_comp hcoords middleTime
  have hc := polyTime_comp hcoords rightTime
  have hv : polyTime encodeValue unary (Prod.snd : Nat × Nat → Nat) :=
    takeUnaryTime Prod.snd (unary ∘ Prod.fst)
  have hz := polyTime_comp (pairSecond coordinates encodeValue) hv
  have h := appendTime (constantTime e [false, true])
    (appendTime (directiveTime ha hb hz) (directiveTime hz hb hc))
  refine reencode (id : Coordinates × (Nat × Nat) → Coordinates × (Nat × Nat))
    (fun _ => rfl) ?_ h
  intro p
  simp only [PlanStream.encode, PlanLayout.witness, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rfl

private theorem groupTime (rv : Cartesian.Reader (Nat × Nat)) (hv : rv.encode = encodeValue) :
    polyTime (fun p : Coordinates × Domain => separatePair (coordinates p.1, encodeGroup p.2))
      id (fun p => PlanStream.encode
        ((p.2.2.flatMap fun a => PlanLayout.witness p.1.1 p.1.2.1 p.1.2.2 a.2) ++ PlanLayout.closeGroup)) := by
  let enc (p : Coordinates × Domain) := separatePair (coordinates p.1, encodeGroup p.2)
  have project : polyTime enc (fun p : Coordinates × DomainValues =>
      separatePair (coordinates p.1, values p.2)) (fun p => (p.1, p.2.2)) := by
    have hv' : polyTime encodeGroup values (Prod.snd : Domain → DomainValues) := by
      have hd := dropUnaryTime (Prod.fst : Domain → Nat) (fun g => values g.2)
      exact reencode (id : Domain → Domain) (eb := (id : Word → Word))
        (fun g => by simp [encodeGroup, values, writeList, List.append_assoc]) (fun _ => rfl) hd
    have h := fanout (pairFirst coordinates encodeGroup)
      (polyTime_comp (pairSecond coordinates encodeGroup) hv')
    refine reencode (id : Coordinates × Domain → Coordinates × Domain) (fun _ => rfl) ?_ h
    intro p
    rfl
  have hmap : polyTime (fun p : Coordinates × DomainValues => separatePair (coordinates p.1, values p.2))
      id (fun p => p.2.flatMap fun a => PlanStream.encode
        (PlanLayout.witness p.1.1 p.1.2.1 p.1.2.2 a.2)) := by
    have h := rv.flatMapTime coordinates (fun p => PlanStream.encode
      (PlanLayout.witness p.1.1 p.1.2.1 p.1.2.2 p.2.2)) (by simpa only [hv] using witnessTime)
    refine reencode (id : Coordinates × DomainValues → Coordinates × DomainValues) ?_ (fun _ => rfl) h
    intro p
    simp only [id_eq, OrderedScan.itemInput, values, hv]
  have h := appendTime (polyTime_comp project hmap)
    (constantTime enc (PlanStream.encode PlanLayout.closeGroup))
  refine reencode (id : Coordinates × Domain → Coordinates × Domain) (fun _ => rfl) ?_ h
  intro p
  simp [PlanStream.encode, List.flatMap_assoc]

def cellBody (p : Coordinates × List Domain) : Word :=
  PlanStream.encode (PlanLayout.oldCell p.1.1 p.1.2.1 p.1.2.2 ++
    p.2.flatMap (fun g =>
      (g.2.flatMap fun a => PlanLayout.witness p.1.1 p.1.2.1 p.1.2.2 a.2) ++ PlanLayout.closeGroup) ++
    PlanLayout.closeCell)

private theorem cellBodyTime (rg : Cartesian.Reader Domain) (hg : rg.encode = encodeGroup)
    (rv : Cartesian.Reader (Nat × Nat)) (hv : rv.encode = encodeValue) :
    polyTime (fun p : Coordinates × List Domain => separatePair (coordinates p.1, groups p.2))
      id cellBody := by
  let e (p : Coordinates × List Domain) := separatePair (coordinates p.1, groups p.2)
  let f (p : Coordinates × Domain) := PlanStream.encode
    ((p.2.2.flatMap fun a => PlanLayout.witness p.1.1 p.1.2.1 p.1.2.2 a.2) ++ PlanLayout.closeGroup)
  have hmap : polyTime e id (fun p => p.2.flatMap fun g => f (p.1, g)) := by
    have h := rg.flatMapTime coordinates f (by simp only [hg]; exact groupTime rv hv)
    refine reencode (id : Coordinates × List Domain → Coordinates × List Domain) ?_ (fun _ => rfl) h
    intro p
    simp only [id_eq, OrderedScan.itemInput, e, groups, hg]
  have hold := polyTime_comp (pairFirst coordinates groups) oldCellTime
  have h := appendTime (appendTime hold hmap) (constantTime e (PlanStream.encode PlanLayout.closeCell))
  refine reencode (id : Coordinates × List Domain → Coordinates × List Domain) (fun _ => rfl) ?_ h
  intro p
  simp [cellBody, f, PlanStream.encode, List.flatMap_assoc]

private theorem expose :
    polyTime (fun p : ((Nat × List Domain) × Nat) × Nat =>
      separatePair (separatePair (state p.1.1, unary p.1.2), unary p.2))
      (fun p : Coordinates × List Domain => separatePair (coordinates p.1, groups p.2))
      (fun p => ((p.1.2, p.1.1.1, p.2), p.1.1.2)) := by
  let left (p : (Nat × List Domain) × Nat) := separatePair (state p.1, unary p.2)
  let E := ((Nat × List Domain) × Nat) × Nat
  have hl := pairFirst left unary
  have hq := pairSecond left unary
  have hp := polyTime_comp hl (pairSecond state unary)
  have hs := polyTime_comp hl (pairFirst state unary)
  have hn := polyTime_comp hs (pairFirst unary groups)
  have hgs := polyTime_comp hs (pairSecond unary groups)
  have hnq : polyTime (fun p : E => separatePair (left p.1, unary p.2))
      id (fun p => separatePair (unary p.1.1.1, unary p.2)) := by
    refine reencode (id : E → E) (fun _ => rfl) ?_ (fanout hn hq)
    intro p
    rfl
  have hcoord : polyTime (fun p : E => separatePair (left p.1, unary p.2))
      coordinates (fun p => (p.1.2, p.1.1.1, p.2)) := by
    refine reencode (id : E → E) (fun _ => rfl) ?_ (fanout hp hnq)
    intro p
    rfl
  refine reencode (id : E → E) (fun _ => rfl) ?_ (fanout hcoord hgs)
  intro p
  rfl

theorem time (rg : Cartesian.Reader Domain) (hg : rg.encode = encodeGroup)
    (rv : Cartesian.Reader (Nat × Nat)) (hv : rv.encode = encodeValue) :
    polyTime state PlanStream.encode (fun p => PlanLayout.sweepOf p.1 p.2) := by
  have hstep := polyTime_comp expose (cellBodyTime rg hg rv hv)
  have hcart := Cartesian.typedTime unaryReader unaryReader state
    (fun s p q => cellBody ((p, s.1, q), s.2)) hstep
  let range := writeList unary
  let prep (p : (Nat × List Domain) × List Nat) :=
    separatePair (state p.1, range p.2)
  have hRange := polyTime_comp (pairFirst unary groups) OrderedScan.rangeUnaryListTime
  have h₁ : polyTime state prep (fun p => (p, List.range p.1)) := by
    have hid : polyTime state state (id : Nat × List Domain → Nat × List Domain) :=
      reencode state (fun _ => rfl) (fun _ => rfl) idTime
    refine reencode (id : Nat × List Domain → Nat × List Domain) (fun _ => rfl) ?_ (fanout hid hRange)
    intro p
    rfl
  have h₂ : polyTime state
      (fun p : ((Nat × List Domain) × List Nat) × List Nat => separatePair (prep p.1, range p.2))
      (fun p => ((p, List.range p.1), List.range p.1)) := by
    refine reencode (id : Nat × List Domain → Nat × List Domain) (fun _ => rfl) ?_ (fanout h₁ hRange)
    intro p
    rfl
  have h := polyTime_comp h₂ hcart
  refine reencode (id : Nat × List Domain → Nat × List Domain) (fun _ => rfl) ?_ h
  intro p
  simp [PlanLayout.sweepOf, PlanStream.encode, List.flatMap_assoc, cellBody]

/-- Install the native directive renderer after generating all ordered
cells and their active-variable witness groups. -/
theorem wordTime :
    polyTime state id (fun p => PlanStream.write (PlanLayout.sweepOf p.1 p.2)) := by
  have render : polyTime PlanStream.encode id PlanStream.write :=
    ⟨PlanStream.routine.code, ⟨PlanStream.routine.finiteAlphabet⟩⟩
  exact polyTime_comp (time PlanReader.group rfl PlanReader.value rfl) render

end Sweep

end PlanTiming

namespace PlanInputs

open TimeModelSpec (Word polyTime)
open FrameEncodingSpec (FrameRecord writeRecord recordOf)
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)


/-- On a canonical record the timed sweep directives address exactly the
ordered initial-matrix layout used by the recipe. -/
theorem sweepTimeOnChecked {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime (CanonicalRecord.encode number w k) id
      (MatrixLookup.recordSweepPlanWord ∘ Subtype.val) := by
  have h : polyTime writeRecord id (fun R => PlanStream.write (PlanLayout.sweep R)) := by
    simpa only [PlanLayout.sweep, ofRecord, Function.comp_def] using
      polyTime_comp (polyTime_comp time sweepFieldsTime) PlanTiming.Sweep.wordTime
  refine reencode (fun R : CanonicalRecord.Checked number w k => R.val)
    (fun _ => rfl) ?_ h
  intro R
  change MatrixLookup.recordSweepPlanWord R.val = PlanStream.write (PlanLayout.sweep R.val)
  obtain ⟨S, hR, _⟩ := CanonicalRecord.represents number w k R
  rw [← hR, PlanLayout.sweep_exact _ (PlanLayout.canonical_nodup number S)]

end PlanInputs

namespace PlanTiming

open TimeModelSpec (Word polyTime)
open FrameWordScansSpec (Config Instruction Runs ExactRuns compile machine words_polyTime_of_runs transfer_runs)
open FrameWordScansSpec.Runs
open Function (update)
open Turing

/-- Emit each bit as a literal directive, in its original position. -/
def literalize (bits : Word) : Word := bits.flatMap fun b => [false, b]

set_option backward.isDefEq.respectTransparency false in
private inductive LiteralPort
  | input | reverse | output
  deriving DecidableEq, Fintype

private inductive LiteralPhase
  | read | mark (bit : Bool) | emit (bit : Bool) | restore | halt
  deriving DecidableEq, Fintype

-- The mark and emit labels retain the just-read bit in their arguments.
private def code : LiteralPhase → Instruction LiteralPort LiteralPhase
  | .read => .pop .input (fun b => b.elim .restore .mark)
  | .mark b => .push .reverse false (.emit b)
  | .emit b => .push .reverse b .read
  | .restore => .transfer .reverse .output (by decide) .halt
  | .halt => .stop

private def stock (input saved output : Word) : LiteralPort → Word
  | .input => input
  | .reverse => saved
  | .output => output

@[simp] private theorem put_input (input saved out next : Word) :
    update (stock input saved out) .input next = stock next saved out := by
  funext p
  cases p <;> rfl

@[simp] private theorem put_reverse (input saved out next : Word) :
    update (stock input saved out) .reverse next = stock input next out := by
  funext p
  cases p <;> rfl

@[simp] private theorem put_output (input saved out next : Word) :
    update (stock input saved out) .output next = stock input saved next := by
  funext p
  cases p <;> rfl

private theorem scan (input saved : Word) (reg : Option Bool) :
    ExactRuns code ⟨some .read, reg, stock input saved []⟩
      ⟨some .restore, none, stock [] ((literalize input).reverse ++ saved) []⟩
      (3 * input.length + 1) := by
  induction input generalizing saved reg with
  | nil =>
    apply ExactRuns.one
    simp [literalize, compile, code, stock]
  | cons b tail ih =>
    have h₁ : ExactRuns code ⟨some .read, reg, stock (b :: tail) saved []⟩
        ⟨some (.mark b), some b, stock tail saved []⟩ 1 := by
      apply ExactRuns.one
      simp [compile, code, stock]
    have h₂ : ExactRuns code ⟨some (.mark b), some b, stock tail saved []⟩
        ⟨some (.emit b), some b, stock tail (false :: saved) []⟩ 1 := by
      apply ExactRuns.one
      simp [compile, code, stock]
    have h₃ : ExactRuns code ⟨some (.emit b), some b, stock tail (false :: saved) []⟩
        ⟨some .read, some b, stock tail (b :: false :: saved) []⟩ 1 := by
      apply ExactRuns.one
      simp [compile, code, stock]
    have h := ((h₁.append h₂).append h₃).append (ih (b :: false :: saved) (some b))
    simpa [literalize, List.reverse_append, List.append_assoc, Nat.mul_succ,
      Nat.add_left_comm, Nat.add_comm] using h

private theorem literalize_length (input : Word) : (literalize input).length = 2 * input.length := by
  induction input with
  | nil => rfl
  | cons b input ih => simp [literalize, Nat.mul_succ]; omega

theorem literalizeTime : polyTime id id literalize := by
  let tm := machine code LiteralPort.input LiteralPort.output LiteralPhase.read
  apply words_polyTime_of_runs code LiteralPort.input LiteralPort.output LiteralPhase.read
    (5 * Polynomial.X + 3)
  intro input
  have hi : initList tm input = ⟨some .read, none, stock input [] []⟩ := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  have ho : haltList tm (literalize input) = ⟨none, none, stock [] [] (literalize input)⟩ := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  change Runs code (initList tm input) (haltList tm (literalize input)) _
  rw [hi, ho]
  have pass := scan input [] none
  simp only [List.append_nil] at pass
  have move := transfer_runs code LiteralPhase.restore LiteralPhase.halt
    LiteralPort.reverse LiteralPort.output (by decide) rfl
    (stock [] (literalize input).reverse []) none
  rw [put_reverse, put_output] at move
  simp only [stock, List.reverse_reverse, List.append_nil, List.length_reverse, literalize_length] at move
  have stop : ExactRuns code ⟨some .halt, none, stock [] [] (literalize input)⟩
      ⟨none, none, stock [] [] (literalize input)⟩ 1 := by
    apply ExactRuns.one
    rfl
  refine (((pass.append move).append stop).bounded ?_)
  simp
  omega

end PlanTiming

section PlanAssembly

open FrameEncodingSpec (FrameRecord)
open TimeModelSpec (Word polyTime separatePair)
open PairPropagationWordsSpec (PairPropagationTime)


/-- The static context runs both checked plan builders on the original frame
and preserves their order in the recorded pair. -/
theorem recordContextTime_of_planTimes {X : Type} {e : X → Word} (record : X → FrameRecord)
    (sweep : polyTime e id (MatrixLookup.recordSweepPlanWord ∘ record))
    (finish : polyTime e id (ClassificationStream.finishPlanWord ∘ record)) :
    polyTime e id (recordContext ∘ record) :=
  FrameEncoding.RetainedPair.reencode (id : X → X) (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.RetainedPair.fanout sweep finish)

/-- Install the complete pair test from the two native static plan builders.
The initial matrix, canonical guard, iteration and retaining output use the
existing exact routines. -/
theorem pairPropagationTime_of_plan_builders
    (sweep : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      (w : (Fin m → A) → A) (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      polyTime (CanonicalRecord.encode number w k) id
        (MatrixLookup.recordSweepPlanWord ∘ Subtype.val))
    (finish : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      (w : (Fin m → A) → A) (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      polyTime (CanonicalRecord.encode number w k) id
        (ClassificationStream.finishPlanWord ∘ Subtype.val)) :
    PairPropagationTime.{u} := by
  apply pairPropagationTime_of_canonical_builders
  · intro A _ _ m w number k
    exact InitialMatrix.timeOnChecked number w k PlanReader.group PlanReader.value rfl rfl
  · intro A _ _ m w number k
    exact recordContextTime_of_planTimes Subtype.val (sweep w number k) (finish w number k)

end PlanAssembly


namespace ClassifierTiming

open TimeModelSpec (Word polyTime unary separatePair decisionBit)
open FrameEncodingSpec (FrameRecord writeList)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameEncoding.RetainedPair (reencode fanout selectPayload selectPayloadTime)
open FrameWordScans (polyTime_comp)
open PlanLayout (Domain encodeGroup encodeValue)
open PlanStream (Directive)
open PlanTiming (constantTime appendTime directiveTime takeUnaryTime dropUnaryTime literalize)

private theorem encode_append (ds es : List Directive) :
    PlanStream.encode (ds ++ es) = PlanStream.encode ds ++ PlanStream.encode es :=
  List.flatMap_append

private theorem encode_flatMap {α : Type*} (xs : List α) (f : α → List Directive) :
    PlanStream.encode (xs.flatMap f) = xs.flatMap (fun x => PlanStream.encode (f x)) :=
  List.flatMap_assoc

theorem rankTime : polyTime encodeValue unary (Prod.snd : Nat × Nat → Nat) :=
  takeUnaryTime Prod.snd (fun value => unary value.1)

theorem tokenTime : polyTime encodeValue unary (Prod.fst : Nat × Nat → Nat) :=
  reencode (id : Nat × Nat → Nat × Nat) (eb := (id : Word → Word))
    (fun _ => rfl) (fun _ => rfl) (dropUnaryTime Prod.snd (fun value => unary value.1))

theorem valuesTime : polyTime encodeGroup (writeList encodeValue) (Prod.snd : Domain → List (Nat × Nat)) :=
  reencode encodeGroup (eb := (id : Word → Word)) (f := InitialSupport.dropToken)
    (fun _ => rfl) (fun g => by
      simp only [encodeGroup, writeList, List.append_assoc, InitialSupport.dropToken_unary, id_eq])
    InitialSupport.dropTokenTime

private def pairValueInput (p : (Nat × (Nat × Nat)) × (Nat × Nat)) : Word :=
  separatePair (separatePair (unary p.1.1, encodeValue p.1.2), encodeValue p.2)

private def pairValue (n : Nat) (a b : Nat × Nat) : Word :=
  PlanStream.encode [.bit true, .cell a.2 n b.2]

private theorem pairValueTime :
    polyTime pairValueInput id (fun p => pairValue p.1.1 p.1.2 p.2) := by
  let inner (p : Nat × (Nat × Nat)) := separatePair (unary p.1, encodeValue p.2)
  have h₁ := pairFirst inner encodeValue
  have h₂ := pairSecond inner encodeValue
  have hleft := polyTime_comp (polyTime_comp h₁ (pairSecond unary encodeValue)) rankTime
  have hright := polyTime_comp h₂ rankTime
  have hwidth := polyTime_comp h₁ (pairFirst unary encodeValue)
  have hraw := appendTime (constantTime pairValueInput [false, true])
    (directiveTime hleft hwidth hright)
  refine reencode (id : (Nat × (Nat × Nat)) × (Nat × Nat) → _) (fun _ => rfl) ?_ hraw
  intro p
  simp [pairValue, PlanStream.encode, Directive.encode, Function.comp_def]

private def pairGroupInput (p : (Nat × Domain) × Domain) : Word :=
  separatePair (separatePair (unary p.1.1, encodeGroup p.1.2), encodeGroup p.2)

private def pairGroup (n : Nat) (a b : Domain) : Word :=
  (a.2.flatMap (fun v => b.2.flatMap (pairValue n v))) ++ PlanStream.encode PlanLayout.closeGroup

private theorem pairGroupTime :
    polyTime pairGroupInput id (fun p => pairGroup p.1.1 p.1.2 p.2) := by
  have hloop := Cartesian.typedTime PlanReader.value PlanReader.value unary pairValue pairValueTime
  let inner (p : Nat × Domain) := separatePair (unary p.1, encodeGroup p.2)
  have h₁ := pairFirst inner encodeGroup
  have h₂ := pairSecond inner encodeGroup
  have hleft := polyTime_comp (polyTime_comp h₁ (pairSecond unary encodeGroup)) valuesTime
  have hright := polyTime_comp h₂ valuesTime
  have hwidth := polyTime_comp h₁ (pairFirst unary encodeGroup)
  have hpack := fanout (fanout hwidth hright) hleft
  let values := writeList encodeValue
  let staged (p : (Nat × List (Nat × Nat)) × List (Nat × Nat)) :=
    separatePair (separatePair (unary p.1.1, values p.1.2), values p.2)
  have hin : polyTime pairGroupInput staged
      (fun p => ((p.1.1, p.2.2), p.1.2.2)) := by
    exact reencode (id : (Nat × Domain) × Domain → (Nat × Domain) × Domain)
      (fun _ => rfl) (fun _ => rfl) hpack
  have hcalculate := polyTime_comp hin hloop
  have hraw := appendTime hcalculate
    (constantTime pairGroupInput (PlanStream.encode PlanLayout.closeGroup))
  exact reencode (id : (Nat × Domain) × Domain → _) (fun _ => rfl) (fun _ => rfl) hraw

def groupListInput (p : Nat × List Domain) : Word :=
  separatePair (unary p.1, writeList encodeGroup p.2)

theorem classifyPairsTime :
    polyTime groupListInput id (fun p => PlanStream.encode (PlanLayout.classifyPairs p.1 p.2)) := by
  have hloop := Cartesian.typedTime PlanReader.group PlanReader.group unary pairGroup pairGroupTime
  have hn := pairFirst unary (writeList encodeGroup)
  have hdom := pairSecond unary (writeList encodeGroup)
  have hpack := fanout (fanout hn hdom) hdom
  let staged (p : (Nat × List Domain) × List Domain) :=
    separatePair (groupListInput p.1, writeList encodeGroup p.2)
  have hin : polyTime groupListInput staged
      (fun p => (p, p.2)) := by
    exact reencode (id : Nat × List Domain → Nat × List Domain) (fun _ => rfl) (fun _ => rfl) hpack
  have h := polyTime_comp hin hloop
  refine reencode (id : Nat × List Domain → Nat × List Domain) (fun _ => rfl) ?_ h
  rintro ⟨n, groups⟩
  change PlanStream.encode (PlanLayout.classifyPairs n groups) =
    groups.flatMap (fun p => groups.flatMap (fun q => pairGroup n p q))
  simp only [PlanLayout.classifyPairs, encode_flatMap, encode_append, pairGroup]
  rfl


/-- Pair two checked outputs using their own encoders. The transducer
charges both copies of the supplied input and the concatenated reply. -/
private theorem pairTime {S A B : Type} {es : S → Word} {ea : A → Word} {eb : B → Word}
    {f : S → A} {g : S → B}
    (hf : polyTime es ea f) (hg : polyTime es eb g) :
    polyTime es (fun p => separatePair (ea p.1, eb p.2)) (fun s => (f s, g s)) :=
  reencode (id : S → S) (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (fanout hf hg)

private def activity (mask : Word) (i : Nat) : Bool := mask[i]?.getD false

abbrev ValueState := Nat × Bool

private def valueState (p : ValueState) : Word :=
  separatePair (unary p.1, decisionBit p.2)

private def keepValue (width : Nat) (active : Bool) (rank : Nat) : Directive :=
  if active then .cell rank width rank else .bit true

private def rawMask (width : Nat) (active : Bool) (value : Nat × Nat) : List Directive :=
  [.bit true, keepValue width active value.2] ++ (unary value.1).map Directive.bit

private theorem encode_literals (bits : Word) :
    PlanStream.encode (bits.map Directive.bit) = literalize bits := by
  simp only [PlanStream.encode, literalize, List.flatMap_map, Directive.encode]

private theorem chooseProbeTime :
    polyTime (fun p : ValueState × (Nat × Nat) => separatePair (valueState p.1, encodeValue p.2))
      id (fun p => (keepValue p.1.1 p.1.2 p.2.2).encode) := by
  let enc (p : ValueState × (Nat × Nat)) := separatePair (valueState p.1, encodeValue p.2)
  have hfirst := pairFirst valueState encodeValue
  have hrank := polyTime_comp (pairSecond valueState encodeValue) rankTime
  have hwidth := polyTime_comp hfirst (pairFirst unary decisionBit)
  have decision : polyTime enc id (fun p => decisionBit p.1.2) := by
    refine reencode (id : ValueState × (Nat × Nat) → _) (eb := decisionBit)
      (fun _ => rfl) (fun _ => rfl) (polyTime_comp hfirst (pairSecond unary decisionBit))
  have hf := appendTime decision (constantTime enc [true])
  have hc := polyTime_comp (fanout (directiveTime hrank hwidth hrank) hf) selectPayloadTime
  refine reencode (id : ValueState × (Nat × Nat) → _) (fun _ => rfl) ?_ hc
  rintro ⟨⟨n, b⟩, a, rank⟩
  cases b <;> rfl

private theorem valueMaskTime (hlit : polyTime id id literalize) :
    polyTime (fun p : ValueState × (Nat × Nat) => separatePair (valueState p.1, encodeValue p.2))
      id (fun p => PlanStream.encode (rawMask p.1.1 p.1.2 p.2)) := by
  let enc (p : ValueState × (Nat × Nat)) := separatePair (valueState p.1, encodeValue p.2)
  have ht := polyTime_comp (pairSecond valueState encodeValue) tokenTime
  have htoken : polyTime enc id (fun p => unary p.2.1) :=
    reencode (id : ValueState × (Nat × Nat) → _) (eb := unary) (fun _ => rfl) (fun _ => rfl) ht
  have h := appendTime (constantTime enc [false, true])
    (appendTime chooseProbeTime (polyTime_comp htoken hlit))
  refine reencode (id : ValueState × (Nat × Nat) → _) (fun _ => rfl) ?_ h
  intro p
  simp only [rawMask, encode_append, encode_literals, id_eq, Function.comp_apply]
  unfold PlanStream.encode
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private abbrev MaskState := Nat × Word

private def maskState (p : MaskState) : Word := separatePair (unary p.1, p.2)

private def groupMask (width : Nat) (mask : Word) (group : Domain) : List Directive :=
  group.2.flatMap (rawMask width (activity mask group.1)) ++ [.bit false]

private theorem oneGroupMaskTime (hlit : polyTime id id literalize) :
    polyTime (fun p : MaskState × Domain => separatePair (maskState p.1, encodeGroup p.2))
      id (fun p => PlanStream.encode (groupMask p.1.1 p.1.2 p.2)) := by
  let enc (p : MaskState × Domain) := separatePair (maskState p.1, encodeGroup p.2)
  have hs := pairFirst maskState encodeGroup
  have hg := pairSecond maskState encodeGroup
  have hn := polyTime_comp hs (pairFirst unary (id : Word → Word))
  have hm := polyTime_comp hs (pairSecond unary (id : Word → Word))
  have hb := polyTime_comp (pairTime hm hg) PlanTiming.groupMaskTime
  have hva := polyTime_comp hg valuesTime
  let input (p : ValueState × List (Nat × Nat)) := separatePair (valueState p.1, writeList encodeValue p.2)
  have harg : polyTime enc input (fun p => ((p.1.1, activity p.1.2 p.2.1), p.2.2)) :=
    pairTime (pairTime hn hb) hva
  have hscan := PlanReader.value.flatMapTime valueState
    (fun p => PlanStream.encode (rawMask p.1.1 p.1.2 p.2)) (valueMaskTime hlit)
  have hloop := polyTime_comp harg hscan
  have h := appendTime hloop (constantTime enc (PlanStream.encode [.bit false]))
  refine reencode (id : MaskState × Domain → _) (fun _ => rfl) ?_ h
  intro p
  simp only [groupMask, encode_append, encode_flatMap, Function.comp_apply, id_eq]

private theorem allGroupMasksTime (hlit : polyTime id id literalize) :
    polyTime (fun p : MaskState × List Domain => separatePair (maskState p.1, writeList encodeGroup p.2))
      id (fun p => PlanStream.encode (PlanLayout.classifyDomains p.1.1 (activity p.1.2) p.2)) := by
  have h := PlanReader.group.flatMapTime maskState
    (fun p => PlanStream.encode (groupMask p.1.1 p.1.2 p.2)) (oneGroupMaskTime hlit)
  refine reencode (id : MaskState × List Domain → _) (fun _ => rfl) ?_ h
  intro p
  rw [PlanLayout.classifyDomains, encode_flatMap]
  apply List.flatMap_congr
  rintro ⟨i, xs⟩ _
  apply congrArg PlanStream.encode
  rfl

abbrev Inputs := PlanInputs.Fields

abbrev inputs : Inputs → Word := PlanInputs.encode

/-- The classifier first checks every ordered pair of active variables and
then records the keep directive for each original domain value. -/
def plan (p : Inputs) : List Directive :=
  (unary p.2.2.1.length).map Directive.bit ++
  PlanLayout.classifyPairs p.1 p.2.2.2 ++ [.bit false, .bit false] ++
  PlanLayout.classifyDomains p.1 (activity p.2.1) p.2.2.1

theorem plan_record (R : FrameRecord) :
    plan ((recordTags R).length, recordActiveWord R, PlanLayout.domains R, PlanLayout.activeGroups R) =
      PlanLayout.classify R := by
  have hcount : (PlanLayout.domains R).length = R.domains.length :=
    PlanLayout.groups_count 0 0 R.domains
  have hdomains :
      PlanLayout.classifyDomains (recordTags R).length (activity (recordActiveWord R)) (PlanLayout.domains R) =
        PlanLayout.classifyDomains (recordTags R).length (recordActive R) (PlanLayout.domains R) := by
    unfold PlanLayout.classifyDomains
    apply List.flatMap_congr
    rintro ⟨i, xs⟩ hi
    have ha : activity (recordActiveWord R) i = recordActive R i :=
      PlanTiming.groupMask_record R hi
    simp only [ha]
  simp only [plan, PlanLayout.classify, hcount, hdomains]

private theorem encodedTime (hlit : polyTime id id literalize) :
    polyTime inputs PlanStream.encode plan := by
  let eGroups := writeList encodeGroup
  let eLists (p : List Domain × List Domain) := separatePair (eGroups p.1, eGroups p.2)
  let eTail (p : Word × List Domain × List Domain) := separatePair (p.1, eLists p.2)
  have hn : polyTime inputs unary (Prod.fst : Inputs → Nat) := pairFirst unary eTail
  have ht : polyTime inputs eTail (Prod.snd : Inputs → Word × List Domain × List Domain) :=
    pairSecond unary eTail
  have hm := polyTime_comp ht (pairFirst (id : Word → Word) eLists)
  have hl := polyTime_comp ht (pairSecond (id : Word → Word) eLists)
  have hall := polyTime_comp hl (pairFirst eGroups eGroups)
  have ha := polyTime_comp hl (pairSecond eGroups eGroups)
  have hHeader : polyTime eGroups id (fun gs => literalize (unary gs.length)) := by
    have h : polyTime eGroups id (fun gs => unary gs.length) :=
      reencode eGroups (eb := (id : Word → Word)) (f := InitialSupport.takeToken)
        (fun _ => rfl) (fun gs => by simp only [eGroups, writeList, id_eq,
          InitialSupport.takeToken_unary]) InitialSupport.takeTokenTime
    exact polyTime_comp h hlit
  have hdomains := polyTime_comp (pairTime (pairTime hn hm) hall) (allGroupMasksTime hlit)
  have hpairs := polyTime_comp (pairTime hn ha) classifyPairsTime
  have h := appendTime (appendTime (appendTime (polyTime_comp hall hHeader) hpairs)
    (constantTime inputs (PlanStream.encode [.bit false, .bit false]))) hdomains
  refine reencode (id : Inputs → Inputs) (fun _ => rfl) ?_ h
  intro p
  simp only [plan, encode_append, encode_literals, Function.comp_apply, id_eq]

/-- Each cell directive is rendered as the unary address of the
corresponding row-major entry. Literal directives preserve their bits. -/
theorem timeWithLiteral (hlit : polyTime id id (fun bits : Word => bits.flatMap fun b => [false, b])) :
    polyTime inputs id (fun p => PlanStream.write (plan p)) := by
  have hrender : polyTime PlanStream.encode id PlanStream.write :=
    ⟨PlanStream.routine.code, ⟨PlanStream.routine.finiteAlphabet⟩⟩
  exact polyTime_comp (encodedTime hlit) hrender

theorem time : polyTime inputs id (fun p => PlanStream.write (plan p)) :=
  timeWithLiteral PlanTiming.literalizeTime

end ClassifierTiming

section NativePairPropagation

open TimeModelSpec (Word polyTime)
open FrameEncodingSpec (writeRecord)
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)


namespace PlanInputs

/-- On a canonical record the timed classifier directives test the original
active pairs and produce the ordered masks for all input variables. -/
theorem finishTimeOnChecked {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime (CanonicalRecord.encode number w k) id
      (ClassificationStream.finishPlanWord ∘ Subtype.val) := by
  have hclassify : polyTime encode id (fun p => PlanStream.write (ClassifierTiming.plan p)) :=
    ClassifierTiming.time
  have h : polyTime writeRecord id (fun R => PlanStream.write (PlanLayout.classify R)) := by
    simpa only [Function.comp_def, ofRecord, ClassifierTiming.plan_record] using polyTime_comp time hclassify
  refine reencode (fun R : CanonicalRecord.Checked number w k => R.val)
    (fun _ => rfl) ?_ h
  intro R
  change ClassificationStream.finishPlanWord R.val = PlanStream.write (PlanLayout.classify R.val)
  obtain ⟨S, hR, _⟩ := CanonicalRecord.represents number w k R
  rw [← hR, PlanLayout.classify_exact _ (PlanLayout.canonical_nodup number S)]

end PlanInputs

/-- The raw-frame pair propagation routine realizes the ordered recipe and
has polynomial work and word size bounds on arbitrary inputs. -/
theorem pairPropagationTime : PairPropagationWordsSpec.PairPropagationTime.{u} := by
  apply pairPropagationTime_of_plan_builders
  · intro A _ _ m w number k
    exact PlanInputs.sweepTimeOnChecked number w k
  · intro A _ _ m w number k
    exact PlanInputs.finishTimeOnChecked number w k

end NativePairPropagation

end TopicsUA.CSP.PairPropagationWords
