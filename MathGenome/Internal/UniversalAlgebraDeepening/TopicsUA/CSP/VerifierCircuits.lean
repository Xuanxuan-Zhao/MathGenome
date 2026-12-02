import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.VerifierTableau
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CircuitEmitterMachine
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.VerifierCircuits
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.DeriveFintype

namespace TopicsUA.CSP.Circuits

open VerifierCircuitSpec
open TimeModelSpec (unary readUnary readList)

open private readUnary_encode readUnary_exact readList_exact readList_length
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace Implementation

abbrev gateValues := Circuits.gateValues
abbrev evaluate := Circuits.evaluate
abbrev Satisfiable := Circuits.Satisfiable
abbrev encodeCircuit := Circuits.encodeCircuit
abbrev decodeCircuit := Circuits.decodeCircuit
abbrev circuitLanguage := Circuits.circuitLanguage
abbrev paddedCertificate := Circuits.paddedCertificate

end Implementation

private def addValue (assignment : Nat → Bool) (values : List Bool) (g : Gate) :
    List Bool :=
  values ++ [g.eval (assignment values.length) (fun i => values[i]?.getD false)]

private theorem values_fold_length (gates : List Gate) (assignment : Nat → Bool)
    (values : List Bool) :
    (gates.foldl (addValue assignment) values).length = values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp
  | cons g gates ih =>
    simp only [List.foldl_cons, ih, addValue, List.length_append, List.length_cons,
      List.length_nil]
    omega

theorem gateValues_length : GateValuesLength := by
  intro gates assignment
  change (gates.foldl (addValue assignment) []).length = gates.length
  simpa using values_fold_length gates assignment []

theorem gateValues_append (gates tail : List Gate) (assignment : Nat → Bool) :
    gateValues (gates ++ tail) assignment =
      tail.foldl (addValue assignment) (gateValues gates assignment) := by
  unfold gateValues
  exact List.foldl_append

private theorem values_fold_prefix (gates : List Gate) (assignment : Nat → Bool)
    (values : List Bool) : values <+: gates.foldl (addValue assignment) values := by
  induction gates generalizing values with
  | nil => exact List.prefix_rfl
  | cons gate gates ih =>
    exact (List.prefix_append _ _).trans (ih (addValue assignment values gate))

theorem gateValues_prefix {gates gates' : List Gate} (h : gates <+: gates')
    (assignment : Nat → Bool) :
    gateValues gates assignment <+: gateValues gates' assignment := by
  obtain ⟨tail, rfl⟩ := h
  rw [gateValues_append]
  exact values_fold_prefix _ _ _

theorem gateValues_at : GateValuesAt := by
  intro gates assignment i
  have hi := i.isLt
  have hprefix : gates.take i.val ++ [gates[i.val]] <+: gates := by
    rw [← List.take_succ_eq_append_getElem hi]
    exact List.take_prefix _ _
  have hv := gateValues_prefix hprefix assignment
  rw [gateValues_append] at hv
  have hlen := gateValues_length (gates.take i.val) assignment
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at hlen
  obtain ⟨tail, he⟩ := hv
  rw [← he, List.getElem?_append_left]
  · simp [addValue, hlen]
  · simp [addValue, hlen]

private theorem readGate_encode (g : Gate) (tail : Word) :
    readGate (encodeGate g ++ tail) = some (g, tail) := by
  cases g <;> simp [encodeGate, readGate, List.append_assoc, readUnary_encode]

private theorem readGate_exact {w : Word} {g : Gate} {tail : Word} :
    readGate w = some (g, tail) ↔ w = encodeGate g ++ tail := by
  refine ⟨?_, fun h => h ▸ readGate_encode g tail⟩
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [readGate]
  · cases a <;> simp [readGate]
  cases a <;> cases b
  · simp [readGate]
    rintro rfl rfl
    rfl
  · cases rest with
    | nil => simp [readGate]
    | cons bit rest =>
      simp [readGate]
      rintro rfl rfl
      rfl
  · cases h : readUnary rest with
    | none => simp [readGate, h]
    | some p =>
      obtain ⟨i, next⟩ := p
      simp [readGate, h]
      rintro rfl rfl
      simp [encodeGate, readUnary_exact.mp h]
  · cases h : readUnary rest with
    | none => simp [readGate, h]
    | some p =>
      obtain ⟨i, next⟩ := p
      cases h' : readUnary next with
      | none => simp [readGate, h, h']
      | some p =>
        obtain ⟨j, last⟩ := p
        simp [readGate, h, h']
        rintro rfl rfl
        simp [encodeGate, readUnary_exact.mp h, readUnary_exact.mp h', List.append_assoc]

theorem decodeCircuit_encode : DecodeEncode := by
  intro c
  have hg := (readList_exact readGate_exact c.gates
    (c.gates.flatMap encodeGate ++ unary c.output) (unary c.output)).mpr rfl
  have ho : readUnary (unary c.output) = some (c.output, []) := by
    simpa only [List.append_nil] using readUnary_encode c.output []
  simp [encodeCircuit, decodeCircuit, List.append_assoc, readUnary_encode, hg, ho,
    c.output_lt, c.bounded]

theorem decodeCircuit_exact : DecodeExact := by
  intro w c
  refine ⟨?_, fun h => h ▸ decodeCircuit_encode c⟩
  rcases w with _ | ⟨b, rest⟩
  · simp [decodeCircuit]
  cases b
  · simp [decodeCircuit]
  cases h : readUnary rest with
  | none => simp [decodeCircuit, h]
  | some p =>
    obtain ⟨n, body⟩ := p
    cases hg : readList readGate n body with
    | none => simp [decodeCircuit, h, hg]
    | some p =>
      obtain ⟨gates, last⟩ := p
      cases ho : readUnary last with
      | none => simp [decodeCircuit, h, hg, ho]
      | some p =>
        obtain ⟨out, tail⟩ := p
        cases tail with
        | cons b tail => simp [decodeCircuit, h, hg, ho]
        | nil =>
          by_cases hb : out < gates.length ∧ ∀ i : Fin gates.length,
              (gates[i.val]).bounded i.val
          · simp [decodeCircuit, h, hg, ho, hb]
            intro he
            subst c
            have hn := readList_length readGate hg
            subst n
            rw [readUnary_exact.mp h,
              (readList_exact readGate_exact gates body last).mp hg,
              readUnary_exact.mp ho]
            simp [encodeCircuit, List.append_assoc]
          · simp [decodeCircuit, h, hg, ho, hb]

private theorem gate_code_length_le (g : Gate) (i : Nat) (h : g.bounded i) :
    (encodeGate g).length ≤ 2 * i + 4 := by
  cases g <;> simp only [Gate.bounded] at h <;>
    simp [encodeGate, unary] <;> omega

private theorem flatMap_code_length {gates : List Gate} (n : Nat)
    (h : ∀ g ∈ gates, (encodeGate g).length ≤ 2 * n + 2) :
    (gates.flatMap encodeGate).length ≤ gates.length * (2 * n + 2) := by
  induction gates with
  | nil => simp
  | cons g gates ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    exact Nat.add_le_add (h g (by simp)) (ih (fun a ha => h a (by simp [ha]))) |>.trans
      (Nat.le_of_eq (Nat.add_comm _ _))

theorem encodeCircuit_size : EncodingSize := by
  intro c
  dsimp only
  have hb : ∀ g ∈ c.gates, (encodeGate g).length ≤ 2 * c.gates.length + 2 := by
    intro g hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have h := gate_code_length_le c.gates[i] i (c.bounded ⟨i, hi⟩)
    omega
  have hlen := flatMap_code_length c.gates.length hb
  have ho := c.output_lt
  simp only [encodeCircuit, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, Nat.zero_add]
  constructor
  · omega
  · rw [Nat.mul_add, Nat.mul_left_comm c.gates.length 2,
      ← Nat.mul_assoc] at hlen
    omega

theorem circuitLanguage_encode : LanguageEncode := by
  intro c
  constructor
  · rintro ⟨c', hc', hs⟩
    rw [decodeCircuit_encode c, Option.some.injEq] at hc'
    simpa [hc'] using hs
  · intro h
    exact ⟨c, decodeCircuit_encode c, h⟩

private theorem ofFn_lookup_slice (w : Word) (offset n : Nat) :
    List.ofFn (fun i : Fin n => w[offset + i.val]?.getD false) =
      List.ofFn (fun i : Fin n => (w.drop offset)[i.val]?.getD false) := by
  simp only [List.getElem?_drop]

private theorem ofFn_lookup (w : Word) (n : Nat) (h : n ≤ w.length) :
    List.ofFn (fun i : Fin n => w[i.val]?.getD false) = w.take n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hi'
    simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn, List.getElem_take]
    simp [List.getElem?_eq_getElem (show i < w.length by omega)]

theorem paddedCertificate_range : PaddedCertificateRange := by
  intro bound c
  constructor
  · rintro ⟨a, ha⟩
    unfold paddedCertificate at ha
    dsimp only at ha
    cases hread : readUnary (List.ofFn (fun i : Fin (bound + 1) => a i.val)) with
    | none => rw [hread] at ha; contradiction
    | some p =>
      obtain ⟨used, tail⟩ := p
      rw [hread] at ha
      by_cases hle : used ≤ bound
      · simp [hle] at ha
        rw [← ha, List.length_take, List.length_ofFn]
        exact Nat.min_le_right _ _
      · simp [hle] at ha
  · intro hc
    let markers := unary c.length ++ List.replicate (bound - c.length) false
    let payload := c ++ List.replicate (bound - c.length) false
    let w := markers ++ payload
    have hm : markers.length = bound + 1 := by
      simp [markers, unary]
      omega
    have hp : payload.length = bound := by
      simp [payload]
      omega
    have he : List.ofFn (fun i : Fin (bound + 1) => w[i.val]?.getD false) = markers := by
      rw [ofFn_lookup w _ (by simp [w, hm])]
      simp [w, ← hm]
    have hf : List.ofFn (fun i : Fin bound => w[bound + 1 + i.val]?.getD false) = payload := by
      rw [ofFn_lookup_slice, show w.drop (bound + 1) = payload by simp [w, ← hm],
        ofFn_lookup payload _ (by rw [hp]), ← hp]
      simp
    refine ⟨fun i => w[i]?.getD false, ?_⟩
    unfold paddedCertificate
    rw [he, hf]
    simp [markers, payload, readUnary_encode, hc]

/-- The semantic compilation result, combined with the actual machine for emitting
its code, yields a reduction on all words. -/
theorem reduceVerifierLanguage_of_compilation (compile : VerifierCompilation) :
    VerifierReduction := by
  intro L hL
  obtain ⟨q, verify, hv, hL⟩ := hL
  obtain ⟨build, hs, _, _, _, ht⟩ := compile q verify hv
  refine ⟨fun w => encodeCircuit (build w), ?_, ?_⟩
  · obtain ⟨m, hm⟩ := ht
    exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩, hm⟩
  · intro w
    rw [circuitLanguage_encode, hL]
    constructor
    · rintro ⟨cert, hc, hv⟩
      obtain ⟨a, ha⟩ := (paddedCertificate_range _ _).mpr hc
      exact ⟨a, by simp [hs w a, ha, hv]⟩
    · rintro ⟨a, ha⟩
      rw [hs w a] at ha
      cases h : paddedCertificate (q.eval w.length) a with
      | none => simp [h] at ha
      | some cert =>
        exact ⟨cert, (paddedCertificate_range _ _).mp ⟨a, h⟩, by simpa [h] using ha⟩


namespace Parser

private def scanIndex (bound : Nat) (w : Word) : Option Word := do
  let (i, rest) ← readUnary w
  if i < bound then some rest else none

private theorem scanIndex_eq_some {bound : Nat} {w tail : Word} :
    scanIndex bound w = some tail ↔ ∃ i < bound, readUnary w = some (i, tail) := by
  unfold scanIndex
  cases h : readUnary w with
  | none => simp
  | some x =>
    rcases x with ⟨i, rest⟩
    by_cases hi : i < bound <;> simp [hi, and_comm]

private theorem scanIndex_shorter {bound : Nat} {w tail : Word}
    (h : scanIndex bound w = some tail) : tail.length < w.length := by
  obtain ⟨i, _, hr⟩ := scanIndex_eq_some.mp h
  rw [readUnary_exact.mp hr]
  simp [unary]; omega

private theorem scanIndex_step (bound : Nat) (w : Word) :
    scanIndex (bound + 1) (true :: w) = scanIndex bound w := by
  cases h : readUnary w with
  | none => simp [scanIndex, readUnary, h]
  | some x => rcases x with ⟨i, rest⟩; simp [scanIndex, readUnary, h]

private theorem scanIndex_zero (w : Word) : scanIndex 0 w = none := by
  unfold scanIndex
  cases readUnary w <;> simp_all

private def scanGate (bound : Nat) (w : Word) : Option Word := do
  let (g, rest) ← readGate w
  if g.bounded bound then some rest else none

private theorem scanGate_eq_some {bound : Nat} {w tail : Word} :
    scanGate bound w = some tail ↔ ∃ g, readGate w = some (g, tail) ∧ g.bounded bound := by
  unfold scanGate
  cases h : readGate w with
  | none => simp
  | some x =>
    rcases x with ⟨g, rest⟩
    by_cases hg : g.bounded bound <;> simp [hg, and_comm]

private theorem scanGate_shorter {bound : Nat} {w tail : Word}
    (h : scanGate bound w = some tail) : tail.length < w.length := by
  obtain ⟨g, hg, _⟩ := scanGate_eq_some.mp h
  rw [readGate_exact.mp hg, List.length_append]
  cases g <;> simp [encodeGate, unary]

private theorem scanGate_not (bound : Nat) (w : Word) :
    scanGate bound (true :: false :: w) = scanIndex bound w := by
  cases h : readUnary w with
  | none => simp [scanGate, readGate, scanIndex, h]
  | some x => rcases x with ⟨i, rest⟩; simp [scanGate, readGate, scanIndex, h, Gate.bounded]

private theorem scanGate_and (bound : Nat) (w : Word) :
    scanGate bound (true :: true :: w) = (scanIndex bound w).bind (scanIndex bound) := by
  cases h : readUnary w with
  | none => simp [scanGate, readGate, scanIndex, h]
  | some x =>
    rcases x with ⟨i, rest⟩
    cases h' : readUnary rest with
    | none => by_cases hi : i < bound <;> simp [scanGate, readGate, scanIndex, h, h', hi]
    | some x =>
      rcases x with ⟨j, tail⟩
      by_cases hi : i < bound <;> simp [scanGate, readGate, scanIndex, h, h', hi, Gate.bounded]

private def checkLast (seen : Nat) (w : Word) : Bool :=
  match scanIndex seen w with
  | some [] => true
  | _ => false

private def loopCheck (seen : Nat) : Nat → Word → Bool
  | 0, w => checkLast seen w
  | n + 1, w =>
    match scanGate seen w with
    | none => false
    | some rest => loopCheck (seen + 1) n rest

private def countCheck (seen : Nat) (w : Word) : Bool :=
  match readUnary w with
  | none => false
  | some (n, rest) => loopCheck 0 (seen + n) rest

private def check : Word → Bool
  | true :: w => countCheck 0 w
  | _ => false

private inductive Stack where
  | input | remaining | seen | temporary | reverse | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .remaining, .seen, .temporary, .reverse, .output}, by intro k; cases k <;> simp⟩

private inductive Field where
  | firstAnd | lastGate | output
  deriving DecidableEq

private instance : Fintype Field :=
  ⟨{.firstAnd, .lastGate, .output}, by intro k; cases k <;> simp⟩

private inductive Phase where
  | reverse | duplicate | header | count | loop | gate | complete
  | index (field : Field) | restore (field : Field)
  | checkEnd | accept | reject (k : Stack)
  deriving Fintype

private abbrev Stmt := Turing.TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
private abbrev Cfg := Turing.TM2.Cfg (fun _ : Stack => Bool) Phase (Option Bool)
private abbrev Bank := Stack → Word

open Turing.TM2.Stmt

private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (o : Option Bool) : Bool := o.getD false

private def popBit (k : Stack) (present empty : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present empty)

private def peekBit (k : Stack) (present empty : Stmt) : Stmt :=
  peek k (fun _ b => b) (branch Option.isSome present empty)

private def setMark (k : Stack) (next : Stmt) : Stmt := push k (fun _ => true) next

private def rejected : Stmt := jump (.reject .input)

private def afterClear : Stack → Option Phase
  | .input => some (.reject .remaining)
  | .remaining => some (.reject .seen)
  | .seen => some (.reject .temporary)
  | .temporary => some (.reject .reverse)
  | .reverse => some (.reject .output)
  | .output => none

private def afterIndex : Field → Phase
  | .firstAnd => .index .lastGate
  | .lastGate => .complete
  | .output => .checkEnd

private def program : Phase → Stmt
  | .reverse =>
    popBit .input (push .reverse bit (jump .reverse)) (jump .duplicate)
  | .duplicate =>
    popBit .reverse (push .input bit (push .output bit (jump .duplicate))) (jump .header)
  | .header =>
    popBit .input (branch bit (jump .count) rejected) rejected
  | .count =>
    popBit .input (branch bit (setMark .remaining (jump .count)) (jump .loop)) rejected
  | .loop => popBit .remaining (jump .gate) (jump (.index .output))
  | .gate =>
    popBit .input
      (branch bit
        (popBit .input (branch bit (jump (.index .firstAnd)) (jump (.index .lastGate))) rejected)
        (popBit .input (branch bit (popBit .input (jump .complete) rejected) (jump .complete))
          rejected))
      rejected
  | .complete => setMark .seen (jump .loop)
  | .index field =>
    popBit .input
      (branch bit
        (popBit .seen (setMark .temporary (jump (.index field))) rejected)
        (peekBit .seen (jump (.restore field)) rejected))
      rejected
  | .restore field =>
    popBit .temporary (setMark .seen (jump (.restore field))) (jump (afterIndex field))
  | .checkEnd => peekBit .input rejected (jump .accept)
  | .accept => popBit .seen (jump .accept) finish
  | .reject k => popBit k (jump (.reject k))
      (match afterClear k with | none => finish | some q => jump q)

private def cfg (p : Option Phase) (bank : Bank) : Cfg := ⟨p, none, bank⟩

private def bank (w n s t r o : Word) : Bank
  | .input => w
  | .remaining => n
  | .seen => s
  | .temporary => t
  | .reverse => r
  | .output => o

private abbrev atPhase (p : Phase) (w n s t r o : Word) :=
  cfg (some p) (bank w n s t r o)

private abbrev halted (o : Word) := cfg none (bank [] [] [] [] [] o)

private abbrev marks (n : Nat) : Word := List.replicate n true

@[simp] private theorem bank_input (w n s t r o : Word) : bank w n s t r o .input = w := rfl
@[simp] private theorem bank_remaining (w n s t r o : Word) : bank w n s t r o .remaining = n := rfl
@[simp] private theorem bank_seen (w n s t r o : Word) : bank w n s t r o .seen = s := rfl
@[simp] private theorem bank_temporary (w n s t r o : Word) : bank w n s t r o .temporary = t := rfl
@[simp] private theorem bank_reverse (w n s t r o : Word) : bank w n s t r o .reverse = r := rfl
@[simp] private theorem bank_output (w n s t r o : Word) : bank w n s t r o .output = o := rfl

@[simp] private theorem bank_put_input (w n s t r o v : Word) :
    Function.update (bank w n s t r o) Stack.input v = bank v n s t r o := by
  funext k; cases k <;> rfl
@[simp] private theorem bank_put_remaining (w n s t r o v : Word) :
    Function.update (bank w n s t r o) Stack.remaining v = bank w v s t r o := by
  funext k; cases k <;> rfl
@[simp] private theorem bank_put_seen (w n s t r o v : Word) :
    Function.update (bank w n s t r o) Stack.seen v = bank w n v t r o := by
  funext k; cases k <;> rfl
@[simp] private theorem bank_put_temporary (w n s t r o v : Word) :
    Function.update (bank w n s t r o) Stack.temporary v = bank w n s v r o := by
  funext k; cases k <;> rfl
@[simp] private theorem bank_put_reverse (w n s t r o v : Word) :
    Function.update (bank w n s t r o) Stack.reverse v = bank w n s t v o := by
  funext k; cases k <;> rfl
@[simp] private theorem bank_put_output (w n s t r o v : Word) :
    Function.update (bank w n s t r o) Stack.output v = bank w n s t r v := by
  funext k; cases k <;> rfl

private abbrev step := Turing.TM2.step program
private def Runs (a b : Cfg) (time : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime step a (some b) time)

private theorem Runs.one {a b : Cfg} (h : step a = some b) : Runs a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem Runs.thenRun {a b c : Cfg} {s t : Nat} (h : Runs a b s)
    (h' : Runs b c t) : Runs a c (s + t) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans step _ _ _ _ _ h h'⟩

private theorem Runs.weaken {a b : Cfg} {s t : Nat} (h : Runs a b s) (hst : s ≤ t) :
    Runs a b t := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hst⟩⟩

private theorem Runs.next {a b c : Cfg} {s t : Nat} (h : step a = some b)
    (hr : Runs b c s) (hst : 1 + s ≤ t) : Runs a c t :=
  ((Runs.one h).thenRun hr).weaken hst

local macro "parser_step" : tactic =>
  `(tactic| simp [step, cfg, program, popBit, peekBit, jump, finish, bit, setMark, rejected,
       afterClear, Function.update_self, Function.update_eq_self])

private theorem reject_stack (s : Bank) (k : Stack) :
    Runs (cfg (some (.reject k)) s) (cfg (afterClear k) (Function.update s k []))
      ((s k).length + 1) := by
  generalize hs : (s k).length = n
  induction n generalizing s with
  | zero =>
    have hnil : s k = [] := List.length_eq_zero_iff.mp hs
    apply Runs.one
    cases k <;> simp [step, cfg, program, popBit, jump, finish, afterClear, hnil]
  | succ n ih =>
    cases h : s k with
    | nil => simp [h] at hs
    | cons b bs =>
      have hb : bs.length = n := by simpa [h] using hs
      have hr := ih (Function.update s k bs) (by simpa using hb)
      rw [Function.update_idem] at hr
      refine Runs.next ?_ hr (by omega)
      simp [step, cfg, program, popBit, jump, h]

private theorem reject_run (w n s t r o : Word) :
    Runs (atPhase (.reject .input) w n s t r o) (halted [])
      (w.length + n.length + s.length + t.length + r.length + o.length + 6) := by
  have h₁ := reject_stack (bank w n s t r o) .input
  have h₂ := reject_stack (bank [] n s t r o) .remaining
  have h₃ := reject_stack (bank [] [] s t r o) .seen
  have h₄ := reject_stack (bank [] [] [] t r o) .temporary
  have h₅ := reject_stack (bank [] [] [] [] r o) .reverse
  have h₆ := reject_stack (bank [] [] [] [] [] o) .output
  simp only [afterClear, bank_input, bank_remaining, bank_seen, bank_temporary,
    bank_reverse, bank_output, bank_put_input, bank_put_remaining, bank_put_seen,
    bank_put_temporary, bank_put_reverse, bank_put_output] at h₁ h₂ h₃ h₄ h₅ h₆
  exact (((((h₁.thenRun h₂).thenRun h₃).thenRun h₄).thenRun h₅).thenRun h₆).weaken (by omega)

private theorem restore_run (field : Field) (w n o : Word) (available moved : Nat) :
    Runs (atPhase (.restore field) w n (marks available) (marks moved) [] o)
      (atPhase (afterIndex field) w n (marks (available + moved)) [] [] o) (moved + 1) := by
  induction moved generalizing available with
  | zero =>
    apply Runs.one
    parser_step
  | succ moved ih =>
    have hr := ih (available + 1)
    rw [show available + 1 + moved = available + (moved + 1) by omega] at hr
    refine Runs.next ?_ hr (by omega)
    simp [List.replicate_succ, step, cfg, program, popBit, setMark, jump]

private def indexTarget (field : Field) (result : Option Word) (remaining available : Nat)
    (out : Word) : Cfg :=
  match result with
  | none => halted []
  | some tail => atPhase (afterIndex field) tail (marks remaining) (marks available) [] [] out

private theorem index_run (field : Field) (w out : Word) (n available moved : Nat) :
    Runs (atPhase (.index field) w (marks n) (marks available) (marks moved) [] out)
      (indexTarget field (scanIndex available w) n (available + moved) out)
      (w.length + n + available + moved + out.length + 8) := by
  induction w generalizing available moved with
  | nil =>
    simp only [scanIndex, readUnary, indexTarget, List.length_nil]
    refine Runs.next ?_ (reject_run [] (marks n) (marks available) (marks moved) [] out) ?_
    · parser_step
    · simp; omega
  | cons b w ih =>
    cases b with
    | false =>
      cases available with
      | zero =>
        rw [scanIndex_zero]
        refine Runs.next ?_ (reject_run w (marks n) [] (marks moved) [] out) ?_
        · parser_step
        · simp; omega
      | succ available =>
        have hscan : scanIndex (available + 1) (false :: w) = some w := by
          simp [scanIndex, readUnary]
        rw [hscan]
        refine Runs.next ?_ (restore_run field w (marks n) out (available + 1) moved) ?_
        · simp [List.replicate_succ, step, cfg, program, popBit, peekBit, bit, jump]
        · simp; omega
    | true =>
      cases available with
      | zero =>
        rw [scanIndex_zero]
        refine Runs.next ?_ (reject_run w (marks n) [] (marks moved) [] out) ?_
        · parser_step
        · simp; omega
      | succ available =>
        rw [scanIndex_step]
        have hr := ih available (moved + 1)
        rw [show available + (moved + 1) = (available + 1) + moved by omega] at hr
        refine Runs.next ?_ hr ?_
        · simp [List.replicate_succ, step, cfg, program, popBit, bit, setMark, jump]
        · simp; omega


private def gateTarget (result : Option Word) (remaining seen : Nat) (out : Word) : Cfg :=
  match result with
  | none => halted []
  | some tail => atPhase .complete tail (marks remaining) (marks seen) [] [] out

private theorem gate_run (w out : Word) (n seen : Nat) :
    Runs (atPhase .gate w (marks n) (marks seen) [] [] out)
      (gateTarget (scanGate seen w) n seen out)
      (2 * (w.length + n + seen + out.length + 8) + 2) := by
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · simp only [scanGate, readGate, gateTarget]
    refine Runs.next ?_ (reject_run [] (marks n) (marks seen) [] [] out) ?_
    · parser_step
    · simp; omega
  · cases a <;>
      simp only [scanGate, readGate, gateTarget] <;>
      refine Runs.next ?_ (reject_run [] (marks n) (marks seen) [] [] out) ?_ <;>
      parser_step <;> omega
  cases a with
  | false =>
    cases b with
    | false =>
      simp only [scanGate, readGate, gateTarget, Gate.bounded]
      apply Runs.weaken (Runs.one ?_) (by omega)
      parser_step
    | true =>
      cases w with
      | nil =>
        simp only [scanGate, readGate, gateTarget]
        refine Runs.next ?_ (reject_run [] (marks n) (marks seen) [] [] out) ?_
        · parser_step
        · simp; omega
      | cons bit w =>
        simp only [scanGate, readGate, gateTarget, Gate.bounded]
        apply Runs.weaken (Runs.one ?_) (by omega)
        parser_step
  | true =>
    cases b with
    | false =>
      rw [scanGate_not]
      have hr := index_run .lastGate w out n seen 0
      simp only [Nat.add_zero] at hr
      have he : indexTarget .lastGate (scanIndex seen w) n seen out =
          gateTarget (scanIndex seen w) n seen out := by
        cases scanIndex seen w <;> rfl
      rw [he] at hr
      refine Runs.next ?_ hr ?_
      · parser_step
      · simp; omega
    | true =>
      rw [scanGate_and]
      have hr := index_run .firstAnd w out n seen 0
      simp only [Nat.add_zero] at hr
      cases hscan : scanIndex seen w with
      | none =>
        rw [hscan] at hr
        change Runs _ (halted []) _ at hr ⊢
        refine Runs.next ?_ hr ?_
        · parser_step
        · simp; omega
      | some tail =>
        rw [hscan] at hr
        have ht := scanIndex_shorter hscan
        have hr' := index_run .lastGate tail out n seen 0
        simp only [Nat.add_zero] at hr'
        have he : indexTarget .lastGate (scanIndex seen tail) n seen out =
            gateTarget (scanIndex seen tail) n seen out := by
          cases scanIndex seen tail <;> rfl
        rw [he] at hr'
        change Runs _ (gateTarget (scanIndex seen tail) n seen out) _
        refine Runs.next ?_ (hr.thenRun hr') ?_
        · parser_step
        · simp; omega

private theorem accept_run (seen : Nat) (o : Word) :
    Runs (atPhase .accept [] [] (marks seen) [] [] o) (halted o) (seen + 1) := by
  induction seen with
  | zero =>
    apply Runs.one
    parser_step
  | succ seen ih =>
    refine Runs.next ?_ ih (by omega)
    simp [List.replicate_succ, step, cfg, program, popBit, jump]

private theorem checkEnd_run (w out : Word) (seen : Nat) :
    Runs (atPhase .checkEnd w [] (marks seen) [] [] out)
      (halted (if w.isEmpty then out else [])) (w.length + seen + out.length + 8) := by
  cases w with
  | nil =>
    exact Runs.next (by parser_step) (accept_run seen out) (by simp; omega)
  | cons b w =>
    refine Runs.next ?_ (reject_run (b :: w) [] (marks seen) [] [] out) ?_
    · parser_step
    · simp; omega

private theorem output_run (w out : Word) (seen : Nat) :
    Runs (atPhase (.index .output) w [] (marks seen) [] [] out)
      (halted (if checkLast seen w then out else []))
      (2 * (w.length + seen + out.length + 8)) := by
  have hr := index_run .output w out 0 seen 0
  simp only [Nat.add_zero] at hr
  cases h : scanIndex seen w with
  | none =>
    rw [h] at hr
    simp only [checkLast, h, Bool.false_eq_true, ↓reduceIte]
    exact hr.weaken (by omega)
  | some tail =>
    rw [h] at hr
    have ht := scanIndex_shorter h
    have he := checkEnd_run tail out seen
    have hcheck : checkLast seen w = tail.isEmpty := by
      cases tail <;> simp [checkLast, h]
    rw [hcheck]
    exact (hr.thenRun he).weaken (by omega)

private theorem loop_run (n seen limit : Nat) (w out : Word)
    (hn : n + seen ≤ limit) (hw : w.length ≤ limit) (ho : out.length ≤ limit) :
    Runs (atPhase .loop w (marks n) (marks seen) [] [] out)
      (halted (if loopCheck seen n w then out else [])) ((n + 1) * (10 * limit + 30)) := by
  induction n generalizing seen w with
  | zero =>
    exact Runs.next (by parser_step) (output_run w out seen) (by simp; omega)
  | succ n ih =>
    have hg := gate_run w out n seen
    cases h : scanGate seen w with
    | none =>
      rw [h] at hg
      simp only [loopCheck, h, Bool.false_eq_true, ↓reduceIte]
      refine Runs.next ?_ hg ?_
      · simp [List.replicate_succ, step, cfg, program, popBit, jump]
      · simp only [Nat.add_mul, Nat.one_mul]
        omega
    | some tail =>
      rw [h] at hg
      have htail := scanGate_shorter h
      have hr := ih (seen + 1) tail (by omega) (by omega)
      have hmark : step (atPhase .complete tail (marks n) (marks seen) [] [] out) =
          some (atPhase .loop tail (marks n) (marks (seen + 1)) [] [] out) := by
        simp [List.replicate_succ, step, cfg, program, setMark, jump]
      simp only [loopCheck, h]
      refine Runs.next ?_ (hg.thenRun ((Runs.one hmark).thenRun hr)) ?_
      · simp [List.replicate_succ, step, cfg, program, popBit, jump]
      · simp only [Nat.add_mul, Nat.one_mul]
        omega

private theorem countCheck_step (n : Nat) (w : Word) :
    countCheck n (true :: w) = countCheck (n + 1) w := by
  cases h : readUnary w with
  | none => simp [countCheck, readUnary, h]
  | some p =>
    rcases p with ⟨k, tail⟩
    simp [countCheck, readUnary, h, show n + (k + 1) = n + 1 + k by omega]

private theorem count_run (n limit : Nat) (w out : Word)
    (hn : n + w.length ≤ limit) (ho : out.length ≤ limit) :
    Runs (atPhase .count w (marks n) [] [] [] out)
      (halted (if countCheck n w then out else []))
      (w.length + (limit + 1) * (10 * limit + 30) + (2 * limit + 8)) := by
  induction w generalizing n with
  | nil =>
    simp only [countCheck, readUnary, Bool.false_eq_true, ↓reduceIte]
    refine Runs.next ?_ (reject_run [] (marks n) [] [] [] out) ?_
    · parser_step
    · simp; omega
  | cons b w ih =>
    cases b
    · have hr := loop_run n 0 limit w out (by simp at hn; omega) (by simp at hn; omega) ho
      simp only [countCheck, readUnary, Nat.add_zero]
      refine Runs.next ?_ hr ?_
      · parser_step
      · have h := Nat.mul_le_mul_right (10 * limit + 30) (show n + 1 ≤ limit + 1 by omega)
        omega
    · rw [countCheck_step]
      refine Runs.next ?_ (ih (n + 1) (by simp at hn ⊢; omega)) ?_
      · simp [List.replicate_succ, step, cfg, program, popBit, bit, setMark, jump]
      · simp; omega

private theorem header_run (w out : Word) (limit : Nat)
    (hw : w.length ≤ limit) (ho : out.length ≤ limit) :
    Runs (atPhase .header w [] [] [] [] out)
      (halted (if check w then out else []))
      (w.length + (limit + 1) * (10 * limit + 30) + (2 * limit + 9)) := by
  rcases w with _ | ⟨b, w⟩
  · simp only [check, Bool.false_eq_true, ↓reduceIte]
    refine Runs.next ?_ (reject_run [] [] [] [] [] out) ?_
    · parser_step
    · simp; omega
  cases b
  · simp only [check, Bool.false_eq_true, ↓reduceIte]
    refine Runs.next ?_ (reject_run w [] [] [] [] out) ?_
    · parser_step
    · simp; omega
  · change Runs _ (halted (if countCheck 0 w then out else [])) _
    refine Runs.next ?_ (count_run 0 limit w out (by simp at hw ⊢; omega) ho) ?_
    · parser_step
    · simp; omega

private theorem reverse_run (w r : Word) :
    Runs (atPhase .reverse w [] [] [] r []) (atPhase .duplicate [] [] [] [] (w.reverse ++ r) [])
      (w.length + 1) := by
  induction w generalizing r with
  | nil =>
    apply Runs.one
    parser_step
  | cons b w ih =>
    rw [List.reverse_cons, List.append_assoc]
    refine Runs.next ?_ (ih (b :: r)) ?_
    · parser_step
    · simp; omega

private theorem duplicate_run (r w o : Word) :
    Runs (atPhase .duplicate w [] [] [] r o) (atPhase .header (r.reverse ++ w) [] [] [] [] (r.reverse ++ o))
      (r.length + 1) := by
  induction r generalizing w o with
  | nil =>
    apply Runs.one
    parser_step
  | cons b r ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Runs.next ?_ (ih (b :: w) (b :: o)) ?_
    · parser_step
    · simp; omega

private noncomputable def time : Polynomial Nat :=
  (Polynomial.X + 1) * (Polynomial.C 10 * Polynomial.X + Polynomial.C 30) +
    Polynomial.C 5 * Polynomial.X + Polynomial.C 11

private theorem parser_run (w : Word) :
    Runs (atPhase .reverse w [] [] [] [] []) (halted (if check w then w else []))
      (time.eval w.length) := by
  have h₁ := reverse_run w []
  have h₂ := duplicate_run w.reverse [] []
  have h₃ := header_run w w w.length le_rfl le_rfl
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂
  apply ((h₁.thenRun h₂).thenRun h₃).weaken
  simp only [time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  omega


private theorem checkLast_eq_true (seen : Nat) (w : Word) :
    checkLast seen w = true ↔ ∃ i < seen, readUnary w = some (i, []) := by
  rw [← scanIndex_eq_some]
  unfold checkLast
  rcases scanIndex seen w with (_ | _ | ⟨b, tail⟩) <;> simp

private def boundedFrom (seen : Nat) (gates : List Gate) : Prop :=
  ∀ i : Fin gates.length, (gates[i.val]).bounded (seen + i.val)

private instance (seen : Nat) (gates : List Gate) : Decidable (boundedFrom seen gates) :=
  inferInstanceAs (Decidable (∀ i : Fin gates.length, (gates[i.val]).bounded (seen + i.val)))

private theorem boundedFrom_cons (seen : Nat) (g : Gate) (gates : List Gate) :
    boundedFrom seen (g :: gates) ↔ g.bounded seen ∧ boundedFrom (seen + 1) gates := by
  constructor
  · intro h
    refine ⟨h 0, fun i => ?_⟩
    simpa only [Fin.val_succ, List.getElem_cons_succ,
      show seen + 1 + i.val = seen + (i.val + 1) by omega] using h i.succ
  · rintro ⟨hg, hs⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hg
    · simpa only [Fin.val_succ, List.getElem_cons_succ,
        show seen + 1 + j.val = seen + (j.val + 1) by omega] using hs j

private theorem loopCheck_eq (seen n : Nat) (w : Word) :
    loopCheck seen n w =
      match readList readGate n w with
      | none => false
      | some (gates, rest) => decide (boundedFrom seen gates) && checkLast (seen + n) rest := by
  induction n generalizing seen w with
  | zero => simp [loopCheck, readList, boundedFrom]
  | succ n ih =>
    cases h : readGate w with
    | none => simp [loopCheck, readList, scanGate, h]
    | some p =>
      obtain ⟨g, next⟩ := p
      have hadd : seen + 1 + n = seen + (n + 1) := by omega
      cases hr : readList readGate n next with
      | none => by_cases hg : g.bounded seen <;> simp [loopCheck, readList, scanGate, h, hr, ih, hg]
      | some p =>
        obtain ⟨gates, rest⟩ := p
        by_cases hg : g.bounded seen <;>
          simp [loopCheck, readList, scanGate, h, hr, ih, hg, boundedFrom_cons, hadd]

private theorem check_iff_code (w : Word) : check w = true ↔ ∃ c, encodeCircuit c = w := by
  rw [show (∃ c, encodeCircuit c = w) ↔ ∃ c, decodeCircuit w = some c by
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, (decodeCircuit_exact _ _).mpr hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, (decodeCircuit_exact _ _).mp hc⟩]
  rcases w with _ | ⟨b, rest⟩
  · simp [check, decodeCircuit]
  cases b
  · simp [check, decodeCircuit]
  cases h : readUnary rest with
  | none => simp [check, countCheck, decodeCircuit, h]
  | some p =>
    obtain ⟨n, body⟩ := p
    cases hg : readList readGate n body with
    | none => simp [check, countCheck, decodeCircuit, h, loopCheck_eq, hg]
    | some p =>
      obtain ⟨gates, last⟩ := p
      have hn := readList_length readGate hg
      subst n
      have hb : boundedFrom 0 gates ↔ ∀ i : Fin gates.length,
          (gates[i.val]).bounded i.val := by simp [boundedFrom]
      simp only [check, countCheck, h, Nat.zero_add, loopCheck_eq, hg, Bool.and_eq_true,
        decide_eq_true_eq, hb, checkLast_eq_true]
      cases ho : readUnary last with
      | none => simp [decodeCircuit, h, hg, ho]
      | some p =>
        obtain ⟨out, tail⟩ := p
        cases tail with
        | cons b tail => simp [decodeCircuit, h, hg, ho]
        | nil =>
          by_cases hb' : out < gates.length ∧ ∀ i : Fin gates.length,
              (gates[i.val]).bounded i.val
          · simp [decodeCircuit, h, hg, ho, hb']
          · simp [decodeCircuit, h, hg, ho, hb', and_comm]

private theorem encodedParse_eq (w : Word) :
    encodeParsedCircuit (decodeCircuit w) = if check w then w else [] := by
  cases h : decodeCircuit w with
  | none =>
    have hf : check w = false := by
      cases hc : check w
      · rfl
      · obtain ⟨c, he⟩ := (check_iff_code w).mp hc
        have hs := (decodeCircuit_exact _ _).mpr he
        rw [h] at hs
        contradiction
    simp [encodeParsedCircuit, hf]
  | some c =>
    have hc := (decodeCircuit_exact _ _).mp h
    simp [encodeParsedCircuit, hc, (check_iff_code w).mpr ⟨c, hc⟩]

private abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Phase
  main := .reverse
  σ := Option Bool
  initialState := none
  m := program

private theorem init_eq (w : Word) :
    Turing.initList machine w = atPhase .reverse w [] [] [] [] [] := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (w : Word) : Turing.haltList machine w = halted w := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

theorem parsing_time : ParsingTime := by
  let m : Turing.TM2ComputableInPolyTime id encodeParsedCircuit decodeCircuit :=
    { tm := machine
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := time
      outputsFun := fun w => by
        change StateTransition.EvalsToInTime step
          (Turing.initList machine (w.map id))
          (some (Turing.haltList machine ((encodeParsedCircuit (decodeCircuit w)).map id))) _
        simp only [List.map_id_fun, init_eq, halt_eq, encodedParse_eq]
        exact Classical.choice (parser_run w) }
  exact ⟨m, ⟨fun _ => inferInstanceAs (Fintype Bool)⟩⟩

end Parser

theorem decodeCircuit_polyTime : ParsingTime := Parser.parsing_time


end TopicsUA.CSP.Circuits

namespace TopicsUA.CSP.Tableau.Formula

variable {ι κ : Type}

@[simp] theorem gateCount_map (f : ι → κ) (e : Formula ι) :
    (e.map f).gateCount = e.gateCount := by
  induction e <;> simp_all [map, gateCount]

theorem bounded_mono {m n : Nat} (h : m ≤ n) {e : Formula Nat} (he : e.Bounded m) :
    e.Bounded n := by
  induction e with
  | var i => exact Nat.lt_of_lt_of_le he h
  | constant => trivial
  | not _ ih => exact ih he
  | and _ _ ih ih' => exact ⟨ih he.1, ih' he.2⟩

theorem bounded_map {n : Nat} (f : ι → Nat) (h : ∀ i, f i < n) (e : Formula ι) :
    (e.map f).Bounded n := by
  induction e with
  | var i => exact h i
  | constant => trivial
  | not _ ih => exact ih
  | and _ _ ih ih' => exact ⟨ih, ih'⟩

theorem eval_congr_bounded {limit : Nat} {e : Formula Nat} (he : e.Bounded limit)
    {a b : Nat → Bool} (h : ∀ i < limit, a i = b i) : e.eval a = e.eval b := by
  induction e with
  | var i => exact h i he
  | constant => rfl
  | not p ih => exact congrArg Bool.not (ih he)
  | and p q ih ih' => exact congrArg₂ (· && ·) (ih he.1) (ih' he.2)

theorem gateCount_le_nodeCount (e : Formula ι) : e.gateCount ≤ e.nodeCount := by
  induction e <;> simp_all only [gateCount, nodeCount] <;> omega

end TopicsUA.CSP.Tableau.Formula

namespace TopicsUA.CSP.Circuits.BooleanFormula

open Tableau (Formula)

def ValidGates (gs : List Gate) : Prop :=
  ∀ i : Fin gs.length, (gs[i.val]).bounded i.val

private theorem valid_extend (gs : List Gate) (hg : ValidGates gs)
    (g : Gate) (h : g.bounded gs.length) : ValidGates (gs ++ [g]) := by
  intro i
  have hi := i.isLt
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases hl : i.val < gs.length
  · rw [List.getElem_append_left hl]
    exact hg ⟨i.val, hl⟩
  · have he : i.val = gs.length := by omega
    have hx : (gs ++ [g])[i.val] = g := by
      rw [List.getElem_append_right (by omega)]
      simp [he]
    rw [hx, he]
    exact h

def wire (assignment : Nat → Bool) (gates : List Gate) (i : Nat) : Bool :=
  (gateValues gates assignment)[i]?.getD false

theorem wire_prefix (assignment : Nat → Bool) {gates gates' : List Gate}
    (h : gates <+: gates') {i : Nat} (hi : i < gates.length) :
    wire assignment gates' i = wire assignment gates i := by
  have hv := gateValues_prefix h assignment
  obtain ⟨tail, ht⟩ := hv
  unfold wire
  rw [← ht, List.getElem?_append_left]
  rwa [gateValues_length]

private theorem wire_extend (assignment : Nat → Bool) (gs : List Gate) (g : Gate) :
    wire assignment (gs ++ [g]) gs.length =
      g.eval (assignment gs.length) (wire assignment gs) := by
  have hv := gateValues_length gs assignment
  simp only [wire, gateValues_append, List.foldl_cons, List.foldl_nil, addValue]
  rw [List.getElem?_append_right (by omega), hv, Nat.sub_self]
  rfl

theorem lower_prefix (base : List Gate) (e : Formula Nat) : base <+: (lower base e).1 := by
  induction e generalizing base with
  | var => exact List.prefix_rfl
  | constant => exact List.prefix_append _ _
  | not p ih => exact (ih base).trans (List.prefix_append _ _)
  | and p q ih ih' =>
    exact ((ih base).trans (ih' (lower base p).1)).trans (List.prefix_append _ _)

theorem lower_length (base : List Gate) (e : Formula Nat) :
    (lower base e).1.length = base.length + e.gateCount := by
  induction e generalizing base with
  | var => rfl
  | constant => simp [lower, Formula.gateCount]
  | not p ih => simp [lower, Formula.gateCount, ih, Nat.add_assoc]
  | and p q ih ih' => simp [lower, Formula.gateCount, ih, ih', Nat.add_assoc]

theorem lower_valid (base : List Gate) (e : Formula Nat) (hb : ValidGates base)
    (he : e.Bounded base.length) :
    ValidGates (lower base e).1 ∧ (lower base e).2 < (lower base e).1.length := by
  induction e generalizing base with
  | var => exact ⟨hb, he⟩
  | constant b =>
    exact ⟨valid_extend _ hb _ trivial, by simp [lower]⟩
  | not e ih =>
    obtain ⟨hv, hwire⟩ := ih base hb he
    exact ⟨valid_extend _ hv _ hwire, by simp [lower]⟩
  | and p q ih ih' =>
    obtain ⟨hv, hwire⟩ := ih base hb he.1
    have hp := (lower_prefix base p).length_le
    obtain ⟨hv', hwire'⟩ := ih' (lower base p).1 hv (Formula.bounded_mono hp he.2)
    have hq := (lower_prefix (lower base p).1 q).length_le
    exact ⟨valid_extend _ hv' _ ⟨hwire.trans_le hq, hwire'⟩, by simp [lower]⟩

theorem lower_eval (base : List Gate) (e : Formula Nat) (hb : ValidGates base)
    (he : e.Bounded base.length) (a : Nat → Bool) :
    wire a (lower base e).1 (lower base e).2 = e.eval (wire a base) := by
  induction e generalizing base with
  | var => rfl
  | constant => simp [lower, Formula.eval, wire_extend, Gate.eval]
  | not e ih =>
    simp only [lower, Formula.eval, wire_extend, Gate.eval]
    rw [ih base hb he]
  | and p q ih ih' =>
    have hvalid := lower_valid base p hb he.1
    have hp := lower_prefix base p
    have hq := lower_prefix (lower base p).1 q
    have he' : q.Bounded (lower base p).1.length := Formula.bounded_mono hp.length_le he.2
    have heval := Formula.eval_congr_bounded he.2 (fun _ hi => wire_prefix a hp hi)
    simp only [lower, Formula.eval, wire_extend, Gate.eval]
    rw [wire_prefix a hq hvalid.2, ih base hb he.1, ih' _ hvalid.1 he', heval]

private theorem valid_pad (gs : List Gate) (h : ValidGates gs) (n : Nat) :
    ValidGates (gs ++ List.replicate n (.constant false)) := by
  intro i
  by_cases hi : i.val < gs.length
  · rw [List.getElem_append_left hi]
    exact h ⟨i, hi⟩
  · rw [List.getElem_append_right (by omega), List.getElem_replicate]
    trivial

theorem lowerBlock_length (base : List Gate) (budget : Nat) (e : Formula Nat)
    (h : e.gateCount ≤ budget) :
    (lowerBlock base budget e).length = base.length + budget + 1 := by
  simp only [lowerBlock, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, lower_length]
  omega

theorem lowerBlock_prefix (base : List Gate) (budget : Nat) (e : Formula Nat) :
    base <+: lowerBlock base budget e :=
  (lower_prefix base e).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

theorem lowerBlock_valid (base : List Gate) (budget : Nat) (e : Formula Nat)
    (h : ValidGates base) (hb : e.Bounded base.length) :
    ValidGates (lowerBlock base budget e) := by
  have ⟨hv, hi⟩ := lower_valid base e h hb
  have hi' : (lower base e).2 < ((lower base e).1 ++
        List.replicate (budget - e.gateCount) (Gate.constant false)).length := by
    simp only [List.length_append]
    omega
  unfold lowerBlock
  exact valid_extend _ (valid_pad _ hv _) _ ⟨hi', hi'⟩

theorem lowerBlock_eval (base : List Gate) (budget : Nat) (e : Formula Nat)
    (h : ValidGates base) (hb : e.Bounded base.length) (hc : e.gateCount ≤ budget) (a : Nat → Bool) :
    wire a (lowerBlock base budget e) (base.length + budget) = e.eval (wire a base) := by
  have hi := (lower_valid base e h hb).2
  have hm : ((lower base e).1 ++
      List.replicate (budget - e.gateCount) (Gate.constant false)).length =
        base.length + budget := by
    simp [lower_length]; omega
  rw [← hm]
  simp only [lowerBlock, wire_extend, Gate.eval]
  rw [wire_prefix a (List.prefix_append _ _) hi, Bool.and_self, lower_eval _ _ h hb]

theorem lowerRow_prefix (base : List Gate) (budget : Nat) (formulas : List (Formula Nat)) :
    base <+: lowerRow base budget formulas := by
  induction formulas generalizing base with
  | nil => exact List.prefix_rfl
  | cons e formulas ih => exact (lowerBlock_prefix base budget e).trans (ih _)

theorem lowerRow_length (base : List Gate) (budget : Nat) (formulas : List (Formula Nat))
    (h : ∀ e ∈ formulas, e.gateCount ≤ budget) :
    (lowerRow base budget formulas).length = base.length + formulas.length * (budget + 1) := by
  induction formulas generalizing base with
  | nil => simp [lowerRow]
  | cons e formulas ih =>
    change (lowerRow (lowerBlock base budget e) budget formulas).length = _
    rw [ih _ (fun p hp => h p (by simp [hp])),
      lowerBlock_length _ _ _ (h e (by simp))]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem lowerRow_valid (base : List Gate) (budget : Nat) (formulas : List (Formula Nat))
    (hbase : ValidGates base) (h : ∀ e ∈ formulas, e.Bounded base.length) :
    ValidGates (lowerRow base budget formulas) := by
  induction formulas generalizing base with
  | nil => exact hbase
  | cons e formulas ih =>
    apply ih _ (lowerBlock_valid _ _ _ hbase (h e (by simp)))
    intro p hp
    exact Formula.bounded_mono (lowerBlock_prefix base budget e).length_le (h p (by simp [hp]))

theorem rowOutput_lt (base : List Gate) (budget : Nat) (formulas : List (Formula Nat))
    (h : ∀ e ∈ formulas, e.gateCount ≤ budget) (i : Fin formulas.length) :
    rowOutput base.length budget i.val < (lowerRow base budget formulas).length := by
  rw [lowerRow_length _ _ _ h]
  have hle := Nat.mul_le_mul_right (budget + 1) i.isLt
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hle
  unfold rowOutput
  omega

theorem lowerRow_eval (base : List Gate) (budget : Nat) (formulas : List (Formula Nat))
    (hbase : ValidGates base) (hb : ∀ e ∈ formulas, e.Bounded base.length)
    (hc : ∀ e ∈ formulas, e.gateCount ≤ budget) (a : Nat → Bool) (i : Fin formulas.length) :
    wire a (lowerRow base budget formulas) (rowOutput base.length budget i.val) =
      (formulas[i.val]).eval (wire a base) := by
  induction formulas generalizing base with
  | nil => exact i.elim0
  | cons p ps ih =>
    have hp := hb p (by simp)
    have hc' := hc p (by simp)
    have hlen := lowerBlock_length base budget p hc'
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, rowOutput, Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
      change wire a (lowerRow (lowerBlock base budget p) budget ps) (base.length + budget) =
        p.eval (wire a base)
      rw [wire_prefix a (lowerRow_prefix _ _ _) (by omega), lowerBlock_eval _ _ _ hbase hp hc']
    · have hprefix := lowerBlock_prefix base budget p
      have hb' : ∀ q ∈ ps, q.Bounded (lowerBlock base budget p).length := by
        intro q hq
        exact Formula.bounded_mono hprefix.length_le (hb q (by simp [hq]))
      have hv := lowerBlock_valid base budget p hbase hp
      have hrest : ∀ q ∈ ps, q.gateCount ≤ budget := fun q hq => hc q (by simp [hq])
      have he : rowOutput base.length budget (j.val + 1) =
          rowOutput (lowerBlock base budget p).length budget j.val := by
        simp only [rowOutput, hlen, Nat.add_mul, Nat.one_mul]
        omega
      simp only [he, Fin.val_succ, List.getElem_cons_succ]
      change wire a (lowerRow (lowerBlock base budget p) budget ps) _ = _
      rw [ih _ hv hb' hrest j]
      exact Formula.eval_congr_bounded (hb _ (by simp)) (fun _ hi => wire_prefix a hprefix hi)

end TopicsUA.CSP.Circuits.BooleanFormula

namespace TopicsUA.CSP.Circuits

open Tableau (Formula Schedule)
open BooleanFormula

namespace BooleanFormula

/-- Appending internal gates preserves the positions of all free inputs. -/
def AppendsInternal (base gates : List Gate) : Prop :=
  ∃ suffix, gates = base ++ suffix ∧ Gate.input ∉ suffix

theorem AppendsInternal.refl (base : List Gate) : AppendsInternal base base :=
  ⟨[], by simp⟩

theorem AppendsInternal.trans {a b c : List Gate}
    (hab : AppendsInternal a b) (hbc : AppendsInternal b c) : AppendsInternal a c := by
  obtain ⟨x, rfl, hx⟩ := hab
  obtain ⟨y, rfl, hy⟩ := hbc
  exact ⟨x ++ y, by simp [List.append_assoc, hx, hy]⟩

theorem AppendsInternal.inputAt {a b : List Gate} (h : AppendsInternal a b) (i : Nat) :
    b[i]? = some Gate.input ↔ a[i]? = some Gate.input := by
  obtain ⟨suffix, rfl, hn⟩ := h
  by_cases hi : i < a.length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    refine ⟨fun h => (hn (List.mem_of_getElem? h)).elim, fun h => by contradiction⟩

theorem lower_appendsInternal (base : List Gate) (e : Formula Nat) :
    AppendsInternal base (lower base e).1 := by
  induction e generalizing base with
  | var => exact .refl _
  | constant b => exact ⟨[.constant b], rfl, by simp⟩
  | not p ih =>
    exact (ih base).trans ⟨[.not (lower base p).2], rfl, by simp⟩
  | and p q ih ih' =>
    exact ((ih base).trans (ih' (lower base p).1)).trans
      ⟨[.and (lower base p).2 (lower (lower base p).1 q).2], rfl, by simp⟩

theorem lowerBlock_appendsInternal (base : List Gate) (budget : Nat) (e : Formula Nat) :
    AppendsInternal base (lowerBlock base budget e) := by
  apply (lower_appendsInternal base e).trans
  refine ⟨List.replicate (budget - e.gateCount) (.constant false) ++
    [.and (lower base e).2 (lower base e).2], ?_, ?_⟩
  · simp [lowerBlock, List.append_assoc]
  · simp

theorem lowerRow_appendsInternal (base : List Gate) (budget : Nat) (formulas : List (Formula Nat)) :
    AppendsInternal base (lowerRow base budget formulas) := by
  induction formulas generalizing base with
  | nil => exact .refl _
  | cons f fs ih => exact (lowerBlock_appendsInternal base budget f).trans (ih _)

end BooleanFormula

namespace ScheduleLowering

variable {inputs width n : Nat}

@[simp] theorem inputGates_length (n : Nat) : (inputGates n).length = n := by
  simp [inputGates]

theorem inputGates_valid (n : Nat) : ValidGates (inputGates n) := by
  intro i
  unfold inputGates
  rw [List.getElem_replicate]
  trivial

theorem inputGates_eval (a : Nat → Bool) (i : Fin n) :
    wire a (inputGates n) i.val = a i.val := by
  have h := gateValues_at (inputGates n) a ⟨i.val, by simp⟩
  simp only [inputGates, List.getElem_replicate, Gate.eval] at h
  exact h

theorem emitLayer_prefix {α : Type} (gs : List Gate) (budget : Nat) (address : α → Nat)
    (formulas : Fin width → Formula α) : gs <+: emitLayer gs budget address formulas :=
  lowerRow_prefix _ _ _

theorem emitLayer_length {α : Type} (gs : List Gate) (budget : Nat) (address : α → Nat)
    (formulas : Fin width → Formula α) (hs : ∀ i, (formulas i).gateCount ≤ budget) :
    (emitLayer gs budget address formulas).length = gs.length + width * (budget + 1) := by
  unfold emitLayer
  rw [lowerRow_length]
  · simp
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    simpa using hs i

theorem emitLayer_valid {α : Type} (gs : List Gate) (budget : Nat) (address : α → Nat)
    (formulas : Fin width → Formula α) (hgs : ValidGates gs) (hi : ∀ i, address i < gs.length) :
    ValidGates (emitLayer gs budget address formulas) := by
  apply lowerRow_valid _ _ _ hgs
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact Formula.bounded_map address hi (formulas i)

theorem emitLayer_eval {α : Type} (gs : List Gate) (budget : Nat) (address : α → Nat)
    (formulas : Fin width → Formula α) (hgs : ValidGates gs) (hi : ∀ i, address i < gs.length)
    (hs : ∀ i, (formulas i).gateCount ≤ budget) (a : Nat → Bool) (i : Fin width) :
    wire a (emitLayer gs budget address formulas) (rowOutput gs.length budget i.val) =
      (formulas i).eval (wire a gs ∘ address) := by
  let es := List.ofFn fun i => (formulas i).map address
  have hb : ∀ e ∈ es, e.Bounded gs.length := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact Formula.bounded_map address hi (formulas j)
  have hc : ∀ e ∈ es, e.gateCount ≤ budget := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    simpa using hs j
  simpa [es, emitLayer] using
    lowerRow_eval gs budget es hgs hb hc a ⟨i.val, by simp [es]⟩

variable (s : Schedule inputs) (budget : Nat)

@[simp] theorem frameGates_length (h : Fits s budget) (r : Nat) :
    (frameGates s budget r).length = rowStart s budget (r + 1) := by
  induction r with
  | zero => simp [frameGates, emitLayer_length, h.1, rowStart]
  | succ r ih =>
    rw [frameGates, emitLayer_length _ _ _ _ h.2.1, ih]
    simp only [rowStart, Nat.add_mul, Nat.one_mul]
    omega

theorem slotWire_lt (h : Fits s budget) (r : Nat) (i : Fin s.width) :
    slotWire s budget r i < (frameGates s budget r).length := by
  have hmul := Nat.mul_le_mul_right (budget + 1) i.isLt
  rw [frameGates_length _ _ h, slotWire, rowOutput, rowStart, rowStart, Nat.add_mul]
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem frameGates_inputPrefix (r : Nat) : inputGates inputs <+: frameGates s budget r := by
  induction r with
  | zero => exact emitLayer_prefix ..
  | succ r ih => exact ih.trans (emitLayer_prefix ..)

theorem frameGates_valid (h : Fits s budget) (r : Nat) : ValidGates (frameGates s budget r) := by
  induction r with
  | zero =>
    exact emitLayer_valid _ _ _ _ (inputGates_valid _) (fun i => by simp)
  | succ r ih => exact emitLayer_valid _ _ _ _ ih (slotWire_lt s budget h r)

theorem frameGates_eval (h : Fits s budget) (a : Nat → Bool) (r : Nat) (i : Fin s.width) :
    wire a (frameGates s budget r) (slotWire s budget r i) =
      s.values (fun i => a i.val) r i := by
  induction r generalizing i with
  | zero =>
    have he := emitLayer_eval (inputGates inputs) budget Fin.val s.initial (inputGates_valid _)
      (fun j => by simp) h.1 a i
    simp only [inputGates_length] at he
    simp only [frameGates, slotWire, rowStart, Nat.zero_mul, Nat.add_zero, Schedule.values]
    rw [he]
    apply congrArg (fun f => (s.initial i).eval f)
    funext j
    exact inputGates_eval a j
  | succ r ih =>
    have he := emitLayer_eval _ budget _ s.transition (frameGates_valid s budget h r)
      (slotWire_lt s budget h r) h.2.1 a i
    rw [frameGates_length _ _ h] at he
    change wire a (emitLayer (frameGates s budget r) budget (slotWire s budget r) s.transition)
      (rowOutput (rowStart s budget (r + 1)) budget i.val) = (s.transition i).eval _
    rw [he]
    apply congrArg (fun f => (s.transition i).eval f)
    funext j
    exact ih j

theorem outputRef_lt (h : Fits s budget) (i : Tableau.Reference inputs s.width) :
    outputRef s budget i < (frameGates s budget s.steps).length := by
  cases i with
  | inl i =>
    exact i.isLt.trans_le (by simpa using (frameGates_inputPrefix s budget s.steps).length_le)
  | inr i => exact slotWire_lt s budget h s.steps i

def circuit (h : Fits s budget) : Circuit where
  gates := lowerBlock (frameGates s budget s.steps) budget (s.output.map (outputRef s budget))
  output := rowStart s budget (s.steps + 1) + budget
  output_lt := by
    rw [lowerBlock_length _ _ _ (by simpa using h.2.2), frameGates_length _ _ h]
    omega
  bounded := lowerBlock_valid _ _ _ (frameGates_valid s budget h _) <|
    Formula.bounded_map _ (outputRef_lt s budget h) s.output

theorem circuit_length (h : Fits s budget) :
    (circuit s budget h).gates.length = rowStart s budget (s.steps + 1) + (budget + 1) := by
  change (lowerBlock _ _ _).length = _
  rw [lowerBlock_length _ _ _ (by simpa using h.2.2), frameGates_length _ _ h, Nat.add_assoc]

theorem circuit_eval (h : Fits s budget) (a : Nat → Bool) :
    evaluate (circuit s budget h) a = s.evaluate (fun i => a i.val) := by
  change wire a _ (rowStart s budget (s.steps + 1) + budget) = _
  rw [← frameGates_length _ _ h]
  change wire a (lowerBlock (frameGates s budget s.steps) budget (s.output.map (outputRef s budget)))
    ((frameGates s budget s.steps).length + budget) = _
  rw [lowerBlock_eval _ _ _ (frameGates_valid s budget h _)
    (Formula.bounded_map _ (outputRef_lt s budget h) s.output) (by simpa using h.2.2),
    Formula.eval_map]
  unfold Schedule.evaluate
  apply congrArg (fun f => s.output.eval f)
  funext i
  cases i with
  | inl i =>
    exact (wire_prefix a (frameGates_inputPrefix s budget s.steps) (by change i.val < _; simp)).trans
      (inputGates_eval a i)
  | inr i => exact frameGates_eval s budget h a s.steps i

theorem frameGates_appendsInternal (r : Nat) :
    AppendsInternal (inputGates inputs) (frameGates s budget r) := by
  induction r with
  | zero => exact lowerRow_appendsInternal _ _ _
  | succ r ih => exact ih.trans (lowerRow_appendsInternal _ _ _)

theorem circuit_inputs (h : Fits s budget) (i : Nat) :
    (circuit s budget h).gates[i]? = some Gate.input ↔ i < inputs := by
  have hd : AppendsInternal (inputGates inputs) (circuit s budget h).gates :=
    (frameGates_appendsInternal s budget s.steps).trans (lowerBlock_appendsInternal _ _ _)
  rw [hd.inputAt]
  by_cases hi : i < inputs
  · simp [inputGates, hi]
  · simp [inputGates, hi]

end ScheduleLowering

namespace VerifierAssembly

open Turing ScheduleLowering

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
variable [∀ k, Fintype (m.tm.Γ k)]

def TransitionBudget (cap : Nat) : Prop :=
  ∀ window (i : Fin (Tableau.registerCount m.tm window)),
    (Tableau.VerifierBuilder.transitionRow m window i).nodeCount ≤ cap

theorem exists_transitionBudget : ∃ cap, TransitionBudget m cap :=
  Tableau.VerifierBuilder.transitionRow_size m

def budget (q : Polynomial Nat) (cap : Nat) (w : Word) : Nat :=
  4 * q.eval w.length + 25 + cap

theorem tableau_fits (q : Polynomial Nat) (cap : Nat) (hc : TransitionBudget m cap) (w : Word) :
    Fits (Tableau.VerifierBuilder.build m q w) (budget q cap w) := by
  let b := q.eval w.length
  let window := (Tableau.stackWindow m.tm m.time q).eval w.length
  have hinit := Tableau.VerifierBuilder.initialRow_size m b w window
  have hfinal := Tableau.VerifierBuilder.outputRow_size m b window
    (Tableau.VerifierBuilder.stackWindow_positive m q w.length)
  refine ⟨fun i => (Formula.gateCount_le_nodeCount _).trans ?_,
    fun i => (Formula.gateCount_le_nodeCount _).trans ?_,
    (Formula.gateCount_le_nodeCount _).trans ?_⟩
  · exact (hinit i).trans (Nat.le_add_right _ _)
  · exact (hc window i).trans (Nat.le_add_left _ _)
  · exact hfinal.trans (Nat.le_add_right _ _)

noncomputable def build (q : Polynomial Nat) (cap : Nat) (hc : TransitionBudget m cap)
    (w : Word) : Circuit :=
  circuit (Tableau.VerifierBuilder.build m q w) (budget q cap w) (tableau_fits m q cap hc w)

private theorem padding_extend (b : Nat) (a : Nat → Bool) :
    Tableau.paddedCertificate b (Tableau.extend (fun i : Fin (2 * b + 1) => a i.val)) =
      paddedCertificate b a := by
  have hm : (fun i : Fin (b + 1) =>
      Tableau.extend (fun j : Fin (2 * b + 1) => a j.val) i.val) = fun i => a i.val := by
    funext i
    have hi := i.isLt
    simp [Tableau.extend, show i.val < 2 * b + 1 by omega]
  have hp : (fun i : Fin b =>
      Tableau.extend (fun j : Fin (2 * b + 1) => a j.val) (b + 1 + i.val)) =
      fun i => a (b + 1 + i.val) := by
    funext i
    have hi := i.isLt
    simp [Tableau.extend, show b + 1 + i.val < 2 * b + 1 by omega]
  simp only [Tableau.paddedCertificate, Tableau.markers, Tableau.payload, hm, hp, paddedCertificate]

theorem build_simulates (q : Polynomial Nat) (cap : Nat) (hc : TransitionBudget m cap) :
    VerifierCircuitSpec.SimulatesVerifier q verify (build m q cap hc) := by
  intro w a
  change evaluate (circuit _ _ _) a = _
  rw [circuit_eval, Tableau.VerifierBuilder.build_correct]
  unfold Tableau.expectedOutput
  change (match Tableau.paddedCertificate (q.eval w.length)
    (Tableau.extend (fun i : Fin (2 * q.eval w.length + 1) => a i.val)) with
    | none => false
    | some cert => verify (pairWords w cert)) = _
  rw [padding_extend]
  cases paddedCertificate (q.eval w.length) a <;> rfl

theorem build_inputs (q : Polynomial Nat) (cap : Nat) (hc : TransitionBudget m cap) :
    VerifierCircuitSpec.HasCertificateInputs q (build m q cap hc) := by
  intro w i
  exact circuit_inputs _ _ _ i


theorem build_lowers (q : Polynomial Nat) (cap : Nat) (hc : TransitionBudget m cap) :
    VerifierCircuitSpec.LowersVerifier q verify (build m q cap hc) := by
  let alphabets : ∀ k, Fintype (m.tm.Γ k) := fun k => inferInstance
  obtain ⟨compiler⟩ := Tableau.verifierTableau q verify m alphabets
  let p := Polynomial.C 4 * q + Polynomial.C (25 + cap)
  refine ⟨m, alphabets, p, compiler, fun w => ?_⟩
  have h : p.eval w.length = budget q cap w := by simp [p, budget, Nat.add_assoc]
  rw [compiler.build_eq w, h]
  exact ⟨tableau_fits m q cap hc w, rfl, rfl⟩

theorem build_size (q : Polynomial Nat) (cap : Nat) (hc : TransitionBudget m cap) :
    VerifierCircuitSpec.HasPolynomialSize (build m q cap hc) := by
  obtain ⟨p, hp⟩ := Tableau.VerifierBuilder.build_polynomial m q
  let k := Polynomial.C 4 * q + Polynomial.C (26 + cap)
  let g := p + (p * p + 1) * k
  refine ⟨Polynomial.C 2 * g * g + Polynomial.C 5 * g + Polynomial.C 2, fun w => ?_⟩
  let s := Tableau.VerifierBuilder.build m q w
  have hg : (build m q cap hc w).gates.length ≤ g.eval w.length := by
    have ⟨hw, _, hd, _, hi⟩ := hp w
    have hj : s.steps + 1 ≤ p.eval w.length := (Nat.le_succ _).trans hd
    have hk : k.eval w.length = budget q cap w + 1 := by
      simp [k, budget]; omega
    change (circuit s _ _).gates.length ≤ _
    rw [circuit_length, rowStart]
    simp only [g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hk]
    calc
      _ = Tableau.inputCount q w + ((s.steps + 1) * s.width + 1) * (budget q cap w + 1) := by
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add hi (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.mul_le_mul hj hw) _))
  refine (encodeCircuit_size (build m q cap hc w)).2.trans ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hg) hg)
    (Nat.mul_le_mul_left 5 hg)) _

end VerifierAssembly

namespace Emitter

open EmitterSpec
open Function (update)

/-- Structured blocks expand into finite control flow. A loop consumes one
symbol from its designated counter at each iteration. -/
inductive Block (R : Type) where
  | skip
  | action (op : Action R)
  | seq (first second : Block R)
  | inspect (r : R) (remove : Bool) (empty zero one : Block R)
  | loop (r : R) (body : Block R)

namespace Block

variable {R L : Type}

def Label : Block R → Type
  | .skip | .action _ => Unit
  | .seq p q => p.Label ⊕ q.Label
  | .inspect _ _ e z o => Unit ⊕ (e.Label ⊕ (z.Label ⊕ o.Label))
  | .loop _ body => Unit ⊕ body.Label

noncomputable instance (b : Block R) : Fintype b.Label := by
  induction b with
  | skip => exact inferInstanceAs (Fintype Unit)
  | action _ => exact inferInstanceAs (Fintype Unit)
  | seq p q ihp ihq =>
    haveI := ihp
    haveI := ihq
    exact inferInstanceAs (Fintype (p.Label ⊕ q.Label))
  | inspect _ _ e z o ihe ihz iho =>
    haveI := ihe
    haveI := ihz
    haveI := iho
    exact inferInstanceAs (Fintype (Unit ⊕ (e.Label ⊕ (z.Label ⊕ o.Label))))
  | loop _ b ih =>
    haveI := ih
    exact inferInstanceAs (Fintype (Unit ⊕ b.Label))

def entry : (b : Block R) → b.Label
  | .skip | .action _ => ()
  | .seq p _ => .inl p.entry
  | .inspect .. | .loop .. => .inl ()

def code : (b : Block R) → (b.Label → L) → L → b.Label → Instruction R L
  | .skip, _, done, _ => .jump done
  | .action a, _, done, _ => .act a done
  | .seq p q, emb, _, .inl pc => p.code (emb ∘ Sum.inl) (emb (.inr q.entry)) pc
  | .seq _ q, emb, done, .inr pc => q.code (emb ∘ Sum.inr) done pc
  | .inspect r remove e z o, emb, _, .inl _ =>
    .inspect r remove (emb (.inr (.inl e.entry))) (emb (.inr (.inr (.inl z.entry))))
      (emb (.inr (.inr (.inr o.entry))))
  | .inspect _ _ e _ _, emb, done, .inr (.inl pc) =>
    e.code (fun j => emb (.inr (.inl j))) done pc
  | .inspect _ _ _ z _, emb, done, .inr (.inr (.inl pc)) =>
    z.code (fun j => emb (.inr (.inr (.inl j)))) done pc
  | .inspect _ _ _ _ o, emb, done, .inr (.inr (.inr pc)) =>
    o.code (fun j => emb (.inr (.inr (.inr j)))) done pc
  | .loop r body, emb, done, .inl _ =>
    .inspect r true done (emb (.inr body.entry)) (emb (.inr body.entry))
  | .loop _ body, emb, _, .inr pc => body.code (emb ∘ Sum.inr) (emb (.inl ())) pc

def program (b : Block R) (input output : R) : Program R (b.Label ⊕ Unit) where
  entry := .inl b.entry
  input := input
  output := output
  code
    | .inl l => b.code Sum.inl (.inr ()) l
    | .inr _ => .halt

variable [DecidableEq R]

def inspectRegs (r : R) (remove : Bool) (s : Registers R) : Registers R :=
  if remove then update s r (s r).tail else s

inductive Runs : Block R → Registers R → Registers R → Nat → Prop where
  | skip (s) : Runs .skip s s 1
  | action (a) (s) : Runs (.action a) s (a.apply s) (a.cost s)
  | seq {p q s t u k l} : Runs p s t k → Runs q t u l → Runs (.seq p q) s u (k + l)
  | empty {r remove e z o s t k} (h : (s r).head? = none) :
      Runs e (inspectRegs r remove s) t k → Runs (.inspect r remove e z o) s t (1 + k)
  | zero {r remove e z o s t k} (h : (s r).head? = some false) :
      Runs z (inspectRegs r remove s) t k → Runs (.inspect r remove e z o) s t (1 + k)
  | one {r remove e z o s t k} (h : (s r).head? = some true) :
      Runs o (inspectRegs r remove s) t k → Runs (.inspect r remove e z o) s t (1 + k)
  | loop_empty {r b s} (h : s r = []) :
      Runs (.loop r b) s s 1
  | loop_next {r b s t u k l} {bit : Bool} (h : (s r).head? = some bit) :
      Runs b (inspectRegs r true s) t k →
      Runs (.loop r b) t u l → Runs (.loop r b) s u (1 + (k + l))

theorem Runs.sound {b : Block R} {s t : Registers R} {k : Nat} (h : Runs b s t k)
    (p : Program R L) (emb : b.Label → L) (done : L)
    (hp : ∀ pc, p.code (emb pc) = b.code emb done pc) :
    Path p ⟨emb b.entry, s⟩ ⟨done, t⟩ k := by
  induction h generalizing done with
  | skip =>
    exact .step (by simp [entry, transition, hp (), code]) (.refl _)
  | action a s =>
    refine Path.step (c' := ⟨done, a.apply s⟩) ?_ (.refl _)
    simp only [entry, transition, hp (), code]
    cases a <;> rfl
  | @seq p₁ p₂ s t u k l _ _ ih₁ ih₂ =>
    exact CircuitEmitterMachine.path_trans
      (ih₁ (emb ∘ Sum.inl) (emb (.inr p₂.entry)) (fun pc => hp (.inl pc)))
      (ih₂ (emb ∘ Sum.inr) done (fun pc => hp (.inr pc)))
  | @empty r remove e z o s t k hs _ ih =>
    exact .step (by simp [entry, transition, hp (.inl ()), code, hs, select, inspectRegs])
      (ih (fun pc => emb (.inr (.inl pc))) done (fun pc => hp (.inr (.inl pc))))
  | @zero r remove e z o s t k hs _ ih =>
    exact .step (by simp [entry, transition, hp (.inl ()), code, hs, select, inspectRegs])
      (ih (fun pc => emb (.inr (.inr (.inl pc)))) done (fun pc => hp (.inr (.inr (.inl pc)))))
  | @one r remove e z o s t k hs _ ih =>
    exact .step (by simp [entry, transition, hp (.inl ()), code, hs, select, inspectRegs])
      (ih (fun pc => emb (.inr (.inr (.inr pc)))) done (fun pc => hp (.inr (.inr (.inr pc)))))
  | @loop_empty r b s hs =>
    exact .step (by simp [entry, transition, hp (.inl ()), code, hs, select]) (.refl _)
  | @loop_next r b s t u k l bit hs _ _ ih₁ ih₂ =>
    refine Path.step (c' := ⟨emb (.inr b.entry), inspectRegs r true s⟩) ?_ ?_
    · cases bit <;> simp [entry, transition, hp (.inl ()), code, hs, select, inspectRegs]
    · exact CircuitEmitterMachine.path_trans
        (ih₁ (emb ∘ Sum.inr) (emb (.inl ())) (fun pc => hp (.inr pc))) (ih₂ emb done hp)

def actions : List (Action R) → Block R
  | [] => .skip
  | a :: as => .seq (.action a) (actions as)

theorem runs_actions (s : Registers R) (ops : List (Action R)) :
    Runs (actions ops) s (runActions s ops) (actionsCost s ops + 1) := by
  induction ops generalizing s with
  | nil => exact .skip _
  | cons op ops ih =>
    simp only [actions, CircuitEmitterMachine.runActions_cons, actionsCost, Nat.add_assoc]
    exact .seq (.action _ _) (ih _)

def RunsWithin (b : Block R) (s t : Registers R) (cost : Nat) : Prop :=
  ∃ k ≤ cost, Runs b s t k

theorem RunsWithin.seq {p q : Block R} {s t u : Registers R} {k l : Nat}
    (hp : RunsWithin p s t k) (hq : RunsWithin q t u l) :
    RunsWithin (.seq p q) s u (k + l) := by
  obtain ⟨i, hi, hp⟩ := hp
  obtain ⟨j, hj, hq⟩ := hq
  exact ⟨i + j, Nat.add_le_add hi hj, .seq hp hq⟩

theorem RunsWithin.weaken {b : Block R} {s t : Registers R} {k l : Nat}
    (h : RunsWithin b s t k) (hle : k ≤ l) : RunsWithin b s t l := by
  obtain ⟨i, hi, hr⟩ := h
  exact ⟨i, hi.trans hle, hr⟩

/-- A counted loop preserves its invariant from one remaining length to the
next. Body correctness and its cost can be stated on this invariant. -/
theorem runs_loop (r : R) (body : Block R) (I : Nat → Registers R → Prop) (cost : Nat)
    (step : ∀ n s, I (n + 1) s → (s r).length = n + 1 →
      ∃ t, I n t ∧ (t r).length = n ∧ RunsWithin body (inspectRegs r true s) t cost)
    (n : Nat) (s : Registers R) (hs : I n s) (hlen : (s r).length = n) :
    ∃ t, I 0 t ∧ t r = [] ∧ RunsWithin (.loop r body) s t (n * (cost + 1) + 1) := by
  induction n generalizing s with
  | zero =>
    have hempty := List.length_eq_zero_iff.mp hlen
    exact ⟨s, hs, hempty, 1, by simp, .loop_empty hempty⟩
  | succ n ih =>
    obtain ⟨u, hu, huLen, k, hk, hkRun⟩ := step n s hs hlen
    obtain ⟨t, ht, htEmpty, l, hl, hlRun⟩ := ih u hu huLen
    have hbit : ∃ bit, (s r).head? = some bit := by
      cases hw : s r with
      | nil => simp [hw] at hlen
      | cons bit tail => exact ⟨bit, rfl⟩
    obtain ⟨bit, hbit⟩ := hbit
    refine ⟨t, ht, htEmpty, 1 + (k + l), ?_, .loop_next hbit hkRun hlRun⟩
    rw [Nat.succ_mul]
    omega

theorem polyTime_of_runs [Fintype R] (b : Block R) (input output : R) (f : Word → Word)
    (time size : Polynomial Nat)
    (h : ∀ w, ∃ t,
      RunsWithin b (initial (b.program input output) w).regs t (time.eval w.length) ∧
        t output = f w ∧ ∀ r, (t r).length ≤ size.eval w.length) :
    PolyTime id id f := by
  let p := b.program input output
  apply CircuitEmitterMachine.polyTime_of_execution p f
    (time + Polynomial.C 2 + Polynomial.C (Fintype.card R) * (size + 1))
  intro w
  obtain ⟨t, ⟨k, hk, hr⟩, hf, hsize⟩ := h w
  have path : Path p (initial p w) ⟨Sum.inr (), t⟩ k :=
    hr.sound p Sum.inl (.inr ()) (fun _ => rfl)
  have done : Execution p ⟨Sum.inr (), t⟩ (f w) (cleanupCost output t) := by
    rw [← hf]
    exact .halt rfl
  refine ⟨k + cleanupCost output t, ?_, CircuitEmitterMachine.path_execution path done⟩
  have hcleanup : cleanupCost output t ≤ 2 + Fintype.card R * (size.eval w.length + 1) := by
    unfold cleanupCost
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _r ∈ Finset.univ.erase output, (size.eval w.length + 1) :=
        Finset.sum_le_sum fun r _ => Nat.add_le_add_right (hsize r) _
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans
          (Nat.le_of_eq Finset.card_univ))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
  omega

end Block
end Emitter

namespace Layout

/-- The numerical parameters available while emitting a row. -/
structure Parameters (R : Type) where
  input : Word
  number : R → Nat

inductive Number (R : Type) where
  | literal (n : Nat)
  | variable (r : R)
  | length
  | add (left right : Number R)
  | sub (left right : Number R)
  | mul (left right : Number R)

namespace Number

variable {R : Type}

def eval (p : Parameters R) : Number R → Nat
  | .literal n => n
  | .variable r => p.number r
  | .length => p.input.length
  | .add a b => eval p a + eval p b
  | .sub a b => eval p a - eval p b
  | .mul a b => eval p a * eval p b

instance : Add (Number R) := ⟨.add⟩
instance : Sub (Number R) := ⟨.sub⟩
instance : Mul (Number R) := ⟨.mul⟩
instance (n : Nat) : OfNat (Number R) n := ⟨.literal n⟩

@[simp] theorem eval_add (p : Parameters R) (a b : Number R) :
    (a + b).eval p = a.eval p + b.eval p := rfl
@[simp] theorem eval_sub (p : Parameters R) (a b : Number R) :
    (a - b).eval p = a.eval p - b.eval p := rfl
@[simp] theorem eval_mul (p : Parameters R) (a b : Number R) :
    (a * b).eval p = a.eval p * b.eval p := rfl
@[simp] theorem eval_literal (p : Parameters R) (n : Nat) :
    (.literal n : Number R).eval p = n := rfl
@[simp] theorem eval_numeral (p : Parameters R) (n : Nat) :
    (OfNat.ofNat n : Number R).eval p = n := rfl

@[simp] theorem eval_zero (p : Parameters R) : (0 : Number R).eval p = 0 := rfl
@[simp] theorem eval_one (p : Parameters R) : (1 : Number R).eval p = 1 := rfl

/-- A fixed polynomial can be written as a finite arithmetic expression. -/
theorem polynomial (p : Polynomial Nat) (x : Number R) :
    ∃ n : Number R, ∀ e, n.eval e = p.eval (x.eval e) := by
  have hpow (k : Nat) : ∃ n : Number R, ∀ e, n.eval e = x.eval e ^ k := by
    induction k with
    | zero => exact ⟨.literal 1, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n * x, fun e => by simp [hn, pow_succ]⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by simp [ha, hb]⟩
  | monomial k c =>
    obtain ⟨n, hn⟩ := hpow k
    exact ⟨.literal c * n, by simp [hn, Polynomial.eval_monomial]⟩

end Number

inductive Test (R : Type) where
  | equal (a b : Number R)
  | less (a b : Number R)
  | inputBit (i : Number R)

def Test.eval {R : Type} (p : Parameters R) : Test R → Bool
  | .equal a b => decide (a.eval p = b.eval p)
  | .less a b => decide (a.eval p < b.eval p)
  | .inputBit i => p.input[i.eval p]?.getD false

/-- A finite description of a family of formulas. Tests use only input data
and numerical parameters of the emitter. The flag conjunction is the only
variable-sized formula pattern needed within a slot. -/
inductive Template (R : Type) where
  | var (i : Number R)
  | constant (b : Bool)
  | not (e : Template R)
  | and (left right : Template R)
  | branch (p : Test R) (yes no : Template R)
  | flags (count : Number R)

namespace Template

variable {R : Type}

def eval (p : Parameters R) : Template R → Formula Nat
  | .var i => .var (i.eval p)
  | .constant b => .constant b
  | .not x => .not (eval p x)
  | .and x y => .and (eval p x) (eval p y)
  | .branch test yes no => if test.eval p then eval p yes else eval p no
  | .flags n => Tableau.CertificateSignals.flagPrefix (n.eval p)

def or (p q : Template R) : Template R := .not (.and (.not p) (.not q))

def select (b p q : Template R) : Template R :=
  (Template.and b p).or (Template.and (.not b) q)

def any : List (Template R) → Template R
  | [] => .constant false
  | p :: ps => p.or (any ps)

@[simp] theorem eval_or (e : Parameters R) (p q : Template R) :
    (p.or q).eval e = (p.eval e).or (q.eval e) := rfl

@[simp] theorem eval_select (e : Parameters R) (b p q : Template R) :
    (select b p q).eval e = Formula.select (b.eval e) (p.eval e) (q.eval e) := rfl

theorem eval_any (e : Parameters R) (xs : List (Template R)) :
    (any xs).eval e = Formula.any (xs.map (eval e)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg ((x.eval e).or) ih

end Template

def Uniform {R : Type} (f : Parameters R → Formula Nat) : Prop :=
  ∃ t : Template R, ∀ e, t.eval e = f e

namespace Uniform

variable {R : Type}

theorem constant (b : Bool) : Uniform (R := R) fun _ => .constant b :=
  ⟨.constant b, fun _ => rfl⟩

theorem var (i : Number R) : Uniform fun e => .var (i.eval e) :=
  ⟨.var i, fun _ => rfl⟩

theorem not {f : Parameters R → Formula Nat} (h : Uniform f) :
    Uniform fun e => .not (f e) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨.not t, fun e => congrArg Formula.not (ht e)⟩

theorem and {f g : Parameters R → Formula Nat} (hf : Uniform f) (hg : Uniform g) :
    Uniform fun e => .and (f e) (g e) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨.and t u, fun e => congrArg₂ Formula.and (ht e) (hu e)⟩

theorem select {f g h : Parameters R → Formula Nat} (hf : Uniform f) (hg : Uniform g)
    (hh : Uniform h) : Uniform fun e => Formula.select (f e) (g e) (h e) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := hh
  exact ⟨.select t u v, fun e => by rw [Template.eval_select, ht, hu, hv]⟩

theorem any {α : Type} (xs : List α) {f : α → Parameters R → Formula Nat}
    (h : ∀ x ∈ xs, Uniform (f x)) : Uniform fun e => Formula.any (xs.map (fun x => f x e)) := by
  induction xs with
  | nil => exact constant false
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := h x (by simp)
    obtain ⟨u, hu⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨t.or u, by simp [ht, hu, Formula.any]⟩

theorem congr {f g : Parameters R → Formula Nat} (hf : Uniform f) (h : ∀ e, f e = g e) :
    Uniform g := ⟨hf.choose, fun e => (hf.choose_spec e).trans (h e)⟩

end Uniform
section Transition

open Tableau.SymbolicStep
open Function (update_of_ne update_self)

variable {R K : Type} {Γ : K → Type} {Λ σ : Type}
variable [DecidableEq K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

def SignalUniform {α : Type} (signal : Parameters R → Signal Nat α) : Prop :=
  ∀ a, Uniform fun e => signal e a

def CellsUniform (width : Number R) (cells : ∀ e : Parameters R,
    SignalCells Nat Γ (width.eval e)) : Prop :=
  ∀ (k : K) (i : Number R) (a : Option (Γ k)), ∃ t : Template R,
    ∀ e (hi : i.eval e < width.eval e), t.eval e = cells e k ⟨i.eval e, hi⟩ a

def FrameUniform (width : Number R) (frame : ∀ e : Parameters R,
    SymbolicFrame Nat Γ Λ σ (width.eval e)) : Prop :=
  SignalUniform (fun e => (frame e).label) ∧ SignalUniform (fun e => (frame e).control) ∧
    CellsUniform width (fun e => (frame e).cells)

private theorem constant_uniform {α : Type} [DecidableEq α] (a : α) :
    SignalUniform (R := R) fun _ => constant a :=
  fun b => Uniform.constant (decide (b = a))

private theorem map_uniform {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    {x : Parameters R → Signal Nat α} (h : SignalUniform x) :
    SignalUniform fun e => map f (x e) := by
  intro b
  apply Uniform.any
  intro a _
  exact (h a).and (Uniform.constant (decide (b = f a)))

private theorem map₂_uniform {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → γ) {x : Parameters R → Signal Nat α} {y : Parameters R → Signal Nat β}
    (hx : SignalUniform x) (hy : SignalUniform y) :
    SignalUniform fun e => map₂ f (x e) (y e) :=
  map_uniform (fun p : α × β => f p.1 p.2) (fun p => (hx p.1).and (hy p.2))

private theorem multiplex_uniform {α β : Type} [Fintype α]
    {key : Parameters R → Signal Nat α} {table : Parameters R → α → Signal Nat β}
    (hk : SignalUniform key) (ht : ∀ a, SignalUniform fun e => table e a) :
    SignalUniform fun e => multiplex (key e) (table e) := by
  intro b
  apply Uniform.any
  intro a _
  exact (hk a).and (ht a b)

variable {width : Number R} {cells : ∀ e : Parameters R, SignalCells Nat Γ (width.eval e)}

omit [DecidableEq K] [∀ k, Fintype (Γ k)] in
private theorem head_uniform (hc : CellsUniform width cells) (k : K) :
    SignalUniform fun e => readHead (cells e) k := by
  intro a
  obtain ⟨t, ht⟩ := hc k 0 a
  refine ⟨.branch (.less 0 width) t (.constant (decide (a = none))), fun e => ?_⟩
  by_cases he : 0 < width.eval e
  · simpa [Template.eval, Test.eval, Number.eval_zero, he, readHead] using ht e he
  · simp [Template.eval, Test.eval, Number.eval_zero, he, readHead, constant]

omit [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
private theorem push_uniform (hc : CellsUniform width cells) (k : K)
    {x : Parameters R → Signal Nat (Option (Γ k))} (hx : SignalUniform x) :
    CellsUniform width (fun e => pushTrack (cells e) k (x e)) := by
  intro j i a
  by_cases hj : j = k
  · subst j
    obtain ⟨own, ho⟩ := hx a
    obtain ⟨prev, hp⟩ := hc k (i - 1) a
    refine ⟨.branch (.equal i 0) own prev, fun e he => ?_⟩
    by_cases hi : i.eval e = 0
    · simpa [Template.eval, Test.eval, Number.eval_zero, Number.eval_one, hi, pushTrack, update_self] using ho e
    · have hb : (i - 1).eval e < width.eval e := by simp; omega
      simpa [Template.eval, Test.eval, Number.eval_zero, Number.eval_one, hi, pushTrack, update_self] using hp e hb
  · obtain ⟨prev, hp⟩ := hc j i a
    exact ⟨prev, fun e h => by simpa [pushTrack, update_of_ne hj] using hp e h⟩

omit [∀ k, Fintype (Γ k)] in
private theorem pop_uniform (hc : CellsUniform width cells) (k : K) :
    CellsUniform width (fun e => popTrack (cells e) k) := by
  intro j i a
  by_cases hj : j = k
  · subst j
    obtain ⟨next, hn⟩ := hc k (i + 1) a
    refine ⟨.branch (.less (i + 1) width) next (.constant (decide (a = none))), fun e he => ?_⟩
    by_cases hi : i.eval e + 1 < width.eval e
    · simpa [Template.eval, Test.eval, Number.eval_one, hi, popTrack, update_self] using hn e hi
    · simp [Template.eval, Test.eval, Number.eval_one, hi, popTrack, update_self, constant]
  · obtain ⟨prev, hp⟩ := hc j i a
    exact ⟨prev, fun e h => by simpa [popTrack, update_of_ne hj] using hp e h⟩

omit [DecidableEq K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
private theorem branch_uniform {condition : Parameters R → Formula Nat}
    {a b : ∀ e, SymbolicFrame Nat Γ Λ σ (width.eval e)}
    (hp : Uniform condition) (ha : FrameUniform width a) (hb : FrameUniform width b) :
    FrameUniform width (fun e => chooseFrame (condition e) (a e) (b e)) := by
  refine ⟨fun l => hp.select (ha.1 l) (hb.1 l), fun v => hp.select (ha.2.1 v) (hb.2.1 v), ?_⟩
  intro k i c
  obtain ⟨p, hp⟩ := hp
  obtain ⟨y, hy⟩ := ha.2.2 k i c
  obtain ⟨n, hn⟩ := hb.2.2 k i c
  exact ⟨.select p y n, fun e he => by simp [chooseFrame, choose, hp, hy e he, hn e he]⟩

theorem encodeAux_uniform (stmt : Turing.TM2.Stmt Γ Λ σ)
    {v : Parameters R → Signal Nat σ} (hv : SignalUniform v) (hc : CellsUniform width cells) :
    FrameUniform width (fun e => encodeAux stmt (v e) (cells e)) := by
  induction stmt generalizing v cells with
  | push k f next ih => exact ih hv (push_uniform hc k (map_uniform (some ∘ f) hv))
  | peek k f next ih => exact ih (map₂_uniform f hv (head_uniform hc k)) hc
  | pop k f next ih => exact ih (map₂_uniform f hv (head_uniform hc k)) (pop_uniform hc k)
  | load f next ih => exact ih (map_uniform f hv) hc
  | branch f left right ih ih' => exact branch_uniform (map_uniform f hv true) (ih hv hc) (ih' hv hc)
  | goto f => exact ⟨map_uniform (some ∘ f) hv, hv, hc⟩
  | halt => exact ⟨constant_uniform none, hv, hc⟩

variable [Fintype Λ]

theorem encodeStep_uniform (program : Λ → Turing.TM2.Stmt Γ Λ σ)
    {base : ∀ e, SymbolicFrame Nat Γ Λ σ (width.eval e)} (hb : FrameUniform width base) :
    FrameUniform width (fun e => encodeStep program (base e)) := by
  let candidates (e : Parameters R) (l : Option Λ) := match l with
    | none => base e
    | some c => encodeAux (program c) (base e).control (base e).cells
  have h : ∀ l, FrameUniform width (fun e => candidates e l) := by
    rintro (_ | l)
    · exact hb
    · exact encodeAux_uniform (program l) hb.2.1 hb.2.2
  refine ⟨multiplex_uniform hb.1 (fun l => (h l).1),
    multiplex_uniform hb.1 (fun l => (h l).2.1), ?_⟩
  intro k i c
  choose per hper using fun l => (h l).2.2 k i c
  let tags : List (Option Λ) := Finset.univ.toList
  let branchOf (l : Option Λ) : Template R := (hb.1 l).choose.and (per l)
  refine ⟨Template.any (tags.map branchOf), fun e hi => ?_⟩
  simp only [Template.eval_any, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  change Formula.and ((hb.1 l).choose.eval e) ((per l).eval e) =
    Formula.and ((base e).label l) ((candidates e l).cells k ⟨i.eval e, hi⟩ c)
  rw [(hb.1 l).choose_spec e, hper l e hi]

end Transition
end Layout

namespace Layout

section Rename

open Tableau.SymbolicStep

variable {ι κ K : Type} {Γ : K → Type} {Λ σ : Type} {width : Nat}
variable [DecidableEq K] [Fintype Λ] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

private theorem rename_any (f : ι → κ) (l : List (Formula ι)) :
    (Formula.any l).map f = Formula.any (l.map (Formula.map f)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp [Formula.any, Formula.or, Formula.map, ih]

private def renameCells (f : ι → κ) (x : SignalCells ι Γ width) : SignalCells κ Γ width :=
  fun k i a => (x k i a).map f

private def renameFrame (f : ι → κ) (x : SymbolicFrame ι Γ Λ σ width) :
    SymbolicFrame κ Γ Λ σ width :=
  ⟨fun l => (x.label l).map f, fun v => (x.control v).map f, renameCells f x.cells⟩

@[simp] private theorem rename_map {α β : Type} [Fintype α] [DecidableEq β]
    (f : ι → κ) (g : α → β) (x : Signal ι α) (b : β) :
    (map g x b).map f = map g (fun a => (x a).map f) b := by
  simp [map, rename_any, List.map_map, Function.comp_def, Formula.map]

@[simp] private theorem rename_map₂ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : ι → κ) (g : α → β → γ) (x : Signal ι α) (y : Signal ι β) (c : γ) :
    (map₂ g x y c).map f = map₂ g (fun a => (x a).map f) (fun b => (y b).map f) c := by
  simp [map₂, Formula.map]

@[simp] private theorem rename_multiplex {α β : Type} [Fintype α]
    (f : ι → κ) (x : Signal ι α) (y : α → Signal ι β) (c : β) :
    (multiplex x y c).map f =
      multiplex (fun a => (x a).map f) (fun a b => (y a b).map f) c := by
  simp [multiplex, rename_any, List.map_map, Function.comp_def, Formula.map]

omit [DecidableEq K] [Fintype Λ] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Fintype (Γ k)] in
@[simp] private theorem rename_head (f : ι → κ) (x : SignalCells ι Γ width) (k : K)
    (a : Option (Γ k)) :
    ((readHead x k) a).map f = readHead (renameCells f x) k a := by
  unfold readHead
  split <;> rfl

omit [Fintype Λ] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
@[simp] private theorem rename_push (f : ι → κ) (x : SignalCells ι Γ width) (k : K)
    (a : Signal ι (Option (Γ k))) :
    renameCells f (pushTrack x k a) =
      pushTrack (renameCells f x) k (fun b => (a b).map f) := by
  funext j i b
  by_cases hj : j = k
  · subst j
    simp only [renameCells, pushTrack, Function.update_self]
    split <;> rfl
  · simp [renameCells, pushTrack, Function.update_of_ne hj]

omit [Fintype Λ] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Fintype (Γ k)] in
@[simp] private theorem rename_pop (f : ι → κ) (x : SignalCells ι Γ width) (k : K) :
    renameCells f (popTrack x k) = popTrack (renameCells f x) k := by
  funext j i b
  by_cases hj : j = k
  · subst j
    simp only [renameCells, popTrack, Function.update_self]
    split <;> rfl
  · simp [renameCells, popTrack, Function.update_of_ne hj]

omit [DecidableEq K] [Fintype Λ] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
@[simp] private theorem rename_chooseFrame (f : ι → κ) (b : Formula ι)
    (x y : SymbolicFrame ι Γ Λ σ width) :
    renameFrame f (chooseFrame b x y) = chooseFrame (b.map f) (renameFrame f x) (renameFrame f y) :=
  rfl

omit [Fintype Λ] in
private theorem rename_aux (f : ι → κ) (s : Turing.TM2.Stmt Γ Λ σ) (v : Signal ι σ)
    (x : SignalCells ι Γ width) :
    renameFrame f (encodeAux s v x) =
      encodeAux s (fun a => (v a).map f) (renameCells f x) := by
  induction s generalizing v x with
  | push k g s ih => simp [encodeAux, ih]
  | peek k g s ih => simp [encodeAux, ih]
  | pop k g s ih => simp [encodeAux, ih]
  | load g s ih => simp [encodeAux, ih]
  | branch g p q ih ih' => simp [encodeAux, ih, ih']
  | goto g => simp [encodeAux, renameFrame]
  | halt => rfl

private theorem rename_step (f : ι → κ) (p : Λ → Turing.TM2.Stmt Γ Λ σ)
    (x : SymbolicFrame ι Γ Λ σ width) :
    renameFrame f (encodeStep p x) = encodeStep p (renameFrame f x) := by
  let candidates (l : Option Λ) : SymbolicFrame ι Γ Λ σ width :=
    match l with | none => x | some q => encodeAux (p q) x.control x.cells
  let other (l : Option Λ) : SymbolicFrame κ Γ Λ σ width :=
    match l with
    | none => renameFrame f x
    | some q => encodeAux (p q) (renameFrame f x).control (renameFrame f x).cells
  have h : ∀ l, renameFrame f (candidates l) = other l := by
    rintro (_ | q)
    · rfl
    · exact rename_aux f (p q) _ _
  have hl : (fun l v => ((candidates l).label v).map f) = fun l v => (other l).label v := by
    funext l v
    exact congrArg (fun c => c.label v) (h l)
  have hc : (fun l v => ((candidates l).control v).map f) = fun l v => (other l).control v := by
    funext l v
    exact congrArg (fun c => c.control v) (h l)
  have hs (k : K) (i : Fin width) :
      (fun l v => ((candidates l).cells k i v).map f) = fun l v => (other l).cells k i v := by
    funext l v
    exact congrArg (fun c => c.cells k i v) (h l)
  change
    SymbolicFrame.mk
      (fun v => (multiplex x.label (fun l => (candidates l).label) v).map f)
      (fun v => (multiplex x.label (fun l => (candidates l).control) v).map f)
      (fun k i v => (multiplex x.label (fun l => (candidates l).cells k i) v).map f) =
    ⟨multiplex (fun v => (x.label v).map f) (fun l => (other l).label),
      multiplex (fun v => (x.label v).map f) (fun l => (other l).control),
      fun k i => multiplex (fun v => (x.label v).map f) (fun l => (other l).cells k i)⟩
  simp only [rename_multiplex, hl, hc, hs]

end Rename
section RowTemplates

open Turing Tableau.SymbolicStep Tableau.RegisterSignals

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
attribute [local instance] Tableau.VerifierBuilder.labelDecidableEq
  Tableau.VerifierBuilder.stateDecidableEq Tableau.VerifierBuilder.alphabetDecidableEq

variable {R : Type} {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
variable [∀ k, Fintype (m.tm.Γ k)]

abbrev Controls := Option m.tm.Λ ⊕ m.tm.σ
abbrev Lane := Σ k, Option (m.tm.Γ k)

noncomputable def controlNumber (r : Controls m) : Nat :=
  (Fintype.equivFin _ r).val

noncomputable def laneNumber (a : Lane m) : Nat :=
  (Fintype.equivFin _ a).val

noncomputable def cellNumber (a : Lane m) (i : Number R) : Number R :=
  .add (.literal (Fintype.card (Controls m)))
    (.add (.literal (laneNumber m a)) (.mul (.literal (Fintype.card (Lane m))) i))

def wireNumber (base limit slot : Number R) : Number R :=
  base + slot * (limit + 1) + limit

@[simp] theorem wireNumber_eval (e : Parameters R) (base limit slot : Number R) :
    (wireNumber base limit slot).eval e =
      BooleanFormula.rowOutput (base.eval e) (limit.eval e) (slot.eval e) := by
  simp [wireNumber, BooleanFormula.rowOutput]

private noncomputable def preceding (width base limit : Number R) (e : Parameters R) :
    SymbolicFrame Nat m.tm.Γ m.tm.Λ m.tm.σ (width.eval e) :=
  symbolicOf fun r => .var (BooleanFormula.rowOutput (base.eval e) (limit.eval e)
    ((Tableau.slotIndex m.tm (width.eval e)) r).val)

private theorem preceding_uniform (width base limit : Number R) :
    FrameUniform width (preceding m width base limit) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l
    exact ⟨.var (wireNumber base limit (.literal (controlNumber m (.inl l)))),
      fun e => by simp [Template.eval, preceding, symbolicOf, Tableau.slotIndex_control, controlNumber]⟩
  · intro v
    exact ⟨.var (wireNumber base limit (.literal (controlNumber m (.inr v)))),
      fun e => by simp [Template.eval, preceding, symbolicOf, Tableau.slotIndex_control, controlNumber]⟩
  · intro k i a
    exact ⟨.var (wireNumber base limit (cellNumber m ⟨k, a⟩ i)),
      fun e hi => by simp [Template.eval, preceding, symbolicOf, Tableau.slotIndex_cell,
        cellNumber, laneNumber, Number.eval]⟩

private theorem transition_mapped (width base limit : Number R) (e : Parameters R)
    (r : Tableau.Slot m.tm (width.eval e)) :
    (Tableau.VerifierBuilder.transitionRow m (width.eval e) (Tableau.slotIndex m.tm (width.eval e) r)).map
        (fun j => BooleanFormula.rowOutput (base.eval e) (limit.eval e) j.val) =
      formulasOf (encodeStep m.tm.m (preceding m width base limit e)) r := by
  let idx := Tableau.slotIndex m.tm (width.eval e)
  let f : Fin (Tableau.registerCount m.tm (width.eval e)) → Nat :=
    fun j => BooleanFormula.rowOutput (base.eval e) (limit.eval e) j.val
  let x := symbolicOf (fun r => Formula.var (idx r))
  have h := rename_step f m.tm.m x
  have hy : renameFrame f x = preceding m width base limit e := rfl
  rw [hy] at h
  unfold Tableau.VerifierBuilder.transitionRow
  rw [Equiv.symm_apply_apply]
  rw [← h]
  rcases r with ((l | v) | ⟨i, ⟨k, a⟩⟩) <;> rfl

theorem transitionControl_template (width base limit : Number R) (r : Controls m) :
    Uniform (fun e =>
      (Tableau.VerifierBuilder.transitionRow m (width.eval e)
        (Tableau.slotIndex m.tm (width.eval e) (.inl r))).map
        (fun i => BooleanFormula.rowOutput (base.eval e) (limit.eval e) i.val)) := by
  have h := encodeStep_uniform m.tm.m (preceding_uniform m width base limit)
  rcases r with l | v
  · exact (h.1 l).congr (fun e => (transition_mapped m width base limit e (.inl (.inl l))).symm)
  · exact (h.2.1 v).congr (fun e => (transition_mapped m width base limit e (.inl (.inr v))).symm)

theorem transitionCell_template (width base limit i : Number R) (a : Lane m) :
    ∃ t : Template R, ∀ e (hi : i.eval e < width.eval e),
      t.eval e = (Tableau.VerifierBuilder.transitionRow m (width.eval e)
        (Tableau.slotIndex m.tm (width.eval e) (.inr (⟨i.eval e, hi⟩, a)))).map
        (fun j => BooleanFormula.rowOutput (base.eval e) (limit.eval e) j.val) := by
  have h := encodeStep_uniform m.tm.m (preceding_uniform m width base limit)
  obtain ⟨k, z⟩ := a
  obtain ⟨t, ht⟩ := h.2.2 k i z
  exact ⟨t, fun e hi => (ht e hi).trans (transition_mapped m width base limit e (.inr (⟨i.eval e, hi⟩, ⟨k, z⟩))).symm⟩

private theorem restrict_map_val {n : Nat} (f : Formula Nat) (hf : f.Bounded n) :
    (f.restrict hf).map Fin.val = f := by
  induction f with
  | var => rfl
  | constant => rfl
  | not f ih => exact congrArg Formula.not (ih hf)
  | and f g ih ih' => exact congrArg₂ Formula.and (ih hf.1) (ih' hf.2)

private theorem paired_header_bit (w : Word) (j : Nat) :
    (pairWords w [])[j]?.getD false =
      if j < w.length then true else if j = w.length then false else
        w[j - (w.length + 1)]?.getD false := by
  unfold pairWords TimeModelSpec.pairWords
  simp only [List.append_nil, List.append_assoc, List.singleton_append]
  by_cases hj : j < w.length
  · rw [List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hj)]
    simp only [List.length_replicate, ite_eq_right hj]
    by_cases he : j = w.length
    · simp [he]
    · have hsucc : j - w.length = (j - (w.length + 1)) + 1 := by omega
      simp [he, hsucc]

private def headerBit (i : Number R) (yes no : Template R) : Template R :=
  .branch (.less i .length) yes
    (.branch (.equal i .length) no (.branch (.inputBit (i - (.length + 1))) yes no))

private theorem headerBit_eval (i : Number R) (yes no : Template R) (e : Parameters R) :
    (headerBit i yes no).eval e =
      if (pairWords e.input [])[i.eval e]?.getD false then yes.eval e else no.eval e := by
  rw [paired_header_bit]
  by_cases hi : i.eval e < e.input.length <;>
    by_cases hj : i.eval e = e.input.length <;>
    simp [headerBit, Template.eval, Test.eval, Number.eval, hi, hj]
  rfl

omit [∀ k, Fintype (m.tm.Γ k)] in
private theorem startCell_template (bound i : Number R) (k : m.tm.K) (a : Option (m.tm.Γ k)) :
    Uniform (fun e => Tableau.VerifierBuilder.startCell m (bound.eval e) e.input k (i.eval e) a) := by
  by_cases hk : k = m.tm.k₀
  · subst k
    let endFixed : Number R := 2 * .length + 1
    let j := i - endFixed
    let yes : Template R := .constant (decide (a = some (m.inputAlphabet.invFun true)))
    let no : Template R := .constant (decide (a = some (m.inputAlphabet.invFun false)))
    let blank : Template R := .constant (decide (a = none))
    refine ⟨.branch (.less i endFixed) (headerBit i yes no)
      (.branch (.less j bound)
        (.select (.flags (j + 1)) (.select (.var (bound + 1 + j)) yes no) blank) blank),
      fun e => ?_⟩
    have hlen : endFixed.eval e = (pairWords e.input []).length := by
      rw [pairWords_length]
      rfl
    simp only [Tableau.VerifierBuilder.startCell]
    simp only [Template.eval, Test.eval, decide_eq_true_eq, hlen]
    by_cases hi : i.eval e < (pairWords e.input []).length
    · simp only [ite_eq_left hi]
      rw [headerBit_eval]
      cases (pairWords e.input [])[i.eval e]?.getD false <;>
        simp [yes, no, Template.eval, constant]
    · rw [ite_eq_right hi]
      have hj : j.eval e = i.eval e - (pairWords e.input []).length := by
        simp [j, hlen]
      rw [hj]
      split
      · simp [yes, no, blank, Template.eval, Template.eval_select, constant,
          Tableau.VerifierBuilder.inputSignal, choose, j, hlen]
      · rfl
  · refine ⟨.constant (decide (a = none)), fun e => ?_⟩
    simp [Tableau.VerifierBuilder.startCell, hk, Template.eval, constant]

theorem initialControl_template (bound width : Number R) (r : Controls m) :
    Uniform (fun e => (Tableau.VerifierBuilder.initialRow m (bound.eval e) e.input (width.eval e)
      (Tableau.slotIndex m.tm (width.eval e) (.inl r))).map Fin.val) := by
  have h (e : Parameters R) :
      (Tableau.VerifierBuilder.initialRow m (bound.eval e) e.input (width.eval e)
      (Tableau.slotIndex m.tm (width.eval e) (.inl r))).map Fin.val =
        Tableau.VerifierBuilder.startFormulas m (bound.eval e) e.input (width.eval e) (.inl r) := by
    unfold Tableau.VerifierBuilder.initialRow
    rw [restrict_map_val, Equiv.symm_apply_apply]
  rcases r with l | v
  · exact (constant_uniform (some m.tm.main) l).congr (fun e => (h e).symm)
  · exact (constant_uniform m.tm.initialState v).congr (fun e => (h e).symm)

theorem initialCell_template (bound width i : Number R) (a : Lane m) :
    ∃ t : Template R, ∀ e (hi : i.eval e < width.eval e),
      t.eval e = (Tableau.VerifierBuilder.initialRow m (bound.eval e) e.input (width.eval e)
        (Tableau.slotIndex m.tm (width.eval e) (.inr (⟨i.eval e, hi⟩, a)))).map Fin.val := by
  obtain ⟨k, z⟩ := a
  obtain ⟨t, ht⟩ := startCell_template m bound i k z
  refine ⟨t, fun e hi => ?_⟩
  unfold Tableau.VerifierBuilder.initialRow
  rw [restrict_map_val, Equiv.symm_apply_apply]
  exact ht e

private theorem map_map_eq {α β γ : Type} (f : Formula α) (g : α → β) (h : β → γ) :
    (f.map g).map h = f.map (h ∘ g) := by
  induction f <;> simp_all only [Formula.map, Function.comp_apply]

theorem output_template (bound width base limit : Number R) :
    ∃ t : Template R, ∀ e (hi : 0 < width.eval e),
      t.eval e = (Tableau.VerifierBuilder.outputRow m (bound.eval e) (width.eval e) hi).map
        (Sum.elim Fin.val (fun j => BooleanFormula.rowOutput (base.eval e) (limit.eval e) j.val)) := by
  let resultLane : Lane m := ⟨m.tm.k₁, some (m.outputAlphabet.invFun true)⟩
  refine ⟨.and (.not (.flags (bound + 1))) (.var (wireNumber base limit (cellNumber m resultLane 0))),
    fun e hi => ?_⟩
  unfold Tableau.VerifierBuilder.outputRow
  simp only [Formula.map, map_map_eq]
  change Formula.and _ _ = Formula.and
    (.not (((Tableau.CertificateSignals.flagPrefix (bound.eval e + 1)).restrict _).map Fin.val))
    (.var (BooleanFormula.rowOutput (base.eval e) (limit.eval e)
      (Tableau.slotIndex m.tm (width.eval e) (.inr (⟨0, hi⟩, resultLane))).val))
  rw [restrict_map_val, Tableau.slotIndex_cell]
  simp [Template.eval, cellNumber, laneNumber, Number.eval]

end RowTemplates
end Layout
namespace Emitter

open EmitterSpec Register
open EmitterSpec.Routine

section Writing

variable {R : Type} [DecidableEq R]

def appendBits (out : R) (bits : Word) : Block (Register R) :=
  .actions (emitBits out bits)

def appendUnary (out source : R) : Block (Register R) :=
  .actions (emitUnary source out)

def reverseOutput (out : R) : Block (Register R) :=
  .actions (Routine.reverse out)

private theorem emitBits_cost (out : R) (bits : Word) (s : Registers (Register R)) :
    actionsCost s (emitBits out bits) = bits.length := by
  induction bits generalizing s with
  | nil => rfl
  | cons bit bits ih =>
    change 1 + actionsCost _ (emitBits out bits) = bits.length + 1
    rw [ih, Nat.add_comm]

theorem appendBits_runs (s : Registers (Register R)) (out : R) (bits : Word) :
    ∃ t, Block.RunsWithin (appendBits out bits) s t (bits.length + 1) ∧
      t (user out) = bits.reverse ++ s (user out) ∧ AgreementExcept out s t := by
  have ⟨hw, hkeep, _⟩ := CircuitEmitterMachine.writes_correct s out out bits
  refine ⟨runActions s (emitBits out bits), ?_, hw, hkeep⟩
  exact ⟨_, Nat.le_of_eq (by rw [emitBits_cost]), Block.runs_actions _ _⟩

private theorem actionsCost_append (s : Registers (Register R)) (as bs : Code R) :
    actionsCost s (as ++ bs) = actionsCost s as + actionsCost (runActions s as) bs := by
  induction as generalizing s with
  | nil => simp [actionsCost]
  | cons a as ih =>
    simp only [List.cons_append, actionsCost, CircuitEmitterMachine.runActions_cons, ih,
      Nat.add_assoc]

private theorem emitUnary_cost (s : Registers (Register R)) (r out : R) :
    actionsCost s (emitUnary r out) =
      (s first).length + (s second).length + 4 * (s (user r)).length + 7 := by
  rw [emitUnary, actionsCost_append, CircuitEmitterMachine.add_cost]
  simp [actionsCost, Action.cost, Nat.add_assoc]

theorem appendUnary_runs (s : Registers (Register R)) (out source : R) :
    ∃ t, Block.RunsWithin (appendUnary out source) s t
        ((s first).length + (s second).length + 4 * (s (user source)).length + 8) ∧
      t (user out) = (TimeModelSpec.unary (s (user source)).length).reverse ++ s (user out) ∧
      AgreementExcept out s t := by
  have ⟨_, _, hw, hkeep, _⟩ := CircuitEmitterMachine.writes_correct s source out []
  refine ⟨runActions s (emitUnary source out), ?_, hw, hkeep⟩
  exact ⟨_, Nat.le_of_eq (by rw [emitUnary_cost, Nat.add_assoc]), Block.runs_actions _ _⟩

private theorem reverse_cost (s : Registers (Register R)) (out : R) :
    actionsCost s (Routine.reverse out) =
      (s first).length + (s second).length + 3 * (s (user out)).length + 5 := by
  simp [Routine.reverse, Routine.clear, Routine.move, actionsCost, Action.cost, Action.apply,
    disjoint, Sink.target, Sink.write, BitMap.apply]
  omega

theorem reverseOutput_runs (s : Registers (Register R)) (out : R) :
    ∃ t, Block.RunsWithin (reverseOutput out) s t
        ((s first).length + (s second).length + 3 * (s (user out)).length + 6) ∧
      t (user out) = (s (user out)).reverse ∧ AgreementExcept out s t := by
  have ⟨_, _, _, _, hw, hkeep⟩ := CircuitEmitterMachine.writes_correct s out out []
  refine ⟨runActions s (Routine.reverse out), ?_, hw, hkeep⟩
  exact ⟨_, Nat.le_of_eq (by rw [reverse_cost, Nat.add_assoc]), Block.runs_actions _ _⟩

def appendRepeated (out count : R) (bits : Word) : Block (Register R) :=
  .loop (user count) (appendBits out bits)

open private emitBits_run from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CircuitEmitterMachine

/-- Emit identical records by a counted loop without scanning the accumulator. -/
theorem appendRepeated_runs (s : Registers (Register R)) (out count : R) (h : out ≠ count)
    (bits : Word) :
    ∃ t, Block.RunsWithin (appendRepeated out count bits) s t
        ((s (user count)).length * (bits.length + 2) + 1) ∧ t (user count) = [] ∧
      t (user out) = (List.replicate (s (user count)).length bits).flatten.reverse ++ s (user out) ∧
      ∀ r, r ≠ user out → r ≠ user count → t r = s r := by
  let n := (s (user count)).length
  let I (k : Nat) (t : Registers (Register R)) :=
    k ≤ n ∧ t (user out) = (List.replicate (n - k) bits).flatten.reverse ++ s (user out) ∧
      ∀ r, r ≠ user out → r ≠ user count → t r = s r
  have hstep : ∀ k t, I (k + 1) t → (t (user count)).length = k + 1 →
      ∃ v, I k v ∧ (v (user count)).length = k ∧
        Block.RunsWithin (appendBits out bits) (Block.inspectRegs (user count) true t) v
          (bits.length + 1) := by
    intro k t ⟨hk, hout, huser⟩ hlen
    let tail := Block.inspectRegs (user count) true t
    let v := runActions tail (emitBits out bits)
    have hv : Block.RunsWithin (appendBits out bits) tail v (bits.length + 1) :=
      ⟨_, Nat.le_of_eq (by rw [emitBits_cost]), Block.runs_actions _ _⟩
    have hbits : v = Function.update tail (user out) (bits.reverse ++ tail (user out)) :=
      emitBits_run tail out bits
    have hkeep (r : Register R) (hr : r ≠ user out) : v r = tail r := by
      rw [hbits, Function.update_of_ne hr]
    have hcounter : (tail (user count)).length = k := by
      simp [tail, Block.inspectRegs, List.length_tail, hlen]
    have hvout : v (user out) =
        bits.reverse ++ ((List.replicate (n - (k + 1)) bits).flatten.reverse ++ s (user out)) := by
      rw [hbits, Function.update_self]
      simp [tail, Block.inspectRegs, h, hout]
    refine ⟨v, ⟨by omega, ?_, ?_⟩, (congrArg List.length (hkeep (user count) (fun he => h (user.inj he).symm))).trans hcounter, hv⟩
    · have he : n - k = (n - (k + 1)) + 1 := by omega
      rw [hvout, he]
      simp [List.replicate_succ', List.flatten_append, List.reverse_append, List.append_assoc]
    · intro r hr hr'
      rw [hkeep r hr]
      simp [tail, Block.inspectRegs, hr', huser r hr hr']
  have hI : I n s := by simp [I]
  obtain ⟨t, ht, hcount, hr⟩ := Block.runs_loop (user count) _ I (bits.length + 1) hstep n s hI rfl
  have ⟨_, hw, hpres⟩ := ht
  refine ⟨t, ?_, hcount, by simpa [n] using hw, hpres⟩
  simpa [appendRepeated, n, Nat.add_assoc] using hr

end Writing
section Resources

variable {R : Type} [DecidableEq R]

/-- Bound on every register, with one unit for the empty test of a scan. -/
def RegisterBound (s : Registers R) (cap : Nat) : Prop :=
  ∀ r, (s r).length + 1 ≤ cap

omit [DecidableEq R] in
theorem RegisterBound.mono {s : Registers R} {a b : Nat}
    (h : RegisterBound s a) (hab : a ≤ b) : RegisterBound s b :=
  fun r => (h r).trans hab

private theorem updated_bound (s : Registers R) (r : R) (w : Word) {cap : Nat}
    (hs : RegisterBound s cap) (hw : w.length + 1 ≤ cap) :
    RegisterBound (Function.update s r w) cap := by
  intro j
  by_cases h : j = r
  · subst j
    simpa only [Function.update_self] using hw
  · simpa only [Function.update_of_ne h] using hs j

private theorem sink_bound (d : Sink R) (w : Word) (s : Registers R) (cap : Nat)
    (hs : RegisterBound s cap) : RegisterBound (d.write w s) (cap + w.length) := by
  rcases d with _ | ⟨r, f⟩
  · exact hs.mono (Nat.le_add_right _ _)
  · apply updated_bound _ _ _ (hs.mono (Nat.le_add_right _ _))
    simp only [List.length_append, List.length_map]
    have h := hs r
    omega

theorem action_resource (op : Action R) (s : Registers R) (cap : Nat) (h : RegisterBound s cap) :
    op.cost s ≤ cap ∧ RegisterBound (op.apply s) (3 * cap) := by
  have hp : 1 ≤ cap := by
    cases op with
    | push r b | sweep r _ _ | cancel r _ => exact (Nat.le_add_left _ _).trans (h r)
  cases op with
  | push r b =>
    refine ⟨hp, updated_bound _ _ _ (h.mono (by omega)) ?_⟩
    simp only [List.length_cons]
    have hr := h r
    omega
  | cancel r t =>
    by_cases hr : r = t
    · simp only [Action.cost, Action.apply, ite_eq_left hr]
      exact ⟨hp, h.mono (by omega)⟩
    · simp only [Action.cost, Action.apply, ite_eq_right hr]
      refine ⟨(Nat.add_le_add_right (Nat.min_le_left _ _) _).trans (h r), ?_⟩
      refine updated_bound _ _ _ (updated_bound _ _ _ (h.mono (by omega)) ?_) ?_
      · have hs := h r
        simp [List.length_drop]
        omega
      · have ht := h t
        simp [List.length_drop]
        omega
  | sweep r a b =>
    by_cases hd : disjoint r a b = true
    · simp only [Action.cost, Action.apply, ite_eq_left hd]
      refine ⟨h r, ?_⟩
      have hclear : RegisterBound (Function.update s r []) cap :=
        updated_bound _ _ _ h hp
      have hw := sink_bound b (s r).reverse _ _ (sink_bound a (s r).reverse _ _ hclear)
      have hr := h r
      rw [List.length_reverse] at hw
      exact hw.mono (by omega)
    · simp only [Action.cost, Action.apply, ite_eq_right hd]
      exact ⟨hp, h.mono (by omega)⟩

theorem actions_resource (ops : List (Action R)) (s : Registers R) (n : Nat)
    (h : RegisterBound s n) :
    actionsCost s ops ≤ ops.length * ((3 : Nat) ^ ops.length * n) ∧
      RegisterBound (runActions s ops) ((3 : Nat) ^ ops.length * n) := by
  induction ops generalizing s n with
  | nil => simpa [actionsCost] using h
  | cons op ops ih =>
    obtain ⟨hcost, hsize⟩ := action_resource op s n h
    obtain ⟨hc, hs⟩ := ih _ _ hsize
    have he : (3 : Nat) ^ (ops.length + 1) * n = (3 : Nat) ^ ops.length * (3 * n) := by
      rw [pow_succ, Nat.mul_assoc]
    have hn : n ≤ (3 : Nat) ^ ops.length * (3 * n) := by
      have hp : 1 ≤ (3 : Nat) ^ ops.length := Nat.one_le_pow _ _ (by omega)
      exact (show n ≤ 3 * n by omega).trans
        (by simpa using Nat.mul_le_mul_right (3 * n) hp)
    simp only [List.length_cons, he, Nat.add_mul, Nat.one_mul,
      CircuitEmitterMachine.runActions_cons, actionsCost]
    exact ⟨by omega, hs⟩

end Resources
section Arithmetic

variable {R : Type} [DecidableEq R]

open private add_clears_temporaries from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CircuitEmitterMachine

/-- User registers represent numbers by their lengths. The multiplier is a
dedicated counter. This block adds the product to the old accumulator. -/
def multiplyAdd (left counter out : R) : Block (Register R) :=
  .loop (user counter) (.actions (Routine.add left out))

private theorem add_preserves_third (s : Registers (Register R)) (left out : R) :
    runActions s (Routine.add left out) third = s third := by
  simp [Routine.add, Routine.clone, Routine.restore, Routine.clear, Routine.move,
    Action.apply, Sink.write, Sink.target, disjoint]

theorem multiplyAdd_runs (s : Registers (Register R)) (left counter out : R)
    (hlc : left ≠ counter) (hlo : left ≠ out) (hco : counter ≠ out) (b : Nat)
    (hb : RegisterBound s b) :
    ∃ t, Block.RunsWithin (multiplyAdd left counter out) s t
        ((s (user counter)).length * (6 * b + 8) + 1) ∧
      t (user out) = List.replicate ((s (user left)).length * (s (user counter)).length) true ++
        s (user out) ∧
      t (user counter) = [] ∧
      (∀ r, r ≠ counter → r ≠ out → t (user r) = s (user r)) ∧
      RegisterBound t (b * b + b) := by
  let n := (s (user counter)).length
  let x := (s (user left)).length
  let I (k : Nat) (t : Registers (Register R)) :=
    k ≤ n ∧
    t (user out) = List.replicate (x * (n - k)) true ++ s (user out) ∧
    (∀ r, r ≠ counter → r ≠ out → t (user r) = s (user r)) ∧
    (t first).length + 1 ≤ b ∧ (t second).length + 1 ≤ b ∧ (t third).length + 1 ≤ b
  have hstep : ∀ k t, I (k + 1) t → (t (user counter)).length = k + 1 →
      ∃ v, I k v ∧ (v (user counter)).length = k ∧
        Block.RunsWithin (.actions (Routine.add left out)) (Block.inspectRegs (user counter) true t) v
          (6 * b + 7) := by
    intro k t ⟨hk, hout, huser, hf, hs, ht⟩ hlen
    let tail := Block.inspectRegs (user counter) true t
    let v := runActions tail (Routine.add left out)
    have hl : tail (user left) = s (user left) := by
      simp [tail, Block.inspectRegs, hlc, huser left hlc hlo]
    have hcounter : (tail (user counter)).length = k := by
      simp [tail, Block.inspectRegs, List.length_tail, hlen]
    have ho : tail (user out) = t (user out) := by
      simp [tail, Block.inspectRegs, Ne.symm hco]
    obtain ⟨hval, hkeep⟩ := CircuitEmitterMachine.add_correct tail left out
    have htemps := add_clears_temporaries tail left out
    have hthird := add_preserves_third tail left out
    have hcost := CircuitEmitterMachine.add_cost tail left out
    have hfa : tail first = t first := by simp [tail, Block.inspectRegs]
    have hsa : tail second = t second := by simp [tail, Block.inspectRegs]
    have hta : tail third = t third := by simp [tail, Block.inspectRegs]
    have hbpos : 1 ≤ b := (Nat.le_add_left _ _).trans (hb first)
    refine ⟨v, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩,
      (congrArg List.length (hkeep counter hco)).trans hcounter, ?_⟩
    · have he : n - k = 1 + (n - (k + 1)) := by omega
      change v (user out) = _
      calc
        _ = List.replicate x true ++ (List.replicate (x * (n - (k + 1))) true ++ s (user out)) := by
          change runActions tail (Routine.add left out) (user out) = _
          rw [hval, hl, ho, hout]
        _ = _ := by rw [he, Nat.mul_add, Nat.mul_one, List.replicate_add, List.append_assoc]
    · intro r hrc hro
      change runActions tail (Routine.add left out) (user r) = _
      rw [hkeep r hro]
      simp [tail, Block.inspectRegs, hrc, huser r hrc hro]
    · simpa [v, htemps.1] using hbpos
    · simpa [v, htemps.2] using hbpos
    · simpa [v, hthird, hta] using ht
    · refine ⟨_, ?_, Block.runs_actions _ _⟩
      rw [hcost, hfa, hsa, hl]
      have hx := hb (user left)
      omega
  have hI : I n s := by simpa [I] using And.intro (hb first) (And.intro (hb second) (hb third))
  obtain ⟨t, ht, hcount, hr⟩ := Block.runs_loop (user counter) _ I _ hstep n s hI rfl
  obtain ⟨_, hout, hs, hfirst, hsecond, hthird⟩ := ht
  have hout' : t (user out) = List.replicate (x * n) true ++ s (user out) := by simpa using hout
  refine ⟨t, by simpa [multiplyAdd, n, Nat.add_assoc] using hr, hout', hcount, hs, ?_⟩
  intro r
  have hbpos : 1 ≤ b := (Nat.le_add_left _ _).trans (hb first)
  have hbb : b ≤ b * b + b := Nat.le_add_left _ _
  cases r with
  | first => exact hfirst.trans hbb
  | second => exact hsecond.trans hbb
  | third => exact hthird.trans hbb
  | user r =>
    by_cases hr : r = counter
    · subst r
      simpa [hcount] using hbpos.trans hbb
    · by_cases h : r = out
      · subst r
        rw [hout', List.length_append, List.length_replicate]
        have hp : x * n ≤ b * b := Nat.mul_le_mul
          ((Nat.le_add_right _ _).trans (hb (user left)))
          ((Nat.le_add_right _ _).trans (hb (user counter)))
        exact Nat.add_assoc (x * n) _ _ ▸ Nat.add_le_add hp (hb (user out))
      · rw [hs r hr h]
        exact (hb (user r)).trans hbb

theorem straightLine (ops : Code R) : ∃ time size : Polynomial Nat, ∀ s n,
    RegisterBound s n →
    Block.RunsWithin (.actions ops) s (runActions s ops) (time.eval n) ∧
      RegisterBound (runActions s ops) (size.eval n) := by
  refine ⟨Polynomial.C (ops.length * (3 ^ ops.length)) * Polynomial.X + 1,
    Polynomial.C (3 ^ ops.length) * Polynomial.X, ?_⟩
  intro s n hs
  obtain ⟨ht, hn⟩ := actions_resource ops s n hs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Nat.mul_assoc]
  exact ⟨⟨_, Nat.add_le_add_right ht _, Block.runs_actions _ _⟩, hn⟩

inductive Arithmetic where
  | add | sub | mul

def Arithmetic.eval : Arithmetic → Nat → Nat → Nat
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def binary (op : Arithmetic) (x y out : R) : Block (Register R) :=
  match op with
  | .add => .actions (Routine.length x out ++ Routine.add y out)
  | .sub => .actions (Routine.subtract x y out)
  | .mul => .seq (.action (Routine.clear (user out))) (multiplyAdd x y out)

set_option maxHeartbeats 900000 in
theorem binary_runs (op : Arithmetic) (x y out : R) (hxy : x ≠ y) (hx : x ≠ out) (hy : y ≠ out) :
    ∃ time size : Polynomial Nat, ∀ s n, RegisterBound s n →
      ∃ t, Block.RunsWithin (binary op x y out) s t (time.eval n) ∧
        RegisterBound t (size.eval n) ∧
        (t (user out)).length = op.eval (s (user x)).length (s (user y)).length ∧
        ∀ r, r ≠ out → r ≠ y → t (user r) = s (user r) := by
  cases op with
  | add =>
    let ops := Routine.length x out ++ Routine.add y out
    obtain ⟨time, size, hs⟩ := straightLine ops
    refine ⟨time, size, fun s n hb => ?_⟩
    obtain ⟨hr, hn⟩ := hs s n hb
    let stage := runActions s (Routine.length x out)
    obtain ⟨_, _, hlen, hkeep⟩ := CircuitEmitterMachine.copies_correct s x out
    obtain ⟨hadd, hkeep'⟩ := CircuitEmitterMachine.add_correct stage y out
    refine ⟨runActions s ops, hr, hn, ?_, ?_⟩
    · simp only [ops, CircuitEmitterMachine.runActions_append]
      rw [hadd]
      simp only [List.length_append, List.length_replicate, stage] at *
      rw [hkeep y hy, hlen, List.length_replicate]
      exact Nat.add_comm _ _
    · intro r hr _
      simp only [ops, CircuitEmitterMachine.runActions_append]
      exact (hkeep' r hr).trans (hkeep r hr)
  | sub =>
    obtain ⟨time, size, hs⟩ := straightLine (Routine.subtract x y out)
    refine ⟨time, size, fun s n hb => ?_⟩
    obtain ⟨hr, hn⟩ := hs s n hb
    obtain ⟨he, hm⟩ := CircuitEmitterMachine.subtract_correct s x y out
    exact ⟨runActions s (Routine.subtract x y out), hr, hn, by rw [he, List.length_drop]; rfl,
      fun r hr _ => hm r hr⟩
  | mul =>
    refine ⟨Polynomial.X + Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 8) + 1,
      Polynomial.X * Polynomial.X + Polynomial.X, fun s n hb => ?_⟩
    let stage := Function.update s (user out) []
    have hb' : RegisterBound stage n :=
      updated_bound _ _ _ hb ((Nat.le_add_left _ _).trans (hb (user out)))
    obtain ⟨t, hrun, hword, _, hkeep, ht⟩ := multiplyAdd_runs stage x y out hxy hx hy n hb'
    have clearRun : Block.RunsWithin (.action (Routine.clear (user out))) s stage n := by
      have he := CircuitEmitterMachine.clear_apply (user out) s
      change Block.RunsWithin (.action (Routine.clear (user out))) s (Function.update s (user out) []) n
      rw [← he]
      exact ⟨_, (action_resource _ _ _ hb).1, .action _ _⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    refine ⟨t, (clearRun.seq hrun).weaken ?_, ht, ?_, ?_⟩
    · have hprod := Nat.mul_le_mul_right (6 * n + 8)
        (show (stage (user y)).length ≤ n from (Nat.le_add_right _ _).trans (hb' _))
      omega
    · rw [hword]
      simp [stage, hx, hy, Arithmetic.eval]
    · intro r hr hry
      rw [hkeep r hry hr]
      simp [stage, hr]

end Arithmetic
section NumberCompiler

open Layout

variable {R V : Type} [DecidableEq R]

def expressionSpace : Number V → Nat
  | .literal _ | .length | .variable _ => 0
  | .add a b | .sub a b | .mul a b => 2 + max (expressionSpace a) (expressionSpace b)

/-- Distinct registers for live parameters and temporary results. The
condition applies only to the finite interval reserved by the block. -/
structure ScratchSpace (source : V → R) (input dest : R) (scratch : Nat → R)
    (start count : Nat) : Prop where
  dest_input : dest ≠ input
  dest_source : ∀ i, dest ≠ source i
  input_separate : ∀ i, start ≤ i → i < start + count → scratch i ≠ input
  source_separate : ∀ i, start ≤ i → i < start + count → ∀ v, scratch i ≠ source v
  dest_separate : ∀ i, start ≤ i → i < start + count → scratch i ≠ dest
  injective : ∀ i j, start ≤ i → i < start + count → start ≤ j → j < start + count →
    scratch i = scratch j → i = j

def composeBinary (op : Arithmetic) (left right : Block (Register R)) (x y dest : R) :
    Block (Register R) :=
  .seq left (.seq right (binary op x y dest))

def constantCode (dest : R) (n : Nat) : Code R :=
  Routine.clear (user dest) :: emitBits dest (List.replicate n true)

def numberBlock (source : V → R) (input : R) (scratch : Nat → R) :
    (dest : R) → (off : Nat) → Number V → Block (Register R)
  | dest, _, .literal n => .actions (constantCode dest n)
  | dest, _, .variable v => .actions (Routine.length (source v) dest)
  | dest, _, .length => .actions (Routine.length input dest)
  | dest, off, .add a b => composeBinary .add
      (numberBlock source input scratch (scratch off) (off + 2) a)
      (numberBlock source input scratch (scratch (off + 1)) (off + 2) b)
      (scratch off) (scratch (off + 1)) dest
  | dest, off, .sub a b => composeBinary .sub
      (numberBlock source input scratch (scratch off) (off + 2) a)
      (numberBlock source input scratch (scratch (off + 1)) (off + 2) b)
      (scratch off) (scratch (off + 1)) dest
  | dest, off, .mul a b => composeBinary .mul
      (numberBlock source input scratch (scratch off) (off + 2) a)
      (numberBlock source input scratch (scratch (off + 1)) (off + 2) b)
      (scratch off) (scratch (off + 1)) dest

def layoutParameters (source : V → R) (input : R) (s : Registers (Register R)) : Parameters V :=
  ⟨s (user input), fun v => (s (user (source v))).length⟩

def ComputesNumber (block : Block (Register R)) (dest : R) (scratch : Nat → R)
    (off count : Nat) (value : Registers (Register R) → Nat) : Prop :=
  ∃ time size : Polynomial Nat, ∀ s n, RegisterBound s n →
    ∃ t, Block.RunsWithin block s t (time.eval n) ∧ RegisterBound t (size.eval n) ∧
      (t (user dest)).length = value s ∧
      ∀ r, r ≠ dest → (∀ j, off ≤ j → j < off + count → r ≠ scratch j) →
        t (user r) = s (user r)

private theorem constantBlock_computes (dest : R) (n : Nat) (scratch : Nat → R) (off : Nat) :
    ComputesNumber (.actions (constantCode dest n)) dest scratch off 0 (fun _ => n) := by
  obtain ⟨time, size, h⟩ := straightLine (constantCode dest n)
  refine ⟨time, size, fun s cap hcap => ?_⟩
  obtain ⟨hr, hs⟩ := h s cap hcap
  let u := Function.update s (user dest) []
  obtain ⟨he, hkeep, _⟩ := CircuitEmitterMachine.writes_correct u dest dest (List.replicate n true)
  refine ⟨runActions s (constantCode dest n), hr, hs, ?_, ?_⟩
  · simp only [constantCode, CircuitEmitterMachine.runActions_cons, CircuitEmitterMachine.clear_apply]
    change (runActions u (emitBits dest _ ) (user dest)).length = n
    rw [he]
    simp [u]
  · intro r hr _
    simp only [constantCode, CircuitEmitterMachine.runActions_cons, CircuitEmitterMachine.clear_apply]
    change runActions u (emitBits dest _) (user r) = s (user r)
    rw [hkeep r hr]
    simp [u, hr]

private theorem lengthBlock_computes (src dest : R) (scratch : Nat → R) (off : Nat) :
    ComputesNumber (.actions (Routine.length src dest)) dest scratch off 0
      (fun s => (s (user src)).length) := by
  obtain ⟨time, size, h⟩ := straightLine (Routine.length src dest)
  refine ⟨time, size, fun s cap hcap => ?_⟩
  obtain ⟨hr, hs⟩ := h s cap hcap
  obtain ⟨_, _, he, hkeep⟩ := CircuitEmitterMachine.copies_correct s src dest
  exact ⟨runActions s (Routine.length src dest), hr, hs,
    by rw [he, List.length_replicate], fun r hr _ => hkeep r hr⟩

omit [DecidableEq R] in
private theorem ScratchSpace.child {source : V → R} {input dest : R} {scratch : Nat → R}
    {off total n : Nat} (h : ScratchSpace source input dest scratch off (2 + total))
    (k : Nat) (hk : k < 2) (hn : n ≤ total) :
    ScratchSpace source input (scratch (off + k)) scratch (off + 2) n := by
  refine ⟨h.input_separate _ (by omega) (by omega), h.source_separate _ (by omega) (by omega),
    fun i h₁ h₂ => h.input_separate i (by omega) (by omega),
    fun i h₁ h₂ => h.source_separate i (by omega) (by omega), ?_, ?_⟩
  · intro i hi hi' he
    have hne := h.injective i (off + k) (by omega) (by omega) (by omega) (by omega) he
    omega
  · exact fun i j hi hi' hj hj' => h.injective i j (by omega) (by omega) (by omega) (by omega)

private theorem computesBinary {source : V → R} {input dest : R} {scratch : Nat → R}
    {off a b : Nat} (op : Arithmetic) {left right : Block (Register R)} {f g : Parameters V → Nat}
    (hp : ScratchSpace source input dest scratch off (2 + max a b))
    (hl : ComputesNumber left (scratch off) scratch (off + 2) a (f ∘ layoutParameters source input))
    (hr : ComputesNumber right (scratch (off + 1)) scratch (off + 2) b
      (g ∘ layoutParameters source input)) :
    ComputesNumber (composeBinary op left right (scratch off) (scratch (off + 1)) dest)
      dest scratch off (2 + max a b) (fun s =>
        op.eval (f (layoutParameters source input s)) (g (layoutParameters source input s))) := by
  have hxy : scratch off ≠ scratch (off + 1) := by
    intro he
    have hf := hp.injective off (off + 1) (by omega) (by omega) (by omega) (by omega) he
    omega
  have hx := hp.dest_separate off (by omega) (by omega)
  have hy := hp.dest_separate (off + 1) (by omega) (by omega)
  obtain ⟨p₁, n₁, h₁⟩ := hl
  obtain ⟨p₂, n₂, h₂⟩ := hr
  obtain ⟨p₃, n₃, h₃⟩ := binary_runs op (scratch off) (scratch (off + 1)) dest hxy hx hy
  refine ⟨p₁ + (p₂.comp n₁ + p₃.comp (n₂.comp n₁)), n₃.comp (n₂.comp n₁), ?_⟩
  intro s cap hs
  obtain ⟨u, hu, huSize, huf, hkeep₁⟩ := h₁ s cap hs
  obtain ⟨v, hv, hvSize, hvg, hkeep₂⟩ := h₂ u (n₁.eval cap) huSize
  obtain ⟨t, ht, htSize, hsout, hkeep₃⟩ := h₃ v (n₂.eval (n₁.eval cap)) hvSize
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  refine ⟨t, hu.seq (hv.seq ht), htSize, ?_, ?_⟩
  · have henv : layoutParameters source input u = layoutParameters source input s := by
      have hi := hkeep₁ input (Ne.symm (hp.input_separate off (by omega) (by omega)))
        (fun j hj hj' => Ne.symm (hp.input_separate j (by omega) (by omega)))
      have hc (k : V) := hkeep₁ (source k)
        (Ne.symm (hp.source_separate off (by omega) (by omega) k))
        (fun j hj hj' => Ne.symm (hp.source_separate j (by omega) (by omega) k))
      unfold layoutParameters
      rw [hi]
      congr 1
      funext k
      rw [hc k]
    have hleft := hkeep₂ (scratch off) hxy (fun j hj hj' he => by
      have hf := hp.injective off j (by omega) (by omega) (by omega) (by omega) he
      omega)
    rw [hsout, hleft, huf, hvg, Function.comp_apply, Function.comp_apply, henv]
  · intro r hr hkeep
    rw [hkeep₃ r hr (hkeep (off + 1) (by omega) (by omega)),
      hkeep₂ r (hkeep (off + 1) (by omega) (by omega))
        (fun j hj hj' => hkeep j (by omega) (by omega)),
      hkeep₁ r (hkeep off (by omega) (by omega)) (fun j hj hj' => hkeep j (by omega) (by omega))]

/-- Numerical expressions compiled to word-register code have polynomial
cost in the initial register lengths, and preserve every live parameter. -/
theorem numberBlock_computes (e : Number V) (source : V → R) (input : R) (scratch : Nat → R)
    (dest : R) (off : Nat) (h : ScratchSpace source input dest scratch off (expressionSpace e)) :
    ComputesNumber (numberBlock source input scratch dest off e)
      dest scratch off (expressionSpace e) (fun s => e.eval (layoutParameters source input s)) := by
  induction e generalizing dest off with
  | literal n => exact constantBlock_computes dest n scratch off
  | length => exact lengthBlock_computes input dest scratch off
  | «variable» v => exact lengthBlock_computes (source v) dest scratch off
  | add a b iha ihb =>
    exact computesBinary .add (f := fun p => a.eval p) (g := fun p => b.eval p) h (iha _ _ (h.child 0 (by omega) (Nat.le_max_left _ _)))
      (ihb _ _ (h.child 1 (by omega) (Nat.le_max_right _ _)))
  | sub a b iha ihb =>
    exact computesBinary .sub (f := fun p => a.eval p) (g := fun p => b.eval p) h (iha _ _ (h.child 0 (by omega) (Nat.le_max_left _ _)))
      (ihb _ _ (h.child 1 (by omega) (Nat.le_max_right _ _)))
  | mul a b iha ihb =>
    exact computesBinary .mul (f := fun p => a.eval p) (g := fun p => b.eval p) h (iha _ _ (h.child 0 (by omega) (Nat.le_max_left _ _)))
      (ihb _ _ (h.child 1 (by omega) (Nat.le_max_right _ _)))

end NumberCompiler
section Records

variable {R : Type} [DecidableEq R]

/-- Fields of the finite-alphabet circuit encoding. Unary fields use the
length of a register as their numerical argument. -/
inductive Field (R : Type) where
  | bits (word : Word)
  | unary (r : R)

def Field.render (s : Registers (Register R)) : Field R → Word
  | .bits word => word
  | .unary r => TimeModelSpec.unary (s (user r)).length

def Field.code (out : R) : Field R → Code R
  | .bits word => emitBits out word
  | .unary r => emitUnary r out

theorem fields_render (fields : List (Field R)) (out : R)
    (h : ∀ r, Field.unary r ∈ fields → r ≠ out) (s : Registers (Register R)) :
    let t := runActions s (fields.flatMap (Field.code out))
    t (user out) = (fields.flatMap (Field.render s)).reverse ++ s (user out) ∧
      AgreementExcept out s t := by
  induction fields generalizing s with
  | nil => simp [AgreementExcept]
  | cons a as ih =>
    let u := runActions s (a.code out)
    have hmain : u (user out) = (a.render s).reverse ++ s (user out) ∧
        AgreementExcept out s u := by
      cases a with
      | bits word =>
        have hh := CircuitEmitterMachine.writes_correct s out out word
        exact ⟨hh.1, hh.2.1⟩
      | unary r =>
        have hh := CircuitEmitterMachine.writes_correct s r out []
        exact ⟨hh.2.2.1, hh.2.2.2.1⟩
    obtain ⟨hword, hp⟩ := ih (fun r hr => h r (by simp [hr])) u
    have he : as.flatMap (Field.render u) = as.flatMap (Field.render s) := by
      apply List.flatMap_congr
      intro b hb
      cases b with
      | bits => rfl
      | unary r =>
        change TimeModelSpec.unary (u (user r)).length = TimeModelSpec.unary (s (user r)).length
        rw [hmain.2 r (h r (by simp [hb]))]
    simp only [List.flatMap_cons, CircuitEmitterMachine.runActions_append,
      List.reverse_append, List.append_assoc]
    refine ⟨?_, fun r hr => (hp r hr).trans (hmain.2 r hr)⟩
    change runActions u (as.flatMap (Field.code out)) (user out) = _
    rw [hword, he, hmain.1]

inductive GateRecord (R : Type) where
  | input
  | constant (bit : Bool)
  | not (source : R)
  | and (left right : R)

def GateRecord.gate (s : Registers (Register R)) : GateRecord R → Gate
  | .input => .input
  | .constant b => .constant b
  | .not r => .not (s (user r)).length
  | .and r t => .and (s (user r)).length (s (user t)).length

def GateRecord.fields : GateRecord R → List (Field R)
  | .input => [.bits [false, false]]
  | .constant b => [.bits [false, true, b]]
  | .not r => [.bits [true, false], .unary r]
  | .and l r => [.bits [true, true], .unary l, .unary r]

omit [DecidableEq R] in
theorem GateRecord.fields_encode (record : GateRecord R) (s : Registers (Register R)) :
    record.fields.flatMap (Field.render s) = encodeGate (record.gate s) := by
  cases record <;> simp [GateRecord.fields, GateRecord.gate, Field.render, encodeGate]

/-- Serializes one known gate constructor with numerical fields in registers. -/
def writeGate (out : R) (record : GateRecord R) : Block (Register R) :=
  .actions (record.fields.flatMap (Field.code out))

theorem writeGate_runs (out : R) (record : GateRecord R)
    (h : ∀ r, Field.unary r ∈ record.fields → r ≠ out) :
    ∃ time size : Polynomial Nat, ∀ s n, RegisterBound s n →
      ∃ t, Block.RunsWithin (writeGate out record) s t (time.eval n) ∧
        RegisterBound t (size.eval n) ∧
        t (user out) = (encodeGate (record.gate s)).reverse ++ s (user out) ∧
        AgreementExcept out s t := by
  let ops := record.fields.flatMap (Field.code out)
  obtain ⟨time, size, hr⟩ := straightLine ops
  refine ⟨time, size, fun s n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := hr s n hn
  have he := fields_render _ _ h s
  simp only [GateRecord.fields_encode] at he
  exact ⟨runActions s ops, h₁, h₂, he.1, he.2⟩

end Records
end Emitter
namespace Layout

open Turing Tableau

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin

/-- The order of a row is the control slots followed by each cell's lane
slots, in increasing cell order. Either enumeration gives the same row. -/
theorem enumerateSlots {α : Type} (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]
    (window : Nat) (f : Tableau.Slot tm window → α) :
    List.ofFn (fun j => f ((Tableau.slotIndex tm window).symm j)) =
      List.ofFn (fun j : Fin (Fintype.card (Option tm.Λ ⊕ tm.σ)) =>
        f (.inl ((Fintype.equivFin _).symm j))) ++
      (List.ofFn (fun (i : Fin window) => List.ofFn
        (fun j : Fin (Fintype.card (Σ k, Option (tm.Γ k))) =>
          f (.inr (i, (Fintype.equivFin _).symm j))))).flatten := by
  let nc := Fintype.card (Option tm.Λ ⊕ tm.σ)
  let nl := Fintype.card (Σ k, Option (tm.Γ k))
  let idx := Tableau.slotIndex tm window
  change List.ofFn (n := nc + window * nl) (fun j => f (idx.symm j)) = _
  rw [List.ofFn_add, List.ofFn_mul]
  congr 1
  · have h (j : Fin nc) : idx.symm (Fin.castAdd (window * nl) j) =
        .inl ((Fintype.equivFin _).symm j) := by
      apply idx.injective
      refine (idx.apply_symm_apply _).trans ?_
      apply Fin.ext
      unfold idx
      rw [Tableau.slotIndex_control, Equiv.apply_symm_apply]
      rfl
    exact congrArg List.ofFn (funext fun j => congrArg f (h j))
  · have h (i : Fin window) (j : Fin nl) (hj : i.val * nl + j.val < window * nl) :
        idx.symm (Fin.natAdd nc ⟨i.val * nl + j.val, hj⟩) =
          .inr (i, (Fintype.equivFin _).symm j) := by
      apply idx.injective
      refine (idx.apply_symm_apply _).trans ?_
      apply Fin.ext
      unfold idx
      rw [Tableau.slotIndex_cell, Equiv.apply_symm_apply]
      change nc + (i.val * nl + j.val) = nc + (j.val + nl * i.val)
      simp [Nat.mul_comm, Nat.add_comm]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    exact congrArg f (h i j _)

end Layout

namespace VerifierAssembly

open Turing

/-- The exact remaining machine requirement for the constructed circuit. -/
def HasEmitter : Prop :=
  ∀ {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
    (alphabets : ∀ k, Fintype (m.tm.Γ k)) (q : Polynomial Nat),
    let _ := alphabets
    ∃ (cap : Nat) (hc : TransitionBudget m cap), PolyTime id encodeCircuit (build m q cap hc)

/-- Verified tableau semantics, gate lowering, and the emitter yield the
compilation witness for the common verifier definition. -/
theorem compile_of_emitter (h : HasEmitter) : VerifierCircuitSpec.VerifierCompilation := by
  intro q verify hverify
  obtain ⟨m, ⟨alphabets⟩⟩ := hverify
  let _ := alphabets
  obtain ⟨cap, hc, hm⟩ := h m alphabets q
  exact ⟨build m q cap hc, build_simulates m q cap hc, build_inputs m q cap hc,
    build_lowers m q cap hc, build_size m q cap hc, hm⟩

end VerifierAssembly
namespace Emitter

section Tests

open Layout EmitterSpec EmitterSpec.Routine Register
open Function (update)

variable {R V : Type} [DecidableEq R]

def testNumber : Test V → Number V
  | .less x y => y - x
  | .equal x y => (x - y) + (y - x)
  | .inputBit i => i

private theorem test_less_as_nonzero (p : Parameters V) (x y : Number V) :
    (Test.less x y).eval p = decide (0 < (testNumber (.less x y)).eval p) := by
  simp [Test.eval, testNumber]

private theorem test_eq_as_zero (p : Parameters V) (x y : Number V) :
    (Test.equal x y).eval p = decide ((testNumber (.equal x y)).eval p = 0) := by
  change decide (x.eval p = y.eval p) =
    decide ((x.eval p - y.eval p) + (y.eval p - x.eval p) = 0)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Prepare the head test. Dropping the first i symbols of a protected input
gives its bit at the computed index. -/
def prepareTest (source : V → R) (input tmp : R) (scratch : Nat → R) (off : Nat)
    (test : Test V) : Block (Register R) :=
  let number := numberBlock source input scratch tmp off (testNumber test)
  match test with
  | .inputBit _ => .seq number (.actions (cancelCopies input tmp))
  | _ => number

def testLocation (tmp : R) : Test V → Register R
  | .inputBit _ => .second
  | _ => .user tmp

def testHead (test : Test V) : Option Bool → Bool :=
  match test with
  | .equal _ _ => Option.isNone
  | .less _ _ => Option.isSome
  | .inputBit _ => (·.getD false)

theorem prepareTest_runs (source : V → R) (input tmp : R) (scratch : Nat → R) (off : Nat)
    (test : Test V)
    (place : ScratchSpace source input tmp scratch off (expressionSpace (testNumber test))) :
    ∃ time size : Polynomial Nat, ∀ s n, RegisterBound s n →
      ∃ t, Block.RunsWithin (prepareTest source input tmp scratch off test) s t (time.eval n) ∧
        RegisterBound t (size.eval n) ∧
        testHead test (t (testLocation tmp test)).head? = test.eval (layoutParameters source input s) ∧
        ∀ r, r ≠ tmp → (∀ j, off ≤ j →
          j < off + expressionSpace (testNumber test) → r ≠ scratch j) → t (user r) = s (user r) := by
  have h := numberBlock_computes (testNumber test) source input scratch tmp off place
  obtain ⟨time, size, hnum⟩ := h
  cases test with
  | less a b =>
    refine ⟨time, size, fun s n hs => ?_⟩
    obtain ⟨t, hr, ht, hv, hkeep⟩ := hnum s n hs
    refine ⟨t, hr, ht, ?_, hkeep⟩
    dsimp only at hv
    rw [test_less_as_nonzero, ← hv]
    change (t (user tmp)).head?.isSome = decide (0 < (t (user tmp)).length)
    cases t (user tmp) <;> rfl
  | equal a b =>
    refine ⟨time, size, fun s n hs => ?_⟩
    obtain ⟨t, hr, ht, hv, hkeep⟩ := hnum s n hs
    refine ⟨t, hr, ht, ?_, hkeep⟩
    dsimp only at hv
    rw [test_eq_as_zero, ← hv]
    change (t (user tmp)).head?.isNone = decide ((t (user tmp)).length = 0)
    cases t (user tmp) <;> rfl
  | inputBit i =>
    let ops := cancelCopies input tmp
    obtain ⟨time', size', hcancel⟩ := straightLine ops
    refine ⟨time + time'.comp size, size'.comp size, fun s n hs => ?_⟩
    obtain ⟨u, hr, hu, hv, hkeep⟩ := hnum s n hs
    obtain ⟨hc, hz⟩ := hcancel u (size.eval n) hu
    simp only [Polynomial.eval_add, Polynomial.eval_comp]
    refine ⟨runActions u ops, hr.seq hc, hz, ?_, ?_⟩
    · have hreg := hkeep input (Ne.symm place.dest_input)
        (fun j hj hj' => Ne.symm (place.input_separate j hj hj'))
      change ((runActions u ops) second).head?.getD false = _
      rw [show ((runActions u ops) second).head? = (u (user input))[(u (user tmp)).length]? from
        CircuitEmitterMachine.indexed_read u input tmp, hreg, hv]
      rfl
    · intro r hr' hs'
      exact ((CircuitEmitterMachine.cancel_correct u input tmp).2.2 r).trans (hkeep r hr' hs')

def inspectCondition (r : Register R) (select : Option Bool → Bool)
    (yes no : Block (Register R)) : Block (Register R) :=
  .inspect r false (if select none then yes else no)
    (if select (some false) then yes else no) (if select (some true) then yes else no)

theorem inspectCondition_runs (r : Register R) (select : Option Bool → Bool)
    (yes no : Block (Register R)) (s t : Registers (Register R)) (time : Nat)
    (h : Block.RunsWithin (if select (s r).head? then yes else no) s t time) :
    Block.RunsWithin (inspectCondition r select yes no) s t (1 + time) := by
  obtain ⟨n, hn, hr⟩ := h
  refine ⟨1 + n, Nat.add_le_add_left hn _, ?_⟩
  cases he : (s r).head? with
  | none =>
    rw [he] at hr
    exact .empty he hr
  | some bit =>
    rw [he] at hr
    cases bit
    · exact .zero he hr
    · exact .one he hr

end Tests
end Emitter
namespace BooleanFormula

/-- The gates emitted by a formula depend on the length of its prefix. -/
def formulaGates : Nat → Formula Nat → List Gate × Nat
  | _, .var i => ([], i)
  | next, .constant b => ([.constant b], next)
  | next, .not p =>
    let (gates, i) := formulaGates next p
    (gates ++ [.not i], next + gates.length)
  | next, .and p q =>
    let (first, i) := formulaGates next p
    let (second, j) := formulaGates (next + first.length) q
    (first ++ second ++ [.and i j], next + first.length + second.length)

theorem lower_formulaGates (base : List Gate) (e : Formula Nat) :
    lower base e =
      let (gates, output) := formulaGates base.length e
      (base ++ gates, output) := by
  induction e generalizing base with
  | var => simp [lower, formulaGates]
  | constant => rfl
  | not p ih => simp [lower, formulaGates, ih, List.append_assoc]
  | and p q ih ih' => simp [lower, formulaGates, ih, ih', List.append_assoc, Nat.add_assoc]

@[simp] theorem formulaGates_length (next : Nat) (e : Formula Nat) :
    (formulaGates next e).1.length = e.gateCount := by
  have h := congrArg (fun p : List Gate × Nat => p.1.length)
    (lower_formulaGates (List.replicate next Gate.input) e)
  simp only [lower_length, List.length_append, List.length_replicate] at h
  exact Nat.add_left_cancel h.symm

end BooleanFormula

namespace Emitter

open EmitterSpec EmitterSpec.Routine Register

section WriteOne

variable {R : Type} [DecidableEq R]

def clearScratch : Code R :=
  [clear first, clear second, clear third]

theorem clearScratch_user (s : Registers (Register R)) (r : R) :
    (runActions s clearScratch) (user r) = s (user r) := by
  simp [clearScratch, CircuitEmitterMachine.clear_apply]

theorem clearScratch_empty (s : Registers (Register R)) :
    (runActions s clearScratch) first = [] ∧ (runActions s clearScratch) second = [] ∧
      (runActions s clearScratch) third = [] := by
  simp [clearScratch, CircuitEmitterMachine.clear_apply]

/-- Emit one gate, return its address, and advance the gate counter. -/
def writeOne (out next dest : R) (record : GateRecord R) : Block (Register R) :=
  .actions (record.fields.flatMap (Field.code out) ++
    Routine.length next dest ++ [.push (user next) true] ++ clearScratch)

theorem writeOne_runs (out next dest : R) (record : GateRecord R)
    (hon : out ≠ next) (hod : out ≠ dest) (hnd : next ≠ dest)
    (h : ∀ r, Field.unary r ∈ record.fields → r ≠ out) :
    ∃ time size : Polynomial Nat, ∀ s n, RegisterBound s n →
      ∃ t, Block.RunsWithin (writeOne out next dest record) s t (time.eval n) ∧
        RegisterBound t (size.eval n) ∧
        t (user out) = (encodeGate (record.gate s)).reverse ++ s (user out) ∧
        (t (user next)).length = (s (user next)).length + 1 ∧
        (t (user dest)).length = (s (user next)).length ∧
        (∀ r, r ≠ out → r ≠ next → r ≠ dest → t (user r) = s (user r)) ∧
        t first = [] ∧ t second = [] ∧ t third = [] := by
  let fields := record.fields.flatMap (Field.code out)
  let ops := fields ++ Routine.length next dest ++ [.push (user next) true] ++ clearScratch
  obtain ⟨time, size, hr⟩ := straightLine ops
  refine ⟨time, size, fun s n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := hr s n hn
  let u := runActions s fields
  let v := runActions u (Routine.length next dest)
  let added := Function.update v (user next) (true :: v (user next))
  let t := runActions added clearScratch
  have hEq : runActions s ops = t := by
    simp only [t, ops, added, v, u, CircuitEmitterMachine.runActions_append,
      CircuitEmitterMachine.runActions_cons, CircuitEmitterMachine.runActions_nil, Action.apply]
  have hfields := fields_render record.fields out h s
  rw [GateRecord.fields_encode] at hfields
  change u (user out) = (encodeGate (record.gate s)).reverse ++ s (user out) ∧
    AgreementExcept out s u at hfields
  obtain ⟨_, _, hdest, hkeep⟩ := CircuitEmitterMachine.copies_correct u next dest
  rw [hEq] at h₁ h₂
  refine ⟨t, h₁, h₂, ?_, ?_, ?_, ?_, clearScratch_empty added⟩
  · rw [show t (user out) = _ from clearScratch_user added out]
    have htemp : added (user out) = u (user out) := by
      have he : added (user out) = v (user out) := by simp [added, hon]
      exact he.trans (hkeep out hod)
    exact htemp.trans hfields.1
  · rw [show t (user next) = _ from clearScratch_user added next]
    simp only [added, Function.update_self, List.length_cons]
    change (runActions u (Routine.length next dest) (user next)).length + 1 = _
    rw [hkeep next hnd, hfields.2 next (Ne.symm hon)]
  · rw [show t (user dest) = _ from clearScratch_user added dest]
    have htemp : added (user dest) = List.replicate (u (user next)).length true := by
      simp only [added, Function.update_of_ne (show user dest ≠ user next from
        fun h => hnd (user.inj h).symm)]
      exact hdest
    rw [htemp, List.length_replicate, hfields.2 next (Ne.symm hon)]
  · intro r hro hrn hrd
    rw [show t (user r) = _ from clearScratch_user added r]
    have hr' : added (user r) = v (user r) := by simp [added, hrn]
    exact hr'.trans ((hkeep r hrd).trans (hfields.2 r hro))

end WriteOne
end Emitter
namespace BooleanFormula

/-- The right-associated conjunction emits the leaf constant and then the
conjunction gates in reverse input order. -/
def conjunctionGates (index : Nat) : List Nat → List Gate
  | [] => []
  | a :: as => .and a index :: conjunctionGates (index + 1) as

@[simp] theorem conjunctionGates_length (index : Nat) (as : List Nat) :
    (conjunctionGates index as).length = as.length := by
  induction as generalizing index with
  | nil => rfl
  | cons a as ih => simp [conjunctionGates, ih]

theorem conjunctionGates_append (index : Nat) (as bs : List Nat) :
    conjunctionGates index (as ++ bs) =
      conjunctionGates index as ++ conjunctionGates (index + as.length) bs := by
  induction as generalizing index with
  | nil => simp [conjunctionGates]
  | cons a as ih =>
    simp only [conjunctionGates, List.cons_append, List.length_cons, ih]
    rw [show index + 1 + as.length = index + (as.length + 1) by omega]

theorem conjunctionGates_bound (index width : Nat) (as : List Nat)
    (h : ∀ a ∈ as, a < width) (hi : index + as.length ≤ width) :
    ((conjunctionGates index as).flatMap encodeGate).length ≤ as.length * (2 * width + 4) := by
  induction as generalizing index with
  | nil => simp [conjunctionGates]
  | cons a as ih =>
    have hlen : (encodeGate (.and a index)).length ≤ 2 * width + 4 := by
      have ha := h a (by simp)
      simp [encodeGate, TimeModelSpec.unary] at *
      omega
    have ht := ih (index + 1) (fun b hb => h b (by simp [hb])) (by simp at hi; omega)
    simpa only [conjunctionGates, List.flatMap_cons, List.length_cons, List.length_append,
      Nat.add_mul, Nat.one_mul, Nat.add_comm _ (2 * width + 4)] using Nat.add_le_add hlen ht

theorem formulaGates_varConjunction (index : Nat) (as : List Nat) :
    formulaGates index (Formula.all (as.map Formula.var)) =
      (.constant true :: conjunctionGates index as.reverse, index + as.length) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [Formula.all, formulaGates, ih, List.reverse_cons, conjunctionGates_append,
      conjunctionGates]

theorem formulaGates_flags (index n : Nat) :
    formulaGates index (Tableau.CertificateSignals.flagPrefix n) =
      (.constant true :: conjunctionGates index (List.range n).reverse, index + n) := by
  simpa only [Tableau.CertificateSignals.flagPrefix, List.length_range] using
    formulaGates_varConjunction index (List.range n)

end BooleanFormula

namespace Emitter

open EmitterSpec EmitterSpec.Routine Register BooleanFormula

section Flags

variable {R : Type} [DecidableEq R]

def writeFlagTail (out next dest count : R) : Block (Register R) :=
  .loop (user count) (writeOne out next dest (.and count dest))

def writeFlags (out next dest count : R) : Block (Register R) :=
  .seq (writeOne out next dest (.constant true)) (writeFlagTail out next dest count)

private theorem rangeReverse_step {n k : Nat} (h : k + 1 ≤ n) :
    (List.range n).reverse.take (n - k) =
      (List.range n).reverse.take (n - (k + 1)) ++ [k] := by
  let j := n - (k + 1)
  have hj : j < (List.range n).reverse.length := by
    simp only [List.length_reverse, List.length_range]
    omega
  rw [show n - k = j + 1 by omega, List.take_succ_eq_append_getElem hj]
  congr 2
  rw [List.getElem_reverse, List.getElem_range]
  simp only [List.length_range]
  omega

private noncomputable def flagRoom : Polynomial Nat :=
  Polynomial.X + Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) +
    Polynomial.C 2 * Polynomial.X + Polynomial.C 3

private theorem flagRoom_eval (cap : Nat) :
    flagRoom.eval cap = cap + cap * (4 * cap + 6) + 2 * cap + 3 := by
  simp [flagRoom]

theorem writeFlagTail_runs (out next dest count : R)
    (hon : out ≠ next) (hod : out ≠ dest) (hnd : next ≠ dest)
    (hco : count ≠ out) (hcn : count ≠ next) (hcd : count ≠ dest) :
    ∃ time size : Polynomial Nat, ∀ s cap,
      RegisterBound s cap → (s (user next)).length = (s (user dest)).length + 1 →
      ∃ t, Block.RunsWithin (writeFlagTail out next dest count) s t (time.eval cap) ∧
        RegisterBound t (size.eval cap) ∧
        t (user out) = ((conjunctionGates (s (user dest)).length
          (List.range (s (user count)).length).reverse).flatMap encodeGate).reverse ++ s (user out) ∧
        (t (user next)).length = (s (user next)).length + (s (user count)).length ∧
        (t (user dest)).length = (s (user dest)).length + (s (user count)).length ∧
        t (user count) = [] ∧
        ∀ r, r ≠ out → r ≠ next → r ≠ dest → r ≠ count → t (user r) = s (user r) := by
  have hrecord : ∀ r, Field.unary r ∈ (GateRecord.and count dest).fields → r ≠ out := by
    intro r hr
    simp [GateRecord.fields] at hr
    rcases hr with rfl | rfl
    · exact hco
    · exact Ne.symm hod
  obtain ⟨t₀, _, hwrite⟩ := writeOne_runs out next dest (.and count dest) hon hod hnd hrecord
  refine ⟨Polynomial.X * (t₀.comp flagRoom + 1) + 1, flagRoom, fun s cap hs hn => ?_⟩
  let n := (s (user count)).length
  let start := (s (user dest)).length
  let indices := (List.range n).reverse
  let prefixGates (k : Nat) := conjunctionGates start (indices.take (n - k))
  let I (k : Nat) (t : Registers (Register R)) :=
    k ≤ n ∧ (t (user next)).length = start + (n - k) + 1 ∧
    (t (user dest)).length = start + (n - k) ∧
    t (user out) = ((prefixGates k).flatMap encodeGate).reverse ++ s (user out) ∧
    (t first).length + 1 ≤ cap ∧ (t second).length + 1 ≤ cap ∧ (t third).length + 1 ≤ cap ∧
    (∀ r, r ≠ out → r ≠ next → r ≠ dest → r ≠ count → t (user r) = s (user r))
  have hn_le : n ≤ cap := (Nat.le_add_right _ _).trans (hs (user count))
  have hstart : start ≤ cap := (Nat.le_add_right _ _).trans (hs (user dest))
  have hs_out := hs (user out)
  have hroom : cap ≤ flagRoom.eval cap := by rw [flagRoom_eval]; omega
  have within {k t} (hI : I k t) (hcount : (t (user count)).length = k) :
      RegisterBound t (flagRoom.eval cap) := by
    obtain ⟨hk, hnext, hdest, hout, hf, ha, hb, hkeep⟩ := hI
    have hlen (k : Nat) : (indices.take (n - k)).length = n - k := by
      simp [indices, List.length_take]
    have hcode := conjunctionGates_bound start (start + n + 1) (indices.take (n - k))
      (by
        intro a ha
        have hmem := List.mem_of_mem_take ha
        have hlt : a < n := by simpa [indices] using hmem
        omega)
      (by rw [hlen]; omega)
    have hcode' : ((prefixGates k).flatMap encodeGate).length ≤ cap * (4 * cap + 6) := by
      apply hcode.trans
      rw [hlen]
      exact Nat.mul_le_mul (Nat.sub_le _ _ |>.trans hn_le) (by omega)
    intro r
    cases r with
    | first => exact hf.trans hroom
    | second => exact ha.trans hroom
    | third => exact hb.trans hroom
    | user r =>
      by_cases hro : r = out
      · subst r
        rw [hout, List.length_append, List.length_reverse, flagRoom_eval]
        omega
      by_cases hrn : r = next
      · subst r
        rw [hnext, flagRoom_eval]
        omega
      by_cases hrd : r = dest
      · subst r
        rw [hdest, flagRoom_eval]
        omega
      by_cases hrc : r = count
      · subst r
        rw [hcount, flagRoom_eval]
        omega
      · rw [hkeep r hro hrn hrd hrc]
        exact (hs (user r)).trans hroom
  have hstep : ∀ k t, I (k + 1) t → (t (user count)).length = k + 1 →
      ∃ u, I k u ∧ (u (user count)).length = k ∧
        Block.RunsWithin (writeOne out next dest (.and count dest))
          (Block.inspectRegs (user count) true t) u (t₀.eval (flagRoom.eval cap)) := by
    intro k t hI hcount
    have ht := within hI hcount
    obtain ⟨hk, hnext, hdest, hout, hf, ha, hb, hkeep⟩ := hI
    let popped := Block.inspectRegs (user count) true t
    have hp : RegisterBound popped (flagRoom.eval cap) := by
      apply updated_bound _ _ _ ht
      have hl := ht (user count)
      simp [List.length_tail]
      omega
    have keep (r : R) (h : r ≠ count) : popped (user r) = t (user r) := by
      simp [popped, Block.inspectRegs, h]
    have hpc : (popped (user count)).length = k := by
      simp [popped, Block.inspectRegs, List.length_tail, hcount]
    obtain ⟨u, hu, _, hwrite, hun, hud, hpres, huf, hua, hub⟩ :=
      hwrite popped _ hp
    have hbpos := (Nat.le_add_left _ _).trans (hs first)
    refine ⟨u, ⟨by omega, ?_, ?_, ?_, by simpa [huf] using hbpos,
      by simpa [hua] using hbpos, by simpa [hub] using hbpos, ?_⟩, ?_, hu⟩
    · rw [hun, keep next (Ne.symm hcn), hnext]
      omega
    · rw [hud, keep next (Ne.symm hcn), hnext]
      omega
    · rw [hwrite, keep out (Ne.symm hco), hout]
      unfold prefixGates
      rw [show indices.take (n - k) = indices.take (n - (k + 1)) ++ [k] from rangeReverse_step hk,
        conjunctionGates_append, List.flatMap_append, List.reverse_append]
      have hlen : (indices.take (n - (k + 1))).length = n - (k + 1) := by
        simp [indices, List.length_take]
      simp [conjunctionGates, GateRecord.gate, hpc, keep dest (Ne.symm hcd), hdest, hlen,
        List.append_assoc]
    · intro r hr₁ hr₂ hr₃ hr₄
      rw [hpres r hr₁ hr₂ hr₃, keep r hr₄, hkeep r hr₁ hr₂ hr₃ hr₄]
    · rw [hpres count hco hcn hcd, hpc]
  have hI : I n s := by
    simp [I, prefixGates, conjunctionGates, start, hn, hs first, hs second, hs third]
  obtain ⟨t, ht, ht0, hr⟩ := Block.runs_loop (user count) _ I _ hstep n s hI rfl
  have hsize := within ht (by simp [ht0])
  obtain ⟨_, hnext, hd, hw, _, _, _, hkeep⟩ := ht
  have htake : indices.take (n - 0) = indices := by simp [indices]
  refine ⟨t, hr.weaken ?_, hsize, ?_, ?_, ?_, ht0, hkeep⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_comp]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn_le) _
  · change t (user out) = ((conjunctionGates start indices).flatMap encodeGate).reverse ++ s (user out)
    simpa only [prefixGates, htake] using hw
  · simp only [Nat.sub_zero] at hnext
    rw [hnext, hn]
    omega
  · simpa using hd

end Flags
end Emitter

namespace Emitter

open EmitterSpec EmitterSpec.Routine Register
open BooleanFormula

section Costed

variable {R : Type} [DecidableEq R]

/-- A block with a verified polynomial cost and register-size effect relative
to its input registers. Its semantic relation describes the resulting words. -/
def Costed (block : Block (Register R))
    (post : Registers (Register R) → Registers (Register R) → Prop) : Prop :=
  ∃ time size : Polynomial Nat, ∀ s n, RegisterBound s n →
    ∃ t, Block.RunsWithin block s t (time.eval n) ∧ RegisterBound t (size.eval n) ∧ post s t

theorem Costed.consequence {block : Block (Register R)} {p q : Registers (Register R) →
    Registers (Register R) → Prop} (h : Costed block p)
    (h' : ∀ s t, p s t → q s t) : Costed block q := by
  obtain ⟨time, size, hr⟩ := h
  refine ⟨time, size, fun s n hs => ?_⟩
  obtain ⟨t, ht, hlen, hp⟩ := hr s n hs
  exact ⟨t, ht, hlen, h' s t hp⟩

theorem Costed.sequence {x y : Block (Register R)} {p q r : Registers (Register R) →
    Registers (Register R) → Prop} (hx : Costed x p) (hy : Costed y q)
    (hr : ∀ s t u, p s t → q t u → r s u) : Costed (.seq x y) r := by
  obtain ⟨tx, sx, h₁⟩ := hx
  obtain ⟨ty, sy, h₂⟩ := hy
  refine ⟨tx + ty.comp sx, sy.comp sx, fun s n hs => ?_⟩
  obtain ⟨t, ht, hn, hp⟩ := h₁ s n hs
  obtain ⟨u, hu, hn', hq⟩ := h₂ t (sx.eval n) hn
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  exact ⟨u, ht.seq hu, hn', hr s t u hp hq⟩

theorem Costed.inspect (r : Register R) (select : Option Bool → Bool)
    {yes no : Block (Register R)} {p q : Registers (Register R) → Registers (Register R) → Prop}
    (hy : Costed yes p) (hn : Costed no q) :
    Costed (inspectCondition r select yes no) (fun s t =>
      if select (s r).head? then p s t else q s t) := by
  obtain ⟨ty, sy, hy⟩ := hy
  obtain ⟨tn, sn, hn⟩ := hn
  refine ⟨1 + (ty + tn), sy + sn, fun s n hs => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  have hyTime : 1 + ty.eval n ≤ 1 + (ty.eval n + tn.eval n) := by omega
  have hnTime : 1 + tn.eval n ≤ 1 + (ty.eval n + tn.eval n) := by omega
  cases hsel : select (s r).head?
  · obtain ⟨t, ht, hlen, hp⟩ := hn s n hs
    have hr := inspectCondition_runs r select yes no s t (tn.eval n) (by simpa [hsel] using ht)
    exact ⟨t, hr.weaken hnTime, hlen.mono (Nat.le_add_left _ _), by simpa [hsel] using hp⟩
  · obtain ⟨t, ht, hlen, hp⟩ := hy s n hs
    have hr := inspectCondition_runs r select yes no s t (ty.eval n) (by simpa [hsel] using ht)
    exact ⟨t, hr.weaken hyTime, hlen.mono (Nat.le_add_right _ _), by simpa [hsel] using hp⟩

/-- The memory and buffer effects of appending gates and returning an address. -/
structure GateEffect (out next dest : R) (s t : Registers (Register R))
    (gates : List Gate) (wire : Nat) : Prop where
  written : t (user out) = (gates.flatMap encodeGate).reverse ++ s (user out)
  nextValue : (t (user next)).length = (s (user next)).length + gates.length
  result : (t (user dest)).length = wire

theorem costed_one (out next dest : R) (record : GateRecord R)
    (hon : out ≠ next) (hod : out ≠ dest) (hnd : next ≠ dest)
    (h : ∀ r, Field.unary r ∈ record.fields → r ≠ out) :
    Costed (writeOne out next dest record) (fun s t =>
      GateEffect out next dest s t [record.gate s] (s (user next)).length ∧
        ∀ r, r ≠ out → r ≠ next → r ≠ dest → t (user r) = s (user r)) := by
  obtain ⟨time, size, hr⟩ := writeOne_runs out next dest record hon hod hnd h
  refine ⟨time, size, fun s n hs => ?_⟩
  obtain ⟨t, ht, hlen, hout, hx, hy, hp, _⟩ := hr s n hs
  exact ⟨t, ht, hlen, ⟨by simpa using hout, hx, hy⟩, hp⟩

theorem costed_flags (out next dest count : R)
    (hon : out ≠ next) (hod : out ≠ dest) (hnd : next ≠ dest)
    (hco : count ≠ out) (hcn : count ≠ next) (hcd : count ≠ dest) :
    Costed (writeFlags out next dest count) (fun s t =>
      let k := (s (user count)).length
      let result := formulaGates (s (user next)).length (Tableau.CertificateSignals.flagPrefix k)
      GateEffect out next dest s t result.1 result.2 ∧
      ∀ r, r ≠ out → r ≠ next → r ≠ dest → r ≠ count → t (user r) = s (user r)) := by
  obtain ⟨tx, sx, hx⟩ := writeOne_runs out next dest (.constant true) hon hod hnd (by
    simp [GateRecord.fields])
  obtain ⟨ty, sy, hy⟩ := writeFlagTail_runs out next dest count hon hod hnd hco hcn hcd
  refine ⟨tx + ty.comp sx, sy.comp sx, fun s n hs => ?_⟩
  obtain ⟨u, hu, hsize, hw, hnext, hdest, hkeep, _⟩ := hx s n hs
  have hrel : (u (user next)).length = (u (user dest)).length + 1 := hnext.trans (by rw [hdest])
  obtain ⟨t, ht, hlen, hout, hn, hd, _, hp⟩ := hy u (sx.eval n) hsize hrel
  have hc := hkeep count hco hcn hcd
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  refine ⟨t, hu.seq ht, hlen, ?_, fun r h₁ h₂ h₃ h₄ => (hp r h₁ h₂ h₃ h₄).trans (hkeep r h₁ h₂ h₃)⟩
  simp only [formulaGates_flags]
  constructor
  · rw [hout, hdest, hc, hw]
    simp [GateRecord.gate, List.reverse_append, List.append_assoc]
  · rw [hn, hnext, hc]
    simp only [List.length_cons, conjunctionGates_length, List.length_reverse, List.length_range]
    omega
  · rw [hd, hdest, hc]

end Costed
end Emitter

namespace Emitter

open Layout EmitterSpec EmitterSpec.Routine Register BooleanFormula

section TemplateCompiler

variable {R V : Type} [DecidableEq R]

def templateSpace : Layout.Template V → Nat
  | .var i => expressionSpace i
  | .constant _ => 0
  | .not f => templateSpace f
  | .and f g => 1 + max (templateSpace f) (templateSpace g)
  | .branch test f g => 1 + max (expressionSpace (testNumber test))
      (max (templateSpace f) (templateSpace g))
  | .flags n => 1 + expressionSpace n

def emitTemplate (source : V → R) (input out next : R) (scratch : Nat → R) :
    (dest : R) → (off : Nat) → Layout.Template V → Block (Register R)
  | dest, off, .var i => numberBlock source input scratch dest off i
  | dest, _, .constant b => writeOne out next dest (.constant b)
  | dest, off, .not f =>
    .seq (emitTemplate source input out next scratch dest off f)
      (writeOne out next dest (.not dest))
  | dest, off, .and f g =>
    .seq (emitTemplate source input out next scratch dest (off + 1) f)
      (.seq (emitTemplate source input out next scratch (scratch off) (off + 1) g)
        (writeOne out next dest (.and dest (scratch off))))
  | dest, off, .branch test f g =>
    .seq (prepareTest source input (scratch off) scratch (off + 1) test)
      (inspectCondition (testLocation (scratch off) test) (testHead test)
        (emitTemplate source input out next scratch dest (off + 1) f)
        (emitTemplate source input out next scratch dest (off + 1) g))
  | dest, off, .flags n =>
    .seq (numberBlock source input scratch (scratch off) (off + 1) n)
      (writeFlags out next dest (scratch off))

/-- Scratch addresses and destinations preserve the immutable parameters.
The gate counter and word buffer have dedicated registers. -/
structure EmissionSpace (source : V → R) (input out next dest : R)
    (scratch : Nat → R) (off space : Nat) : Prop extends
    ScratchSpace source input dest scratch off space where
  out_next : out ≠ next
  out_dest : out ≠ dest
  next_dest : next ≠ dest
  out_input : out ≠ input
  next_input : next ≠ input
  out_source : ∀ v, out ≠ source v
  next_source : ∀ v, next ≠ source v
  scratch_out : ∀ i, off ≤ i → i < off + space → scratch i ≠ out
  scratch_next : ∀ i, off ≤ i → i < off + space → scratch i ≠ next

def Away (r : R) (scratch : Nat → R) (off count : Nat) : Prop :=
  ∀ i, off ≤ i → i < off + count → r ≠ scratch i

omit [DecidableEq R] in
theorem Away.slice {r : R} {scratch : Nat → R} {off count : Nat}
    (h : Away r scratch off count) (start len : Nat) (h₁ : off ≤ start)
    (h₂ : start + len ≤ off + count) : Away r scratch start len :=
  fun j hj hj' => h j (by omega) (by omega)

def Kept (out next dest : R) (scratch : Nat → R) (off size : Nat)
    (s t : Registers (Register R)) : Prop :=
  ∀ r, r ≠ out → r ≠ next → r ≠ dest → Away r scratch off size →
    t (user r) = s (user r)

omit [DecidableEq R] in
theorem EmissionSpace.suffix {source : V → R} {input out next dest : R}
    {scratch : Nat → R} {off size : Nat} (h : EmissionSpace source input out next dest scratch off size)
    (len : Nat) (hl : 1 + len ≤ size) :
    EmissionSpace source input out next dest scratch (off + 1) len := by
  refine ⟨⟨h.dest_input, h.dest_source, ?_, ?_, ?_, ?_⟩, h.out_next, h.out_dest, h.next_dest,
    h.out_input, h.next_input, h.out_source, h.next_source, ?_, ?_⟩
  · exact fun i hi hi' => h.input_separate i (by omega) (by omega)
  · exact fun i hi hi' => h.source_separate i (by omega) (by omega)
  · exact fun i hi hi' => h.dest_separate i (by omega) (by omega)
  · exact fun i j hi hi' hj hj' => h.injective i j (by omega) (by omega) (by omega) (by omega)
  · exact fun i hi hi' => h.scratch_out i (by omega) (by omega)
  · exact fun i hi hi' => h.scratch_next i (by omega) (by omega)

omit [DecidableEq R] in
theorem EmissionSpace.reserve {source : V → R} {input out next dest : R}
    {scratch : Nat → R} {off size : Nat} (h : EmissionSpace source input out next dest scratch off size)
    (len : Nat) (hl : 1 + len ≤ size) :
    EmissionSpace source input out next (scratch off) scratch (off + 1) len := by
  have s := h.suffix len hl
  refine ⟨⟨h.input_separate _ (by omega) (by omega),
    h.source_separate _ (by omega) (by omega), s.input_separate, s.source_separate, ?_,
    s.injective⟩, h.out_next, Ne.symm (h.scratch_out _ (by omega) (by omega)),
    Ne.symm (h.scratch_next _ (by omega) (by omega)), h.out_input, h.next_input,
    h.out_source, h.next_source, s.scratch_out, s.scratch_next⟩
  intro i hi hi' he
  have hix := h.injective i off (by omega) (by omega) (by omega) (by omega) he
  omega

omit [DecidableEq R] in
theorem layoutParameters_agree (source : V → R) (input : R) {s t : Registers (Register R)}
    (hi : t (user input) = s (user input)) (hc : ∀ v, t (user (source v)) = s (user (source v))) :
    layoutParameters source input t = layoutParameters source input s := by
  unfold layoutParameters
  rw [hi]
  congr 1
  funext v
  rw [hc v]

omit [DecidableEq R] in
theorem Kept.parameters {source : V → R} {input out next dest : R} {scratch : Nat → R}
    {off size : Nat} (h : EmissionSpace source input out next dest scratch off size)
    {s t : Registers (Register R)} (hk : Kept out next dest scratch off size s t) :
    layoutParameters source input t = layoutParameters source input s := by
  apply layoutParameters_agree
  · exact hk input (Ne.symm h.out_input) (Ne.symm h.next_input) (Ne.symm h.dest_input)
      (fun j hj hj' => Ne.symm (h.input_separate j hj hj'))
  · intro v
    exact hk (source v) (Ne.symm (h.out_source v)) (Ne.symm (h.next_source v)) (Ne.symm (h.dest_source v))
      (fun j hj hj' => Ne.symm (h.source_separate j hj hj' v))

omit [DecidableEq R] in
theorem GateEffect.append {out next d e : R} {s t u : Registers (Register R)}
    {gs hs : List Gate} {i j : Nat} (a : GateEffect out next d s t gs i)
    (b : GateEffect out next e t u hs j) : GateEffect out next e s u (gs ++ hs) j :=
  ⟨by rw [b.written, a.written, List.flatMap_append, List.reverse_append, List.append_assoc],
    by rw [b.nextValue, a.nextValue, List.length_append, Nat.add_assoc], b.result⟩

def TemplateResult (source : V → R) (input out next dest : R) (scratch : Nat → R)
    (off : Nat) (e : Layout.Template V) (s t : Registers (Register R)) : Prop :=
  let (gates, wire) := formulaGates (s (user next)).length (e.eval (layoutParameters source input s))
  GateEffect out next dest s t gates wire ∧
    Kept out next dest scratch off (templateSpace e) s t

private theorem numericPost {source : V → R} {input dest : R} {scratch : Nat → R} {off : Nat}
    (n : Number V) (hp : ScratchSpace source input dest scratch off (expressionSpace n)) :
    Costed (numberBlock source input scratch dest off n) (fun s t =>
      (t (user dest)).length = n.eval (layoutParameters source input s) ∧
      ∀ r, r ≠ dest → Away r scratch off (expressionSpace n) → t (user r) = s (user r)) :=
  numberBlock_computes n source input scratch dest off hp

omit [DecidableEq R] in
private theorem number_keeps_parameters {source : V → R} {input dest : R} {scratch : Nat → R}
    {off count : Nat} (hp : ScratchSpace source input dest scratch off count)
    {s t : Registers (Register R)}
    (h : ∀ r, r ≠ dest → Away r scratch off count → t (user r) = s (user r)) :
    layoutParameters source input t = layoutParameters source input s := by
  apply layoutParameters_agree
  · exact h input (Ne.symm hp.dest_input) (fun j hj hj' => Ne.symm (hp.input_separate j hj hj'))
  · intro v
    exact h (source v) (Ne.symm (hp.dest_source v))
      (fun j hj hj' => Ne.symm (hp.source_separate j hj hj' v))

/-- Each finite template emits its exact gate block in polynomial time in the
incoming register lengths. References read the immutable numerical parameters. -/
theorem emitTemplate_costed (e : Layout.Template V) (source : V → R) (input out next dest : R)
    (scratch : Nat → R) (off : Nat)
    (h : EmissionSpace source input out next dest scratch off (templateSpace e)) :
    Costed (emitTemplate source input out next scratch dest off e)
      (TemplateResult source input out next dest scratch off e) := by
  induction e generalizing dest off with
  | var n =>
    refine (numericPost n h.toScratchSpace).consequence ?_
    intro s u ⟨hn, hk⟩
    refine ⟨⟨?_, ?_, hn⟩, fun r _ _ hr ha => hk r hr ha⟩
    · simpa using hk out h.out_dest (fun j hj hj' => Ne.symm (h.scratch_out j hj hj'))
    · have hlen := congrArg List.length
        (hk next h.next_dest (fun j hj hj' => Ne.symm (h.scratch_next j hj hj')))
      simpa using hlen
  | constant b =>
    refine (costed_one out next dest (.constant b) h.out_next h.out_dest h.next_dest
      (by simp [GateRecord.fields])).consequence ?_
    intro s u ⟨he, hk⟩
    exact ⟨he, fun r hro hrn hrd _ => hk r hro hrn hrd⟩
  | not f ih =>
    have ha := ih dest off h
    have hb := costed_one out next dest (.not dest) h.out_next h.out_dest h.next_dest
      (by intro r hr; simp [GateRecord.fields] at hr; subst r; exact Ne.symm h.out_dest)
    refine ha.sequence hb ?_
    intro s t u hp ⟨he, hk⟩
    let result := formulaGates (s (user next)).length (f.eval (layoutParameters source input s))
    change GateEffect out next dest s t result.1 result.2 ∧ _ at hp
    have hnext := hp.1.nextValue
    have hg : (GateRecord.not dest).gate t = Gate.not result.2 := hp.1.result ▸ rfl
    rw [hg, hnext] at he
    change GateEffect out next dest s u (result.1 ++ [.not result.2])
      ((s (user next)).length + result.1.length) ∧ _
    exact ⟨hp.1.append he, fun r hro hrn hrd hra => (hk r hro hrn hrd).trans (hp.2 r hro hrn hrd hra)⟩
  | and f g ih ih' =>
    let z := scratch off
    have haPlace := h.suffix (templateSpace f) (by
      change 1 + templateSpace f ≤ 1 + max (templateSpace f) (templateSpace g)
      omega)
    have hbPlace := h.reserve (templateSpace g) (by
      change 1 + templateSpace g ≤ 1 + max (templateSpace f) (templateSpace g)
      omega)
    have ha := ih dest (off + 1) haPlace
    have hb := ih' z (off + 1) hbPlace
    have hc := costed_one out next dest (.and dest z) h.out_next h.out_dest h.next_dest
      (by
        intro r hr
        simp [GateRecord.fields] at hr
        rcases hr with rfl | rfl
        · exact Ne.symm h.out_dest
        · exact Ne.symm hbPlace.out_dest)
    refine ha.sequence (hb.sequence (r := fun t v => ∃ u,
      TemplateResult source input out next z scratch (off + 1) g t u ∧
      GateEffect out next dest u v [(.and dest z : GateRecord R).gate u] (u (user next)).length ∧
      ∀ r, r ≠ out → r ≠ next → r ≠ dest → v (user r) = u (user r))
      hc (fun t u v hb hc => ⟨u, hb, hc⟩)) ?_
    intro s t v hl ⟨u, hr, he, hk⟩
    let a := formulaGates (s (user next)).length (f.eval (layoutParameters source input s))
    let b := formulaGates ((s (user next)).length + a.1.length)
      (g.eval (layoutParameters source input s))
    change GateEffect out next dest s t a.1 a.2 ∧ _ at hl
    have henv := hl.2.parameters haPlace
    have hrt : GateEffect out next z t u b.1 b.2 ∧
        Kept out next z scratch (off + 1) (templateSpace g) t u := by
      unfold TemplateResult at hr
      rw [henv, hl.1.nextValue] at hr
      exact hr
    have hd_z : dest ≠ z := Ne.symm (h.dest_separate off (by omega) (by
      change off < off + (1 + max (templateSpace f) (templateSpace g))
      omega))
    have hd_away : Away dest scratch (off + 1) (templateSpace g) := by
      intro j hj hj' he
      exact h.dest_separate j (by omega) (by
        change j < off + (1 + max (templateSpace f) (templateSpace g))
        omega) he.symm
    have hval := congrArg List.length (hrt.2 dest (Ne.symm h.out_dest) (Ne.symm h.next_dest) hd_z hd_away)
    have hgate : (GateRecord.and dest z).gate u = Gate.and a.2 b.2 := by
      change Gate.and (u (user dest)).length (u (user z)).length = _
      rw [hval, hl.1.result, hrt.1.result]
    rw [hgate, hrt.1.nextValue, hl.1.nextValue] at he
    change GateEffect out next dest s v (a.1 ++ b.1 ++ [.and a.2 b.2])
      ((s (user next)).length + a.1.length + b.1.length) ∧ _
    refine ⟨(hl.1.append hrt.1).append he, ?_⟩
    intro r hro hrn hrd haway
    have haway_f := haway.slice (off + 1) (templateSpace f) (by omega) (by
      change off + 1 + templateSpace f ≤ off + (1 + max (templateSpace f) (templateSpace g))
      omega)
    have haway_g := haway.slice (off + 1) (templateSpace g) (by omega) (by
      change off + 1 + templateSpace g ≤ off + (1 + max (templateSpace f) (templateSpace g))
      omega)
    rw [hk r hro hrn hrd, hrt.2 r hro hrn (haway off (by omega) (by
      change off < off + (1 + max (templateSpace f) (templateSpace g))
      omega)) haway_g, hl.2 r hro hrn hrd haway_f]
  | branch test f g ih ih' =>
    let z := scratch off
    let k := expressionSpace (testNumber test)
    have hs : templateSpace (.branch test f g) = 1 + max k (max (templateSpace f) (templateSpace g)) := rfl
    have calPlace := (h.reserve k (by rw [hs]; omega)).toScratchSpace
    have haPlace := h.suffix (templateSpace f) (by rw [hs]; omega)
    have hbPlace := h.suffix (templateSpace g) (by rw [hs]; omega)
    have ha := ih dest (off + 1) haPlace
    have hb := ih' dest (off + 1) hbPlace
    have ht := prepareTest_runs source input z scratch (off + 1) test calPlace
    refine Costed.sequence ht (Costed.inspect (testLocation z test) (testHead test) ha hb) ?_
    intro s t u ⟨he, hkeep⟩ hm
    have hparam := number_keeps_parameters calPlace hkeep
    have hn : t (user next) = s (user next) :=
      hkeep next (Ne.symm (h.scratch_next off (by omega) (by rw [hs]; omega)))
        (fun j hj hj' => Ne.symm (h.scratch_next j (by omega) (by rw [hs]; omega)))
    have ho : t (user out) = s (user out) :=
      hkeep out (Ne.symm (h.scratch_out off (by omega) (by rw [hs]; omega)))
        (fun j hj hj' => Ne.symm (h.scratch_out j (by omega) (by rw [hs]; omega)))
    rw [he] at hm
    unfold TemplateResult
    rw [Template.eval]
    by_cases hb' : test.eval (layoutParameters source input s) = true
    · simp only [ite_eq_left hb', TemplateResult, hn, hparam] at hm ⊢
      rcases hm with ⟨gm, hk⟩
      refine ⟨⟨gm.written.trans (by rw [ho]), gm.nextValue.trans (by rw [hn]), gm.result⟩, ?_⟩
      intro r hro hrn hrd hra
      exact (hk r hro hrn hrd (hra.slice _ _ (by omega) (by rw [hs]; omega))).trans
        (hkeep r (hra off (by omega) (by rw [hs]; omega))
          (hra.slice _ _ (by omega) (by rw [hs]; omega)))
    · simp only [ite_eq_right hb', TemplateResult, hn, hparam] at hm ⊢
      rcases hm with ⟨gm, hk⟩
      refine ⟨⟨gm.written.trans (by rw [ho]), gm.nextValue.trans (by rw [hn]), gm.result⟩, ?_⟩
      intro r hro hrn hrd hra
      exact (hk r hro hrn hrd (hra.slice _ _ (by omega) (by rw [hs]; omega))).trans
        (hkeep r (hra off (by omega) (by rw [hs]; omega))
          (hra.slice _ _ (by omega) (by rw [hs]; omega)))
  | flags n =>
    let z := scratch off
    let k := expressionSpace n
    have hs : templateSpace (.flags n) = 1 + k := rfl
    have calPlace := (h.reserve k (by rw [hs])).toScratchSpace
    have ho_z : z ≠ out := h.scratch_out off (by omega) (by rw [hs]; omega)
    have hn_z : z ≠ next := h.scratch_next off (by omega) (by rw [hs]; omega)
    have hd_z : z ≠ dest := h.dest_separate off (by omega) (by rw [hs]; omega)
    refine (numericPost n calPlace).sequence
      (costed_flags out next dest z h.out_next h.out_dest h.next_dest ho_z hn_z hd_z) ?_
    intro s t u ⟨hn, hk⟩ ⟨he, hkeep⟩
    have hnext := hk next (Ne.symm hn_z)
      (fun j hj hj' => Ne.symm (h.scratch_next j (by omega) (by rw [hs]; omega)))
    have hout := hk out (Ne.symm ho_z)
      (fun j hj hj' => Ne.symm (h.scratch_out j (by omega) (by rw [hs]; omega)))
    change GateEffect out next dest t u _ _ at he
    rw [hn, hnext] at he
    dsimp only [TemplateResult, Layout.Template.eval]
    refine ⟨⟨he.written.trans (by rw [hout]), he.nextValue.trans (by rw [hnext]), he.result⟩, ?_⟩
    intro r hro hrn hrd haway
    exact (hkeep r hro hrn hrd (haway off (by omega) (by rw [hs]; omega))).trans
      (hk r (haway off (by omega) (by rw [hs]; omega))
        (haway.slice _ _ (by omega) (by rw [hs]; omega)))

end TemplateCompiler
end Emitter
namespace Emitter

open EmitterSpec EmitterSpec.Routine Register

section MoreCosted

variable {R : Type} [DecidableEq R]

theorem costed_actions (ops : Code R) :
    Costed (.actions ops) (fun s t => t = runActions s ops) := by
  obtain ⟨p, q, hr⟩ := straightLine ops
  refine ⟨p, q, fun s n hs => ?_⟩
  obtain ⟨h₁, h₂⟩ := hr s n hs
  exact ⟨_, h₁, h₂, rfl⟩

theorem appendRepeated_length (n : Nat) (bits : Word) :
    (List.replicate n bits).flatten.length = n * bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ, Nat.succ_mul, ih, Nat.add_comm]

theorem costed_repeated (out count : R) (h : out ≠ count) (bits : Word) :
    Costed (appendRepeated out count bits) (fun s t =>
      t (user count) = [] ∧
      t (user out) = (List.replicate (s (user count)).length bits).flatten.reverse ++ s (user out) ∧
      ∀ r, r ≠ user out → r ≠ user count → t r = s r) := by
  refine ⟨Polynomial.X * Polynomial.C (bits.length + 2) + 1,
    Polynomial.X * Polynomial.C bits.length + Polynomial.X, fun s n hs => ?_⟩
  obtain ⟨t, hrun, hz, hw, hp⟩ := appendRepeated_runs s out count h bits
  have hn : (s (user count)).length ≤ n := (Nat.le_add_right _ _).trans (hs _)
  have hg : n ≤ n * bits.length + n := Nat.le_add_left _ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  refine ⟨t, hrun.weaken (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _), ?_, hz, hw, hp⟩
  intro r
  by_cases h₁ : r = user out
  · subst r
    rw [hw, List.length_append, List.length_reverse, appendRepeated_length, Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hn) (hs _)
  by_cases h₂ : r = user count
  · subst r
    rw [hz]
    exact (Nat.le_add_left _ _).trans ((hs (user count)).trans hg)
  · rw [hp r h₁ h₂]
    exact (hs r).trans hg

theorem costed_length (r d : R) :
    Costed (.actions (Routine.length r d)) (fun s t =>
      (t (user d)).length = (s (user r)).length ∧ AgreementExcept d s t) := by
  refine (costed_actions (Routine.length r d)).consequence ?_
  rintro s t rfl
  obtain ⟨_, _, he, hp⟩ := CircuitEmitterMachine.copies_correct s r d
  exact ⟨by rw [he, List.length_replicate], hp⟩

theorem costed_clear (r : Register R) :
    Costed (.actions [clear r]) (fun s t => t = Function.update s r []) := by
  refine (costed_actions [clear r]).consequence ?_
  rintro s t rfl
  simp [CircuitEmitterMachine.clear_apply]

theorem costed_push (r : Register R) (b : Bool) :
    Costed (.actions [.push r b]) (fun s t => t = Function.update s r (b :: s r)) := by
  refine (costed_actions [.push r b]).consequence ?_
  rintro s t rfl
  rfl

theorem costed_add (r d : R) :
    Costed (.actions (Routine.add r d)) (fun s t =>
      (t (user d)).length = (s (user d)).length + (s (user r)).length ∧ AgreementExcept d s t) := by
  refine (costed_actions (Routine.add r d)).consequence ?_
  rintro s t rfl
  obtain ⟨he, hp⟩ := CircuitEmitterMachine.add_correct s r d
  refine ⟨?_, hp⟩
  rw [he, List.length_append, List.length_replicate, Nat.add_comm]

theorem costed_subtract (r n d : R) :
    Costed (.actions (Routine.subtract r n d)) (fun s t =>
      (t (user d)).length = (s (user r)).length - (s (user n)).length ∧ AgreementExcept d s t) := by
  refine (costed_actions (Routine.subtract r n d)).consequence ?_
  rintro s t rfl
  obtain ⟨he, hp⟩ := CircuitEmitterMachine.subtract_correct s r n d
  exact ⟨by rw [he, List.length_drop], hp⟩

end MoreCosted
end Emitter

namespace ScheduleEmitter

open Layout Emitter EmitterSpec EmitterSpec.Routine Register BooleanFormula

inductive Fixed where
  | input | buffer | gate | value
  | certificate | budget | width | steps | span | inputs | total
  | previous | position | cellsLeft | stepsLeft
  | start | padding
  deriving DecidableEq

inductive Parameter where
  | certificate | budget | width | previous | position
  deriving DecidableEq

instance : Fintype Fixed :=
  ⟨{.input, .buffer, .gate, .value, .certificate, .budget, .width, .steps, .span, .inputs,
    .total, .previous, .position, .cellsLeft, .stepsLeft, .start, .padding},
    by intro r; cases r <;> simp⟩

abbrev R (n : Nat) := Fixed ⊕ Fin (n + 1)
abbrev Bank (n : Nat) := Registers (Register (R n))
abbrev Script (n : Nat) := Block (Register (R n))

abbrev reg {n : Nat} (r : Fixed) : R n := Sum.inl r
abbrev cell {n : Nat} (r : Fixed) : Register (R n) := user (reg r)
abbrev amount {n : Nat} (s : Bank n) (r : Fixed) : Nat := (s (cell r)).length

def address (n i : Nat) : R n := .inr ⟨i % (n + 1), Nat.mod_lt _ (by omega)⟩

def source {n : Nat} : Parameter → R n
  | .certificate => reg .certificate
  | .budget => reg .budget
  | .width => reg .width
  | .previous => reg .previous
  | .position => reg .position

def env {n : Nat} (s : Bank n) : Parameters Parameter :=
  layoutParameters source (reg .input) s

theorem template_space (n k : Nat) (h : k ≤ n + 1) :
    EmissionSpace source (reg .input) (reg .buffer) (reg .gate) (reg .value) (address n) 0 k := by
  refine ⟨⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, by simp, by simp, by simp, by simp, by simp,
    ?_, ?_, ?_, ?_⟩
  · intro v; cases v <;> simp [source]
  · simp [address]
  · intro i _ _ v; cases v <;> simp [address, source]
  · simp [address]
  · intro i j _ hi _ hj he
    have hp := congrArg Fin.val (Sum.inr.inj he)
    simp only [Nat.zero_add] at hi hj
    change i % (n + 1) = j % (n + 1) at hp
    simpa [Nat.mod_eq_of_lt (hi.trans_le h), Nat.mod_eq_of_lt (hj.trans_le h)] using hp
  · intro v; cases v <;> simp [source]
  · intro v; cases v <;> simp [source]
  · simp [address]
  · simp [address]

def paddingCounters (n : Nat) : EmitterSpec.Routine.Code (R n) :=
  Routine.add (reg .budget) (reg .start) ++
    Routine.subtract (reg .start) (reg .gate) (reg .padding) ++
    Routine.add (reg .padding) (reg .gate)

def paddingCount {n : Nat} (s : Bank n) : Nat :=
  amount s .start + amount s .budget - amount s .gate

private theorem paddingCounters_costed (n : Nat) :
    Costed (.actions (paddingCounters n)) (fun s t =>
      amount t .padding = paddingCount s ∧
      amount t .gate = amount s .gate + paddingCount s ∧
      ∀ r : Fixed, r ≠ .start → r ≠ .padding → r ≠ .gate → t (cell r) = s (cell r)) := by
  refine (costed_actions (paddingCounters n)).consequence ?_
  rintro s t rfl
  let u := runActions s (Routine.add (reg .budget) (reg .start))
  let v := runActions u (Routine.subtract (reg .start) (reg .gate) (reg .padding))
  obtain ⟨h₁, hp₁⟩ := CircuitEmitterMachine.add_correct s (reg .budget) (reg .start)
  obtain ⟨h₂, hp₂⟩ := CircuitEmitterMachine.subtract_correct u (reg .start) (reg .gate) (reg .padding)
  obtain ⟨h₃, hp₃⟩ := CircuitEmitterMachine.add_correct v (reg .padding) (reg .gate)
  unfold paddingCounters
  simp only [CircuitEmitterMachine.runActions_append]
  change amount (runActions v _) .padding = _ ∧ amount (runActions v _) .gate = _ ∧ _
  have hn : amount v .padding = paddingCount s := by
    change (runActions u (Routine.subtract _ _ _) (cell .padding)).length = _
    have hU : u (cell .gate) = s (cell .gate) := hp₁ (reg .gate) (by simp)
    have hV : u (cell .start) = _ := h₁
    rw [h₂, List.length_drop, hU, hV, List.length_append, List.length_replicate]
    exact congrArg (fun z => z - amount s .gate) (Nat.add_comm _ _)
  have hg : v (cell .gate) = s (cell .gate) :=
    (hp₂ (reg .gate) (by simp)).trans (hp₁ (reg .gate) (by simp))
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg List.length (hp₃ (reg .padding) (by simp))).trans hn
  · change ((runActions v (Routine.add (reg .padding) (reg .gate))) (cell .gate)).length = _
    rw [h₃, List.length_append, List.length_replicate]
    exact (congrArg₂ Nat.add hn (congrArg List.length hg)).trans (Nat.add_comm _ _)
  · intro r ha hb hc
    exact (hp₃ (reg r) (by simpa using hc)).trans
      ((hp₂ (reg r) (by simpa using hb)).trans (hp₁ (reg r) (by simpa using ha)))

def paddingGates (count address : Nat) : List Gate :=
  List.replicate count (.constant false) ++ [.and address address]

def finishSlot (n : Nat) : Script n :=
  .seq (.actions (paddingCounters n))
    (.seq (appendRepeated (reg .buffer) (reg .padding) (encodeGate (.constant false)))
      (writeOne (reg .buffer) (reg .gate) (reg .value) (.and (reg .value) (reg .value))))

private theorem encode_padding (n : Nat) :
    (List.replicate n (Gate.constant false)).flatMap encodeGate =
      (List.replicate n (encodeGate (.constant false))).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem finishSlot_costed (n : Nat) :
    Costed (finishSlot n) (fun s t =>
      GateEffect (reg .buffer) (reg .gate) (reg .value) s t
        (paddingGates (paddingCount s) (amount s .value)) (amount s .gate + paddingCount s) ∧
      ∀ r : Fixed, r ≠ .start → r ≠ .padding → r ≠ .gate → r ≠ .value → r ≠ .buffer →
        t (cell r) = s (cell r)) := by
  have ha := paddingCounters_costed n
  have hb := costed_repeated (reg .buffer : R n) (reg .padding) (by simp) (encodeGate (.constant false))
  have hc := costed_one (reg .buffer : R n) (reg .gate) (reg .value) (.and (reg .value) (reg .value))
    (by simp) (by simp) (by simp) (by
      intro r hr
      simp [GateRecord.fields] at hr
      subst r
      simp)
  obtain ⟨p₁, q₁, ha⟩ := ha
  obtain ⟨p₂, q₂, hb⟩ := hb
  obtain ⟨p₃, q₃, hc⟩ := hc
  refine ⟨p₁ + (p₂.comp q₁ + p₃.comp (q₂.comp q₁)), q₃.comp (q₂.comp q₁), ?_⟩
  intro s k hsize
  obtain ⟨u, hu, huv, hn, hh, hp⟩ := ha s k hsize
  obtain ⟨v, hv, hvv, _, hw, hvp⟩ := hb u (q₁.eval k) huv
  obtain ⟨t, ht, htSize, hgate, hkeep⟩ := hc v (q₂.eval (q₁.eval k)) hvv
  have hvalue : v (cell .value) = s (cell .value) :=
    (hvp _ (by simp) (by simp)).trans (hp _ (by simp) (by simp) (by simp))
  have hcounter : amount v .gate = amount s .gate + paddingCount s :=
    (congrArg List.length (hvp _ (by simp) (by simp))).trans hh
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  refine ⟨t, hu.seq (hv.seq ht), htSize, ?_, ?_⟩
  · constructor
    · have hN : (u (cell .padding)).length = paddingCount s := hn
      have hB : u (cell .buffer) = s (cell .buffer) :=
        hp .buffer (by simp) (by simp) (by simp)
      rw [hgate.written, hw, hN, hB]
      simp [GateRecord.gate, hvalue, paddingGates, encode_padding, List.reverse_append,
        List.append_assoc]
    · rw [hgate.nextValue]
      change amount v .gate + 1 = _
      rw [hcounter]
      simp [paddingGates, Nat.add_assoc]
    · exact hgate.result.trans hcounter
  · intro r h₁ h₂ h₃ h₄ h₅
    rw [hkeep _ (by simpa using h₅) (by simpa using h₃) (by simpa using h₄),
      hvp _ (by simpa using h₅) (by simpa using h₂), hp _ h₁ h₂ h₃]

def workspace (n : Nat) : List (Register (R n)) :=
  [first, second, third, cell .start, cell .padding] ++
    List.ofFn (fun i : Fin (n + 1) => user (.inr i))

def Clean {n : Nat} (s : Bank n) : Prop :=
  ∀ r ∈ workspace n, s r = []

def reset (n : Nat) : Script n := .actions ((workspace n).map clear)

private theorem clears_apply {α : Type} [DecidableEq α] (rs : List (Register α))
    (s : Registers (Register α)) (r : Register α) :
    runActions s (rs.map clear) r = if r ∈ rs then [] else s r := by
  induction rs generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, CircuitEmitterMachine.runActions_cons, CircuitEmitterMachine.clear_apply, ih]
    by_cases h : r ∈ as
    · simp [h]
    · simp [h, Function.update_apply]

theorem reset_costed (n : Nat) :
    Costed (reset n) (fun s t => Clean t ∧ ∀ r, r ∉ workspace n → t r = s r) := by
  refine (costed_actions _).consequence ?_
  rintro s t rfl
  exact ⟨fun r hr => by rw [clears_apply, ite_eq_left hr],
    fun r hr => by rw [clears_apply, ite_eq_right hr]⟩

theorem cell_workspace {n : Nat} (r : Fixed) :
    (cell r : Register (R n)) ∈ workspace n ↔ r = .start ∨ r = .padding := by
  simp [workspace, List.mem_ofFn]

theorem bound_of_clean {n cap : Nat} {s : Bank n} (h : Clean s)
    (hf : ∀ r : Fixed, amount s r + 1 ≤ cap) : RegisterBound s cap := by
  have hp := (Nat.le_add_left _ _).trans (hf .input)
  intro r
  cases r with
  | first => rw [h _ (by simp [workspace])]; exact hp
  | second => rw [h _ (by simp [workspace])]; exact hp
  | third => rw [h _ (by simp [workspace])]; exact hp
  | user r =>
    cases r with
    | inl r => exact hf r
    | inr i =>
      have hm : user (Sum.inr i : R n) ∈ workspace n :=
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [h _ hm]
      exact hp

def Stable (r : Fixed) : Prop :=
  r ≠ .start ∧ r ≠ .padding ∧ r ≠ .gate ∧ r ≠ .value ∧ r ≠ .buffer

def slotGates (index budget : Nat) (e : Formula Nat) : List Gate :=
  let g := formulaGates index e
  g.1 ++ paddingGates (budget - g.1.length) g.2

theorem lowerBlock_slotGates (base : List Gate) (budget : Nat) (e : Formula Nat) :
    lowerBlock base budget e = base ++ slotGates base.length budget e := by
  unfold lowerBlock slotGates paddingGates
  rw [lower_formulaGates]
  simp [List.append_assoc]

def emitSlot (n : Nat) (e : Layout.Template Parameter) : Script n :=
  .seq (.actions (Routine.length (reg .gate) (reg .start)))
    (.seq (emitTemplate source (reg .input) (reg .buffer) (reg .gate) (address n) (reg .value) 0 e)
      (.seq (finishSlot n) (reset n)))

def SlotResult {n : Nat} (e : Layout.Template Parameter) (s t : Bank n) : Prop :=
  let f := e.eval (env s)
  let m := (formulaGates (amount s .gate) f).1.length
  GateEffect (reg .buffer) (reg .gate) (reg .value) s t (slotGates (amount s .gate) (amount s .budget) f)
      (amount s .gate + m + (amount s .budget - m)) ∧
    (∀ r : Fixed, Stable r → t (cell r) = s (cell r)) ∧ Clean t

theorem emitSlot_costed (n : Nat) (e : Layout.Template Parameter) (h : templateSpace e ≤ n + 1) :
    Costed (emitSlot n e) (SlotResult e) := by
  let placement := template_space n (templateSpace e) h
  obtain ⟨p₁, q₁, hcopy⟩ := costed_length (reg .gate : R n) (reg .start)
  obtain ⟨p₂, q₂, hem⟩ := emitTemplate_costed e source _ _ _ _ (address n) 0 placement
  obtain ⟨p₃, q₃, hpad⟩ := finishSlot_costed n
  obtain ⟨p₄, q₄, hr⟩ := reset_costed n
  refine ⟨p₁ + (p₂.comp q₁ + (p₃.comp (q₂.comp q₁) + p₄.comp (q₃.comp (q₂.comp q₁)))),
     q₄.comp (q₃.comp (q₂.comp q₁)), ?_⟩
  intro s k hsize
  obtain ⟨u, hu, huSize, hstart, hcopyKeep⟩ := hcopy s k hsize
  obtain ⟨v, hv, hvSize, hTemplate⟩ := hem u (q₁.eval k) huSize
  obtain ⟨z, hz, hzSize, hPad, hpadKeep⟩ := hpad v (q₂.eval (q₁.eval k)) hvSize
  obtain ⟨t, ht, htSize, hClean, hreset⟩ := hr z (q₃.eval (q₂.eval (q₁.eval k))) hzSize
  have henv : env u = env s := by
    apply layoutParameters_agree source _
    · exact hcopyKeep _ (by simp)
    · intro p
      cases p <;> exact hcopyKeep _ (by simp [source])
  have huG : amount u .gate = amount s .gate := congrArg List.length (hcopyKeep _ (by simp))
  have huB : u (cell .buffer) = s (cell .buffer) := hcopyKeep _ (by simp)
  have huL : u (cell .budget) = s (cell .budget) := hcopyKeep _ (by simp)
  have hTemplate : GateEffect (reg .buffer) (reg .gate) (reg .value) u v
      (formulaGates (amount s .gate) (e.eval (env s))).1
      (formulaGates (amount s .gate) (e.eval (env s))).2 ∧
      Kept (reg .buffer) (reg .gate) (reg .value) (address n) 0 (templateSpace e) u v := by
    unfold TemplateResult at hTemplate
    change (let (gates, wire) := formulaGates (amount u .gate) (e.eval (env u))
      GateEffect _ _ _ u v gates wire ∧ _) at hTemplate
    rw [henv, huG] at hTemplate
    exact hTemplate
  let a := formulaGates (amount s .gate) (e.eval (env s))
  obtain ⟨hG, hkept⟩ := hTemplate
  have hvS : amount v .start = amount s .gate := by
    exact (congrArg List.length (hkept _ (by simp) (by simp) (by simp)
      (by intro j _ _; simp [address]))).trans hstart
  have hvL : amount v .budget = amount s .budget :=
    congrArg List.length ((hkept _ (by simp) (by simp) (by simp)
      (by intro j _ _; simp [address])).trans huL)
  have hvG : amount v .gate = amount s .gate + a.1.length := hG.nextValue.trans
    (congrArg (· + a.1.length) huG)
  have hvP : paddingCount v = amount s .budget - a.1.length := by
    rw [paddingCount, hvS, hvL, hvG, Nat.add_sub_add_left]
  have hvI : amount v .value = a.2 := hG.result
  have h₀ : GateEffect (reg .buffer) (reg .gate) (reg .value) s v a.1 a.2 :=
    ⟨hG.written.trans (congrArg (_ ++ ·) huB), hvG, hvI⟩
  rw [hvP, hvG, hvI] at hPad
  have hc := h₀.append hPad
  have hkeepReset (p : Fixed) (hh : p ≠ .start) (hh' : p ≠ .padding) :
      t (cell p) = z (cell p) := hreset _ (by simp [cell_workspace, hh, hh'])
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  refine ⟨t, hu.seq (hv.seq (hz.seq ht)), htSize, ?_, ?_, hClean⟩
  · change GateEffect _ _ _ s t (a.1 ++ paddingGates _ _) _
    constructor
    · exact (hkeepReset _ (by simp) (by simp)).trans hc.written
    · exact (congrArg List.length (hkeepReset _ (by simp) (by simp))).trans hc.nextValue
    · exact (congrArg List.length (hkeepReset _ (by simp) (by simp))).trans hc.result
  · intro r ⟨ha, hb, hg, hval, hbuf⟩
    rw [hkeepReset _ ha hb, hpadKeep r ha hb hg hval hbuf]
    exact (hkept _ (by simpa using hbuf) (by simpa using hg) (by simpa using hval)
      (by intro j _ _; simp [address])).trans (hcopyKeep _ (by simpa using ha))

/-- The buffer stores the reverse gate records, followed by an unchanged
suffix used for the header. -/
structure Matches {n : Nat} (s : Bank n) (suffix : Word) (gates : List Gate) : Prop where
  next : amount s .gate = gates.length
  buffer : s (cell .buffer) = (gates.flatMap encodeGate).reverse ++ suffix
  value : amount s .value ≤ gates.length
  clean : Clean s

theorem slot_matches {n : Nat} {e : Layout.Template Parameter} {s t : Bank n}
    (he : SlotResult e s t) {suffix : Word} {gs : List Gate} (hm : Matches s suffix gs) :
    Matches t suffix (lowerBlock gs (amount s .budget) (e.eval (env s))) := by
  obtain ⟨hf, _, hc⟩ := he
  rw [lowerBlock_slotGates, ← hm.next]
  let a := formulaGates (amount s .gate) (e.eval (env s))
  refine ⟨?_, ?_, ?_, hc⟩
  · exact hf.nextValue.trans (by rw [List.length_append]; exact congrArg (· + _) hm.next)
  · rw [hf.written, hm.buffer, List.flatMap_append, List.reverse_append, List.append_assoc]
  · have hr : amount t .value = _ := hf.result
    rw [hr, List.length_append, ← hm.next]
    simp only [slotGates, paddingGates, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.zero_add]
    omega

def stamp {n : Nat} (s : Bank n) (f : Layout.Template Parameter) : Formula Nat := f.eval (env s)

def Stayed {n : Nat} (s t : Bank n) : Prop :=
  ∀ r : Fixed, Stable r → t (cell r) = s (cell r)

theorem Stayed.refl {n : Nat} (s : Bank n) : Stayed s s := fun _ _ => rfl

theorem Stayed.trans {n : Nat} {s t u : Bank n} (h : Stayed s t) (h' : Stayed t u) : Stayed s u :=
  fun r hr => (h' r hr).trans (h r hr)

theorem Stayed.budget {n : Nat} {s t : Bank n} (h : Stayed s t) :
    amount t .budget = amount s .budget := congrArg List.length (h .budget (by simp [Stable]))

theorem Stayed.env {n : Nat} {s t : Bank n} (h : Stayed s t) : env t = env s := by
  apply layoutParameters_agree source _
  · exact h .input (by simp [Stable])
  · intro k
    cases k <;> apply h <;> simp [Stable]

def emitList (n : Nat) : List (Layout.Template Parameter) → Script n
  | [] => .skip
  | f :: fs => .seq (emitSlot n f) (emitList n fs)

def ListResult {n : Nat} (fs : List (Layout.Template Parameter)) (s t : Bank n) : Prop :=
  Stayed s t ∧ ∀ suffix gs, Matches s suffix gs →
    Matches t suffix (lowerRow gs (amount s .budget) (fs.map (stamp s)))

theorem emitList_costed (n : Nat) (fs : List (Layout.Template Parameter))
    (h : ∀ f ∈ fs, templateSpace f ≤ n + 1) :
    Costed (emitList n fs) (ListResult fs) := by
  induction fs with
  | nil =>
    refine ⟨1, Polynomial.X, fun s k hs => ⟨s, ?_, ?_, Stayed.refl s, ?_⟩⟩
    · exact ⟨1, by simp, .skip _⟩
    · simpa using hs
    · exact fun _ _ h => h
  | cons f fs ih =>
    refine (emitSlot_costed n f (h f (by simp))).sequence
      (ih fun a ha => h a (by simp [ha])) ?_
    intro s t u hx ⟨hy, hrest⟩
    have hk : Stayed s t := hx.2.1
    have hs := hk.env
    have hl := hk.budget
    refine ⟨hk.trans hy, ?_⟩
    intro suffix gs hm
    have hm' := hrest suffix _ (slot_matches hx hm)
    rw [hl] at hm'
    have hf : stamp t = stamp s := funext fun f => by rw [stamp, stamp, hs]
    rw [hf] at hm'
    exact hm'

theorem lowerRow_append (gs : List Gate) (budget : Nat) (fs hs : List (Formula Nat)) :
    lowerRow gs budget (fs ++ hs) = lowerRow (lowerRow gs budget fs) budget hs :=
  List.foldl_append

theorem lowerRow_prefix_of_prefix (gs : List Gate) (budget : Nat) {fs hs : List (Formula Nat)}
    (h : fs <+: hs) : lowerRow gs budget fs <+: lowerRow gs budget hs := by
  obtain ⟨tail, rfl⟩ := h
  rw [lowerRow_append]
  exact lowerRow_prefix _ _ _

theorem code_prefix {gs full : List Gate} (h : gs <+: full) :
    gs.flatMap encodeGate <+: full.flatMap encodeGate := by
  obtain ⟨tail, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

def ControlsBound {n : Nat} (s : Bank n) (cap : Nat) : Prop :=
  ∀ r : Fixed, Stable r → amount s r + 1 ≤ cap

theorem matches_bound {n cap : Nat} {s : Bank n} {suffix : Word} {gs full : List Gate}
    (hm : Matches s suffix gs) (hprefix : gs <+: full) (hc : ControlsBound s cap)
    (hn : full.length + 1 ≤ cap)
    (hb : (full.flatMap encodeGate).length + suffix.length + 1 ≤ cap) :
    RegisterBound s cap := by
  apply bound_of_clean hm.clean
  intro r
  have hp : 1 ≤ cap := (Nat.le_add_left _ _).trans hn
  by_cases h₁ : r = .start
  · subst r
    have he := hm.clean (cell .start) (by simp [cell_workspace])
    simpa only [amount, he, List.length_nil, Nat.zero_add] using hp
  by_cases h₂ : r = .padding
  · subst r
    have he := hm.clean (cell .padding) (by simp [cell_workspace])
    simpa only [amount, he, List.length_nil, Nat.zero_add] using hp
  by_cases h₃ : r = .gate
  · rw [h₃, hm.next]
    exact (Nat.add_le_add_right hprefix.length_le _).trans hn
  by_cases h₄ : r = .value
  · rw [h₄]
    exact (Nat.add_le_add_right (hm.value.trans hprefix.length_le) _).trans hn
  by_cases h₅ : r = .buffer
  · rw [h₅]
    change (s (cell .buffer)).length + 1 ≤ _
    rw [hm.buffer, List.length_append, List.length_reverse]
    exact (Nat.add_le_add_right (Nat.add_le_add_right (code_prefix hprefix).length_le _) _).trans hb
  exact hc _ ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem Matches.updated {n : Nat} {s : Bank n} {suffix : Word} {gs : List Gate}
    (h : Matches s suffix gs) (r : Fixed) (hr : Stable r) (w : Word) :
    Matches (Function.update s (cell r) w) suffix gs := by
  rcases hr with ⟨h₁, h₂, h₃, h₄, h₅⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [amount, Ne.symm h₃] using h.next
  · simpa [Ne.symm h₅] using h.buffer
  · simpa [amount, Ne.symm h₄] using h.value
  · intro j hj
    have hm : j ≠ cell r := by
      rintro rfl
      exact (cell_workspace r).mp hj |>.elim h₁ h₂
    rw [Function.update_of_ne hm]
    exact h.clean j hj

def atPosition (e : Parameters Parameter) (i : Nat) : Parameters Parameter :=
  ⟨e.input, Function.update e.number .position i⟩

theorem env_atPosition {n : Nat} {s t : Bank n}
    (h : ∀ r : Fixed, Stable r → r ≠ .position → r ≠ .cellsLeft → t (cell r) = s (cell r)) :
    env t = atPosition (env s) (amount t .position) := by
  unfold env layoutParameters atPosition
  rw [h .input (by simp [Stable]) (by simp) (by simp)]
  congr 1
  funext p
  have hc := h .certificate (by simp [Stable]) (by simp) (by simp)
  have hb := h .budget (by simp [Stable]) (by simp) (by simp)
  have hw := h .width (by simp [Stable]) (by simp) (by simp)
  have hp := h .previous (by simp [Stable]) (by simp) (by simp)
  cases p <;> simp [source, amount, hc, hb, hw, hp]

structure RowPlan where
  controls : List (Layout.Template Parameter)
  lanes : List (Layout.Template Parameter)

def RowPlan.render (pl : RowPlan) (e : Parameters Parameter) (cells : Nat) : List (Formula Nat) :=
  pl.controls.map (Layout.Template.eval e) ++
    (List.range cells).flatMap (fun i => pl.lanes.map (Layout.Template.eval (atPosition e i)))

theorem RowPlan.render_succ (pl : RowPlan) (e : Parameters Parameter) (n : Nat) :
    pl.render e (n + 1) = pl.render e n ++ pl.lanes.map (Layout.Template.eval (atPosition e n)) := by
  simp [RowPlan.render, List.range_succ, List.flatMap_append, List.append_assoc]

theorem RowPlan.render_prefix (pl : RowPlan) (e : Parameters Parameter) (i j : Nat) (h : i ≤ j) :
    pl.render e i <+: pl.render e j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j h ih =>
    exact ih.trans (by rw [RowPlan.render_succ]; exact List.prefix_append _ _)

def StayedInRow {n : Nat} (s t : Bank n) : Prop :=
  ∀ r : Fixed, Stable r → r ≠ .position → r ≠ .cellsLeft → t (cell r) = s (cell r)

theorem StayedInRow.trans {n : Nat} {s t u : Bank n} (a : StayedInRow s t) (b : StayedInRow t u) :
    StayedInRow s u := fun r hr hp hc => (b r hr hp hc).trans (a r hr hp hc)

def prepareCells (n : Nat) : Script n :=
  .seq (.actions (Routine.length (reg .width) (reg .cellsLeft)))
    (.seq (.actions [clear (cell .position)]) (reset n))

theorem prepareCells_costed (n : Nat) :
    Costed (prepareCells n) (fun s t =>
      amount t .cellsLeft = amount s .width ∧ amount t .position = 0 ∧ StayedInRow s t ∧
      ∀ suffix gs, Matches s suffix gs → Matches t suffix gs) := by
  obtain ⟨p, q, hlen⟩ := costed_length (reg .width : R n) (reg .cellsLeft)
  obtain ⟨p', q', hclear⟩ := costed_clear (cell .position : Register (R n))
  obtain ⟨p'', q'', hreset⟩ := reset_costed n
  refine ⟨p + (p'.comp q + p''.comp (q'.comp q)), q''.comp (q'.comp q), ?_⟩
  intro s cap hs
  obtain ⟨u, hu, huSize, huCount, huKeep⟩ := hlen s cap hs
  obtain ⟨v, hv, hvSize, rfl⟩ := hclear u (q.eval cap) huSize
  obtain ⟨t, ht, tSize, tClean, tKeep⟩ := hreset _ (q'.eval (q.eval cap)) hvSize
  have hkeep (r : Fixed) (hr : r ≠ .start) (hr' : r ≠ .padding)
      (hp : r ≠ .position) :
      t (cell r) = u (cell r) := (tKeep _ (by simp [cell_workspace, hr, hr'])).trans
        (Function.update_of_ne (by simpa using hp) _ _)
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  refine ⟨t, hu.seq (hv.seq ht), tSize, ?_, ?_, ?_, ?_⟩
  · exact (congrArg List.length (hkeep _ (by simp) (by simp) (by simp))).trans huCount
  · change (t (cell .position)).length = 0
    rw [show t (cell .position) = [] by
      exact (tKeep _ (by simp [cell_workspace])).trans (Function.update_self _ _ _)]
    rfl
  · intro r hr hp hc
    exact (hkeep r hr.1 hr.2.1 hp).trans (huKeep _ (by simpa using hc))
  · intro suffix gs hm
    have hh (r : Fixed) (ha : r ≠ .start) (hb : r ≠ .padding) (hc : r ≠ .position)
        (hd : r ≠ .cellsLeft) : t (cell r) = s (cell r) :=
      (hkeep r ha hb hc).trans (huKeep _ (by simpa using hd))
    exact ⟨(congrArg List.length (hh .gate (by simp) (by simp) (by simp) (by simp))).trans hm.next,
      (hh .buffer (by simp) (by simp) (by simp) (by simp)).trans hm.buffer,
      by rw [show amount t .value = amount s .value from
        congrArg List.length (hh .value (by simp) (by simp) (by simp) (by simp))]; exact hm.value,
      tClean⟩

def emitCell (n : Nat) (pl : RowPlan) : Script n :=
  .seq (emitList n pl.lanes) (.actions [.push (cell .position) true])

theorem emitCell_costed (n : Nat) (pl : RowPlan) (h : ∀ f ∈ pl.lanes, templateSpace f ≤ n + 1) :
    Costed (emitCell n pl) (fun s t =>
      amount t .position = amount s .position + 1 ∧
      (∀ r : Fixed, Stable r → r ≠ .position → t (cell r) = s (cell r)) ∧
      ∀ suffix gs, Matches s suffix gs →
        Matches t suffix (lowerRow gs (amount s .budget) (pl.lanes.map (stamp s)))) := by
  refine (emitList_costed n pl.lanes h).sequence (costed_push (cell .position) true) ?_
  rintro s u _ ⟨hu, hmatch⟩ rfl
  refine ⟨?_, ?_, ?_⟩
  · have hPos : u (cell .position) = s (cell .position) := hu _ (by simp [Stable])
    simp [amount, hPos]
  · intro r hr hp
    exact (Function.update_of_ne (by simpa using hp) _ _).trans (hu _ hr)
  · intro suffix gs hm
    exact (hmatch suffix gs hm).updated .position (by simp [Stable]) _

def emitRow (n : Nat) (pl : RowPlan) : Script n :=
  .seq (emitList n pl.controls) (.seq (prepareCells n) (.loop (cell .cellsLeft) (emitCell n pl)))

def RowPlan.spaceOK (pl : RowPlan) (n : Nat) : Prop :=
  (∀ f ∈ pl.controls, templateSpace f ≤ n + 1) ∧ (∀ f ∈ pl.lanes, templateSpace f ≤ n + 1)

theorem emitRow_runs (n : Nat) (pl : RowPlan) (hspace : pl.spaceOK n) :
    ∃ time : Polynomial Nat, ∀ (s : Bank n) (suffix : Word) (gs : List Gate) (cap : Nat),
      let full := lowerRow gs (amount s .budget) (pl.render (env s) (amount s .width))
      Matches s suffix gs → ControlsBound s cap →
      full.length + 1 ≤ cap → (full.flatMap encodeGate).length + suffix.length + 1 ≤ cap →
      ∃ t, Block.RunsWithin (emitRow n pl) s t (time.eval cap) ∧
        Matches t suffix full ∧ StayedInRow s t ∧ amount t .position = amount s .width ∧
        t (cell .cellsLeft) = [] ∧ ControlsBound t cap := by
  obtain ⟨p₁, q₁, hcontrols⟩ := emitList_costed n pl.controls hspace.1
  obtain ⟨p₂, _, hprep⟩ := prepareCells_costed n
  obtain ⟨p₃, _, hcell⟩ := emitCell_costed n pl hspace.2
  refine ⟨p₁ + (p₂.comp q₁ + (Polynomial.X * (p₃ + 1) + 1)), ?_⟩
  intro s suffix gs cap full hstart hcontrol hfullN hfullB
  let m := amount s .width
  let partialGates (k : Nat) := lowerRow gs (amount s .budget) (pl.render (env s) (m - k))
  let I (k : Nat) (t : Bank n) :=
    k ≤ m ∧ amount t .position = m - k ∧ StayedInRow s t ∧ Matches t suffix (partialGates k)
  have hwidth := hcontrol .width (by simp [Stable])
  have hb (t : Bank n) (hk : amount t .cellsLeft ≤ m) (hp : amount t .position ≤ m)
      (hs : StayedInRow s t) : ControlsBound t cap := by
    intro r hr
    by_cases hrp : r = .position
    · rw [hrp]
      exact (Nat.add_le_add_right hp _).trans hwidth
    by_cases hrc : r = .cellsLeft
    · rw [hrc]
      exact (Nat.add_le_add_right hk _).trans hwidth
    · exact (congrArg (fun w : Word => w.length + 1) (hs _ hr hrp hrc)).trans_le (hcontrol _ hr)
  have prefixG (k : Nat) : partialGates k <+: full :=
    lowerRow_prefix_of_prefix _ _ (pl.render_prefix (env s) (m - k) m (Nat.sub_le _ _))
  have hrowStart := matches_bound hstart (lowerRow_prefix _ _ _) hcontrol hfullN hfullB
  obtain ⟨u, hu, huSize, huKeep, huMatch⟩ := hcontrols s cap hrowStart
  have hMatch := huMatch suffix gs hstart
  obtain ⟨v, hv, _, hvCount, hvPos, hvKeep, hvMatch⟩ := hprep u (q₁.eval cap) huSize
  have hbegin : I m v := by
    refine ⟨le_rfl, by simpa using hvPos, ?_, ?_⟩
    · intro r hr hp hc
      exact (hvKeep r hr hp hc).trans (huKeep r hr)
    · change Matches v suffix (lowerRow gs (amount s .budget) (pl.render (env s) (m - m)))
      rw [Nat.sub_self]
      simp only [RowPlan.render, List.range_zero, List.flatMap_nil, List.append_nil]
      change Matches v suffix (lowerRow gs (amount s .budget) (pl.controls.map (stamp s)))
      exact hvMatch suffix _ hMatch
  have hcount : amount v .cellsLeft = m :=
    hvCount.trans (congrArg List.length (huKeep .width (by simp [Stable])))
  have hstep : ∀ k t, I (k + 1) t → amount t .cellsLeft = k + 1 →
      ∃ u, I k u ∧ amount u .cellsLeft = k ∧
        Block.RunsWithin (emitCell n pl) (Block.inspectRegs (cell .cellsLeft) true t) u
          (p₃.eval cap) := by
    intro k t ⟨hk, hpos, hkeep, hMatch⟩ htcount
    let popped := Block.inspectRegs (cell .cellsLeft) true t
    have hpKeep : StayedInRow s popped := by
      intro r hr hp hc
      simpa [popped, Block.inspectRegs, hc] using hkeep r hr hp hc
    have hpPosition : amount popped .position = m - (k + 1) := by
      simpa [amount, popped, Block.inspectRegs] using hpos
    have hpCount : amount popped .cellsLeft = k := by
      simp [amount, popped, Block.inspectRegs, List.length_tail, show (t (cell .cellsLeft)).length = k + 1 from htcount]
    have hpMatch : Matches popped suffix (partialGates (k + 1)) :=
      hMatch.updated .cellsLeft (by simp [Stable]) _
    have hpControl := hb popped (by rw [hpCount]; omega)
      (by rw [hpPosition]; omega) hpKeep
    have hpBound := matches_bound hpMatch (prefixG _) hpControl hfullN hfullB
    obtain ⟨u, hru, _, huPos, huKeep, huMatch⟩ := hcell popped cap hpBound
    have hcount' : amount u .cellsLeft = k :=
      (congrArg List.length (huKeep .cellsLeft (by simp [Stable]) (by simp))).trans hpCount
    refine ⟨u, ⟨by omega, ?_, ?_, ?_⟩, hcount', hru⟩
    · rw [huPos, hpPosition]
      omega
    · intro r hr hp hc
      exact (huKeep r hr hp).trans (hpKeep r hr hp hc)
    · have hm' := huMatch suffix _ hpMatch
      have hb' : amount popped .budget = amount s .budget :=
        congrArg List.length (hpKeep .budget (by simp [Stable]) (by simp) (by simp))
      have he : stamp popped = Layout.Template.eval (atPosition (env s) (m - (k + 1))) := by
        funext f
        rw [stamp, env_atPosition hpKeep, hpPosition]
      rw [hb', he] at hm'
      have hEq : partialGates k = lowerRow (partialGates (k + 1)) (amount s .budget)
          (pl.lanes.map (Layout.Template.eval (atPosition (env s) (m - (k + 1))))) := by
        unfold partialGates
        rw [show m - k = (m - (k + 1)) + 1 by omega, pl.render_succ, lowerRow_append]
      exact hEq.symm ▸ hm'
  obtain ⟨t, ht, hcnt, hr⟩ := Block.runs_loop (cell .cellsLeft) _ I (p₃.eval cap)
    hstep m v hbegin hcount
  obtain ⟨_, hPosition, hStayed, hMatched⟩ := ht
  have hzero : amount t .cellsLeft = 0 := by simp [amount, hcnt]
  have hpos : amount t .position = m := by simpa using hPosition
  have hout : Matches t suffix full := by simpa [partialGates, full] using hMatched
  refine ⟨t, (hu.seq (hv.seq hr)).weaken ?_, hout, hStayed, hpos, hcnt,
    hb t (by rw [hzero]; omega) (by rw [hpos]) hStayed⟩
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one]
  have hmul := Nat.mul_le_mul_right (p₃.eval cap + 1) (show m ≤ cap by omega)
  omega

section ChoosePlans

open Turing
attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
variable [∀ k, Fintype (m.tm.Γ k)]

noncomputable def InitialFormulas (m : TM2ComputableInPolyTime id decisionBit verify) [∀ k, Fintype (m.tm.Γ k)]
    (e : Parameters Parameter) : List (Formula Nat) :=
  List.ofFn fun j => (Tableau.VerifierBuilder.initialRow m (e.number .certificate) e.input
    (e.number .width) j).map Fin.val

noncomputable def TransitionFormulas (m : TM2ComputableInPolyTime id decisionBit verify)
    [∀ k, Fintype (m.tm.Γ k)] (e : Parameters Parameter) : List (Formula Nat) :=
  List.ofFn fun j => (Tableau.VerifierBuilder.transitionRow m (e.number .width) j).map
    (fun i => rowOutput (e.number .previous) (e.number .budget) i.val)

noncomputable def OutputFormula (m : TM2ComputableInPolyTime id decisionBit verify)
    [∀ k, Fintype (m.tm.Γ k)] (e : Parameters Parameter) (hw : 0 < e.number .width) : Formula Nat :=
  (Tableau.VerifierBuilder.outputRow m (e.number .certificate) (e.number .width) hw).map
    (Sum.elim Fin.val (fun i => rowOutput (e.number .previous) (e.number .budget) i.val))

structure Plans where
  initial : RowPlan
  transition : RowPlan
  output : Layout.Template Parameter

def PlansCorrect (plans : Plans) : Prop :=
  (∀ e, plans.initial.render e (e.number .width) = InitialFormulas m e) ∧
  (∀ e, plans.transition.render e (e.number .width) = TransitionFormulas m e) ∧
  ∀ e (hw : 0 < e.number .width), plans.output.eval e = OutputFormula m e hw

private theorem RowPlan.render_ofFn (pl : RowPlan) (e : Parameters Parameter) (width : Nat) :
    pl.render e width = pl.controls.map (Layout.Template.eval e) ++
      (List.ofFn fun i : Fin width => pl.lanes.map (Layout.Template.eval (atPosition e i.val))).flatten := by
  have he : List.range width = List.ofFn (fun i : Fin width => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  unfold RowPlan.render
  rw [he, List.flatMap_def, List.map_ofFn]
  rfl

private theorem choose_rowPlan
    (rows : (e : Parameters Parameter) → Fin (Tableau.registerCount m.tm (e.number .width)) → Formula Nat)
    (controls : ∀ r : Controls m, ∃ t : Layout.Template Parameter, ∀ e,
      t.eval e = rows e (Tableau.slotIndex m.tm (e.number .width) (.inl r)))
    (lanes : ∀ a : Lane m, ∃ t : Layout.Template Parameter, ∀ e (h : e.number .position < e.number .width),
      t.eval e = rows e (Tableau.slotIndex m.tm (e.number .width) (.inr (⟨e.number .position, h⟩, a)))) 
    (independent : ∀ e i j, rows (atPosition e i) j = rows e j) :
    ∃ pl : RowPlan, ∀ e, pl.render e (e.number .width) = List.ofFn (rows e) := by
  choose cs hc using controls
  choose ls hl using lanes
  let cs' : List (Layout.Template Parameter) :=
    List.ofFn (fun j : Fin (Fintype.card (Controls m)) => cs ((Fintype.equivFin _).symm j))
  let ls' : List (Layout.Template Parameter) :=
    List.ofFn (fun j : Fin (Fintype.card (Lane m)) => ls ((Fintype.equivFin _).symm j))
  refine ⟨⟨cs', ls'⟩, fun e => ?_⟩
  rw [RowPlan.render_ofFn]
  have hr : List.ofFn (rows e) =
      List.ofFn (fun r => rows e (Tableau.slotIndex m.tm (e.number .width)
        (.inl ((Fintype.equivFin _).symm r)))) ++
      (List.ofFn fun i : Fin (e.number .width) => List.ofFn (fun r =>
        rows e (Tableau.slotIndex m.tm (e.number .width)
          (.inr (i, (Fintype.equivFin _).symm r))))).flatten := by
    simpa only [Equiv.apply_symm_apply] using
      (enumerateSlots m.tm (e.number .width) (fun r => rows e (Tableau.slotIndex m.tm (e.number .width) r)))
  rw [hr]
  congr 1
  · simp only [cs', List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact hc _ e
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    simp only [ls', List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    have hi : (atPosition e i.val).number .position < (atPosition e i.val).number .width := by
      simp [atPosition]
    change (ls ((Fintype.equivFin _).symm j)).eval (atPosition e i.val) = _
    rw [hl _ _ hi, independent]
    have hv : (atPosition e i.val).number .position = i.val := by simp [atPosition]
    have he : (⟨(atPosition e i.val).number .position, hi⟩ : Fin (e.number .width)) = i := Fin.ext hv
    exact congrArg (fun k => rows e (Tableau.slotIndex m.tm (e.number .width)
      (.inr (k, (Fintype.equivFin _).symm j)))) he

theorem plans_exist : ∃ p : Plans, PlansCorrect m p := by
  let certificate : Number Parameter := .variable .certificate
  let width : Number Parameter := .variable .width
  let position : Number Parameter := .variable .position
  let previous : Number Parameter := .variable .previous
  let limit : Number Parameter := .variable .budget
  obtain ⟨a, ha⟩ := choose_rowPlan m
    (fun e j => (Tableau.VerifierBuilder.initialRow m (e.number .certificate) e.input (e.number .width) j).map Fin.val)
    (initialControl_template m certificate width) (initialCell_template m certificate width position)
    (fun _ _ _ => rfl)
  obtain ⟨b, hb⟩ := choose_rowPlan m
    (fun e j => (Tableau.VerifierBuilder.transitionRow m (e.number .width) j).map
      (fun i : Fin (Tableau.registerCount m.tm (e.number .width)) =>
        rowOutput (e.number .previous) (e.number .budget) i.val))
    (transitionControl_template m width previous limit) (transitionCell_template m width previous limit position)
    (fun _ _ _ => rfl)
  obtain ⟨c, hc⟩ := output_template m certificate width previous limit
  exact ⟨⟨a, b, c⟩, ha, hb, hc⟩

end ChoosePlans
section Initialization

abbrev Setting := Fixed × Number Empty

def settings (n : Nat) : List Setting → Script n
  | [] => .skip
  | (r, expression) :: rest =>
    .seq (numberBlock Empty.elim (reg .input) (address n) (reg r) 0 expression) (settings n rest)

def settingEnv (w : Word) : Parameters Empty := ⟨w, Empty.elim⟩

def settingValues (w : Word) (initial : Fixed → Nat) (ls : List Setting) : Fixed → Nat :=
  ls.foldl (fun f (r, e) => Function.update f r (e.eval (settingEnv w))) initial

def SettingResult {n : Nat} (ls : List Setting) (s t : Bank n) : Prop :=
  (∀ r, amount t r = settingValues (s (cell .input)) (amount s) ls r) ∧
    ∀ r, r ∉ ls.map Prod.fst → t (cell r) = s (cell r)

theorem settings_costed (n : Nat) (ls : List Setting)
    (hsize : ∀ s ∈ ls, expressionSpace s.2 ≤ n + 1)
    (hinput : ∀ s ∈ ls, s.1 ≠ .input) :
    Costed (settings n ls) (SettingResult ls) := by
  induction ls with
  | nil =>
    refine ⟨1, Polynomial.X, fun s k hs => ⟨s, ?_, by simpa using hs, ?_⟩⟩
    · exact ⟨1, by simp, .skip _⟩
    · exact ⟨fun r => rfl, fun _ _ => rfl⟩
  | cons pair rest ih =>
    obtain ⟨r, e⟩ := pair
    have hs := hsize (r, e) (by simp)
    have hn := hinput (r, e) (by simp)
    have hplace : ScratchSpace Empty.elim (reg .input) (reg r) (address n) 0 (expressionSpace e) := by
      refine ⟨by simpa using hn, (fun v => nomatch v), ?_, (fun _ _ _ v => nomatch v), ?_, ?_⟩
      · simp [address]
      · simp [address]
      · exact (template_space n _ hs).injective
    refine Costed.sequence (numberBlock_computes e _ _ _ _ _ hplace)
      (ih (fun s hm => hsize s (by simp [hm])) (fun s hm => hinput s (by simp [hm]))) ?_
    intro s u t ⟨he, hk⟩ ⟨ht, hkeep⟩
    have hi : u (cell .input) = s (cell .input) :=
      hk _ (by simpa using Ne.symm hn) (by intro j _ _; simp [address])
    have henv : layoutParameters (V := Empty) Empty.elim (reg .input) s = settingEnv (s (cell .input)) := by
      unfold layoutParameters settingEnv
      congr 1
      funext v
      exact v.elim
    have hu : amount u = Function.update (amount s) r (e.eval (settingEnv (s (cell .input)))) := by
      funext j
      by_cases h : j = r
      · subst j
        rw [Function.update_self]
        simpa only [henv] using he
      · rw [Function.update_of_ne h]
        exact congrArg List.length (hk _ (by simpa using h) (by intro j _ _; simp [address]))
    refine ⟨?_, ?_⟩
    · intro j
      rw [ht j, hi, hu]
      rfl
    · intro j hj
      simp only [List.map_cons, List.mem_cons, not_or] at hj
      exact (hkeep j hj.2).trans (hk _ (by simpa using hj.1)
        (by intro i _ _; simp [address]))

def headerFields : List (Emitter.Field (R n)) := [.bits [true], .unary (reg .total)]

def emitHeader (n : Nat) : Script n :=
  .seq (.actions ((headerFields (n := n)).flatMap (Emitter.Field.code (reg .buffer))))
    (.seq (appendRepeated (reg .buffer) (reg .cellsLeft) (encodeGate .input)) (reset n))

def header (n : Nat) : Word := true :: TimeModelSpec.unary n

theorem emitHeader_costed (n : Nat) :
    Costed (emitHeader n) (fun s t =>
      t (cell .buffer) =
        ((ScheduleLowering.inputGates (amount s .cellsLeft)).flatMap encodeGate).reverse ++
          (header (amount s .total)).reverse ++ s (cell .buffer) ∧
      t (cell .cellsLeft) = [] ∧ Clean t ∧
      ∀ r : Fixed, r ≠ .cellsLeft → r ≠ .buffer → r ≠ .start → r ≠ .padding →
        t (cell r) = s (cell r)) := by
  have hfields (s : Bank n) := fields_render (headerFields (n := n)) (reg .buffer)
    (by intro r h; simp [headerFields] at h; subst r; simp) s
  let code := (headerFields (n := n)).flatMap (Emitter.Field.code (reg .buffer))
  obtain ⟨p₁, q₁, h₁⟩ := costed_actions code
  obtain ⟨p₂, q₂, h₂⟩ := costed_repeated (reg .buffer : R n) (reg .cellsLeft) (by simp) (encodeGate .input)
  obtain ⟨p₃, q₃, h₃⟩ := reset_costed n
  refine ⟨p₁ + (p₂.comp q₁ + p₃.comp (q₂.comp q₁)), q₃.comp (q₂.comp q₁), fun s k hk => ?_⟩
  obtain ⟨u, hr, hn, rfl⟩ := h₁ s k hk
  obtain ⟨v, hv, hvSize, hvZero, hvOut, hvKeep⟩ := h₂ _ (q₁.eval k) hn
  obtain ⟨t, ht, htSize, hClean, htKeep⟩ := h₃ v (q₂.eval (q₁.eval k)) hvSize
  obtain ⟨hsOut, hsKeep⟩ := hfields s
  have hcount := congrArg List.length (hsKeep (reg .cellsLeft) (by simp))
  have hh : (headerFields (n := n)).flatMap (Emitter.Field.render s) = header (amount s .total) := by
    simp [headerFields, Emitter.Field.render, header, amount]
  simp only [Polynomial.eval_add, Polynomial.eval_comp]
  refine ⟨t, hr.seq (hv.seq ht), htSize, ?_, ?_, hClean, ?_⟩
  · rw [htKeep _ (by simp [cell_workspace]), hvOut, hcount, hsOut, hh]
    simp [ScheduleLowering.inputGates, List.flatMap_replicate, List.append_assoc, amount]
  · exact (htKeep _ (by simp [cell_workspace])).trans hvZero
  · intro r ha hb hc hd
    rw [htKeep _ (by simp [cell_workspace, hc, hd]), hvKeep _ (by simpa using hb) (by simpa using ha)]
    exact hsKeep _ (by simpa using hb)

end Initialization
section Advance

def advanceRow (n : Nat) : Script n :=
  .seq (.actions (Routine.add (reg .span) (reg .previous))) (reset n)

theorem advanceRow_costed (n : Nat) :
    Costed (advanceRow n) (fun s t =>
      amount t .previous = amount s .previous + amount s .span ∧
      (∀ r : Fixed, r ≠ .previous → r ≠ .start → r ≠ .padding → t (cell r) = s (cell r)) ∧
      ∀ suffix gs, Matches s suffix gs → Matches t suffix gs) := by
  refine (costed_add (reg .span : R n) (reg .previous)).sequence (reset_costed n) ?_
  intro s u t ⟨hnum, hkeep⟩ ⟨hclean, hrest⟩
  have he (r : Fixed) (ha : r ≠ .previous) (hb : r ≠ .start) (hc : r ≠ .padding) :
      t (cell r) = s (cell r) :=
    (hrest _ (by simp [cell_workspace, hb, hc])).trans (hkeep _ (by simpa using ha))
  have hprev := congrArg List.length
    (hrest (cell .previous) (by simp [cell_workspace]))
  refine ⟨hprev.trans hnum, he, ?_⟩
  intro suffix gs hm
  refine ⟨(congrArg List.length (he _ (by simp) (by simp) (by simp))).trans hm.next,
    (he _ (by simp) (by simp) (by simp)).trans hm.buffer, ?_, hclean⟩
  have hv : amount t .value = amount s .value :=
    congrArg List.length (he _ (by simp) (by simp) (by simp))
  rw [hv]
  exact hm.value

theorem advanceRow_bound {n cap : Nat} {s t : Bank n} (hc : ControlsBound s cap)
    (hprev : amount t .previous + 1 ≤ cap)
    (hkeep : ∀ r : Fixed, r ≠ .previous → r ≠ .start → r ≠ .padding → t (cell r) = s (cell r)) :
    ControlsBound t cap := by
  intro r hr
  by_cases h : r = .previous
  · simpa [h] using hprev
  · exact (congrArg (fun w : Word => w.length + 1) (hkeep _ h hr.1 hr.2.1)).trans_le (hc _ hr)

def repeatRows (n : Nat) (pl : RowPlan) : Script n :=
  .loop (cell .stepsLeft) (.seq (emitRow n pl) (advanceRow n))

theorem frameGates_mono {inputs : Nat} (s : Schedule inputs) (budget : Nat) (i j : Nat) (h : i ≤ j) :
    ScheduleLowering.frameGates s budget i <+: ScheduleLowering.frameGates s budget j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j h ih =>
    exact ih.trans (ScheduleLowering.emitLayer_prefix ..)

end Advance

section Geometry

noncomputable section

open Turing ScheduleLowering
attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
variable [∀ k, Fintype (m.tm.Γ k)]
variable (q : Polynomial Nat) (cap : Nat)

abbrev schedule (w : Word) := Tableau.VerifierBuilder.build m q w
abbrev slotBudget (w : Word) := VerifierAssembly.budget q cap w
abbrev cellWidth (w : Word) := (Tableau.stackWindow m.tm m.time q).eval w.length

def span (w : Word) : Nat := (schedule m q w).width * (slotBudget q cap w + 1)

def total (w : Word) : Nat :=
  rowStart (schedule m q w) (slotBudget q cap w) ((schedule m q w).steps + 1) + (slotBudget q cap w + 1)

noncomputable def slotCountPolynomial : Polynomial Nat :=
  Polynomial.C (Fintype.card (Controls m)) +
    Tableau.stackWindow m.tm m.time q * Polynomial.C (Fintype.card (Lane m))

noncomputable def budgetPolynomial : Polynomial Nat :=
  Polynomial.C 4 * q + Polynomial.C (25 + cap)

noncomputable def spanPolynomial : Polynomial Nat :=
  slotCountPolynomial m q * (budgetPolynomial q cap + 1)

noncomputable def inputPolynomial : Polynomial Nat := Polynomial.C 2 * q + 1

noncomputable def totalPolynomial : Polynomial Nat :=
  inputPolynomial q + (Tableau.timeBound m.time q + 1) * spanPolynomial m q cap +
    (budgetPolynomial q cap + 1)

@[simp] theorem eval_inputPolynomial (w : Word) :
    (inputPolynomial q).eval w.length = Tableau.inputCount q w := by
  simp [inputPolynomial, Tableau.inputCount]

@[simp] theorem eval_budgetPolynomial (w : Word) :
    (budgetPolynomial q cap).eval w.length = slotBudget q cap w := by
  simp [budgetPolynomial, VerifierAssembly.budget, Nat.add_assoc]

@[simp] theorem eval_slotCountPolynomial (w : Word) :
    (slotCountPolynomial m q).eval w.length = (schedule m q w).width := by
  simp only [slotCountPolynomial, Tableau.VerifierBuilder.build, Tableau.registerCount,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

@[simp] theorem eval_spanPolynomial (w : Word) :
    (spanPolynomial m q cap).eval w.length = span m q cap w := by
  simp [spanPolynomial, span]

@[simp] theorem eval_totalPolynomial (w : Word) :
    (totalPolynomial m q cap).eval w.length = total m q cap w := by
  simp only [totalPolynomial, total, rowStart, span, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, eval_inputPolynomial, eval_budgetPolynomial,
    eval_spanPolynomial]
  rfl

structure Configured {n : Nat} (w : Word) (s : Bank n) : Prop where
  input : s (cell .input) = w
  certified : amount s .certificate = q.eval w.length
  budget : amount s .budget = VerifierAssembly.budget q cap w
  width : amount s .width = cellWidth m q w
  steps : amount s .steps = (schedule m q w).steps
  span : amount s .span = span m q cap w
  inputs : amount s .inputs = Tableau.inputCount q w
  total : amount s .total = total m q cap w

theorem Configured.preserved {n : Nat} {w : Word} {s t : Bank n} (hc : Configured m q cap w s)
    (h : ∀ r : Fixed, r ∈ ([.input, .certificate, .budget, .width, .steps, .span, .inputs, .total]
      : List Fixed) → t (cell r) = s (cell r)) : Configured m q cap w t :=
  ⟨(h _ (by simp)).trans hc.input,
    (congrArg List.length (h _ (by simp))).trans hc.certified,
    (congrArg List.length (h _ (by simp))).trans hc.budget,
    (congrArg List.length (h _ (by simp))).trans hc.width,
    (congrArg List.length (h _ (by simp))).trans hc.steps,
    (congrArg List.length (h _ (by simp))).trans hc.span,
    (congrArg List.length (h _ (by simp))).trans hc.inputs,
    (congrArg List.length (h _ (by simp))).trans hc.total⟩

theorem Configured.inputEnv {n : Nat} {w : Word} {s : Bank n} (hc : Configured m q cap w s) :
    (env s).input = w := hc.input

theorem env_amount {n : Nat} (s : Bank n) (r : Parameter) :
    (env s).number r = amount s (match r with
      | .certificate => .certificate
      | .budget => .budget
      | .width => .width
      | .previous => .previous
      | .position => .position) := by cases r <;> rfl

theorem Configured.initialRow_eq {n : Nat} {w : Word} {s : Bank n}
    (hc : Configured m q cap w s) {pl : Plans} (hp : PlansCorrect m pl) :
    lowerRow (inputGates (Tableau.inputCount q w)) (amount s .budget)
        (pl.initial.render (env s) (amount s .width)) =
      frameGates (schedule m q w) (slotBudget q cap w) 0 := by
  rw [← env_amount s .width, hp.1, hc.budget]
  unfold InitialFormulas
  have hword := Configured.inputEnv m q cap hc
  rw [hword]
  have hb : (env s).number .certificate = q.eval w.length := hc.certified
  have hw : (env s).number .width = cellWidth m q w := hc.width
  generalize (env s).number .certificate = b at hb ⊢
  generalize (env s).number .width = d at hw ⊢
  subst b d
  rfl

theorem Configured.transitionRow_eq {n : Nat} {w : Word} {s : Bank n}
    (hc : Configured m q cap w s) {pl : Plans} (hp : PlansCorrect m pl) (r : Nat)
    (hprev : amount s .previous = rowStart (schedule m q w) (slotBudget q cap w) r) :
    lowerRow (frameGates (schedule m q w) (slotBudget q cap w) r)
      (amount s .budget) (pl.transition.render (env s) (amount s .width)) =
      frameGates (schedule m q w) (slotBudget q cap w) (r + 1) := by
  rw [← env_amount s .width, hp.2.1, hc.budget]
  unfold TransitionFormulas
  have hv : (env s).number .previous = _ := hprev
  have hb : (env s).number .budget = _ := hc.budget
  have hw : (env s).number .width = cellWidth m q w := hc.width
  rw [hv, hb]
  generalize (env s).number .width = d at hw ⊢
  subst d
  rfl

theorem Configured.output_eq {n : Nat} {w : Word} {s : Bank n}
    (hc : Configured m q cap w s) {pl : Plans} (hp : PlansCorrect m pl)
    (hprev : amount s .previous = rowStart (schedule m q w) (slotBudget q cap w) (schedule m q w).steps) :
    pl.output.eval (env s) = (schedule m q w).output.map (outputRef (schedule m q w) (slotBudget q cap w)) := by
  have hl : 0 < (env s).number .width := by
    rw [env_amount, hc.width]
    exact Tableau.VerifierBuilder.stackWindow_positive m q w.length
  rw [hp.2.2 _ hl]
  unfold OutputFormula
  have hv : (env s).number .previous = _ := hprev
  have hlimit : (env s).number .budget = _ := hc.budget
  have hw : (env s).number .width = cellWidth m q w := hc.width
  have hb : (env s).number .certificate = q.eval w.length := hc.certified
  rw [hv, hlimit]
  generalize (env s).number .certificate = b at hb ⊢
  generalize (env s).number .width = d at hl hw ⊢
  subst b d
  rfl

end

end Geometry
section TransitionLoop

open Turing ScheduleLowering
noncomputable section

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
variable [∀ k, Fintype (m.tm.Γ k)]
variable (q : Polynomial Nat) (cap : Nat) (hc : VerifierAssembly.TransitionBudget m cap) (w : Word)

abbrev finished := VerifierAssembly.build m q cap hc w
abbrev layer (j : Nat) := frameGates (schedule m q w) (slotBudget q cap w) j
abbrev startOf (j : Nat) := rowStart (schedule m q w) (slotBudget q cap w) j

theorem layer_prefix_finished {j : Nat} (h : j ≤ (schedule m q w).steps) :
    layer m q cap w j <+: (finished m q cap hc w).gates :=
  (frameGates_mono _ _ _ _ h).trans (lowerBlock_prefix _ _ _)

theorem layer_address_le {j : Nat} (hj : j ≤ (schedule m q w).steps) :
    startOf m q cap w j ≤ (finished m q cap hc w).gates.length := by
  have hg := (layer_prefix_finished m q cap hc w hj).length_le
  rw [frameGates_length _ _ (VerifierAssembly.tableau_fits m q cap hc w)] at hg
  exact (Nat.le_add_right _ _).trans (by simpa only [rowStart, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    using hg)

theorem startOf_succ (j : Nat) :
    startOf m q cap w (j + 1) = startOf m q cap w j + span m q cap w := by
  simp [rowStart, span, Nat.add_mul, Nat.add_assoc]

theorem control_pop {n room : Nat} {s : Bank n} (h : ControlsBound s room) (r : Fixed) :
    ControlsBound (Block.inspectRegs (cell r) true s) room := by
  intro j hj
  by_cases h' : j = r
  · subst j
    have hlen := h _ hj
    simp only [amount, Block.inspectRegs, ite_true, Function.update_self, List.length_tail]
    exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans hlen
  · simpa [amount, Block.inspectRegs, h'] using h _ hj

theorem configured_row {n : Nat} {s t : Bank n} (cfg : Configured m q cap w s)
    (h : StayedInRow s t) : Configured m q cap w t := by
  refine cfg.preserved m q cap ?_
  intro r hr
  cases r <;> simp_all [Stable, StayedInRow]

theorem configured_stepPop {n : Nat} {s : Bank n} (cfg : Configured m q cap w s) :
    Configured m q cap w (Block.inspectRegs (cell .stepsLeft) true s) := by
  refine cfg.preserved m q cap ?_
  intro r hr
  have hs : r ≠ .stepsLeft := by rintro rfl; simp at hr
  simp [Block.inspectRegs, hs]

theorem configured_advance {n : Nat} {s t : Bank n} (cfg : Configured m q cap w s)
    (h : ∀ r : Fixed, r ≠ .previous → r ≠ .start → r ≠ .padding → t (cell r) = s (cell r)) :
    Configured m q cap w t := by
  refine cfg.preserved m q cap ?_
  intro r hr
  have a : r ≠ .previous := by rintro rfl; simp at hr
  have b : r ≠ .start := by rintro rfl; simp at hr
  have c : r ≠ .padding := by rintro rfl; simp at hr
  exact h r a b c

theorem repeatRows_runs (n : Nat) (pl : Plans) (hp : PlansCorrect m pl) (hspace : pl.transition.spaceOK n) :
    ∃ time : Polynomial Nat, ∀ (w : Word) (s : Bank n) (suffix : Word) (room : Nat),
      Configured m q cap w s → amount s .stepsLeft = (schedule m q w).steps →
      amount s .previous = startOf m q cap w 0 →
      Matches s suffix (layer m q cap w 0) → ControlsBound s room →
      (finished m q cap hc w).gates.length + 1 ≤ room →
      ((finished m q cap hc w).gates.flatMap encodeGate).length + suffix.length + 1 ≤ room →
      ∃ t, Block.RunsWithin (repeatRows n pl.transition) s t (time.eval room) ∧
        Configured m q cap w t ∧ amount t .previous = startOf m q cap w (schedule m q w).steps ∧
        Matches t suffix (layer m q cap w (schedule m q w).steps) ∧ ControlsBound t room := by
  obtain ⟨p₁, hrow⟩ := emitRow_runs n pl.transition hspace
  obtain ⟨p₂, _, hadv⟩ := advanceRow_costed n
  refine ⟨Polynomial.X * ((p₁ + p₂) + 1) + 1, ?_⟩
  intro w s suffix room cfg hcount hprev hbase hroom hfullN hfullB
  let rows := (schedule m q w).steps
  let I (k : Nat) (t : Bank n) :=
    k ≤ rows ∧ Configured m q cap w t ∧ amount t .previous = startOf m q cap w (rows - k) ∧
      Matches t suffix (layer m q cap w (rows - k)) ∧ ControlsBound t room
  have hstep : ∀ k t, I (k + 1) t → amount t .stepsLeft = k + 1 →
      ∃ u, I k u ∧ amount u .stepsLeft = k ∧
        Block.RunsWithin (.seq (emitRow n pl.transition) (advanceRow n))
          (Block.inspectRegs (cell .stepsLeft) true t) u ((p₁ + p₂).eval room) := by
    intro k t ⟨hcount, cfg, hprev, hm, ct⟩ hk
    let j := rows - (k + 1)
    let popped := Block.inspectRegs (cell .stepsLeft) true t
    have hpCfg := configured_stepPop m q cap w cfg
    have hpCtrl := control_pop ct .stepsLeft
    have hpCount : amount popped .stepsLeft = k := by
      simp [amount, popped, Block.inspectRegs, List.length_tail,
        show (t (cell .stepsLeft)).length = k + 1 from hk]
    have hpPrev : amount popped .previous = startOf m q cap w j := by
      simpa [amount, popped, Block.inspectRegs] using hprev
    have hpMatch : Matches popped suffix (layer m q cap w j) :=
      hm.updated .stepsLeft (by simp [Stable]) _
    have hnext : j + 1 = rows - k := by omega
    have hframe := Configured.transitionRow_eq m q cap hpCfg hp j hpPrev
    have hprefix := layer_prefix_finished m q cap hc w (j := j + 1) (by omega)
    have hn' : (layer m q cap w (j + 1)).length + 1 ≤ room :=
      (Nat.add_le_add_right hprefix.length_le _).trans hfullN
    have hb' : ((layer m q cap w (j + 1)).flatMap encodeGate).length + suffix.length + 1 ≤ room :=
      (Nat.add_le_add_right (Nat.add_le_add_right (code_prefix hprefix).length_le _) _).trans hfullB
    obtain ⟨v, hrun, hmatches, hkept, _, _, hcontrol⟩ := hrow popped suffix _ room
      hpMatch hpCtrl (hframe ▸ hn') (hframe ▸ hb')
    rw [hframe] at hmatches
    have hvCfg := configured_row m q cap w hpCfg hkept
    have hvBound := matches_bound hmatches hprefix hcontrol hfullN hfullB
    obtain ⟨u, hr, _, hvPrev, hvKept, hvMatch⟩ := hadv v room hvBound
    have hvalue : amount u .previous = startOf m q cap w (j + 1) := by
      have hprev' : amount v .previous = amount popped .previous :=
        congrArg List.length (hkept .previous (by simp [Stable]) (by simp) (by simp))
      rw [hvPrev, hprev', hpPrev, hvCfg.span, startOf_succ]
    have hpBound : amount u .previous + 1 ≤ room := by
      rw [hvalue]
      exact (Nat.add_le_add_right (layer_address_le m q cap hc w (j := j + 1) (by omega)) _).trans hfullN
    have hk' : amount u .stepsLeft = k :=
      (congrArg List.length (hvKept .stepsLeft (by simp) (by simp) (by simp))).trans
        ((congrArg List.length (hkept .stepsLeft (by simp [Stable]) (by simp) (by simp))).trans hpCount)
    refine ⟨u, ⟨by omega, configured_advance m q cap w hvCfg hvKept, ?_, ?_,
      advanceRow_bound hcontrol hpBound hvKept⟩, hk', ?_⟩
    · simpa only [hnext] using hvalue
    · simpa only [hnext] using hvMatch suffix _ hmatches
    · simpa only [Polynomial.eval_add] using hrun.seq hr
  have hs : I rows s := ⟨le_rfl, cfg, by simpa using hprev, by simpa using hbase, hroom⟩
  obtain ⟨t, ⟨_, ct, hpt, hmt, hbt⟩, _, hrun⟩ := Block.runs_loop (cell .stepsLeft) _ I _
    hstep rows s hs hcount
  refine ⟨t, hrun.weaken ?_, ct, by simpa using hpt, by simpa using hmt, hbt⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hsize : rows ≤ room := by
    have h := hroom .stepsLeft (by simp [Stable])
    omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hsize) _

end
end TransitionLoop
section Startup

open Turing ScheduleLowering
noncomputable section

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
variable [∀ k, Fintype (m.tm.Γ k)]
variable (q : Polynomial Nat) (cap : Nat)

def polynomials : List (Fixed × Polynomial Nat) :=
  [(.certificate, q), (.budget, budgetPolynomial q cap),
   (.width, Tableau.stackWindow m.tm m.time q),
   (.steps, Tableau.timeBound m.time q), (.stepsLeft, Tableau.timeBound m.time q),
   (.span, spanPolynomial m q cap),
   (.inputs, inputPolynomial q), (.cellsLeft, inputPolynomial q),
   (.gate, inputPolynomial q), (.previous, inputPolynomial q),
   (.total, totalPolynomial m q cap)]

private def inputLengthExpression (p : Polynomial Nat) : Number Empty :=
  (Number.polynomial p (.length : Number Empty)).choose

private theorem inputLengthExpression_eval (p : Polynomial Nat) (w : Word) :
    (inputLengthExpression p).eval (settingEnv w) = p.eval w.length :=
  (Number.polynomial p (.length : Number Empty)).choose_spec _

def dataSettings : List Setting :=
  (polynomials m q cap).map fun (r, p) => (r, inputLengthExpression p)

theorem settingValues_polynomials (w : Word) (old : Fixed → Nat) (ps : List (Fixed × Polynomial Nat)) :
    settingValues w old (ps.map fun (r, p) => (r, inputLengthExpression p)) =
      ps.foldl (fun f (r, p) => Function.update f r (p.eval w.length)) old := by
  induction ps generalizing old with
  | nil => rfl
  | cons pair ps ih =>
    rcases pair with ⟨r, p⟩
    simp only [List.map_cons, settingValues, List.foldl_cons, inputLengthExpression_eval]
    exact ih _

theorem data_input : ∀ u ∈ dataSettings m q cap, u.1 ≠ .input := by
  intro u hu
  obtain ⟨⟨r, p⟩, h, rfl⟩ := List.mem_map.mp hu
  cases r <;> simp_all [polynomials]

def initialBank (n : Nat) (w : Word) : Bank n :=
  Function.update (fun _ => []) (cell .input) w

theorem initialBank_bound (n : Nat) (w : Word) : RegisterBound (initialBank n w) (w.length + 1) := by
  intro r
  by_cases h : r = cell .input
  · subst r
    simp [initialBank]
  · simp [initialBank, h]

def prepare (n : Nat) : Script n :=
  .seq (settings n (dataSettings m q cap)) (emitHeader n)

theorem prepare_runs (n : Nat) (hsize : ∀ s ∈ dataSettings m q cap, expressionSpace s.2 ≤ n + 1) :
    ∃ p b : Polynomial Nat, ∀ w,
      ∃ t, Block.RunsWithin (prepare m q cap n) (initialBank n w) t (p.eval w.length) ∧
        RegisterBound t (b.eval w.length) ∧ Configured m q cap w t ∧
        amount t .stepsLeft = (schedule m q w).steps ∧
        amount t .previous = rowStart (schedule m q w) (slotBudget q cap w) 0 ∧
        Matches t ((header (total m q cap w)).reverse) (inputGates (Tableau.inputCount q w)) := by
  obtain ⟨p₁, b₁, hs⟩ := settings_costed n _ hsize (data_input m q cap)
  obtain ⟨p₂, b₂, hh⟩ := emitHeader_costed n
  refine ⟨(p₁ + p₂.comp b₁).comp (Polynomial.X + 1), (b₂.comp b₁).comp (Polynomial.X + 1), fun w => ?_⟩
  let s := initialBank n w
  obtain ⟨u, hr, hroom, hvals, hkeep⟩ := hs s _ (initialBank_bound n w)
  have hword : s (cell .input) = w := by simp [s, initialBank]
  have hvals' (r : Fixed) : amount u r =
    (polynomials m q cap).foldl (fun f (r, p) => Function.update f r (p.eval w.length)) (amount s) r := by
    rw [hvals r, hword, dataSettings, settingValues_polynomials]
  have hcfg : Configured m q cap w u := by
    constructor
    · rw [hkeep .input (by
        intro hr
        obtain ⟨x, hx, he⟩ := List.mem_map.mp hr
        exact data_input m q cap x hx he)]
      exact hword
    · simp [hvals', polynomials]
    · simp [hvals', polynomials]
    · simp [hvals', polynomials]
    · simp [hvals', polynomials, Tableau.VerifierBuilder.build]
    · simp [hvals', polynomials]
    · simp [hvals', polynomials]
    · simp [hvals', polynomials]
  have hsteps : amount u .stepsLeft = (schedule m q w).steps := by
    simp [hvals', polynomials, Tableau.VerifierBuilder.build]
  have hprev : amount u .previous = Tableau.inputCount q w := by simp [hvals', polynomials]
  have hleft : amount u .cellsLeft = Tableau.inputCount q w := by simp [hvals', polynomials]
  have hgate : amount u .gate = Tableau.inputCount q w := by simp [hvals', polynomials]
  have hbuffer : u (cell .buffer) = [] := by
    rw [hkeep .buffer (by simp [dataSettings, polynomials])]
    simp [s, initialBank]
  have hvalue : amount u .value = 0 := by simp [hvals', polynomials, s, initialBank, amount]
  obtain ⟨t, ht, htRoom, htBuf, _, htClean, htKeep⟩ := hh u _ hroom
  have hret (r : Fixed) (h₁ : r ≠ .cellsLeft) (h₂ : r ≠ .buffer) (h₃ : r ≠ .start)
      (h₄ : r ≠ .padding) : amount t r = amount u r :=
    congrArg List.length (htKeep r h₁ h₂ h₃ h₄)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine ⟨t, hr.seq ht, htRoom, ?_, ?_, ?_, ⟨?_, ?_, ?_, htClean⟩⟩
  · apply Configured.preserved m q cap hcfg
    intro r hr
    cases r <;> simp_all
  · exact (hret _ (by simp) (by simp) (by simp) (by simp)).trans hsteps
  · rw [hret _ (by simp) (by simp) (by simp) (by simp), hprev]
    simp [rowStart]
  · rw [hret _ (by simp) (by simp) (by simp) (by simp), hgate, inputGates_length]
  · rw [htBuf, hleft, hcfg.total, hbuffer, List.append_nil]
  · rw [hret _ (by simp) (by simp) (by simp) (by simp), hvalue]
    exact Nat.zero_le _

def finish (n : Nat) : Script n :=
  .seq (appendUnary (reg .buffer) (reg .value)) (reverseOutput (reg .buffer))

theorem finish_costed (n : Nat) :
    Costed (finish n) (fun s t =>
      t (cell .buffer) = (s (cell .buffer)).reverse ++ TimeModelSpec.unary (amount s .value)) := by
  have ha := costed_actions (emitUnary (reg .value : R n) (reg .buffer))
  have hb := costed_actions (Routine.reverse (reg .buffer : R n))
  refine ha.sequence hb ?_
  rintro s _ _ rfl rfl
  have h₁ := CircuitEmitterMachine.writes_correct s (reg .value) (reg .buffer) []
  have h₂ := CircuitEmitterMachine.writes_correct (runActions s (emitUnary (reg .value) (reg .buffer)))
    (reg .buffer) (reg .buffer) []
  rw [h₂.2.2.2.2.1, h₁.2.2.1, List.reverse_append, List.reverse_reverse]

end
end Startup

section Compiler

open Turing ScheduleLowering
noncomputable section

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)
variable [∀ k, Fintype (m.tm.Γ k)]
variable (q : Polynomial Nat) (cap : Nat) (hc : VerifierAssembly.TransitionBudget m cap)

private theorem le_sum_of_mem {k : Nat} {sizes : List Nat} (h : k ∈ sizes) :
    k ≤ sizes.sum := by
  induction sizes with
  | nil => simp at h
  | cons d rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem workspace_exists (pl : Plans) :
    ∃ n : Nat, (∀ s ∈ dataSettings m q cap, expressionSpace s.2 ≤ n + 1) ∧
      pl.initial.spaceOK n ∧ pl.transition.spaceOK n ∧ templateSpace pl.output ≤ n + 1 := by
  let templates := pl.initial.controls ++ pl.initial.lanes ++
    pl.transition.controls ++ pl.transition.lanes ++ [pl.output]
  let sizes := (dataSettings m q cap).map (fun s => expressionSpace s.2) ++ templates.map templateSpace
  have hsetting (s : Setting) (hs : s ∈ dataSettings m q cap) :
      expressionSpace s.2 ≤ sizes.sum + 1 := by
    have h : expressionSpace s.2 ∈ sizes :=
      List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
    exact (le_sum_of_mem h).trans (Nat.le_succ _)
  have htemplate (e : Layout.Template Parameter) (he : e ∈ templates) :
      templateSpace e ≤ sizes.sum + 1 :=
    (le_sum_of_mem (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))).trans (Nat.le_succ _)
  exact ⟨sizes.sum, hsetting,
    ⟨fun e he => htemplate e (by simp [templates, he]), fun e he => htemplate e (by simp [templates, he])⟩,
    ⟨fun e he => htemplate e (by simp [templates, he]), fun e he => htemplate e (by simp [templates, he])⟩,
    htemplate _ (by simp [templates])⟩

def emitter (n : Nat) (pl : Plans) : Script n :=
  .seq (prepare m q cap n)
    (.seq (emitRow n pl.initial)
      (.seq (repeatRows n pl.transition)
        (.seq (emitSlot n pl.output) (finish n))))

private theorem circuit_body_header_length_le (c : Circuit) :
    (c.gates.flatMap encodeGate).length + (header c.gates.length).length ≤ (encodeCircuit c).length := by
  simp only [encodeCircuit, header, List.length_append, List.length_cons, List.length_nil]
  omega

/-- All runs write the exact code of the circuit used in the correctness
proof. The bound for the counted row and cell loops comes from the size of
the prepared registers and the final circuit code. -/
theorem emitter_runs (n : Nat) (pl : Plans) (hp : PlansCorrect m pl)
    (hsetup : ∀ s ∈ dataSettings m q cap, expressionSpace s.2 ≤ n + 1)
    (hinit : pl.initial.spaceOK n) (htrans : pl.transition.spaceOK n)
    (hout : templateSpace pl.output ≤ n + 1) :
    ∃ time size : Polynomial Nat, ∀ w : Word, ∃ t,
      Block.RunsWithin (emitter m q cap n pl) (initialBank n w) t (time.eval w.length) ∧
        t (cell .buffer) = encodeCircuit (finished m q cap hc w) ∧ RegisterBound t (size.eval w.length) := by
  obtain ⟨pStart, bStart, hrStart⟩ := prepare_runs m q cap n hsetup
  obtain ⟨pInitial, hrInitial⟩ := emitRow_runs n pl.initial hinit
  obtain ⟨pRows, hrRows⟩ := repeatRows_runs m q cap hc n pl hp htrans
  obtain ⟨pOutput, bOutput, hrOutput⟩ := emitSlot_costed n pl.output hout
  obtain ⟨pFinish, bFinish, hrFinish⟩ := finish_costed n
  obtain ⟨bCode, hCode⟩ := VerifierAssembly.build_size m q cap hc
  let room := bStart + bCode + 1
  refine ⟨pStart + (pInitial.comp room + (pRows.comp room +
      (pOutput.comp room + pFinish.comp (bOutput.comp room)))),
    bFinish.comp (bOutput.comp room), fun w => ?_⟩
  let suffix := (header (total m q cap w)).reverse
  let k := room.eval w.length
  have hk : k = bStart.eval w.length + bCode.eval w.length + 1 := by simp [k, room]
  have hfit := VerifierAssembly.tableau_fits m q cap hc w
  have hcount : (finished m q cap hc w).gates.length = total m q cap w :=
    circuit_length _ _ hfit
  have hfullCount : (finished m q cap hc w).gates.length + 1 ≤ k := by
    have h := (encodeCircuit_size (finished m q cap hc w)).1.trans (hCode w)
    omega
  have hfullBody :
      ((finished m q cap hc w).gates.flatMap encodeGate).length + suffix.length + 1 ≤ k := by
    have h := (circuit_body_header_length_le (finished m q cap hc w)).trans (hCode w)
    rw [hcount] at h
    simp only [suffix, List.length_reverse]
    omega
  obtain ⟨u, hu, huBound, huCfg, huSteps, huPrev, huMatched⟩ := hrStart w
  have huControls : ControlsBound u k := fun r _ => (huBound (cell r)).trans (by omega)
  have hrow := Configured.initialRow_eq m q cap huCfg hp
  have hfirst := layer_prefix_finished m q cap hc w (j := 0) (Nat.zero_le _)
  have hfirstN : (layer m q cap w 0).length + 1 ≤ k :=
    (Nat.add_le_add_right hfirst.length_le _).trans hfullCount
  have hfirstB : ((layer m q cap w 0).flatMap encodeGate).length + suffix.length + 1 ≤ k :=
    (Nat.add_le_add_right (Nat.add_le_add_right (code_prefix hfirst).length_le _) _).trans hfullBody
  obtain ⟨v, hv, hvMatched, hvKeep, _, _, hvControls⟩ := hrInitial u suffix _ k
    huMatched huControls (hrow ▸ hfirstN) (hrow ▸ hfirstB)
  rw [hrow] at hvMatched
  have hvCfg := configured_row m q cap w huCfg hvKeep
  have hvSteps : amount v .stepsLeft = (schedule m q w).steps :=
    (congrArg List.length (hvKeep .stepsLeft (by simp [Stable]) (by simp) (by simp))).trans huSteps
  have hvPrev : amount v .previous = startOf m q cap w 0 :=
    (congrArg List.length (hvKeep .previous (by simp [Stable]) (by simp) (by simp))).trans huPrev
  obtain ⟨x, hx, hxCfg, hxPrev, hxMatched, hxControls⟩ := hrRows w v suffix k
    hvCfg hvSteps hvPrev hvMatched hvControls hfullCount hfullBody
  have hxBound := matches_bound hxMatched (layer_prefix_finished m q cap hc w le_rfl)
    hxControls hfullCount hfullBody
  obtain ⟨y, hy, hyBound, hySlot⟩ := hrOutput x k hxBound
  have hformula := Configured.output_eq m q cap hxCfg hp hxPrev
  have hyMatched := slot_matches hySlot hxMatched
  rw [hformula, hxCfg.budget] at hyMatched
  have hyMatched : Matches y suffix (finished m q cap hc w).gates := hyMatched
  have hyWire : amount y .value = (finished m q cap hc w).output := by
    have h := hySlot.1.result
    change amount y .value = amount x .gate +
      (formulaGates (amount x .gate) (pl.output.eval (env x))).1.length +
      (amount x .budget - (formulaGates (amount x .gate) (pl.output.eval (env x))).1.length) at h
    simp only [formulaGates_length] at h
    rw [hxMatched.next, hformula, Formula.gateCount_map, hxCfg.budget,
      frameGates_length _ _ hfit] at h
    have hlim : (schedule m q w).output.gateCount ≤ VerifierAssembly.budget q cap w := hfit.2.2
    rw [Nat.add_assoc, Nat.add_sub_of_le hlim] at h
    exact h
  obtain ⟨t, ht, htBound, htWord⟩ := hrFinish y (bOutput.eval k) hyBound
  simp only [Polynomial.eval_comp, Polynomial.eval_add]
  refine ⟨t, hu.seq (hv.seq (hx.seq (hy.seq ht))), ?_, htBound⟩
  rw [htWord, hyMatched.buffer, hyWire, List.reverse_append, List.reverse_reverse]
  simp only [List.reverse_reverse, ← hcount]
  rfl

theorem build_polyTime : PolyTime id encodeCircuit (VerifierAssembly.build m q cap hc) := by
  obtain ⟨pl, hp⟩ := plans_exist m
  obtain ⟨n, hsetup, hinit, htrans, hout⟩ := workspace_exists m q cap pl
  obtain ⟨time, size, hr⟩ := emitter_runs m q cap hc n pl hp hsetup hinit htrans hout
  have hword : PolyTime id id (fun w => encodeCircuit (finished m q cap hc w)) :=
    Block.polyTime_of_runs (emitter m q cap n pl) (cell .input) (cell .buffer) _ time size (by
      intro w
      obtain ⟨t, ht, hw, hb⟩ := hr w
      exact ⟨t, ht, hw, fun r => (Nat.le_succ _).trans (hb r)⟩)
  obtain ⟨machine, alphabets⟩ := hword
  exact ⟨⟨machine.toTM2ComputableAux, machine.time, machine.outputsFun⟩, alphabets⟩

end
end Compiler

end ScheduleEmitter

theorem compileVerifier : VerifierCircuitSpec.VerifierCompilation := by
  apply VerifierAssembly.compile_of_emitter
  intro verify m alphabets q
  let _ := alphabets
  obtain ⟨cap, hc⟩ := VerifierAssembly.exists_transitionBudget m
  exact ⟨cap, hc, ScheduleEmitter.build_polyTime m q cap hc⟩

theorem reduceVerifierLanguage : VerifierCircuitSpec.VerifierReduction :=
  reduceVerifierLanguage_of_compilation compileVerifier

end TopicsUA.CSP.Circuits
