import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.VerifierCircuits
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ThreeCNF
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

namespace TopicsUA.CSP.ThreeCNF

open ThreeCNFSpec
open TimeModelSpec (Word unary readUnary readIndex)
open Circuits (Circuit Gate)

open private readUnary_encode readUnary_exact readIndex_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace Implementation

abbrev Assignment := ThreeCNF.Assignment
abbrev evalLiteral := @Literal.eval
abbrev evalClause := @Clause.eval
abbrev Satisfies := ThreeCNF.Satisfies
abbrev Satisfiable := ThreeCNF.Satisfiable
abbrev encodeFormula := ThreeCNF.encodeFormula
abbrev decodeFormula := ThreeCNF.decodeFormula
abbrev language := ThreeCNF.language
abbrev ofCircuit := ThreeCNF.ofCircuit
abbrev circuitToCNF := ThreeCNF.circuitToCNF

end Implementation

private theorem readLiteral_exact {n : Nat} {w rest : Word} {a : Literal n} :
    readLiteral n w = some (a, rest) ↔ w = encodeLiteral a ++ rest := by
  rcases a with ⟨i, sign⟩
  constructor
  · intro h
    cases w with
    | nil => simp [readLiteral] at h
    | cons b w =>
      cases hr : readIndex n w with
      | none => simp [readLiteral, hr] at h
      | some p =>
        obtain ⟨j, tail⟩ := p
        simp [readLiteral, hr] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        simp [encodeLiteral, readIndex_exact.mp hr]
  · rintro rfl
    have hr := readIndex_exact.mpr (rfl : unary i.val ++ rest = unary i.val ++ rest)
    simp [encodeLiteral, readLiteral, hr]

private theorem readClause_exact {n : Nat} {w rest : Word} {c : Clause n} :
    readClause n w = some (c, rest) ↔ true :: w = encodeClause c ++ rest := by
  rcases c with ⟨a, b, c⟩
  constructor
  · intro h
    cases ha : readLiteral n w with
    | none => simp [readClause, ha] at h
    | some p =>
      obtain ⟨a', wa⟩ := p
      cases hb : readLiteral n wa with
      | none => simp [readClause, ha, hb] at h
      | some p =>
        obtain ⟨b', wb⟩ := p
        cases hc : readLiteral n wb with
        | none => simp [readClause, ha, hb, hc] at h
        | some p =>
          obtain ⟨c', wc⟩ := p
          simp [readClause, ha, hb, hc] at h
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
          rw [readLiteral_exact.mp ha, readLiteral_exact.mp hb, readLiteral_exact.mp hc]
          simp [encodeClause, List.append_assoc]
  · intro h
    simp [encodeClause, List.append_assoc] at h
    subst w
    have ha : readLiteral n (encodeLiteral a ++ (encodeLiteral b ++
        (encodeLiteral c ++ rest))) = some (a, _) := readLiteral_exact.mpr rfl
    have hb : readLiteral n (encodeLiteral b ++ (encodeLiteral c ++ rest)) =
        some (b, _) := readLiteral_exact.mpr rfl
    have hc : readLiteral n (encodeLiteral c ++ rest) = some (c, rest) :=
      readLiteral_exact.mpr rfl
    simp [readClause, ha, hb, hc]

private theorem readClauses_encode {n fuel : Nat} (cs : List (Clause n))
    (hf : cs.length ≤ fuel) :
    readClauses n fuel (cs.flatMap encodeClause ++ [false]) = some cs := by
  induction cs generalizing fuel with
  | nil =>
    cases fuel <;> rfl
  | cons c cs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      let tail := cs.flatMap encodeClause ++ [false]
      have hr : readClause n ((encodeClause c).tail ++ tail) = some (c, tail) :=
        readClause_exact.mpr rfl
      rw [List.flatMap_cons, List.append_assoc]
      change readClauses n (fuel + 1) (true :: ((encodeClause c).tail ++ tail)) = _
      simp [readClauses, hr, tail, ih (by simpa using hf)]

private theorem readClauses_sound {n fuel : Nat} {w : Word} {cs : List (Clause n)}
    (h : readClauses n fuel w = some cs) :
    w = cs.flatMap encodeClause ++ [false] := by
  induction fuel generalizing w cs with
  | zero =>
    rcases w with _ | ⟨b, _ | ⟨d, ws⟩⟩
    · contradiction
    · cases b
      · have h' : some [] = some cs := h
        cases Option.some.inj h'
        rfl
      · contradiction
    · cases b <;> contradiction
  | succ fuel ih =>
    cases w with
    | nil => simp [readClauses] at h
    | cons b w =>
      cases b
      · cases w with
        | nil =>
          have h' : some [] = some cs := h
          cases Option.some.inj h'
          rfl
        | cons b w => contradiction
      · cases hc : readClause n w with
        | none => simp [readClauses, hc] at h
        | some p =>
          obtain ⟨c, rest⟩ := p
          cases hs : readClauses n fuel rest with
          | none => simp [readClauses, hc, hs] at h
          | some ds =>
            simp [readClauses, hc, hs] at h
            subst cs
            rw [readClause_exact.mp hc, ih hs]
            simp [List.append_assoc]

private theorem flatMap_clause_length_ge {n : Nat} (cs : List (Clause n)) :
    cs.length ≤ (cs.flatMap encodeClause).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, encodeClause]
    omega

theorem decodeFormula_encode : DecodeEncode := by
  intro F
  rcases F with ⟨n, cs⟩
  let rest := cs.flatMap encodeClause ++ [false]
  have hf : cs.length ≤ rest.length := (flatMap_clause_length_ge cs).trans (by simp [rest])
  rw [encodeFormula, List.append_assoc]
  change decodeFormula (true :: (unary n ++ rest)) = _
  rw [decodeFormula]
  have hr : readClauses n rest.length rest = some cs := readClauses_encode cs hf
  simp [readUnary_encode, hr]

theorem decodeFormula_exact : DecodeExact := by
  intro w F
  refine ⟨?_, fun h => h ▸ decodeFormula_encode F⟩
  intro h
  rcases w with _ | ⟨b, w⟩
  · simp [decodeFormula] at h
  cases b
  · simp [decodeFormula] at h
  cases hu : readUnary w with
  | none => simp [decodeFormula, hu] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    cases hc : readClauses n rest.length rest with
    | none => simp [decodeFormula, hu, hc] at h
    | some cs =>
      simp [decodeFormula, hu, hc] at h
      subst F
      simp [encodeFormula, readUnary_exact.mp hu, readClauses_sound hc, List.append_assoc]

theorem empty_rejected : EmptyRejected := by
  rintro ⟨F, h, _⟩
  simp [decodeFormula] at h

theorem language_encode : LanguageEncode := by
  intro F
  constructor
  · rintro ⟨G, hG, hs⟩
    rw [decodeFormula_encode F, Option.some.injEq] at hG
    rwa [hG]
  · exact fun h => ⟨F, decodeFormula_encode F, h⟩

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β)
    (b : Nat) (h : ∀ x ∈ xs, (f x).length ≤ b) :
    (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem encodeFormula_size : FormulaEncodingSize := by
  intro F
  have hlo := flatMap_clause_length_ge F.clauses
  have hhi := flatMap_length_le F.clauses encodeClause (3 * F.numVars + 4) (by
    intro c _
    have h₁ := c.first.var.isLt
    have h₂ := c.second.var.isLt
    have h₃ := c.third.var.isLt
    simp [encodeClause, encodeLiteral, unary]
    omega)
  simp only [encodeFormula, unary, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]
  omega

private def wire {n : Nat} (a : Fin n → Bool) (i : Nat) : Bool :=
  if hi : i < n then a ⟨i, hi⟩ else false

private theorem gateClauses_iff {n : Nat} (a : Fin n → Bool) (z : Fin n) (g : Gate)
    (h : g.bounded z.val) (input : Bool) (hi : g = .input → a z = input) :
    (∀ clause ∈ gateClauses z g h, clause.eval a = true) ↔ a z = g.eval input (wire a) := by
  cases g with
  | input => simp [gateClauses, Gate.eval, hi rfl]
  | constant b =>
    cases he : a z <;> cases b <;>
      simp [gateClauses, Clause.unit, Clause.eval, Literal.eval, Gate.eval, he]
  | not i =>
    have hb : i < n := h.trans z.isLt
    cases hz : a z <;> cases hx : a ⟨i, hb⟩ <;>
      simp [gateClauses, Clause.two, Clause.eval, Literal.eval, Gate.eval, wire, hb, hz, hx]
  | and i j =>
    have hb : i < n := h.1.trans z.isLt
    have hj : j < n := h.2.trans z.isLt
    cases hz : a z <;> cases hx : a ⟨i, hb⟩ <;> cases hy : a ⟨j, hj⟩ <;>
      simp [gateClauses, Clause.two, Clause.eval, Literal.eval, Gate.eval, wire, hb, hj, hz, hx, hy]

private def values (c : Circuit) (inputs : Nat → Bool) (i : Fin c.gates.length) : Bool :=
  (Circuits.gateValues c.gates inputs)[i.val]?.getD false

private theorem value_at (c : Circuit) (inputs : Nat → Bool) (i : Fin c.gates.length) :
    values c inputs i = c.gates[i.val].eval (inputs i.val) (wire (values c inputs)) := by
  have h := Circuits.gateValues_at c.gates inputs i
  have hp : Circuits.gateValues (c.gates.take i.val) inputs <+:
      Circuits.gateValues c.gates inputs :=
    Circuits.gateValues_prefix (List.take_prefix _ _) _
  have hl : (Circuits.gateValues (c.gates.take i.val) inputs).length = i.val := by
    rw [Circuits.gateValues_length, List.length_take, min_eq_left (Nat.le_of_lt i.isLt)]
  have hw : ∀ j < i.val,
      (Circuits.gateValues (c.gates.take i.val) inputs)[j]?.getD false =
        wire (values c inputs) j := by
    intro j hj
    have hb : j < c.gates.length := hj.trans i.isLt
    obtain ⟨tail, he⟩ := hp
    have he' : (Circuits.gateValues c.gates inputs)[j]? =
        (Circuits.gateValues (c.gates.take i.val) inputs)[j]? := by
      rw [← he, List.getElem?_append_left (by rwa [hl])]
    simp only [wire, dite_eq_left hb, values, he']
  change values c inputs i = _ at h
  rw [h]
  have hbounded := c.bounded i
  generalize hg : c.gates[i.val] = g at hbounded ⊢
  cases g with
  | input => rfl
  | constant _ => rfl
  | not j => simp only [Gate.eval, hw j hbounded]
  | and j k => simp only [Gate.eval, hw j hbounded.1, hw k hbounded.2]

private theorem formula_iff (c : Circuit) (a : Fin c.gates.length → Bool) :
    Satisfies (ofCircuit c) a ↔
      (∀ (i : Fin c.gates.length) clause,
        clause ∈ gateClauses i c.gates[i.val] (c.bounded i) → clause.eval a = true) ∧
      a ⟨c.output, c.output_lt⟩ = true := by
  let out : Clause c.gates.length := Clause.unit ⟨⟨c.output, c.output_lt⟩, true⟩
  change (∀ clause : Clause c.gates.length,
    clause ∈ ((List.ofFn fun i : Fin c.gates.length =>
      gateClauses i c.gates[i.val] (c.bounded i)).flatten ++ [out]) →
        clause.eval a = true) ↔ _
  simp only [List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun i clause hi => h clause (Or.inl ⟨_, ⟨i, rfl⟩, hi⟩), ?_⟩
    have ho := h _ (Or.inr rfl)
    simpa [out, Clause.unit, Clause.eval, Literal.eval] using ho
  · rintro ⟨hg, ho⟩ clause (⟨_, ⟨i, rfl⟩, hi⟩ | rfl)
    · exact hg i clause hi
    · simpa [out, Clause.unit, Clause.eval, Literal.eval] using ho

theorem circuit_extension : CircuitExtension := by
  intro c inputs
  constructor
  · intro h
    have hi : ∀ (i : Fin c.gates.length), c.gates[i.val] = .input →
        values c inputs i = inputs i.val := by
      intro i hi
      rw [value_at, hi]
      rfl
    refine ⟨values c inputs, hi, (formula_iff c _).mpr ⟨?_, h⟩⟩
    intro i
    exact (gateClauses_iff _ i _ (c.bounded i) _ (hi i)).mpr (value_at c inputs i)
  · rintro ⟨a, hinputs, hs⟩
    obtain ⟨hg, ho⟩ := (formula_iff c a).mp hs
    have ha : ∀ i : Fin c.gates.length, a i = values c inputs i := by
      intro ⟨i, hi⟩
      induction i using Nat.strong_induction_on with
      | h i ih =>
        let z : Fin c.gates.length := ⟨i, hi⟩
        have hza := (gateClauses_iff a z _ (c.bounded z) _ (hinputs z)).mp (hg z)
        change a z = values c inputs z
        rw [hza, value_at]
        have hw : ∀ j < i, wire a j = wire (values c inputs) j := by
          intro j hj
          have hb : j < c.gates.length := hj.trans hi
          change wire (n := c.gates.length) a j = wire (values c inputs) j
          simpa only [wire, dite_eq_left hb] using ih j hj hb
        have hb := c.bounded z
        generalize hh : c.gates[z.val] = g at hb ⊢
        cases g with
        | input => rfl
        | constant _ => rfl
        | not j => simp only [Gate.eval, hw j hb]
        | and j k => simp only [Gate.eval, hw j hb.1, hw k hb.2]
    exact (ha ⟨c.output, c.output_lt⟩).symm.trans ho

theorem ofCircuit_satisfiable (c : Circuit) : Circuits.Satisfiable c ↔ Satisfiable (ofCircuit c) := by
  constructor
  · rintro ⟨inputs, hi⟩
    obtain ⟨a, _, ha⟩ := (circuit_extension c inputs).mp hi
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨wire a, (circuit_extension c (wire a)).mpr
      ⟨a, fun i _ => by
        change a i = wire (n := c.gates.length) a i.val
        simp [wire, i.isLt], ha⟩⟩

private theorem gateClauses_length_le {n : Nat} (z : Fin n) (g : Gate)
    (h : g.bounded z.val) : (gateClauses z g h).length ≤ 3 := by
  cases g <;> simp [gateClauses]

theorem circuit_clause_bound : CircuitClauseBound := by
  intro c
  let lists := List.ofFn (fun i : Fin c.gates.length =>
    gateClauses i c.gates[i.val] (c.bounded i))
  have h := flatMap_length_le lists id 3 (by
    intro cs hcs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs
    exact gateClauses_length_le i _ _)
  change (lists.flatten ++ [_]).length ≤ _
  simp [List.length_append, Nat.mul_comm, ← List.flatMap_id, lists] at h ⊢
  exact h

theorem circuitToCNF_size : CircuitToCNFSize := by
  intro w
  dsimp
  cases hc : Circuits.decodeCircuit w with
  | none => simp [circuitToCNF, hc]
  | some c =>
    have hn := (Circuits.encodeCircuit_size c).1
    rw [(Circuits.decodeCircuit_exact _ _).mp hc] at hn
    rw [circuitToCNF, hc]
    refine (encodeFormula_size (ofCircuit c)).2.trans ?_
    have hm := circuit_clause_bound c
    change c.gates.length + 3 + (ofCircuit c).clauses.length * (3 * c.gates.length + 4) ≤ _
    gcongr
    omega

theorem circuitToCNF_correct : CircuitToCNFCorrect := by
  intro w
  cases hc : Circuits.decodeCircuit w with
  | none =>
    simp [Circuits.circuitLanguage, hc, circuitToCNF, show ¬ language [] from empty_rejected]
  | some c =>
    have he := (language_encode (ofCircuit c))
    change language (encodeFormula (ofCircuit c)) ↔ _ at he
    simpa [Circuits.circuitLanguage, hc, circuitToCNF, he] using ofCircuit_satisfiable c


/-! The emitter receives a canonical circuit code or the empty word.
It scans unary gate indices into work registers and writes clauses to a
reversed output buffer. One final reversal produces the CNF word. -/
namespace Translation

open EmitterSpec CircuitEmitterMachine
open EmitterSpec.Register (user first second third)

open private clone_false reverse_run add_clears_temporaries
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CircuitEmitterMachine

private inductive Counter where
  | remaining | seen | left | right
  deriving DecidableEq

private instance : Fintype Counter :=
  ⟨{.remaining, .seen, .left, .right}, by intro k; cases k <;> simp⟩

private inductive RegisterName where
  | input | output | count (c : Counter)
  deriving DecidableEq, Fintype

private inductive ReadField where
  | count | negation | firstAnd | secondAnd | output
  deriving DecidableEq

private instance : Fintype ReadField :=
  ⟨{.count, .negation, .firstAnd, .secondAnd, .output}, by intro f; cases f <;> simp⟩

private def ReadField.counter : ReadField → Counter
  | .count => .remaining
  | .negation | .firstAnd | .output => .left
  | .secondAnd => .right

private inductive Block where
  | header | fresh | constant (b : Bool) | negation | conjunction | output | reverse
  deriving Fintype

private inductive Phase where
  | header | loop | tag | low | high | constant
  | start (f : ReadField) | read (f : ReadField) | mark (f : ReadField)
  | block (b : Block) (i : Fin 80)
  | done
  deriving Fintype

private inductive Field where
  | bit (b : Bool) | index (r : Counter)

private def literal (sign : Bool) (r : Counter) : List Field :=
  [.bit sign, .index r]

private def clause (a b c : List Field) : List Field := [.bit true] ++ a ++ b ++ c
private def unit (a : List Field) : List Field := clause a a a
private def two (a b : List Field) : List Field := clause a b b

private def fields : Block → List Field
  | .header => [.bit true, .index .remaining]
  | .fresh => []
  | .constant b => unit (literal b .seen)
  | .negation =>
    two (literal false .seen) (literal false .left) ++
      two (literal true .seen) (literal true .left)
  | .conjunction =>
    two (literal false .seen) (literal true .left) ++
      two (literal false .seen) (literal true .right) ++
      clause (literal true .seen) (literal false .left) (literal false .right)
  | .output => unit (literal true .left) ++ [.bit false]
  | .reverse => []

private abbrev Reg := EmitterSpec.Register RegisterName
private abbrev Code := List (Action Reg)
private abbrev Bank := RegisterName → Word

private def fieldCode : Field → Code
  | .bit b => [.push (user .output) b]
  | .index r => Routine.emitUnary (.count r) .output

private def extraCode : Block → Code
  | .fresh | .constant _ | .negation | .conjunction => [.push (user (.count .seen)) true]
  | .reverse => Routine.reverse .output
  | _ => []

private def blockCode (b : Block) : Code := (fields b).flatMap fieldCode ++ extraCode b

private def afterBlock : Block → Phase
  | .output => .block .reverse 0
  | .reverse => .done
  | _ => .loop

private def afterRead : ReadField → Phase
  | .count => .block .header 0
  | .negation => .block .negation 0
  | .firstAnd => .start .secondAnd
  | .secondAnd => .block .conjunction 0
  | .output => .block .output 0

private def programCode : Phase → Instruction Reg Phase
  | .header => .inspect (user .input) true .done .done (.start .count)
  | .loop => .inspect (user (.count .remaining)) true (.start .output) .tag .tag
  | .tag => .inspect (user .input) true .done .low .high
  | .low => .inspect (user .input) true .done (.block .fresh 0) .constant
  | .high => .inspect (user .input) true .done (.start .negation) (.start .firstAnd)
  | .constant => .inspect (user .input) true .done (.block (.constant false) 0)
      (.block (.constant true) 0)
  | .start f => .act (Routine.clear (user (.count f.counter))) (.read f)
  | .read f => .inspect (user .input) true .done (afterRead f) (.mark f)
  | .mark f => .act (.push (user (.count f.counter)) true) (.read f)
  | .block b i =>
    match (blockCode b)[i.val]? with
    | some a =>
      if h : i.val + 1 < 80 then .act a (.block b ⟨i.val + 1, h⟩) else .halt
    | none => .jump (afterBlock b)
  | .done => .halt

private def program : Program Reg Phase :=
  ⟨.header, user .input, user .output, programCode⟩

private def bank (s : Bank) : Registers Reg
  | .user r => s r
  | _ => []

@[simp] private theorem bank_user (s : Bank) (r : RegisterName) : bank s (user r) = s r := rfl

@[simp] private theorem bank_update (s : Bank) (r : RegisterName) (w : Word) :
    Function.update (bank s) (user r) w = bank (Function.update s r w) := by
  funext k
  cases k with
  | user k =>
    by_cases h : k = r
    · subst k; simp
    · simp [h, Function.update_of_ne]
  | first | second | third => rfl

private abbrev cfg (l : Phase) (s : Bank) : Configuration Reg Phase := ⟨l, bank s⟩

private def Segment (l : Phase) (s : Bank) (l' : Phase) (s' : Bank) (bound : Nat) : Prop :=
  ∃ t ≤ bound, Path program (cfg l s) (cfg l' s') t

private theorem Segment.trans {l l' l'' : Phase} {s s' s'' : Bank} {a b : Nat}
    (h : Segment l s l' s' a) (h' : Segment l' s' l'' s'' b) :
    Segment l s l'' s'' (a + b) := by
  obtain ⟨t, ht, hp⟩ := h
  obtain ⟨t', ht', hp'⟩ := h'
  exact ⟨t+t', by omega, path_trans hp hp'⟩

private theorem Segment.weaken {l l' : Phase} {s s' : Bank} {a b : Nat}
    (h : Segment l s l' s' a) (hle : a ≤ b) : Segment l s l' s' b := by
  obtain ⟨t, ht, hp⟩ := h
  exact ⟨t, ht.trans hle, hp⟩

private theorem one {l l' : Phase} {s s' : Bank} {k : Nat}
    (h : transition program (cfg l s) = some (cfg l' s', k)) : Segment l s l' s' k :=
  ⟨k, le_rfl, by simpa using Path.step h (.refl _)⟩

private theorem inspect_run {l : Phase} {r : RegisterName} {e z o : Phase}
    (h : programCode l = .inspect (user r) true e z o) (s : Bank) :
    Segment l s (select e z o (s r).head?) (Function.update s r (s r).tail) 1 := by
  apply one
  simp [transition, program, h]

private theorem push_run {l l' : Phase} {r : RegisterName} {b : Bool}
    (h : programCode l = .act (.push (user r) b) l') (s : Bank) :
    Segment l s l' (Function.update s r (b :: s r)) 1 := by
  apply one
  simp [transition, program, h, Action.apply, Action.cost]

private theorem clear_run {l l' : Phase} {r : RegisterName}
    (h : programCode l = .act (Routine.clear (user r)) l') (s : Bank) :
    Segment l s l' (Function.update s r []) ((s r).length + 1) := by
  apply one
  simp only [transition, program, h, clear_apply, bank_update, Option.some.injEq,
    Prod.mk.injEq, true_and]
  simp [Action.cost, Routine.clear, disjoint, Sink.target]

private abbrev marks (n : Nat) : Word := List.replicate n true

private def setRead (s : Bank) (f : ReadField) (rest : Word) (k : Nat) : Bank :=
  Function.update (Function.update s .input rest) (.count f.counter) (marks k)

private theorem read_path (f : ReadField) (s : Bank) (n : Nat) (rest : Word)
    (hr : s .input = unary n ++ rest) (cur : Nat)
    (hc : s (.count f.counter) = marks cur) :
    Segment (.read f) s (afterRead f) (setRead s f rest (cur+n)) (2*n + 1) := by
  induction n generalizing s cur with
  | zero =>
    have h := inspect_run (l := .read f) (r := .input) rfl s
    have hs : setRead s f rest cur = Function.update s .input rest := by
      unfold setRead
      have hp : (Function.update s RegisterName.input rest) (.count f.counter) = marks cur := by
        simpa using hc
      rw [← hp, Function.update_eq_self]
    simpa [unary, select, hr, hs] using h
  | succ n ih =>
    have hu : s .input = true :: (unary n ++ rest) := by
      simpa [unary, List.replicate_succ] using hr
    let t := Function.update s .input (unary n ++ rest)
    let u := Function.update t (.count f.counter) (marks (cur+1))
    have h₁ : Segment (.read f) s (.mark f) t 1 := by
      simpa [select, hu, t] using inspect_run (l := .read f) (r := .input) rfl s
    have h₂ : Segment (.mark f) t (.read f) u 1 := by
      simpa [t, u, hc, List.replicate_succ] using
        push_run (l := .mark f) (r := .count f.counter) (b := true) rfl t
    have h₃ := ih u (by simp [u, t]) (cur+1) (by simp [u])
    have he : setRead u f rest (cur+1+n) = setRead s f rest (cur+(n+1)) := by
      have hk : cur+1+n = cur+(n+1) := by omega
      rw [hk]
      funext r
      by_cases hr₁ : r = .input
      · simp [hr₁, setRead]
      by_cases hr₂ : r = .count f.counter
      · simp [hr₂, setRead]
      · simp [hr₁, hr₂, setRead, t, u]
    rw [he] at h₃
    exact ((h₁.trans h₂).trans h₃).weaken (by omega)

private theorem start_path (f : ReadField) (s : Bank) (n : Nat) (rest : Word)
    (hr : s .input = unary n ++ rest) :
    Segment (.start f) s (afterRead f) (setRead s f rest n)
      ((s (.count f.counter)).length + 2*n+2) := by
  have h₁ := clear_run (l := .start f) (r := .count f.counter) rfl s
  let t := Function.update s (.count f.counter) []
  have h₂ := read_path f t n rest (by simpa [t] using hr) 0 (by simp [t])
  have he : setRead t f rest (0+n) = setRead s f rest n := by
    funext r
    by_cases hr₁ : r = .input
    · simp [hr₁, setRead]
    by_cases hr₂ : r = .count f.counter
    · simp [hr₂, setRead]
    · simp [hr₁, hr₂, setRead, t]
  rw [he] at h₂
  exact (h₁.trans h₂).weaken (by omega)

private theorem blockCode_short (b : Block) : (blockCode b).length < 80 := by
  cases b <;> decide +revert

private theorem block_path_aux (b : Block) (i : Nat) (hi : i < 80)
    (s : Registers Reg) :
    Path program ⟨.block b ⟨i,hi⟩, s⟩
      ⟨afterBlock b, runActions s ((blockCode b).drop i)⟩
      (actionsCost s ((blockCode b).drop i) + 1) := by
  generalize hd : (blockCode b).drop i = tail
  induction tail generalizing i s with
  | nil =>
    have hget : (blockCode b)[i]? = none := by
      rw [← List.head?_drop, hd]
      rfl
    simpa [actionsCost] using
      (Path.step (p := program) (c := ⟨.block b ⟨i,hi⟩, s⟩)
        (c' := ⟨afterBlock b, s⟩) (k := 1)
        (by simp [transition, program, programCode, hget]) (.refl _))
  | cons a tail ih =>
    have hget : (blockCode b)[i]? = some a := by
      rw [← List.head?_drop, hd]
      rfl
    have hlt : i < (blockCode b).length := List.getElem?_eq_some_iff.mp hget |>.choose
    have hi' : i+1 < 80 := by have := blockCode_short b; omega
    have htail : (blockCode b).drop (i+1) = tail := by
      rw [List.drop_add_one_eq_tail_drop, hd]
      rfl
    simpa [actionsCost, Nat.add_assoc] using
      (Path.step (p := program) (c := ⟨.block b ⟨i,hi⟩, s⟩)
        (c' := ⟨.block b ⟨i+1,hi'⟩, a.apply s⟩) (k := a.cost s)
        (by simp [transition, program, programCode, hget, hi'])
        (ih (i+1) hi' (a.apply s) htail))

private theorem block_path (b : Block) (s : Registers Reg) :
    Path program ⟨.block b 0,s⟩
      ⟨afterBlock b, runActions s (blockCode b)⟩ (actionsCost s (blockCode b)+1) := by
  simpa using block_path_aux b 0 (by decide) s

private def fieldWord (counts : Counter → Nat) : Field → Word
  | .bit b => [b]
  | .index r => unary (counts r)

private def countLength (s : Bank) (r : Counter) : Nat := (s (.count r)).length

private def emit (s : Bank) (fs : List Field) : Bank :=
  Function.update s .output ((fs.flatMap (fieldWord (countLength s))).reverse ++ s .output)

private theorem run_field (s : Bank) (f : Field) :
    runActions (bank s) (fieldCode f) = bank (emit s [f]) := by
  cases f with
  | bit b => simp [fieldCode, emit, fieldWord, Action.apply]
  | index r =>
    have hw := (writes_correct (bank s) (.count r) RegisterName.output []).2.2
    obtain ⟨hout, hp, _, _⟩ := hw
    funext k
    cases k with
    | user k =>
      by_cases hk : k = .output
      · subst k
        simpa [fieldCode, emit, fieldWord, countLength] using hout
      · simpa [fieldCode, emit, hk] using hp k hk
    | first | second =>
      simp [fieldCode, Routine.emitUnary, runActions_append, Action.apply,
        (add_clears_temporaries (bank s) (.count r) RegisterName.output).1,
        (add_clears_temporaries (bank s) (.count r) RegisterName.output).2, bank]
    | third =>
      simp [fieldCode, Routine.emitUnary, Routine.add, Routine.restore, Routine.move,
        runActions_append, clone_false, Action.apply, disjoint, Sink.target, Sink.write, bank]

private theorem emit_cons (s : Bank) (f : Field) (fs : List Field) :
    emit (emit s [f]) fs = emit s (f :: fs) := by
  funext r
  by_cases hr : r = .output
  · subst r
    simp [emit, show countLength
       (Function.update s RegisterName.output ((fieldWord (countLength s) f).reverse ++
          s RegisterName.output)) = countLength s by funext q; simp [countLength],
      List.reverse_append, List.append_assoc]
  · simp [emit, hr]

private theorem run_fields (s : Bank) (fs : List Field) :
    runActions (bank s) (fs.flatMap fieldCode) = bank (emit s fs) := by
  induction fs generalizing s with
  | nil => simp [emit, Function.update_eq_self]
  | cons f fs ih =>
    rw [List.flatMap_cons, runActions_append, run_field, ih, emit_cons]

private theorem cost_append (s : Registers Reg) (p q : Code) :
    actionsCost s (p ++ q) = actionsCost s p + actionsCost (runActions s p) q := by
  induction p generalizing s with
  | nil => simp [actionsCost]
  | cons a p ih => simp [actionsCost, ih, Nat.add_assoc]

private theorem cost_fields (s : Bank) (fs : List Field) (N : Nat)
    (hs : ∀ r, countLength s r ≤ N) :
    actionsCost (bank s) (fs.flatMap fieldCode) ≤ fs.length * (4*N+7) := by
  induction fs generalizing s with
  | nil => simp [actionsCost]
  | cons f fs ih =>
    have hc : actionsCost (bank s) (fieldCode f) ≤ 4*N+7 := by
      cases f with
      | bit b => simp [fieldCode, actionsCost, Action.cost]
      | index r =>
        have h := hs r
        have ha := add_cost (bank s) (.count r) RegisterName.output
        simp only [bank, List.length_nil] at ha
        simp only [fieldCode, Routine.emitUnary, cost_append, actionsCost, Action.cost,
          ha, countLength] at h ⊢
        omega
    have ht := ih (emit s [f]) (by simpa [countLength, emit] using hs)
    rw [List.flatMap_cons, cost_append, run_field]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def isGate : Block → Bool
  | .fresh | .constant _ | .negation | .conjunction => true
  | _ => false

private def finishBlock (s : Bank) (b : Block) : Bank :=
  let t := emit s (fields b)
  if isGate b then Function.update t (.count .seen) (true :: t (.count .seen)) else t

private theorem run_extra (b : Block) (s : Bank) (h : b ≠ .reverse) :
    runActions (bank (emit s (fields b))) (extraCode b) = bank (finishBlock s b) := by
  cases b with
  | header | output => rfl
  | reverse => exact (h rfl).elim
  | fresh | constant _ | negation | conjunction =>
    simp only [extraCode, finishBlock, isGate, ite_true, runActions_cons,
      runActions_nil, Action.apply, bank_user, bank_update]

private theorem block_emit (b : Block) (h : b ≠ .reverse) (s : Bank) (N : Nat)
    (hs : ∀ r, countLength s r ≤ N) :
    Segment (.block b 0) s (afterBlock b) (finishBlock s b) (150*(N+1)) := by
  have hr := block_path b (bank s)
  rw [blockCode, runActions_append, run_fields] at hr
  have hc := cost_fields s (fields b) N hs
  have hlen : (fields b).length ≤ 21 := by
    cases b <;> simp [fields, unit, two, clause, literal]
  have hmul := Nat.mul_le_mul_right (4*N+7) hlen
  refine ⟨actionsCost (bank s) (blockCode b) + 1, ?_, ?_⟩
  · rw [blockCode, cost_append, run_fields]
    have he : actionsCost (bank (emit s (fields b))) (extraCode b) ≤ 1 := by
      cases b <;> simp_all [extraCode, actionsCost, Action.cost]
    omega
  · rw [blockCode]
    rw [run_extra b s h] at hr
    exact hr

private theorem block_reverse (s : Bank) :
    Segment (.block .reverse 0) s .done
      (Function.update s .output (s .output).reverse) (3*(s .output).length+6) := by
  have hrun : runActions (bank s) (blockCode .reverse) =
      bank (Function.update s .output (s .output).reverse) := by
    change runActions (bank s) (Routine.reverse _) = _
    funext k
    cases k with
    | user k =>
      by_cases hk : k = .output
      · subst k
        simpa using reverse_run (bank s) RegisterName.output RegisterName.output
      · simpa [hk] using reverse_run (bank s) RegisterName.output k
    | first | second | third =>
      simp [Routine.reverse, Routine.clear, Routine.move, Action.apply, disjoint,
        Sink.target, Sink.write, BitMap.apply, bank]
  have hcost : actionsCost (bank s) (blockCode .reverse) + 1 = 3*(s .output).length+6 := by
    change actionsCost (bank s) (Routine.reverse _) + 1 = _
    simp [Routine.reverse, Routine.clear, Routine.move, actionsCost, Action.apply, Action.cost,
      disjoint, Sink.target, Sink.write, BitMap.apply, bank]
    omega
  exact ⟨_, le_rfl, by simpa [hrun, hcost, afterBlock] using block_path .reverse (bank s)⟩

private def state (w : Word) (n i a b : Nat) (out : Word) : Bank
  | .input => w
  | .output => out
  | .count .remaining => marks n
  | .count .seen => marks i
  | .count .left => marks a
  | .count .right => marks b

@[simp] private theorem state_input (w n i a b out) :
    state w n i a b out .input = w := rfl
@[simp] private theorem state_output (w n i a b out) :
    state w n i a b out .output = out := rfl
@[simp] private theorem state_remaining (w n i a b out) :
    state w n i a b out (.count .remaining) = marks n := rfl
@[simp] private theorem state_seen (w n i a b out) :
    state w n i a b out (.count .seen) = marks i := rfl
@[simp] private theorem state_left (w n i a b out) :
    state w n i a b out (.count .left) = marks a := rfl
@[simp] private theorem state_right (w n i a b out) :
    state w n i a b out (.count .right) = marks b := rfl

@[simp] private theorem state_set_input (w n i a b out v) :
    Function.update (state w n i a b out) .input v = state v n i a b out := by
  funext k; cases k with
  | count c => cases c <;> rfl
  | _ => rfl
@[simp] private theorem state_set_output (w n i a b out v) :
    Function.update (state w n i a b out) .output v = state w n i a b v := by
  funext k; cases k with
  | count c => cases c <;> rfl
  | _ => rfl
@[simp] private theorem state_set_remaining (w n i a b out v) :
    Function.update (state w n i a b out) (.count .remaining) (marks v) =
      state w v i a b out := by
  funext k; cases k with
  | count c => cases c <;> rfl
  | _ => rfl
@[simp] private theorem state_set_seen (w n i a b out v) :
    Function.update (state w n i a b out) (.count .seen) (marks v) =
      state w n v a b out := by
  funext k; cases k with
  | count c => cases c <;> rfl
  | _ => rfl
@[simp] private theorem state_set_left (w n i a b out v) :
    Function.update (state w n i a b out) (.count .left) (marks v) =
      state w n i v b out := by
  funext k; cases k with
  | count c => cases c <;> rfl
  | _ => rfl
@[simp] private theorem state_set_right (w n i a b out v) :
    Function.update (state w n i a b out) (.count .right) (marks v) =
      state w n i a v out := by
  funext k; cases k with
  | count c => cases c <;> rfl
  | _ => rfl

private theorem state_bound {w : Word} {n i a b N : Nat} {out : Word}
    (hn : n ≤ N) (hi : i ≤ N) (ha : a ≤ N) (hb : b ≤ N) :
    ∀ r, countLength (state w n i a b out) r ≤ N := by
  intro r
  cases r <;> simp_all [countLength]

private def gateBlock : Gate → Block
  | .input => .fresh
  | .constant b => .constant b
  | .not _ => .negation
  | .and .. => .conjunction

private def leftAfter (a : Nat) : Gate → Nat
  | .not i | .and i _ => i
  | _ => a

private def rightAfter (b : Nat) : Gate → Nat
  | .and _ j => j
  | _ => b

private def gateWord (i : Nat) (g : Gate) : Word :=
  (fields (gateBlock g)).flatMap
    (fieldWord (countLength (state [] 0 i (leftAfter 0 g) (rightAfter 0 g) [])))

private theorem gateWord_encode {n : Nat} (z : Fin n) (g : Gate) (h : g.bounded z.val) :
    gateWord z.val g = (gateClauses z g h).flatMap encodeClause := by
  cases g <;>
    simp [gateWord, gateBlock, fields, unit, two, clause, literal, fieldWord, countLength,
      leftAfter, rightAfter, gateClauses, Clause.unit, Clause.two, encodeClause, encodeLiteral,
      List.append_assoc]

private theorem gate_emit (w out : Word) (n i a b N : Nat) (g : Gate)
    (hn : n ≤ N) (hi : i ≤ N) (ha : leftAfter a g ≤ N) (hb : rightAfter b g ≤ N) :
    Segment (.block (gateBlock g) 0)
      (state w n i (leftAfter a g) (rightAfter b g) out) .loop
      (state w n (i+1) (leftAfter a g) (rightAfter b g) ((gateWord i g).reverse ++ out))
      (150*(N+1)) := by
  have hr := block_emit (gateBlock g) (by cases g <;> simp [gateBlock])
    (state w n i (leftAfter a g) (rightAfter b g) out) N (state_bound hn hi ha hb)
  cases g <;>
    simpa [afterBlock, finishBlock, emit, isGate, gateBlock, gateWord, fields, leftAfter,
      rightAfter, fieldWord, countLength, literal, unit, two, clause, ← List.replicate_succ] using hr

private theorem pop_input {l l' : Phase} {e z o : Phase} {bit : Bool}
    (h : programCode l = .inspect (user .input) true e z o)
    (hl : select e z o (some bit) = l') (w out : Word) (n i a b : Nat) :
    Segment l (state (bit::w) n i a b out) l' (state w n i a b out) 1 := by
  simpa [hl] using inspect_run h (state (bit::w) n i a b out)

private theorem gate_tags (p q : Bool) (w out : Word) (n i a b : Nat) :
    Segment .loop (state (p::q::w) (n+1) i a b out)
      (if p then (if q then .start .firstAnd else .start .negation)
       else (if q then .constant else .block .fresh 0))
      (state w n i a b out) 3 := by
  have h₁ : Segment .loop (state (p::q::w) (n+1) i a b out) .tag
      (state (p::q::w) n i a b out) 1 := by
    simpa [List.replicate_succ, select] using
      inspect_run (l := .loop) (r := .count .remaining) rfl (state (p::q::w) (n+1) i a b out)
  cases p <;> cases q
  · exact (h₁.trans (pop_input (l := .tag) rfl rfl _ _ _ _ _ _)).trans
      (pop_input (l := .low) rfl rfl _ _ _ _ _ _)
  · exact (h₁.trans (pop_input (l := .tag) rfl rfl _ _ _ _ _ _)).trans
      (pop_input (l := .low) rfl rfl _ _ _ _ _ _)
  · exact (h₁.trans (pop_input (l := .tag) rfl rfl _ _ _ _ _ _)).trans
      (pop_input (l := .high) rfl rfl _ _ _ _ _ _)
  · exact (h₁.trans (pop_input (l := .tag) rfl rfl _ _ _ _ _ _)).trans
      (pop_input (l := .high) rfl rfl _ _ _ _ _ _)

private theorem gate_path (g : Gate) (w out : Word) (n i a b N : Nat)
    (hn : n ≤ N) (hi : i ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hg : g.bounded i) :
    Segment .loop (state (Circuits.encodeGate g ++ w) (n+1) i a b out) .loop
      (state w n (i+1) (leftAfter a g) (rightAfter b g) ((gateWord i g).reverse ++ out))
      (160*(N+1)) := by
  have hleft : leftAfter a g ≤ N := by
    cases g with
    | input | constant _ => exact ha
    | not j => exact (Nat.le_of_lt hg).trans hi
    | and j k => exact (Nat.le_of_lt hg.1).trans hi
  have hright : rightAfter b g ≤ N := by
    cases g with
    | input | constant _ | not _ => exact hb
    | and j k => exact (Nat.le_of_lt hg.2).trans hi
  have hf := gate_emit w out n i a b N g hn hi hleft hright
  cases g with
  | input =>
    exact ((gate_tags false false w out n i a b).trans hf).weaken (by omega)
  | constant value =>
    have ht := gate_tags false true (value::w) out n i a b
    have hv : Segment .constant (state (value::w) n i a b out)
        (.block (.constant value) 0) (state w n i a b out) 1 := by
      cases value <;> exact pop_input (l := .constant) rfl rfl _ _ _ _ _ _
    exact ((ht.trans hv).trans hf).weaken (by omega)
  | not j =>
    have ht := gate_tags true false (unary j ++ w) out n i a b
    have hj := start_path .negation (state (unary j ++ w) n i a b out) j w rfl
    simp [afterRead, setRead, ReadField.counter] at hj
    change j ≤ N at hleft
    exact ((ht.trans hj).trans hf).weaken (by omega)
  | and j k =>
    have ht := gate_tags true true (unary j ++ (unary k ++ w)) out n i a b
    have hj := start_path .firstAnd
      (state (unary j ++ (unary k ++ w)) n i a b out) j (unary k ++ w) rfl
    have hk := start_path .secondAnd (state (unary k ++ w) n i j b out) k w rfl
    simp [afterRead, setRead, ReadField.counter] at hj hk
    change j ≤ N at hleft
    change k ≤ N at hright
    simpa [Circuits.encodeGate, List.append_assoc] using
      (((ht.trans hj).trans hk).trans hf).weaken (show _ ≤ 160*(N+1) by omega)

private def gateWords (i : Nat) : List Gate → Word
  | [] => []
  | g :: gs => gateWord i g ++ gateWords (i+1) gs

open private boundedFrom boundedFrom_cons from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.VerifierCircuits

private theorem gates_path (gs : List Gate) (w out : Word) (i a b N : Nat)
    (hi : i + gs.length ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hg : boundedFrom i gs) :
    ∃ x ≤ N, ∃ y ≤ N,
      Segment .loop (state (gs.flatMap Circuits.encodeGate ++ w) gs.length i a b out)
        .loop (state w 0 (i+gs.length) x y ((gateWords i gs).reverse ++ out))
        (gs.length * (160*(N+1))) := by
  induction gs generalizing i a b out with
  | nil =>
    refine ⟨a, ha, b, hb, 0, Nat.zero_le _, ?_⟩
    simpa [gateWords] using Path.refl (p := program) (cfg .loop (state w 0 i a b out))
  | cons g gs ih =>
    obtain ⟨hg, hs⟩ := (boundedFrom_cons i g gs).mp hg
    have hleft : leftAfter a g ≤ N := by
      cases g with
      | input | constant _ => exact ha
      | not j => have : j < i := hg; exact Nat.le_trans (Nat.le_of_lt this) (by omega)
      | and j k => have : j < i := hg.1; exact Nat.le_trans (Nat.le_of_lt this) (by omega)
    have hright : rightAfter b g ≤ N := by
      cases g with
      | input | constant _ | not _ => exact hb
      | and j k => have : k < i := hg.2; exact Nat.le_trans (Nat.le_of_lt this) (by omega)
    have h := gate_path g (gs.flatMap Circuits.encodeGate ++ w) out gs.length i a b N
      (by simp at hi; omega) (by omega) ha hb hg
    obtain ⟨x, hx, y, hy, ht⟩ := ih ((gateWord i g).reverse ++ out)
      (i+1) (leftAfter a g) (rightAfter b g) (by simp at hi; omega) hleft hright hs
    refine ⟨x, hx, y, hy, ?_⟩
    simpa [gateWords, List.append_assoc, List.reverse_append, Nat.add_mul,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h.trans ht

private theorem gateWords_encode {n : Nat} (gs : List Gate) (i : Nat)
    (hn : i + gs.length ≤ n) (hb : boundedFrom i gs) :
    gateWords i gs = ((List.ofFn fun j : Fin gs.length =>
      gateClauses (⟨i+j.val, by omega⟩ : Fin n) gs[j.val] (hb j)).flatten).flatMap encodeClause := by
  induction gs generalizing i with
  | nil => simp [gateWords]
  | cons g gs ih =>
    have hn' : i+1+gs.length ≤ n := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
    obtain ⟨hg, hs⟩ := (boundedFrom_cons i g gs).mp hb
    rw [gateWords, List.ofFn_succ, List.flatten_cons, List.flatMap_append, ih (i+1) hn' hs]
    simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, ← gateWord_encode]
    congr 1
    apply congrArg (fun l : List (List (Clause n)) => l.flatten.flatMap encodeClause)
    congr 1
    funext j
    simp only [Fin.val_succ, List.getElem_cons_succ]
    have hh : i+1+j.val = i+(j.val+1) := by omega
    congr 1
    exact Fin.ext hh

private def headerWord (n : Nat) : Word := true :: unary n
private def outputWord (j : Nat) : Word :=
  true :: ((true :: unary j) ++ (true :: unary j) ++ (true :: unary j) ++ [false])

private theorem code_eq (c : Circuit) :
    encodeFormula (ofCircuit c) =
      headerWord c.gates.length ++ gateWords 0 c.gates ++ outputWord c.output := by
  have hb : boundedFrom 0 c.gates := by
    intro i
    simpa using c.bounded i
  rw [gateWords_encode (n := c.gates.length) c.gates 0 (by simp) hb]
  simp [encodeFormula, ofCircuit, headerWord, outputWord, Clause.unit, encodeClause,
    encodeLiteral, List.append_assoc]

private theorem begin_path (w : Word) (n N : Nat) (hn : n ≤ N) :
    Segment .header (state (true :: (unary n ++ w)) 0 0 0 0 []) .loop
      (state w n 0 0 0 (headerWord n).reverse) (155*(N+1)) := by
  have h₁ : Segment .header (state (true :: (unary n ++ w)) 0 0 0 0 []) (.start .count)
      (state (unary n ++ w) 0 0 0 0 []) 1 := pop_input (l := .header) rfl rfl _ _ _ _ _ _
  have h₂ := start_path .count (state (unary n ++ w) 0 0 0 0 []) n w rfl
  have h₃ := block_emit .header (by simp) (state w n 0 0 0 []) N
    (state_bound hn (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  simp [afterRead, setRead, ReadField.counter] at h₂
  have h₃' : Segment (.block .header 0) (state w n 0 0 0 []) .loop
      (state w n 0 0 0 (headerWord n).reverse) (150*(N+1)) := by
    simpa [afterBlock, finishBlock, emit, isGate, fields, fieldWord, countLength, headerWord] using h₃
  exact ((h₁.trans h₂).trans h₃').weaken (by omega)

private theorem finish_path (out : Word) (i a b j N : Nat)
    (hi : i ≤ N) (ha : a ≤ N) (hb : b ≤ N) (hj : j ≤ N) :
    Segment .loop (state (unary j) 0 i a b out) .done
      (state [] 0 i j b (out.reverse ++ outputWord j))
      (155*(N+1) + (3*(out.reverse ++ outputWord j).length+6)) := by
  have h₁ : Segment .loop (state (unary j) 0 i a b out) (.start .output)
      (state (unary j) 0 i a b out) 1 := by
    have h := inspect_run (l := .loop) (r := .count .remaining) rfl (state (unary j) 0 i a b out)
    have he : Function.update (state (unary j) 0 i a b out) (.count .remaining) [] =
        state (unary j) 0 i a b out := by
      exact state_set_remaining _ _ _ _ _ _ 0
    simpa [select, he] using h
  have h₂ := start_path .output (state (unary j) 0 i a b out) j [] (by simp)
  simp [afterRead, setRead, ReadField.counter] at h₂
  have h₃ := block_emit .output (by simp) (state [] 0 i j b out) N
    (state_bound (Nat.zero_le _) hi hj hb)
  have h₃' : Segment (.block .output 0) (state [] 0 i j b out) (.block .reverse 0)
      (state [] 0 i j b ((outputWord j).reverse ++ out)) (150*(N+1)) := by
    simpa [afterBlock, finishBlock, emit, isGate, fields, fieldWord, countLength, outputWord,
      clause, unit, literal, List.append_assoc] using h₃
  have h₄ := block_reverse (state [] 0 i j b ((outputWord j).reverse ++ out))
  simp only [state_output, state_set_output, List.reverse_append, List.reverse_reverse] at h₄
  have hc : (((outputWord j).reverse ++ out).length) = (out.reverse ++ outputWord j).length := by
    simp [Nat.add_comm]
  rw [hc] at h₄
  exact ((((h₁.trans h₂).trans h₃').weaken (show _ ≤ 155*(N+1) by omega)).trans h₄)

private theorem state_init (w : Word) : initial program w = cfg .header (state w 0 0 0 0 []) := by
  change Configuration.mk _ _ = Configuration.mk _ _
  congr 1
  funext r
  cases r with
  | user r => cases r with
    | count c => cases c <;> rfl
    | _ => rfl
  | _ => rfl

private theorem cleanup_bound (w out : Word) (n i a b N : Nat)
    (hw : w.length ≤ N) (hn : n ≤ N) (hi : i ≤ N) (ha : a ≤ N) (hb : b ≤ N) :
    cleanupCost (user RegisterName.output) (bank (state w n i a b out)) ≤
      2 + Fintype.card Reg * (N+1) := by
  have hs : ∀ r ∈ (Finset.univ.erase (user RegisterName.output) : Finset Reg),
      (bank (state w n i a b out) r).length + 1 ≤ N + 1 := by
    intro r hr
    have hne := (Finset.mem_erase.mp hr).1
    cases r with
    | user r => cases r with
      | input => simpa using hw
      | output => exact (hne rfl).elim
      | count c => cases c <;> simpa
    | _ => simp [bank]
  unfold cleanupCost
  have hh := Finset.sum_le_sum hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hh
  exact Nat.add_le_add_left
    (hh.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))) 2

open Polynomial in
private noncomputable def translationTime : Polynomial Nat :=
  C 500 * (X+1)^2 + C (Fintype.card Reg) * (X+1) + C 100

private theorem translationTime_eval (n : Nat) :
    translationTime.eval n = 500*(n+1)^2 + Fintype.card Reg*(n+1) + 100 := by
  simp [translationTime]

/-- Account for the header, one pass over the gates, final reversal, and
cleanup within the same quadratic budget. -/
private theorem canonical_execution (c : Circuit) :
    ∀ N ≥ (Circuits.encodeCircuit c).length, ∃ t ≤ translationTime.eval N,
      Execution program (initial program (Circuits.encodeCircuit c)) (encodeFormula (ofCircuit c)) t := by
  intro N hN
  let n := c.gates.length
  have hn : n ≤ N := (Circuits.encodeCircuit_size c).1.trans hN
  have hout : c.output ≤ N := (Nat.le_of_lt c.output_lt).trans hn
  have hsize := circuitToCNF_size (Circuits.encodeCircuit c)
  have hword : (encodeFormula (ofCircuit c)).length ≤ N+3+(3*N+1)*(3*N+4) := by
    dsimp only at hsize
    rw [circuitToCNF, Circuits.decodeCircuit_encode c] at hsize
    exact hsize.trans (by gcongr)
  have h₁ := begin_path (c.gates.flatMap Circuits.encodeGate ++ unary c.output) n N hn
  have hb : boundedFrom 0 c.gates := by intro i; simpa using c.bounded i
  obtain ⟨a, ha, b, hb', h₂⟩ := gates_path c.gates (unary c.output) (headerWord n).reverse 0 0 0 N
    (by simpa [n] using hn) (Nat.zero_le _) (Nat.zero_le _) hb
  simp only [Nat.zero_add] at h₂
  have h₃ := finish_path ((gateWords 0 c.gates).reverse ++ (headerWord n).reverse)
    n a b c.output N hn ha hb' hout
  have hEq : ((gateWords 0 c.gates).reverse ++ (headerWord n).reverse).reverse ++ outputWord c.output =
      encodeFormula (ofCircuit c) := by simp [n, List.reverse_append, code_eq]
  rw [hEq] at h₃
  obtain ⟨t, ht, hr⟩ := (h₁.trans h₂).trans h₃
  have hs : cfg .header (state (true :: (unary n ++
        (c.gates.flatMap Circuits.encodeGate ++ unary c.output))) 0 0 0 0 []) =
      initial program (Circuits.encodeCircuit c) := by
    rw [state_init]
    simp [Circuits.encodeCircuit, n, List.append_assoc]
  rw [hs] at hr
  let s := state [] 0 n c.output b (encodeFormula (ofCircuit c))
  have hfinal : Execution program (cfg .done s) (encodeFormula (ofCircuit c))
      (cleanupCost (user RegisterName.output) (bank s)) := Execution.halt rfl
  refine ⟨_, ?_, path_execution hr hfinal⟩
  have hclean := cleanup_bound [] (encodeFormula (ofCircuit c)) 0 n c.output b N
    (Nat.zero_le _) (Nat.zero_le _) hn hout hb'
  have hmul := Nat.mul_le_mul_right (160*(N+1)) hn
  rw [translationTime_eval]
  dsimp [s]
  have hbudget : 155*(N+1) + N*(160*(N+1)) +
      (155*(N+1) + (3*(N+3+(3*N+1)*(3*N+4))+6)) + 2 ≤
        500*(N+1)^2 + 100 := by nlinarith [Nat.zero_le (N^2)]
  change n * (160 * (N + 1)) ≤ _ at hmul
  change t ≤ 155*(N+1) + n*(160*(N+1)) +
    (155*(N+1) + (3*(encodeFormula (ofCircuit c)).length+6)) at ht
  omega

private theorem empty_execution (N : Nat) : ∃ t ≤ translationTime.eval N,
    Execution program (initial program []) [] t := by
  let s := state [] 0 0 0 0 []
  have h₁ : Segment .header s .done s 1 := by
    simpa [s, select] using inspect_run (l := .header) (r := .input) rfl s
  obtain ⟨t, ht, hp⟩ := h₁
  have hfinal : Execution program (cfg .done s) [] (cleanupCost (user RegisterName.output) (bank s)) :=
    Execution.halt rfl
  refine ⟨t + cleanupCost (user RegisterName.output) (bank s), ?_, ?_⟩
  · have hc := cleanup_bound [] [] 0 0 0 0 N (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _)
    rw [translationTime_eval]
    dsimp [s]
    omega
  · rw [state_init]
    exact path_execution hp hfinal

end Translation

/-! The validator and the emitter have disjoint stack banks. Transfer the
validated word by two scans, leaving the validator's bank empty. -/
namespace SerialMachine

open Turing.TM2 StateTransition Function

private abbrev Stmt (K L : Type) := Turing.TM2.Stmt (fun _ : K => Bool) L (Option Bool)
private abbrev Config (K L : Type) := Turing.TM2.Cfg (fun _ : K => Bool) L (Option Bool)

private inductive Label (L M : Type) where
  | validate (l : L) | backward | forward | translate (m : M)
  deriving Fintype

private def withLabel {L M : Type} (f : L → M) (last : Option M) : Option L → Option M
  | none => last
  | some l => some (f l)

private def liftStmt {A B L M : Type} (stack : A → B) (label : L → M) (last : Option M) :
    Stmt A L → Stmt B M
  | .push k b q => .push (stack k) b (liftStmt stack label last q)
  | .peek k f q => .peek (stack k) f (liftStmt stack label last q)
  | .pop k f q => .pop (stack k) f (liftStmt stack label last q)
  | .load f q => .load f (liftStmt stack label last q)
  | .branch b q q' => .branch b (liftStmt stack label last q) (liftStmt stack label last q')
  | .goto l => .goto (label ∘ l)
  | .halt => match last with | none => .halt | some l => .goto (fun _ => l)

private def liftConfig {A B L M : Type} (pack : (A → Word) → B → Word)
    (label : L → M) (last : Option M) (c : Config A L) : Config B M :=
  ⟨withLabel label last c.l, c.var, pack c.stk⟩

private theorem stepAux_lift {A B L M : Type} [DecidableEq A] [DecidableEq B]
    (stack : A → B) (label : L → M) (last : Option M)
    (pack : (A → Word) → B → Word)
    (get : ∀ s k, pack s (stack k) = s k)
    (put : ∀ s k w, update (pack s) (stack k) w = pack (update s k w))
    (q : Stmt A L) (v : Option Bool) (s : A → Word) :
    stepAux (liftStmt stack label last q) v (pack s) =
      liftConfig pack label last (stepAux q v s) := by
  induction q generalizing v s with
  | push k b q ih => simp [liftStmt, get, put, ih]
  | peek k f q ih => simp [liftStmt, get, ih]
  | pop k f q ih => simp [liftStmt, get, put, ih]
  | load f q ih => simp [liftStmt, ih]
  | branch b q q' ih ih' => cases h : b v <;> simp [liftStmt, h, ih, ih']
  | goto l => rfl
  | halt => cases last <;> rfl

private def lift_timed {A B : Type} {f : A → Option A} {g : B → Option B} (φ : A → B)
    (step : ∀ a b, f a = some b → g (φ a) = some (φ b))
    {a b : A} {t : Nat}
    (run : EvalsToInTime f a (some b) t) :
    EvalsToInTime g (φ a) (some (φ b)) t := by
  let F (z : Option A) := z.bind f
  let G (z : Option B) := z.bind g
  have h : ∀ n (x y : A), F^[n] (some x) = some y → G^[n] (some (φ x)) = some (φ y) := by
    intro n
    induction n with
    | zero => intro x y hxy; simpa using congrArg (Option.map φ) hxy
    | succ n ih =>
      intro x y hxy
      rw [Function.iterate_succ_apply'] at hxy ⊢
      cases hn : F^[n] (some x) with
      | none => rw [hn] at hxy; contradiction
      | some z =>
        rw [ih x z hn]
        rw [hn] at hxy
        exact step z y hxy
  exact ⟨⟨run.steps, h _ a b run.evals_in_steps⟩, run.steps_le_m⟩

private def join {A B : Type} (left : A → Word) (right : B → Word) : A ⊕ B → Word :=
  Sum.elim left right

@[simp] private theorem join_left {A B : Type} (left : A → Word) (right : B → Word) (k : A) :
    join left right (.inl k) = left k := rfl

@[simp] private theorem join_right {A B : Type} (left : A → Word) (right : B → Word) (k : B) :
    join left right (.inr k) = right k := rfl

@[simp] private theorem join_put_left {A B : Type} [DecidableEq A] [DecidableEq B]
    (left : A → Word) (right : B → Word) (k : A) (w : Word) :
    update (join left right) (.inl k) w = join (update left k w) right := by
  funext r
  cases r with
  | inl r => by_cases hr : r = k <;> simp [hr, update_of_ne]
  | inr r => rfl

@[simp] private theorem join_put_right {A B : Type} [DecidableEq A] [DecidableEq B]
    (left : A → Word) (right : B → Word) (k : B) (w : Word) :
    update (join left right) (.inr k) w = join left (update right k w) := by
  funext r
  cases r with
  | inr r => by_cases hr : r = k <;> simp [hr, update_of_ne]
  | inl r => rfl

private def blanks {A : Type} : A → Word := fun _ => []

private def transfer {A L : Type} (src dst : A) (loop next : L) : Stmt A L :=
  .pop src (fun _ b => b) (.branch Option.isSome
    (.push dst (fun b => b.getD false) (.load (fun _ => none) (.goto fun _ => loop)))
    (.goto fun _ => next))

private def control {A B L M : Type}
    (validate : L → Stmt A L) (translate : M → Stmt B M)
    (cOut buffer : A) (tIn : B) (entry : M) : Label L M → Stmt (A ⊕ B) (Label L M)
  | .validate l => liftStmt Sum.inl Label.validate (some .backward) (validate l)
  | .backward => transfer (.inl cOut) (.inl buffer) .backward .forward
  | .forward => transfer (.inl buffer) (.inr tIn) .forward (.translate entry)
  | .translate m => liftStmt Sum.inr Label.translate none (translate m)

section

variable {A B L M : Type} [DecidableEq A] [DecidableEq B]
variable (validate : L → Stmt A L) (translate : M → Stmt B M)
variable (out scratch : A) (dest : B) (entry : M)

private abbrev serial := control validate translate out scratch dest entry
private abbrev Combined := Config (A ⊕ B) (Label L M)
private abbrev stepSerial := Turing.TM2.step (serial validate translate out scratch dest entry)

private def validation (c : Config A L) : Combined (A := A) (B := B) (L := L) (M := M) :=
  liftConfig (fun s => join s blanks) Label.validate (some .backward) c

private def translation (c : Config B M) : Combined (A := A) (B := B) (L := L) (M := M) :=
  liftConfig (fun s => join blanks s) Label.translate none c

private def validation_run {a b : Config A L} {t : Nat}
    (h : EvalsToInTime (Turing.TM2.step validate) a (some b) t) :
    EvalsToInTime (stepSerial validate translate out scratch dest entry)
      (validation (B := B) (M := M) a) (some (validation b)) t := by
  apply lift_timed _ ?_ h
  rintro ⟨la, v, s⟩ b hb
  cases la with
  | none => contradiction
  | some l =>
    simp only [Turing.TM2.step] at hb
    cases hb
    simp only [stepSerial, validation, liftConfig, withLabel, Turing.TM2.step, serial, control]
    have h := stepAux_lift Sum.inl (Label.validate (M := M)) (some .backward)
      (fun s => join s (blanks (A := B))) (fun _ _ => rfl) (by intros; apply join_put_left)
      (validate l) v s
    exact congrArg some h

private def translation_run {a b : Config B M} {t : Nat}
    (h : EvalsToInTime (Turing.TM2.step translate) a (some b) t) :
    EvalsToInTime (stepSerial validate translate out scratch dest entry)
      (translation (A := A) (L := L) a) (some (translation b)) t := by
  apply lift_timed _ ?_ h
  rintro ⟨la, v, s⟩ b hb
  cases la with
  | none => contradiction
  | some m =>
    simp only [Turing.TM2.step] at hb
    cases hb
    simp only [stepSerial, translation, liftConfig, withLabel, Turing.TM2.step, serial, control]
    have h := stepAux_lift Sum.inr (Label.translate (L := L)) none
      (fun s => join (blanks (A := A)) s)
      (fun _ _ => rfl) (by intros; apply join_put_right)
      (translate m) v s
    exact congrArg some h

private def transferBank (l : Label L M) (left : A → Word) (right : B → Word) :
    Combined (A := A) (B := B) (L := L) (M := M) :=
  ⟨some l, none, join left right⟩

private abbrev Timed (c c' : Combined (A := A) (B := B) (L := L) (M := M)) (t : Nat) : Prop :=
  Nonempty (EvalsToInTime (stepSerial validate translate out scratch dest entry) c (some c') t)

private theorem timed_one {c c' : Combined (A := A) (B := B) (L := L) (M := M)}
    (h : stepSerial validate translate out scratch dest entry c = some c') :
    Timed validate translate out scratch dest entry c c' 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem timed_trans {c c' c'' : Combined (A := A) (B := B) (L := L) (M := M)}
    {m n : Nat} (h : Timed validate translate out scratch dest entry c c' m)
    (h' : Timed validate translate out scratch dest entry c' c'' n) :
    Timed validate translate out scratch dest entry c c'' (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  simpa [Nat.add_comm] using
    (Nonempty.intro (EvalsToInTime.trans _ _ _ _ _ _ h h'))

private abbrev filled {T : Type} [DecidableEq T] (r : T) (w : Word) : T → Word :=
  update blanks r w

private theorem filled_empty {T : Type} [DecidableEq T] (k : T) :
    filled k [] = blanks := Function.update_eq_self _ blanks

private theorem filled_set_other {T : Type} [DecidableEq T] (i j : T) (h : i ≠ j)
    (x y z : Word) :
    update (update (filled i x) j y) i z = update (filled i z) j y := by
  funext k
  by_cases hi : k = i
  · subst k; simp [h]
  · by_cases hj : k = j
    · subst k; simp [h.symm, update_of_ne]
    · simp [hi, hj, update_of_ne]

private theorem backward_run (hne : scratch ≠ out) (w acc : Word) :
    Timed validate translate out scratch dest entry
      (transferBank .backward (update (filled out w) scratch acc) blanks)
      (transferBank .forward (filled scratch (w.reverse ++ acc)) blanks) (w.length+1) := by
  induction w generalizing acc with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, filled_empty, List.length_nil, Nat.zero_add]
    apply timed_one
    have hu : update (filled scratch acc) out [] = filled scratch acc := by
      have hzero : filled scratch acc out = [] := by simp [hne.symm, blanks]
      exact hzero ▸ update_eq_self out (filled scratch acc)
    simp [stepSerial, serial, transferBank, Turing.TM2.step, control, transfer, hne.symm,
      blanks, hu]
  | cons b w ih =>
    have h : Timed validate translate out scratch dest entry
        (transferBank .backward (update (filled out (b::w)) scratch acc) blanks)
        (transferBank .backward (update (filled out w) scratch (b::acc)) blanks) 1 := by
      apply timed_one
      simp [stepSerial, serial, transferBank, Turing.TM2.step, control, transfer, hne.symm,
        filled_set_other out scratch hne.symm, Function.update_idem]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using timed_trans _ _ _ _ _ _ h (ih (b::acc))

private theorem forward_run (w acc : Word) :
    Timed validate translate out scratch dest entry
      (transferBank .forward (filled scratch w) (filled dest acc))
      (transferBank (.translate entry) blanks (filled dest (w.reverse ++ acc))) (w.length+1) := by
  induction w generalizing acc with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, filled_empty, List.length_nil, Nat.zero_add]
    apply timed_one
    simp [stepSerial, serial, transferBank, Turing.TM2.step, control, transfer, blanks, filled_empty]
  | cons b w ih =>
    have h : Timed validate translate out scratch dest entry
        (transferBank .forward (filled scratch (b::w)) (filled dest acc))
        (transferBank .forward (filled scratch w) (filled dest (b::acc))) 1 := by
      apply timed_one
      simp [stepSerial, serial, transferBank, Turing.TM2.step, control, transfer]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using timed_trans _ _ _ _ _ _ h (ih (b::acc))

private theorem transfer_run (hne : scratch ≠ out) (w : Word) :
    Timed validate translate out scratch dest entry
      (validation (B := B) (M := M) ⟨none, none, filled out w⟩)
      (translation (A := A) (L := L) ⟨some entry, none, filled dest w⟩) (2*w.length+2) := by
  have h := backward_run validate translate out scratch dest entry hne w []
  have h' := forward_run validate translate out scratch dest entry w.reverse []
  have he : (w.length+1) + (w.length+1) = 2*w.length+2 := by omega
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, filled_empty] at h h'
  have hu : update (filled out w) scratch [] = filled out w := by
    have hzero : filled out w scratch = [] := by simp [hne, blanks]
    exact hzero ▸ update_eq_self scratch (filled out w)
  rw [hu] at h
  simpa [validation, translation, liftConfig, withLabel, transferBank, he] using
    timed_trans _ _ _ _ _ _ h h'

end

end SerialMachine

namespace Validator

open private machine time parser_run init_eq halt_eq encodedParse_eq
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.VerifierCircuits

private abbrev checker := machine
private noncomputable abbrev checkTime := time

private def codeOrEmpty (w : Word) : Word :=
  Circuits.encodeParsedCircuit (Circuits.decodeCircuit w)

private theorem checked_run (w : Word) :
    Nonempty (StateTransition.EvalsToInTime checker.step (Turing.initList checker w)
      (some (Turing.haltList checker (codeOrEmpty w))) (checkTime.eval w.length)) := by
  rw [codeOrEmpty, init_eq, halt_eq, encodedParse_eq]
  exact parser_run w

private theorem codeOrEmpty_length (w : Word) : (codeOrEmpty w).length ≤ w.length := by
  cases h : Circuits.decodeCircuit w with
  | none => simp [codeOrEmpty, h, Circuits.encodeParsedCircuit]
  | some c => simp [codeOrEmpty, h, Circuits.encodeParsedCircuit,
      (Circuits.decodeCircuit_exact _ _).mp h]

end Validator

namespace Translation

open EmitterSpec

open private machine execution_run init_eq halt_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CircuitEmitterMachine

private noncomputable abbrev translator := machine program

private theorem translated_run (w : Word) :
    Nonempty (StateTransition.EvalsToInTime translator.step
      (Turing.initList translator (Validator.codeOrEmpty w))
      (some (Turing.haltList translator (circuitToCNF w))) (translationTime.eval w.length)) := by
  rw [Validator.codeOrEmpty, circuitToCNF]
  cases h : Circuits.decodeCircuit w with
  | none =>
    change Nonempty (StateTransition.EvalsToInTime _ (Turing.initList translator [])
      (some (Turing.haltList translator [])) _)
    rw [init_eq, halt_eq]
    obtain ⟨t, ht, hr⟩ := empty_execution w.length
    obtain ⟨hr⟩ := execution_run program hr
    exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans ht⟩⟩
  | some c =>
    change Nonempty (StateTransition.EvalsToInTime _ (Turing.initList translator (Circuits.encodeCircuit c))
      (some (Turing.haltList translator (encodeFormula (ofCircuit c)))) _)
    rw [init_eq, halt_eq]
    obtain ⟨t, ht, hr⟩ := canonical_execution c w.length
      (by rw [(Circuits.decodeCircuit_exact _ _).mp h])
    obtain ⟨hr⟩ := execution_run program hr
    exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans ht⟩⟩

end Translation

namespace ReductionMachine

open Validator Translation SerialMachine StateTransition

private abbrev CK := checker.K
private abbrev TK := translator.K
private abbrev CL := checker.Λ
private abbrev TL := translator.Λ

private noncomputable abbrev combinedProgram :
    Label CL TL → Stmt (CK ⊕ TK) (Label CL TL) :=
  control checker.m translator.m checker.k₁ checker.k₀ translator.k₀ translator.main

private noncomputable abbrev machine : Turing.FinTM2 where
  K := CK ⊕ TK
  k₀ := .inl checker.k₀
  k₁ := .inr translator.k₁
  Γ := fun _ => Bool
  Λ := Label CL TL
  main := .validate checker.main
  σ := Option Bool
  initialState := none
  m := combinedProgram

private theorem init_combined (w : Word) :
    Turing.initList machine w = validation (B := TK) (M := TL) (Turing.initList checker w) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k =>
    by_cases h : k = checker.k₀
    · subst k; rfl
    · have h' : Sum.inl (β := TK) k ≠ Sum.inl checker.k₀ := fun he => h (Sum.inl.inj he)
      change (if _ : Sum.inl (β := TK) k = Sum.inl checker.k₀ then w else []) =
        (if _ : k = checker.k₀ then w else [])
      simp [h, h']
  | inr k => rfl

private theorem halt_combined (w : Word) :
    Turing.haltList machine w = translation (A := CK) (L := CL) (Turing.haltList translator w) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr k =>
    by_cases h : k = translator.k₁
    · subst k; rfl
    · have h' : Sum.inr (α := CK) k ≠ Sum.inr translator.k₁ := fun he => h (Sum.inr.inj he)
      change (if _ : Sum.inr (α := CK) k = Sum.inr translator.k₁ then w else []) =
        (if _ : k = translator.k₁ then w else [])
      simp [h, h']

private theorem checked_output (w : Word) :
    Turing.haltList checker w = ⟨none, none, filled checker.k₁ w⟩ := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  by_cases h : k = checker.k₁
  · subst k; rfl
  · change (if _ : k = checker.k₁ then w else []) = filled checker.k₁ w k
    simp [h, Function.update_of_ne, blanks]

private theorem translator_input (w : Word) :
    Turing.initList translator w = ⟨some translator.main, none, filled translator.k₀ w⟩ := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  by_cases h : k = translator.k₀
  · subst k; rfl
  · change (if _ : k = translator.k₀ then w else []) = filled translator.k₀ w k
    simp [h, Function.update_of_ne, blanks]

open Polynomial in
private noncomputable def reductionTime : Polynomial Nat :=
  checkTime + (C 2 * X + C 2) + translationTime

private theorem runs (w : Word) :
    Nonempty (EvalsToInTime machine.step (Turing.initList machine w)
      (some (Turing.haltList machine (circuitToCNF w))) (reductionTime.eval w.length)) := by
  obtain ⟨hcheck⟩ := checked_run w
  obtain ⟨hemit⟩ := translated_run w
  let v := codeOrEmpty w
  have hlen : v.length ≤ w.length := codeOrEmpty_length w
  have h₁ := validation_run checker.m translator.m checker.k₁ checker.k₀ translator.k₀
    translator.main hcheck
  have h₃ := translation_run checker.m translator.m checker.k₁ checker.k₀ translator.k₀
    translator.main hemit
  have h₂ := transfer_run checker.m translator.m checker.k₁ checker.k₀ translator.k₀
    translator.main (by decide) v
  rw [← checked_output, ← translator_input] at h₂
  have h₁₂ := timed_trans _ _ _ _ _ _ (Nonempty.intro h₁) h₂
  have h := timed_trans _ _ _ _ _ _ h₁₂ (Nonempty.intro h₃)
  obtain ⟨h⟩ := h
  rw [init_combined, halt_combined]
  refine ⟨⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩⟩
  simp only [reductionTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private theorem computes_reduction : CircuitToCNFTime := by
  let m : Turing.TM2ComputableInPolyTime id id circuitToCNF :=
    { tm := machine
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := reductionTime
      outputsFun := fun w => by
        change EvalsToInTime machine.step (Turing.initList machine (w.map id))
          (some (Turing.haltList machine ((circuitToCNF w).map id))) _
        simp only [List.map_id_fun, id_eq]
        exact Classical.choice (runs w) }
  exact ⟨m, ⟨fun _ => inferInstanceAs (Fintype Bool)⟩⟩

end ReductionMachine

theorem circuitToCNF_polyTime : CircuitToCNFTime := ReductionMachine.computes_reduction

theorem circuitLanguage_reduces : Reduction :=
  ⟨circuitToCNF, circuitToCNF_polyTime, circuitToCNF_correct⟩

end TopicsUA.CSP.ThreeCNF
