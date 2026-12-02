import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameExternalStream
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.FrameExternalStream

open TimeModelSpec (unary readUnary readIndex readTuple readList readConstraint
  encodeConstraint)
open FrameExternalStreamSpec (constraintStream)

universe u

def encodeStream {L : Signature.{u}} (e : SymbolEnumeration L) (I : Instance L) : Word :=
  FrameExternalStreamSpec.encodeStream e I

def decodeStream {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word) : Word × Word :=
  FrameExternalStreamSpec.decodeStream e w

open private readUnary_encode readUnary_exact readIndex_exact readList_exact
  readList_length readConstraint_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def readStreamConstraint {L : Signature.{u}} (e : SymbolEnumeration L)
    (n : Nat) (w : Word) : Option (Constraint L n × Word) :=
  match readIndex (Fintype.card L.Symbol) w with
  | none => none
  | some (i, t) =>
    match readUnary t with
    | none => none
    | some (r, tail) =>
      if r = L.arity (e.symm i) then readConstraint e n (unary i.val ++ tail) else none

private theorem readStreamConstraint_exact {L : Signature.{u}} (e : SymbolEnumeration L)
    {n : Nat} {w : Word} {c : Constraint L n} {rest : Word} :
    readStreamConstraint e n w = some (c, rest) ↔ w = constraintStream e c ++ rest := by
  constructor
  · intro h
    cases hi : readIndex (Fintype.card L.Symbol) w with
    | none => simp [readStreamConstraint, hi] at h
    | some p =>
      obtain ⟨i, t⟩ := p
      cases hr : readUnary t with
      | none => simp [readStreamConstraint, hi, hr] at h
      | some p =>
        obtain ⟨r, tail⟩ := p
        by_cases har : r = L.arity (e.symm i)
        · have hc : readConstraint e n (unary i.val ++ tail) = some (c, rest) := by
            simpa [readStreamConstraint, hi, hr, har] using h
          have ih : i = e c.1 := by
            have hw := (readConstraint_exact e).mp hc
            simp only [encodeConstraint, List.append_assoc] at hw
            have h1 := readUnary_encode i.val tail
            rw [hw, readUnary_encode] at h1
            exact Fin.ext ((Option.some.inj h1).symm |> congrArg Prod.fst)
          subst i
          have ht := (readConstraint_exact e).mp hc
          simp only [encodeConstraint, List.append_assoc, List.append_cancel_left_eq] at ht
          rw [readIndex_exact.mp hi, readUnary_exact.mp hr, har, e.symm_apply_apply, ht]
          simp [constraintStream, List.append_assoc]
        · simp [readStreamConstraint, hi, hr, har] at h
  · rintro rfl
    have hi : readIndex (Fintype.card L.Symbol)
        (unary (e c.1).val ++
          (unary (L.arity c.1) ++ ((List.ofFn c.2).flatMap fun i => unary i.val) ++ rest)) =
        some (e c.1, unary (L.arity c.1) ++ ((List.ofFn c.2).flatMap fun i => unary i.val) ++ rest) :=
      readIndex_exact.mpr rfl
    rw [constraintStream, List.append_assoc, List.append_assoc, readStreamConstraint]
    simp only [List.append_assoc] at hi
    rw [hi]
    simp only [readUnary_encode, e.symm_apply_apply, ite_true]
    exact (readConstraint_exact e).mpr (by simp [encodeConstraint, List.append_assoc])

private theorem encodeStream_injective {L : Signature.{u}} (e : SymbolEnumeration L) :
    Function.Injective (encodeStream e) := by
  rintro ⟨n, cs⟩ ⟨n', ds⟩ h
  simp only [encodeStream, FrameExternalStreamSpec.encodeStream, List.singleton_append,
    List.append_assoc] at h
  replace h := (List.cons.inj h).2
  have h₁ := congrArg readUnary h
  change readUnary (unary n ++ (unary cs.length ++ cs.flatMap (constraintStream e))) =
    readUnary (unary n' ++ (unary ds.length ++ ds.flatMap (constraintStream e))) at h₁
  simp only [readUnary_encode, Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨hn, ht⟩ := h₁
  subst n'
  have h₂ := readUnary_encode cs.length (cs.flatMap (constraintStream e))
  rw [ht, readUnary_encode] at h₂
  obtain ⟨hm, hw⟩ := Prod.mk.inj (Option.some.inj h₂.symm)
  have hc := (readList_exact (fun {_ _ _} => readStreamConstraint_exact e)
    cs (cs.flatMap (constraintStream e)) []).mpr (List.append_nil _).symm
  have hd := (readList_exact (fun {_ _ _} => readStreamConstraint_exact e)
    ds (ds.flatMap (constraintStream e)) []).mpr (List.append_nil _).symm
  rw [hm, hw, hd] at hc
  cases Option.some.inj hc
  rfl

theorem agreement : FrameExternalStreamSpec.Agreement.{u} := by
  intro L e w
  cases h : TimeModelSpec.decodeInstance e w with
  | none => simp [FrameExternalStreamSpec.decodeStream, h, FrameExternalStreamSpec.encodeStream]
  | some I =>
    refine ⟨?_, fun J => ?_⟩
    · simp [FrameExternalStreamSpec.decodeStream, h, FrameExternalStreamSpec.encodeStream]
    · simp only [FrameExternalStreamSpec.decodeStream, h, Option.map_some, Option.getD_some,
        Option.some.injEq, Prod.mk.injEq, true_and]
      exact (encodeStream_injective e).eq_iff.symm

private theorem streamList_length {L : Signature.{u}} (e : SymbolEnumeration L) {n : Nat}
    (cs : List (Constraint L n)) :
    (cs.flatMap (constraintStream e)).length ≤ (cs.flatMap (encodeConstraint e)).length +
      (maxArity L + 1) * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h : L.arity c.1 ≤ maxArity L :=
      Finset.le_sup (f := L.arity) (Finset.mem_univ c.1)
    simp [constraintStream, encodeConstraint, unary, Nat.mul_succ] at *
    omega

theorem sizeBound : FrameExternalStreamSpec.SizeBound.{u} := by
  intro L e w
  cases h : decodeInstance e w with
  | none => simp [FrameExternalStreamSpec.decodeStream, h]
  | some I =>
    have hw : TimeModelSpec.encodeInstance e I = w := (decodeInstance_exact e w I).mp h
    have hm : I.constraints.length ≤ w.length := by
      have hb := (encodeInstance_size e I).1
      rw [hw] at hb
      omega
    have hs := streamList_length e I.constraints
    have hlen : (encodeStream e I).length ≤ w.length + (maxArity L + 1) * I.constraints.length := by
      rw [← hw]
      simp only [encodeStream, FrameExternalStreamSpec.encodeStream, TimeModelSpec.encodeInstance,
        List.length_append]
      omega
    change ((w, ((TimeModelSpec.decodeInstance e w).map
      (FrameExternalStreamSpec.encodeStream e)).getD []) : Word × Word).2.length ≤ _
    rw [show TimeModelSpec.decodeInstance e w = some I from h]
    change (encodeStream e I).length ≤ _
    have := Nat.mul_le_mul_left (maxArity L + 1) hm
    rw [show maxArity L + 2 = (maxArity L + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega

namespace Machine

private def scope (n : Nat) : Nat → Word → Option (Word × Word)
  | 0, w => some ([], w)
  | r + 1, w => do
    let (i, w') ← readUnary w
    if i < n then
      let (s, tail) ← scope n r w'
      pure (unary i ++ s, tail)
    else none

private def occurrence (arity : Fin C → Nat) (n : Nat) (w : Word) :
    Option (Word × Word) := do
  let (i, w') ← readUnary w
  if h : i < C then
    let r := arity ⟨i, h⟩
    let (s, tail) ← scope n r w'
    pure (unary i ++ unary r ++ s, tail)
  else none

private def occurrences (arity : Fin C → Nat) (n : Nat) : Nat → Word → Option Word
  | 0, [] => some []
  | 0, _ :: _ => none
  | m + 1, w => do
    let (s, w') ← occurrence arity n w
    let tail ← occurrences arity n m w'
    pure (s ++ tail)

private def numberedArity {L : Signature.{u}} (e : SymbolEnumeration L)
    (i : Fin (Fintype.card L.Symbol)) : Nat := L.arity (e.symm i)

private theorem scope_eq (n r : Nat) (w : Word) :
    scope n r w = (readTuple (readIndex n) r w).map
      (fun (f, tail) => ((List.ofFn f).flatMap fun i => unary i.val, tail)) := by
  induction r generalizing w with
  | zero => simp [scope, readTuple]
  | succ r ih =>
    cases h : readUnary w with
    | none => simp [scope, readTuple, readIndex, h]
    | some p =>
      obtain ⟨i, tail⟩ := p
      by_cases hlt : i < n
      · cases hrest : readTuple (readIndex n) r tail with
        | none => simp [scope, readTuple, readIndex, h, hlt, ih, hrest]
        | some p =>
          obtain ⟨f, suffix⟩ := p
          simp [scope, readTuple, readIndex, h, hlt, ih, hrest, List.ofFn_succ]
      · simp [scope, readTuple, readIndex, h, hlt]

private theorem occurrence_eq {L : Signature.{u}} (e : SymbolEnumeration L) (n : Nat)
    (w : Word) :
    occurrence (numberedArity e) n w = (readConstraint e n w).map
      (fun (c, tail) => (constraintStream e c, tail)) := by
  cases h : readUnary w with
  | none => simp [occurrence, readConstraint, readIndex, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    by_cases hlt : i < Fintype.card L.Symbol
    · cases hrest : readTuple (readIndex n) (L.arity (e.symm ⟨i, hlt⟩)) tail with
      | none => simp [occurrence, readConstraint, readIndex, h, hlt, numberedArity, scope_eq, hrest]
      | some p =>
        obtain ⟨f, suffix⟩ := p
        simp [occurrence, readConstraint, readIndex, h, hlt, numberedArity, scope_eq, hrest,
          constraintStream]
    · simp [occurrence, readConstraint, readIndex, h, hlt]

private def emptyTail {α : Type*} (p : List α × Word) (f : List α → Word) : Option Word :=
  match p.2 with
  | [] => some (f p.1)
  | _ :: _ => none

private theorem occurrences_eq {L : Signature.{u}} (e : SymbolEnumeration L) (n m : Nat)
    (w : Word) :
    occurrences (numberedArity e) n m w =
      (readList (readConstraint e n) m w).bind (emptyTail · (List.flatMap (constraintStream e))) := by
  induction m generalizing w with
  | zero => cases w <;> rfl
  | succ m ih =>
    simp only [occurrences, occurrence_eq, readList]
    cases h : readConstraint e n w with
    | none => rfl
    | some p =>
      obtain ⟨c, tail⟩ := p
      cases hrest : readList (readConstraint e n) m tail with
      | none => simp [ih, hrest]
      | some p =>
        obtain ⟨cs, suffix⟩ := p
        cases suffix <;> simp [ih, hrest, emptyTail]

private def prepend (p : Word) : Option Word → Option Word :=
  Option.map (p ++ ·)

@[simp] private theorem prepend_none (p : Word) : prepend p none = none := rfl
@[simp] private theorem prepend_some (p w : Word) : prepend p (some w) = some (p ++ w) := rfl

@[simp] private theorem prepend_prepend (p q : Word) (w : Option Word) :
    prepend p (prepend q w) = prepend (p ++ q) w := by
  cases w <;> simp [List.append_assoc]

private def scopeRest (arity : Fin C → Nat) (n m r : Nat) (w : Word) : Option Word := do
  let (p, tail) ← scope n r w
  prepend p (occurrences arity n m tail)

private def indexRest (arity : Fin C → Nat) (n used m r : Nat) (w : Word) : Option Word := do
  let (i, tail) ← readUnary w
  if i < n then prepend (unary i) (scopeRest arity (n + used) m r tail) else none

private def symbolRest (arity : Fin C → Nat) (n m j : Nat) (w : Word) : Option Word := do
  let (i, tail) ← readUnary w
  if h : j + i < C then
    let r := arity ⟨j + i, h⟩
    prepend (unary i ++ unary r) (scopeRest arity n m r tail)
  else none

private def recordCountRest (arity : Fin C → Nat) (n m : Nat) (w : Word) : Option Word := do
  let (i, tail) ← readUnary w
  prepend (unary i) (occurrences arity n (m + i) tail)

private def variableCountRest (arity : Fin C → Nat) (n m : Nat) (w : Word) : Option Word := do
  let (i, tail) ← readUnary w
  prepend (unary i) (recordCountRest arity (n + i) m tail)

private def headerRest (arity : Fin C → Nat) (n m : Nat) : Word → Option Word
  | true :: w => prepend [true] (variableCountRest arity n m w)
  | _ => none

private theorem scopeRest_zero (arity : Fin C → Nat) (n m : Nat) (w : Word) :
    scopeRest arity n m 0 w = occurrences arity n m w := by simp [scopeRest, scope, prepend]

private theorem scopeRest_succ (arity : Fin C → Nat) (n m r : Nat) (w : Word) :
    scopeRest arity n m (r + 1) w = indexRest arity n 0 m r w := by
  cases h : readUnary w with
  | none => simp [scopeRest, scope, indexRest, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    by_cases hi : i < n
    · cases h' : scope n r tail with
      | none => simp [scopeRest, scope, indexRest, h, hi, h']
      | some p =>
        obtain ⟨s, suffix⟩ := p
        simp [scopeRest, scope, indexRest, h, hi, h']
    · simp [scopeRest, scope, indexRest, h, hi]

private theorem occurrences_succ (arity : Fin C → Nat) (n m : Nat) (w : Word) :
    occurrences arity n (m + 1) w = symbolRest arity n m 0 w := by
  cases h : readUnary w with
  | none => simp [occurrences, occurrence, symbolRest, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    by_cases hi : i < C
    · cases h' : scope n (arity ⟨i, hi⟩) tail with
      | none => simp [occurrences, occurrence, symbolRest, scopeRest, h, hi, h']
      | some p =>
        obtain ⟨s, suffix⟩ := p
        cases ho : occurrences arity n m suffix <;>
          simp [occurrences, occurrence, symbolRest, scopeRest, h, hi, h', ho, List.append_assoc]
    · simp [occurrences, occurrence, symbolRest, h, hi]

private theorem headerRest_eq {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word) :
    headerRest (numberedArity e) 0 0 w =
      (TimeModelSpec.decodeInstance e w).map (FrameExternalStreamSpec.encodeStream e) := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases b with
    | false => rfl
    | true =>
      cases hv : readUnary w with
      | none => simp [headerRest, variableCountRest, TimeModelSpec.decodeInstance, hv]
      | some p =>
        obtain ⟨n, tail⟩ := p
        cases hc : readUnary tail with
        | none => simp [headerRest, variableCountRest, recordCountRest,
            TimeModelSpec.decodeInstance, hv, hc]
        | some p =>
          obtain ⟨m, suffix⟩ := p
          cases hs : readList (readConstraint e n) m suffix with
          | none => simp [headerRest, variableCountRest, recordCountRest, occurrences_eq,
              TimeModelSpec.decodeInstance, hv, hc, hs]
          | some p =>
            obtain ⟨cs, rest⟩ := p
            cases rest with
            | nil =>
              have hm := readList_length _ hs
              simp [headerRest, variableCountRest, recordCountRest, occurrences_eq, emptyTail,
                TimeModelSpec.decodeInstance, hv, hc, hs, FrameExternalStreamSpec.encodeStream,
                hm, List.append_assoc]
            | cons b rest =>
              simp [headerRest, variableCountRest, recordCountRest, occurrences_eq, emptyTail,
                TimeModelSpec.decodeInstance, hv, hc, hs]

private inductive Stack
  | input | back | saved | vars | records | used | result | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .back, .saved, .vars, .records, .used, .result, .output}, by
    intro k
    cases k <;> simp⟩

private inductive Phase (C A : Nat)
  | copy | rewind | header | vars | records | nextRecord
  | symbol (i : Fin (C + 1))
  | nextIndex (r : Fin (A + 1))
  | index (r : Fin (A + 1))
  | restore (r : Fin (A + 1))
  | accept | reject | clearInput | clearBack | clearVars | clearRecords | clearUsed
  | separator | retained
  deriving Fintype

private abbrev Stmt (C A : Nat) :=
  Turing.TM2.Stmt (fun _ : Stack => Bool) (Phase C A) (Option Bool)

private abbrev Cfg (C A : Nat) :=
  Turing.TM2.Cfg (fun _ : Stack => Bool) (Phase C A) (Option Bool)

open Turing.TM2.Stmt
open Function (update)

private def jump (p : Phase C A) : Stmt C A := goto fun _ => p

private def top (b : Option Bool) : Bool := b.getD false

private def popBit (k : Stack) (present empty : Stmt C A) : Stmt C A :=
  pop k (fun _ b => b) (branch Option.isSome present empty)

private def peekBit (k : Stack) (present empty : Stmt C A) : Stmt C A :=
  peek k (fun _ b => b) (branch Option.isSome present empty)

private def move (src dst : Stack) (again next : Phase C A) : Stmt C A :=
  popBit src (push dst top (jump again)) (jump next)

private def clear (src : Stack) (again next : Phase C A) : Stmt C A :=
  popBit src (jump again) (jump next)

/-- Push the bits in listed order. A program uses this only for arities from
the fixed finite control table, or for the two bits in a retained-input tag. -/
private def emit (dst : Stack) (w : Word) (tail : Stmt C A) : Stmt C A :=
  w.foldr (fun b q => push dst (fun _ => b) q) tail

private theorem emit_step (k : Stack) (w : Word) (q : Stmt C A)
    (v : Option Bool) (s : Stack → Word) :
    Turing.TM2.stepAux (emit k w q) v s =
      Turing.TM2.stepAux q v (update s k (w.reverse ++ s k)) := by
  induction w generalizing s with
  | nil => simp [emit]
  | cons b w ih =>
    change Turing.TM2.stepAux (push k (fun _ => b) (emit k w q)) v s = _
    simp [ih, List.reverse_cons, List.append_assoc]

private def program (arity : Fin C → Fin (A + 1)) : Phase C A → Stmt C A
  | .copy => popBit .input
      (push .back top (push .saved (fun _ => true) (push .saved top (jump .copy))))
      (jump .rewind)
  | .rewind => move .back .input .rewind .header
  | .header => popBit .input
      (branch top (push .result top (jump .vars)) (jump .reject)) (jump .reject)
  | .vars => popBit .input
      (push .result top (branch top (push .vars top (jump .vars)) (jump .records)))
      (jump .reject)
  | .records => popBit .input
      (push .result top (branch top (push .records top (jump .records)) (jump .nextRecord)))
      (jump .reject)
  | .nextRecord => popBit .records
      (jump (.symbol 0)) (peekBit .input (jump .reject) (jump .accept))
  | .symbol j =>
    popBit .input
      (if h : j.val < C then
        branch top
          (push .result top (jump (.symbol ⟨j.val + 1, by omega⟩)))
          (push .result top (emit .result (unary (arity ⟨j.val, h⟩).val)
            (jump (.nextIndex (arity ⟨j.val, h⟩)))))
       else jump .reject)
      (jump .reject)
  | .nextIndex r =>
    if h : r.val = 0 then jump .nextRecord
    else jump (.index ⟨r.val - 1, by omega⟩)
  | .index r =>
    popBit .input
      (branch top
        (popBit .vars (push .used top (push .result (fun _ => true) (jump (.index r))))
          (jump .reject))
        (peekBit .vars (push .result (fun _ => false) (jump (.restore r))) (jump .reject)))
      (jump .reject)
  | .restore r => move .used .vars (.restore r) (.nextIndex r)
  | .accept => move .result .output .accept .clearInput
  | .reject => clear .result .reject .clearInput
  | .clearInput => clear .input .clearInput .clearBack
  | .clearBack => clear .back .clearBack .clearVars
  | .clearVars => clear .vars .clearVars .clearRecords
  | .clearRecords => clear .records .clearRecords .clearUsed
  | .clearUsed => clear .used .clearUsed .separator
  | .separator => push .output (fun _ => false) (jump .retained)
  | .retained => popBit .saved (push .output top (jump .retained)) (load (fun _ => none) halt)

private def machine (arity : Fin C → Fin (A + 1)) : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Phase C A
  main := .copy
  σ := Option Bool
  initialState := none
  m := program arity

private def tags (w : Word) : Word := w.flatMap (fun b => [true, b])

private def rendered (saved result output : Word) (remaining : Option Word) : Word :=
  saved ++ false :: ((prepend result.reverse remaining).getD [] ++ output)

/-- Interpret the unprocessed suffix of each state. The rendered output combines
this suffix with the reverse accumulator only when the rest of the parse succeeds. -/
private def observe (arity : Fin C → Fin (A + 1)) (q : Cfg C A) : Word :=
  let ar := fun i => (arity i).val
  let s := q.stk
  let w := s .input
  let n := (s .vars).length
  let m := (s .records).length
  let u := (s .used).length
  let saved := (s .saved).reverse
  let output := s .output
  let render := rendered saved (s .result) output
  match q.l with
  | some .copy =>
    rendered (saved ++ tags w) (s .result) output (headerRest ar n m ((s .back).reverse ++ w))
  | some .rewind => render (headerRest ar n m ((s .back).reverse ++ w))
  | some .header => render (headerRest ar n m w)
  | some .vars => render (variableCountRest ar n m w)
  | some .records => render (recordCountRest ar n m w)
  | some .nextRecord => render (occurrences ar n m w)
  | some (.symbol j) => render (symbolRest ar n m j.val w)
  | some (.nextIndex r) => render (scopeRest ar n m r.val w)
  | some (.index r) => render (indexRest ar n u m r.val w)
  | some (.restore r) => render (scopeRest ar (n + u) m r.val w)
  | some .accept => render (some [])
  | some .reject | some .clearInput | some .clearBack | some .clearVars
  | some .clearRecords | some .clearUsed | some .separator => saved ++ false :: output
  | some .retained => saved ++ output
  | none => output

private def Inv (q : Cfg C A) : Prop :=
  let s := q.stk
  let emptyInput := s .result = [] ∧ s .input = []
  let emptyBack := emptyInput ∧ s .back = []
  let emptyVars := emptyBack ∧ s .vars = []
  let emptyRecords := emptyVars ∧ s .records = []
  let emptyUsed := emptyRecords ∧ s .used = []
  match q.l with
  | some .copy | some .rewind | some .header | some .vars | some .records
  | some .nextRecord | some (.symbol _) | some (.nextIndex _) => s .used = []
  | some .clearInput => s .result = []
  | some .clearBack => emptyInput
  | some .clearVars => emptyBack
  | some .clearRecords => emptyVars
  | some .clearUsed => emptyRecords
  | some .separator | some .retained => emptyUsed
  | none => emptyUsed ∧ s .saved = [] ∧ q.var = none
  | _ => True

private def phaseCredit : Option (Phase C A) → Nat
  | some .copy => 20
  | some .rewind => 19
  | some .header => 18
  | some .vars => 17
  | some .records => 16
  | some .nextRecord | some (.symbol _) | some (.index _) => 12
  | some (.nextIndex _) => 13
  | some (.restore _) => 14
  | some .accept | some .reject => 9
  | some .clearInput => 8
  | some .clearBack => 7
  | some .clearVars => 6
  | some .clearRecords => 5
  | some .clearUsed => 4
  | some .separator => 3
  | some .retained => 2
  | none => 0

private def copyCredit : Option (Phase C A) → Nat
  | some .copy => 5
  | _ => 0

/-- Moving a bit between stacks can pay for a transition. The input credit also
pays for record counters and the bounded arity emissions. -/
private def credit (q : Cfg C A) : Nat :=
  let s := q.stk
  (A + 10 + copyCredit q.l) * (s .input).length +
    (A + 11) * (s .back).length + (s .saved).length + (s .vars).length +
    2 * (s .records).length + 2 * (s .used).length + (s .result).length + phaseCredit q.l

@[simp] private theorem unary_len (n : Nat) : (unary n).length = n + 1 := by simp [unary]

private theorem unary_zero : unary 0 = [false] := rfl

private theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := rfl

private theorem rendered_prepend (saved result out p : Word) (remaining : Option Word) :
    rendered saved result out (prepend p remaining) =
      rendered saved (p.reverse ++ result) out remaining := by
  cases remaining <;> simp [rendered, List.append_assoc]

private theorem rendered_push (saved result out : Word) (b : Bool) (remaining : Option Word) :
    rendered saved result out (prepend [b] remaining) =
      rendered saved (b :: result) out remaining :=
  rendered_prepend saved result out [b] remaining

private theorem Fin.val_sub_one_succ {n : Nat} (r : Fin (n + 1)) (h : ¬r.val = 0) :
    r.val - 1 + 1 = r.val := by omega


private theorem vars_false (ar : Fin C → Nat) (n m : Nat) (w : Word) :
    variableCountRest ar n m (false :: w) = prepend [false] (recordCountRest ar n m w) := by
  simp [variableCountRest, readUnary, unary_zero]

private theorem vars_true (ar : Fin C → Nat) (n m : Nat) (w : Word) :
    variableCountRest ar n m (true :: w) = prepend [true] (variableCountRest ar (n + 1) m w) := by
  cases h : readUnary w with
  | none => simp [variableCountRest, readUnary, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    have he : n + (i + 1) = (n + 1) + i := by omega
    simp [variableCountRest, readUnary, h, unary_succ, he]

private theorem records_false (ar : Fin C → Nat) (n m : Nat) (w : Word) :
    recordCountRest ar n m (false :: w) = prepend [false] (occurrences ar n m w) := by
  simp [recordCountRest, readUnary, unary_zero]

private theorem records_true (ar : Fin C → Nat) (n m : Nat) (w : Word) :
    recordCountRest ar n m (true :: w) = prepend [true] (recordCountRest ar n (m + 1) w) := by
  cases h : readUnary w with
  | none => simp [recordCountRest, readUnary, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    have he : m + (i + 1) = (m + 1) + i := by omega
    simp [recordCountRest, readUnary, h, unary_succ, he]

private theorem symbol_overflow (ar : Fin C → Nat) (n m j : Nat) (w : Word) (hj : C ≤ j) :
    symbolRest ar n m j w = none := by
  cases h : readUnary w with
  | none => simp [symbolRest, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    have hi : ¬j + i < C := by omega
    simp [symbolRest, h, hi]

private theorem symbol_false (ar : Fin C → Nat) (n m j : Nat) (w : Word) (hj : j < C) :
    symbolRest ar n m j (false :: w) =
      prepend [false] (prepend (unary (ar ⟨j, hj⟩)) (scopeRest ar n m (ar ⟨j, hj⟩) w)) := by
  simp [symbolRest, readUnary, unary_zero, hj]

private theorem symbol_true (ar : Fin C → Nat) (n m j : Nat) (w : Word) :
    symbolRest ar n m j (true :: w) = prepend [true] (symbolRest ar n m (j + 1) w) := by
  cases h : readUnary w with
  | none => simp [symbolRest, readUnary, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    have he : j + (i + 1) = (j + 1) + i := by omega
    by_cases hlt : j + 1 + i < C <;> simp [symbolRest, readUnary, h, unary_succ, he, hlt]

private theorem index_empty (ar : Fin C → Nat) (u m r : Nat) (w : Word) :
    indexRest ar 0 u m r w = none := by
  cases h : readUnary w <;> simp [indexRest, h]

private theorem index_false (ar : Fin C → Nat) (n u m r : Nat) (w : Word) :
    indexRest ar (n + 1) u m r (false :: w) =
      prepend [false] (scopeRest ar ((n + 1) + u) m r w) := by
  simp [indexRest, unary_zero, readUnary]

private theorem index_true (ar : Fin C → Nat) (n u m r : Nat) (w : Word) :
    indexRest ar (n + 1) u m r (true :: w) =
      prepend [true] (indexRest ar n (u + 1) m r w) := by
  cases h : readUnary w with
  | none => simp [indexRest, readUnary, h]
  | some p =>
    obtain ⟨i, tail⟩ := p
    have he : (n + 1) + u = n + (u + 1) := by omega
    by_cases hlt : i < n <;> simp [indexRest, readUnary, h, unary_succ, he, hlt]

open Lean.Parser.Tactic in
local macro "machine_step" "[" extra:(simpStar <|> simpErase <|> simpLemma),* "]" : tactic =>
  `(tactic| (simp_all [program, popBit, peekBit, jump, move, clear, top, emit_step, Inv, observe,
    credit, copyCredit, phaseCredit, Function.update, List.append_assoc, Nat.mul_succ,
    rendered_push, $(⟨extra.elemsAndSeps⟩),*]; try omega))

set_option linter.unusedSimpArgs false in
private theorem advances (arity : Fin C → Fin (A + 1)) (p : Phase C A) (v : Option Bool)
    (s : Stack → Word) (h : Inv (⟨some p, v, s⟩ : Cfg C A)) :
    let next := Turing.TM2.stepAux (program arity p) v s
    Inv next ∧ observe arity next = observe arity ⟨some p, v, s⟩ ∧
      credit next < credit ⟨some p, v, s⟩ := by
  cases p with
  | copy =>
    cases hi : s .input with
    | nil => machine_step [hi, tags]
    | cons b w => machine_step [hi, tags]
  | rewind =>
    cases hb : s .back with
    | nil => machine_step [hb]
    | cons b w => machine_step [hb]
  | header =>
    cases hi : s .input with
    | nil => machine_step [hi, headerRest, rendered]
    | cons b w =>
      cases b <;> machine_step [hi, headerRest, rendered]
  | vars =>
    cases hi : s .input with
    | nil => machine_step [hi, variableCountRest, readUnary, rendered]
    | cons b w => cases b <;> machine_step [hi, vars_false, vars_true]
  | records =>
    cases hi : s .input with
    | nil => machine_step [hi, recordCountRest, readUnary, rendered]
    | cons b w => cases b <;> machine_step [hi, records_false, records_true]
  | nextRecord =>
    cases hm : s .records with
    | nil =>
      cases hi : s .input <;> machine_step [hm, hi, occurrences, rendered]
    | cons b m =>
      have hz : ((0 : Fin (C + 1)) : Nat) = 0 := rfl
      machine_step [hm, occurrences_succ, hz]
  | symbol j =>
    cases hi : s .input with
    | nil => machine_step [hi, symbolRest, readUnary, rendered]
    | cons b w =>
      by_cases hj : j.val < C
      · cases b with
        | false =>
          have ha : (arity ⟨j.val, hj⟩).val ≤ A :=
            Nat.lt_succ_iff.mp (arity ⟨j.val, hj⟩).isLt
          machine_step [hi, hj, symbol_false, rendered_prepend]
        | true => machine_step [hi, hj, symbol_true]
      · have hj' : C ≤ j.val := Nat.le_of_not_gt hj
        simp only [program, dite_eq_right hj]
        machine_step [hi, symbol_overflow, hj', rendered]
  | nextIndex r =>
    by_cases hr : r.val = 0
    · machine_step [hr, scopeRest_zero]
    · have he := scopeRest_succ (fun i => (arity i).val) (s .vars).length
        (s .records).length (r.val - 1) (s .input)
      rw [Fin.val_sub_one_succ r hr] at he
      machine_step [hr, he]
  | index r =>
    cases hi : s .input with
    | nil => machine_step [hi, indexRest, readUnary, rendered]
    | cons b w =>
      cases hv : s .vars with
      | nil =>
        cases b <;> machine_step [hi, hv, index_empty, rendered]
      | cons a vars =>
        cases b <;> machine_step [hi, hv, index_false, index_true]
  | restore r =>
    cases hu : s .used with
    | nil => machine_step [hu]
    | cons b w =>
      have he : ((s .vars).length + 1) + w.length = (s .vars).length + (w.length + 1) := by
        omega
      machine_step [hu, he]
  | accept =>
    cases hb : s .result <;> machine_step [hb, rendered]
  | reject =>
    cases hb : s .result <;> machine_step [hb]
  | clearInput =>
    cases hb : s .input <;> machine_step [hb]
  | clearBack =>
    cases hb : s .back <;> machine_step [hb]
  | clearVars =>
    cases hb : s .vars <;> machine_step [hb]
  | clearRecords =>
    cases hb : s .records <;> machine_step [hb]
  | clearUsed =>
    cases hb : s .used <;> machine_step [hb]
  | separator => machine_step []
  | retained =>
    cases hb : s .saved <;> machine_step [hb]

private theorem atHalt (arity : Fin C → Fin (A + 1)) (v : Option Bool)
    (s : Stack → Word) (h : Inv (⟨none, v, s⟩ : Cfg C A)) :
    Turing.haltList (machine arity) (s .output) = (⟨none, v, s⟩ : Cfg C A) := by
  obtain ⟨⟨⟨⟨⟨⟨hr, hi⟩, hb⟩, hn⟩, hm⟩, hu⟩, hs, hv⟩ := h
  change v = none at hv
  subst v
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k with
  | input => exact hi.symm
  | back => exact hb.symm
  | saved => exact hs.symm
  | vars => exact hn.symm
  | records => exact hm.symm
  | used => exact hu.symm
  | result => exact hr.symm
  | output => rfl

private theorem runs (arity : Fin C → Fin (A + 1)) (q : Cfg C A) (hq : Inv q) :
    Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step (program arity)) q
      (some (Turing.haltList (machine arity) (observe arity q))) (credit q)) := by
  cases q with
  | mk p v s =>
    cases p with
    | none =>
      rw [show observe arity (⟨none, v, s⟩ : Cfg C A) = s .output from rfl, atHalt arity v s hq]
      exact ⟨⟨StateTransition.EvalsTo.refl _ _, Nat.zero_le _⟩⟩
    | some p =>
      let next := Turing.TM2.stepAux (program arity p) v s
      have hs : Turing.TM2.step (program arity) ⟨some p, v, s⟩ = some next := rfl
      obtain ⟨hn, ho, hc⟩ := advances arity p v s hq
      change credit next < credit (⟨some p, v, s⟩ : Cfg C A) at hc
      obtain ⟨htail⟩ := runs arity next hn
      rw [ho] at htail
      have hstep : StateTransition.EvalsToInTime (Turing.TM2.step (program arity))
          ⟨some p, v, s⟩ (some next) 1 := ⟨⟨1, hs⟩, le_rfl⟩
      have hfull := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hstep htail
      exact ⟨⟨hfull.toEvalsTo, hfull.steps_le_m.trans hc⟩⟩
termination_by credit q

private def initialStacks (w : Word) : Stack → Word
  | .input => w
  | _ => []

private theorem atStart (arity : Fin C → Fin (A + 1)) (w : Word) :
    Turing.initList (machine arity) w = (⟨some .copy, none, initialStacks w⟩ : Cfg C A) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private def arityTable {L : Signature.{u}} (e : SymbolEnumeration L) :
    Fin (Fintype.card L.Symbol) → Fin (maxArity L + 1) :=
  fun i => ⟨numberedArity e i, Nat.lt_succ_of_le
    (Finset.le_sup (f := L.arity) (Finset.mem_univ (e.symm i)))⟩

private theorem observesStart {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word) :
    observe (arityTable e) ⟨some .copy, none, initialStacks w⟩ =
      TimeModelSpec.separatePair (FrameExternalStreamSpec.decodeStream e w) := by
  simp only [observe, initialStacks, List.reverse_nil, List.nil_append]
  change rendered (tags w) [] [] (headerRest (numberedArity e) 0 0 w) = _
  rw [headerRest_eq]
  cases h : TimeModelSpec.decodeInstance e w <;>
    simp [TimeModelSpec.separatePair, FrameExternalStreamSpec.decodeStream, rendered,
      tags, prepend, h]

private theorem time {L : Signature.{u}} (e : SymbolEnumeration L) :
    TimeModelSpec.polyTime id TimeModelSpec.separatePair (FrameExternalStreamSpec.decodeStream e) := by
  let arity := arityTable e
  let computer : Turing.TM2ComputableInPolyTime id TimeModelSpec.separatePair
      (FrameExternalStreamSpec.decodeStream e) := {
    tm := machine arity
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C (maxArity L + 15) * Polynomial.X + Polynomial.C 20
    outputsFun := fun w => by
      let q : Cfg (Fintype.card L.Symbol) (maxArity L) := ⟨some .copy, none, initialStacks w⟩
      have hq : Inv q := rfl
      have hr := Classical.choice (runs arity q hq)
      change StateTransition.EvalsToInTime (Turing.TM2.step (program arity))
        (Turing.initList (machine arity) (w.map id))
        (some (Turing.haltList (machine arity)
          ((TimeModelSpec.separatePair (FrameExternalStreamSpec.decodeStream e w)).map id))) _
      simp only [List.map_id_fun, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, id]
      rw [atStart arity w, ← observesStart e w]
      simpa [q, credit, copyCredit, phaseCredit, initialStacks, Nat.add_assoc] using hr
  }
  have finiteStacks : Nonempty (∀ k, Fintype (computer.tm.Γ k)) := by
    change Nonempty (Stack → Fintype Bool)
    exact ⟨fun _ => inferInstance⟩
  exact ⟨computer, finiteStacks⟩

end Machine

theorem runtime : FrameExternalStreamSpec.Runtime.{u} := @Machine.time
end TopicsUA.CSP.FrameExternalStream
