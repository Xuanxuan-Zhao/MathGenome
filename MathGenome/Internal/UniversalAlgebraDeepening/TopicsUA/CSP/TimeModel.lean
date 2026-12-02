import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances
import Mathlib.Data.Fintype.Option

/-!
# Fixed-template CSPs as bit languages

The instance format uses unary fields for counts, relation labels, and variable indices.
Each variable has one marker even when it is unused. For a fixed signature, the size
bounds control the encoding by a polynomial in the explicit instance size.

The verifier uses the exact length-prefixed pairing of bit words. The two pairing
machines use only Boolean stacks and finite control.
-/

namespace TopicsUA.CSP

universe u v

abbrev Word := TimeModelSpec.Word
abbrev Language := TimeModelSpec.Language
abbrev SymbolEnumeration := TimeModelSpec.SymbolEnumeration
abbrev encodeInstance := @TimeModelSpec.encodeInstance
abbrev decodeInstance := @TimeModelSpec.decodeInstance
abbrev scopeEntries := @TimeModelSpec.scopeEntries
abbrev maxArity := TimeModelSpec.maxArity
abbrev pairWords := TimeModelSpec.pairWords
abbrev unpairWords := TimeModelSpec.unpairWords
abbrev separatePair := TimeModelSpec.separatePair
abbrev optionalPair := TimeModelSpec.optionalPair
abbrev decisionBit := TimeModelSpec.decisionBit
abbrev PolyTime := @TimeModelSpec.polyTime
abbrev InP := TimeModelSpec.inP
abbrev InNP := TimeModelSpec.inNP
abbrev ManyOneReduction := TimeModelSpec.manyOneReduction
abbrev NPHard := TimeModelSpec.npHard
abbrev NPComplete := TimeModelSpec.npComplete

def CspLanguage {L : Signature.{u}} (e : SymbolEnumeration L) (D : Template.{u, v} L) :
    Language :=
  fun w => ∃ I, decodeInstance e w = some I ∧ I.Satisfiable D

open TimeModelSpec (unary readUnary readIndex readConstraint readList readTuple
  encodeConstraint splitPrefix)

private theorem readUnary_encode (n : Nat) (rest : Word) :
    readUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [unary, List.replicate_succ, readUnary] at ih ⊢
    rw [ih]

private theorem readUnary_exact {w : Word} {n : Nat} {rest : Word} :
    readUnary w = some (n, rest) ↔ w = unary n ++ rest := by
  refine ⟨?_, fun h => h ▸ readUnary_encode n rest⟩
  induction w generalizing n with
  | nil => simp [readUnary]
  | cons b w ih =>
    cases b
    · simp [readUnary, unary]
      rintro rfl rfl
      rfl
    · cases h : readUnary w with
      | none => simp [readUnary, h]
      | some p =>
        obtain ⟨k, tail⟩ := p
        simp only [readUnary, h, Option.map_some, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        simp [unary, List.replicate_succ, ih h]

private theorem readIndex_exact {n : Nat} {w : Word} {i : Fin n} {rest : Word} :
    readIndex n w = some (i, rest) ↔ w = unary i.val ++ rest := by
  constructor
  · intro h
    cases h' : readUnary w with
    | none => simp [readIndex, h'] at h
    | some p =>
      obtain ⟨a, tail⟩ := p
      by_cases hlt : a < n
      · simp [readIndex, h', hlt] at h
        obtain ⟨rfl, rfl⟩ := h
        exact readUnary_exact.mp h'
      · simp [readIndex, h', hlt] at h
  · rintro rfl
    simp [readIndex, readUnary_encode, i.isLt]

private theorem readList_exact {α : Type*} {read : Word → Option (α × Word)} {write : α → Word}
    (hread : ∀ {w a rest}, read w = some (a, rest) ↔ w = write a ++ rest)
    (as : List α) (w rest : Word) :
    readList read as.length w = some (as, rest) ↔ w = as.flatMap write ++ rest := by
  induction as generalizing w with
  | nil => simp [readList]
  | cons a as ih =>
    constructor
    · intro h
      cases h' : read w with
      | none => simp [readList, h'] at h
      | some p =>
        obtain ⟨b, tail⟩ := p
        cases h'' : readList read as.length tail with
        | none => simp [readList, h', h''] at h
        | some p =>
          obtain ⟨bs, suffix⟩ := p
          simp [readList, h', h''] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          simp [hread.mp h', (ih tail).mp h'', List.append_assoc]
    · rintro rfl
      have h' : read (write a ++ (as.flatMap write ++ rest)) =
          some (a, as.flatMap write ++ rest) := hread.mpr rfl
      simp [readList, List.append_assoc, h', (ih _).mpr rfl]

private theorem readList_length {α : Type*} (read : Word → Option (α × Word))
    {n : Nat} {w : Word} {as : List α} {tail : Word}
    (h : readList read n w = some (as, tail)) : as.length = n := by
  induction n generalizing w as tail with
  | zero =>
    simp [readList] at h
    simp [← h.1]
  | succ n ih =>
    cases h' : read w with
    | none => simp [readList, h'] at h
    | some p =>
      obtain ⟨a, rest⟩ := p
      cases h'' : readList read n rest with
      | none => simp [readList, h', h''] at h
      | some p =>
        obtain ⟨bs, suffix⟩ := p
        simp [readList, h', h''] at h
        simp [← h.1, ih h'']

private theorem readTuple_exact {α : Type*} {read : Word → Option (α × Word)} {write : α → Word}
    (hread : ∀ {w a rest}, read w = some (a, rest) ↔ w = write a ++ rest)
    {n : Nat} (as : Fin n → α) (w rest : Word) :
    readTuple read n w = some (as, rest) ↔ w = (List.ofFn as).flatMap write ++ rest := by
  induction n generalizing w with
  | zero =>
    have h : Fin.elim0 = as := funext fun i => i.elim0
    simp [readTuple, h]
  | succ n ih =>
    rw [← Fin.cons_self_tail as, List.ofFn_cons]
    generalize as 0 = a, Fin.tail as = ts
    constructor
    · intro h
      cases h' : read w with
      | none => simp [readTuple, h'] at h
      | some p =>
        obtain ⟨b, tail⟩ := p
        cases h'' : readTuple read n tail with
        | none => simp [readTuple, h', h''] at h
        | some p =>
          obtain ⟨bs, suffix⟩ := p
          simp [readTuple, h', h''] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          simp [hread.mp h', (ih bs tail).mp h'', List.append_assoc]
    · rintro rfl
      have h' : read (write a ++ ((List.ofFn ts).flatMap write ++ rest)) =
          some (a, (List.ofFn ts).flatMap write ++ rest) := hread.mpr rfl
      simp [readTuple, List.append_assoc, h', (ih ts _).mpr rfl]

private theorem readConstraint_exact {L : Signature.{u}} (e : SymbolEnumeration L)
    {n : Nat} {w : Word} {c : Constraint L n} {rest : Word} :
    readConstraint e n w = some (c, rest) ↔ w = encodeConstraint e c ++ rest := by
  constructor
  · intro h
    cases h' : readIndex (Fintype.card L.Symbol) w with
    | none => simp [readConstraint, h'] at h
    | some p =>
      obtain ⟨i, tail⟩ := p
      cases h'' : readTuple (readIndex n) (L.arity (e.symm i)) tail with
      | none => simp [readConstraint, h', h''] at h
      | some p =>
        obtain ⟨scope, suffix⟩ := p
        simp [readConstraint, h', h''] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [encodeConstraint, readIndex_exact.mp h',
          (readTuple_exact (fun {_ _ _} => readIndex_exact) scope _ _).mp h'',
          List.append_assoc]
  · obtain ⟨s, scope⟩ := c
    rintro rfl
    let tail := (List.ofFn scope).flatMap (fun i : Fin n => unary i.val) ++ rest
    have hi : readIndex (Fintype.card L.Symbol) (unary (e s).val ++ tail) = some (e s, tail) :=
      readIndex_exact.mpr rfl
    have hs : readTuple (readIndex n) (L.arity s) tail = some (scope, rest) :=
      (readTuple_exact (fun {_ _ _} => readIndex_exact) scope _ _).mpr rfl
    rw [readConstraint, encodeConstraint, List.append_assoc]
    rw [show (List.ofFn scope).flatMap (fun i : Fin n => unary i.val) ++ rest = tail from rfl, hi]
    have hmatch (t : L.Symbol) (ht : t = s) :
        (match readTuple (readIndex n) (L.arity t) tail with
          | none => none
          | some (f, suff) => some ((⟨t, f⟩ : Constraint L n), suff)) =
          some ((⟨s, scope⟩ : Constraint L n), rest) := by
      subst t
      rw [hs]
    exact hmatch _ (e.symm_apply_apply s)

theorem decodeInstance_exact {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word)
    (I : Instance L) : decodeInstance e w = some I ↔ encodeInstance e I = w := by
  constructor
  · intro h
    cases w with
    | nil => simp [TimeModelSpec.decodeInstance] at h
    | cons b w =>
      cases b
      · simp [TimeModelSpec.decodeInstance] at h
      · cases h₁ : readUnary w with
        | none => simp [TimeModelSpec.decodeInstance, h₁] at h
        | some p =>
          obtain ⟨n, rest⟩ := p
          cases h₂ : readUnary rest with
          | none => simp [TimeModelSpec.decodeInstance, h₁, h₂] at h
          | some p =>
            obtain ⟨m, tail⟩ := p
            cases h₃ : readList (readConstraint e n) m tail with
            | none => simp [TimeModelSpec.decodeInstance, h₁, h₂, h₃] at h
            | some p =>
              obtain ⟨cs, suffix⟩ := p
              cases suffix with
              | cons a suffix => simp [TimeModelSpec.decodeInstance, h₁, h₂, h₃] at h
              | nil =>
                simp [TimeModelSpec.decodeInstance, h₁, h₂, h₃] at h
                subst I
                have hm := readList_length _ h₃
                subst m
                have ht := (readList_exact (fun {_ _ _} => readConstraint_exact e)
                  cs tail []).mp h₃
                simp [TimeModelSpec.encodeInstance, readUnary_exact.mp h₁,
                  readUnary_exact.mp h₂, ht, List.append_assoc]
  · obtain ⟨n, cs⟩ := I
    rintro rfl
    simp [TimeModelSpec.encodeInstance, TimeModelSpec.decodeInstance, List.append_assoc,
      readUnary_encode, (readList_exact (fun {_ _ _} => readConstraint_exact e)
        cs _ []).mpr (List.append_nil _).symm]

@[simp] theorem decodeInstance_encode {L : Signature.{u}} (e : SymbolEnumeration L)
    (I : Instance L) : decodeInstance e (encodeInstance e I) = some I :=
  (decodeInstance_exact e _ I).mpr rfl

theorem encodeInstance_injective : TimeModelSpec.EncodeInjective.{u} := by
  intro L e I J h
  have heq := congrArg (decodeInstance e) h
  simpa only [decodeInstance_encode, Option.some.injEq] using heq

@[simp] theorem cspLanguage_empty {L : Signature.{u}} (e : SymbolEnumeration L)
    (D : Template.{u, v} L) : ¬ CspLanguage e D [] := by
  simp [CspLanguage, TimeModelSpec.decodeInstance]

@[simp] theorem cspLanguage_encode {L : Signature.{u}} (e : SymbolEnumeration L)
    (D : Template.{u, v} L) (I : Instance L) :
    CspLanguage e D (encodeInstance e I) ↔ I.Satisfiable D := by
  simp [CspLanguage]

@[simp] private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private theorem scope_length_bounds {n : Nat} (is : List (Fin n)) :
    is.length ≤ (is.flatMap fun i => unary i.val).length ∧
      (is.flatMap fun i => unary i.val).length ≤ n * is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, unary_length,
      Nat.mul_succ]
    have hi := i.isLt
    omega

private theorem constraint_length_bounds {L : Signature.{u}} (e : SymbolEnumeration L)
    {n : Nat} (cs : List (Constraint L n)) :
    let a := (cs.map fun c => L.arity c.1).sum
    a ≤ (cs.flatMap (encodeConstraint e)).length ∧
      (cs.flatMap (encodeConstraint e)).length ≤ Fintype.card L.Symbol * cs.length + n * a ∧
      a ≤ maxArity L * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hs := scope_length_bounds (List.ofFn c.2)
    rw [List.length_ofFn] at hs
    have hlabel := (e c.1).isLt
    have ha : L.arity c.1 ≤ maxArity L :=
      Finset.le_sup (f := L.arity) (Finset.mem_univ c.1)
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_cons,
      encodeConstraint, List.length_append, unary_length, Nat.mul_succ, Nat.mul_add] at ih ⊢
    omega

theorem encodeInstance_size : TimeModelSpec.EncodingSize.{u} := by
  intro L e I
  have h := constraint_length_bounds e I.constraints
  simp only [maxArity] at h
  simp only [TimeModelSpec.encodeInstance, TimeModelSpec.scopeEntries, List.length_append,
    List.length_cons, List.length_nil, unary_length, Nat.add_mul, Nat.one_mul]
  omega

private theorem splitPrefix_exact {n : Nat} {w x c : Word} :
    splitPrefix n w = some (x, c) ↔ x.length = n ∧ w = x ++ c := by
  induction n generalizing w x c with
  | zero => cases x <;> simp [splitPrefix, eq_comm]
  | succ n ih =>
    cases w with
    | nil =>
      cases x <;> simp [splitPrefix]
    | cons b w =>
      cases h : splitPrefix n w with
      | none =>
        simp only [splitPrefix, h, Option.map_none, reduceCtorEq, false_iff]
        rintro ⟨hlen, heq⟩
        cases x with
        | nil => simp at hlen
        | cons a x =>
          simp at hlen heq
          have := ih.mpr ⟨hlen, heq.2⟩
          rw [h] at this
          contradiction
      | some p =>
        obtain ⟨xs, cs⟩ := p
        obtain ⟨hlen, hw⟩ := ih.mp h
        subst n
        subst w
        simp only [splitPrefix, h, Option.map_some, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          simp
        · rintro ⟨h₁, h₂⟩
          cases x with
          | nil => simp at h₁
          | cons a x =>
            simp at h₁ h₂ ⊢
            obtain ⟨rfl, heq⟩ := h₂
            have hp : splitPrefix xs.length (xs ++ cs) = some (x, c) :=
              ih.mpr ⟨h₁, heq⟩
            simpa [h] using hp

theorem unpairWords_exact (w x c : Word) :
    unpairWords w = some (x, c) ↔ pairWords x c = w := by
  constructor
  · intro h
    cases h' : readUnary w with
    | none => simp [TimeModelSpec.unpairWords, h'] at h
    | some p =>
      obtain ⟨n, rest⟩ := p
      obtain ⟨rfl, rfl⟩ := splitPrefix_exact.mp (by simpa [TimeModelSpec.unpairWords, h'] using h)
      simpa [TimeModelSpec.pairWords, unary, List.append_assoc] using (readUnary_exact.mp h').symm
  · rintro rfl
    change TimeModelSpec.unpairWords (TimeModelSpec.pairWords x c) = some (x, c)
    rw [TimeModelSpec.unpairWords, show TimeModelSpec.pairWords x c = unary x.length ++ (x ++ c) by
      simp [TimeModelSpec.pairWords, unary, List.append_assoc], readUnary_encode]
    exact splitPrefix_exact.mpr ⟨rfl, rfl⟩

@[simp] theorem unpairWords_pair (x c : Word) : unpairWords (pairWords x c) = some (x, c) :=
  (unpairWords_exact _ x c).mpr rfl

theorem pairWords_length (x c : Word) : (pairWords x c).length = 2 * x.length + 1 + c.length := by
  simp [TimeModelSpec.pairWords]
  omega

theorem pairedCertificate_bound (q : Polynomial Nat) (w c : Word) (h : c.length ≤ q.eval w.length) :
    (pairWords w c).length ≤ 2 * w.length + 1 + q.eval w.length := by
  rw [pairWords_length]
  omega

@[simp] private theorem separatePair_cons (b : Bool) (x c : Word) :
    separatePair (b :: x, c) = true :: b :: separatePair (x, c) := rfl

@[simp] private theorem separatePair_nil (c : Word) :
    separatePair ([], c) = false :: c := rfl

theorem separatePair_length (x c : Word) :
    (separatePair (x, c)).length = 2 * x.length + 1 + c.length := by
  induction x with
  | nil => simp [Nat.add_comm]
  | cons b x ih => simp only [separatePair_cons, List.length_cons, ih]; omega

private theorem separatePair_eq {x x' c c' : Word} (h : separatePair (x, c) = separatePair (x', c')) :
    x = x' ∧ c = c' := by
  induction x generalizing x' with
  | nil =>
    cases x' with
    | nil => simpa using h
    | cons b x' => simp at h
  | cons b x ih =>
    cases x' with
    | nil => simp at h
    | cons b' x' =>
      simp only [separatePair_cons, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

theorem separatePair_injective : Function.Injective separatePair := by
  rintro ⟨x, c⟩ ⟨x', c'⟩ h
  exact Prod.ext (separatePair_eq h).1 (separatePair_eq h).2

theorem optionalPair_injective : Function.Injective optionalPair := by
  intro a b h
  cases a <;> cases b <;> simp [optionalPair, TimeModelSpec.optionalPair] at h ⊢
  exact separatePair_injective h

namespace PairMachine

private inductive Stack where
  | input | count | buffer | output
  deriving DecidableEq

private inductive Phase where
  | assemble | assembleCopy | assembleReverse | assembleLength
  | prefix | split | parseCopy | parseReverse
  | discardLength | discardBuffer
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .count, .buffer, .output}, by intro k; cases k <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.assemble, .assembleCopy, .assembleReverse, .assembleLength, .prefix, .split,
    .parseCopy, .parseReverse, .discardLength, .discardBuffer}, by intro p; cases p <;> simp⟩

private abbrev Stmt := Turing.TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)

open Turing.TM2.Stmt

private def jump (p : Phase) : Stmt := goto fun _ => p
private def finish : Stmt := load (fun _ => none) halt
private def bit (b : Option Bool) : Bool := b.getD false
private def popBit (k : Stack) (present empty : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present empty)

private def transfer (source dest : Stack) (again : Phase) (next : Stmt) : Stmt :=
  popBit source (push dest bit (jump again)) next

private def program : Phase → Stmt
  | .assemble =>
    popBit .input
      (branch bit
        (popBit .input (push .buffer bit (push .count (fun _ => true) (jump .assemble)))
          (jump .discardLength))
        (jump .assembleCopy))
      (jump .discardLength)
  | .assembleCopy => transfer .input .buffer .assembleCopy (jump .assembleReverse)
  | .assembleReverse =>
    transfer .buffer .output .assembleReverse (push .output (fun _ => false) (jump .assembleLength))
  | .assembleLength => transfer .count .output .assembleLength finish
  | .prefix =>
    popBit .input
      (branch bit (push .count (fun _ => true) (jump .prefix)) (jump .split))
      (jump .discardLength)
  | .split =>
    popBit .count
      (popBit .input (push .buffer (fun _ => true) (push .buffer bit (jump .split)))
        (jump .discardLength))
      (push .buffer (fun _ => false) (jump .parseCopy))
  | .parseCopy => transfer .input .buffer .parseCopy (jump .parseReverse)
  | .parseReverse =>
    transfer .buffer .output .parseReverse (push .output (fun _ => true) finish)
  | .discardLength => popBit .count (jump .discardLength) (jump .discardBuffer)
  | .discardBuffer => popBit .buffer (jump .discardBuffer) finish

private abbrev machine (start : Phase) : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Phase
  main := start
  σ := Option Bool
  initialState := none
  m := program

private abbrev Cfg := Turing.TM2.Cfg (fun _ : Stack => Bool) Phase (Option Bool)

private def stackContents (i n r o : Word) : Stack → Word
  | .input => i
  | .count => n
  | .buffer => r
  | .output => o

private def cfg (p : Option Phase) (v : Option Bool) (i n r o : Word) : Cfg :=
  ⟨p, v, stackContents i n r o⟩

private abbrev atPhase (p : Phase) := cfg (some p)
private abbrev halted (o : Word) := cfg none none [] [] [] o

@[simp] private theorem update_input (i n r o w : Word) :
    Function.update (stackContents i n r o) Stack.input w = stackContents w n r o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_count (i n r o w : Word) :
    Function.update (stackContents i n r o) Stack.count w = stackContents i w r o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_buffer (i n r o w : Word) :
    Function.update (stackContents i n r o) Stack.buffer w = stackContents i n w o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output (i n r o w : Word) :
    Function.update (stackContents i n r o) Stack.output w = stackContents i n r w := by
  funext k
  cases k <;> rfl

@[simp] private theorem stackContents_input (i n r o : Word) : stackContents i n r o .input = i := rfl
@[simp] private theorem stackContents_count (i n r o : Word) : stackContents i n r o .count = n := rfl
@[simp] private theorem stackContents_buffer (i n r o : Word) : stackContents i n r o .buffer = r := rfl
@[simp] private theorem stackContents_output (i n r o : Word) : stackContents i n r o .output = o := rfl

private abbrev step : Cfg → Option Cfg := Turing.TM2.step program

private def Runs (a b : Cfg) (t : Nat) : Prop := Nonempty (StateTransition.EvalsToInTime step a b t)

private theorem Runs.one {a b : Cfg} (h : step a = some b) : Runs a b 1 := by
  exact ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem Runs.thenRun {a b c : Cfg} {m n : Nat} (h : Runs a b m)
    (h' : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans step _ _ _ _ _ h h'⟩

private theorem Runs.weaken {a b : Cfg} {m n : Nat} (h : Runs a b m) (hmn : m ≤ n) :
    Runs a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩⟩

private theorem Runs.next {a b c : Cfg} {m n : Nat} (h : step a = some b)
    (hr : Runs b c m) (hn : 1 + m ≤ n) : Runs a c n :=
  ((Runs.one h).thenRun hr).weaken hn

-- The simplification lemmas above unfold each concrete transition and all four stack updates.
local macro "pair_step" : tactic =>
  `(tactic| simp [step, cfg, program, transfer, popBit, jump, finish, bit])

private theorem discardBuffer_run (r : Word) (v : Option Bool) :
    Runs (atPhase .discardBuffer v [] [] r []) (halted []) (r.length + 1) := by
  induction r generalizing v with
  | nil =>
    apply Runs.one
    pair_step
  | cons b r ih =>
    refine Runs.next (b := atPhase .discardBuffer (some b) [] [] r []) ?_ (ih _) ?_
    · pair_step
    · simp; omega

private theorem discardLength_run (n r : Word) (v : Option Bool) :
    Runs (atPhase .discardLength v [] n r []) (halted []) (n.length + r.length + 2) := by
  induction n generalizing v with
  | nil =>
    refine Runs.next (b := atPhase .discardBuffer none [] [] r []) ?_
      (discardBuffer_run r none) ?_
    · pair_step
    · simp; omega
  | cons b n ih =>
    refine Runs.next (b := atPhase .discardLength (some b) [] n r []) ?_ (ih _) ?_
    · pair_step
    · simp; omega

private theorem assembleLength_run (n o : Word) (v : Option Bool) :
    Runs (atPhase .assembleLength v [] n [] o) (halted (n.reverse ++ o)) (n.length + 1) := by
  induction n generalizing v o with
  | nil =>
    apply Runs.one
    pair_step
  | cons b n ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Runs.next (b := atPhase .assembleLength (some b) [] n [] (b :: o))
      ?_ (ih _ _) ?_
    · pair_step
    · simp; omega

private theorem assembleReverse_run (r n o : Word) (v : Option Bool) :
    Runs (atPhase .assembleReverse v [] n r o) (halted (n.reverse ++ false :: (r.reverse ++ o)))
      (r.length + n.length + 2) := by
  induction r generalizing o v with
  | nil =>
    simpa using Runs.next
      (a := atPhase .assembleReverse v [] n [] o)
      (b := atPhase .assembleLength none [] n [] (false :: o))
      (by pair_step) (assembleLength_run n (false :: o) none) (by omega)
  | cons b r ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Runs.next (b := atPhase .assembleReverse (some b) [] n r (b :: o))
      ?_ (ih _ _) ?_
    · pair_step
    · simp; omega

private theorem parseReverse_run (r o : Word) (v : Option Bool) :
    Runs (atPhase .parseReverse v [] [] r o) (halted (true :: (r.reverse ++ o))) (r.length + 1) := by
  induction r generalizing o v with
  | nil =>
    apply Runs.one
    pair_step
  | cons b r ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Runs.next (b := atPhase .parseReverse (some b) [] [] r (b :: o))
      ?_ (ih _ _) ?_
    · pair_step
    · simp; omega

private theorem assembleCopy_run (c n r : Word) (v : Option Bool) :
    Runs (atPhase .assembleCopy v c n r []) (atPhase .assembleReverse none [] n (c.reverse ++ r) [])
      (c.length + 1) := by
  induction c generalizing r v with
  | nil =>
    apply Runs.one
    pair_step
  | cons b c ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Runs.next (b := atPhase .assembleCopy (some b) c n (b :: r) []) ?_ (ih _ _) ?_
    · pair_step
    · simp; omega

private theorem parseCopy_run (c r : Word) (v : Option Bool) :
    Runs (atPhase .parseCopy v c [] r []) (atPhase .parseReverse none [] [] (c.reverse ++ r) [])
      (c.length + 1) := by
  induction c generalizing r v with
  | nil =>
    apply Runs.one
    pair_step
  | cons b c ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine Runs.next (b := atPhase .parseCopy (some b) c [] (b :: r) []) ?_ (ih _ _) ?_
    · pair_step
    · simp; omega


private theorem assemble_run (x c r : Word) (n : Nat) (v : Option Bool) :
    Runs (atPhase .assemble v (separatePair (x, c)) (List.replicate n true) r [])
      (halted (List.replicate (n + x.length) true ++ false :: (r.reverse ++ x ++ c)))
      (5 * x.length + 2 * c.length + n + r.length + 6) := by
  induction x generalizing r n v with
  | nil =>
    let count := List.replicate n true
    have hcopy := assembleCopy_run c count r (some false)
    have hrev := assembleReverse_run (c.reverse ++ r) count [] none
    have hrun := hcopy.thenRun hrev
    simp only [List.reverse_append, List.reverse_reverse, List.append_nil, List.reverse_replicate,
      List.length_append, List.length_reverse, List.length_replicate, count] at hrun
    simp only [separatePair_nil, List.length_nil, Nat.add_zero, Nat.mul_zero, Nat.zero_add,
      List.append_nil]
    refine Runs.next (b := atPhase .assembleCopy (some false) c (List.replicate n true) r [])
      ?_ hrun ?_
    · pair_step
    · omega
  | cons b x ih =>
    have hrun := ih (b :: r) (n + 1) (some b)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      at hrun ⊢
    rw [show n + (x.length + 1) = n + 1 + x.length by omega]
    simp only [separatePair_cons]
    refine Runs.next (b := atPhase .assemble (some b) (separatePair (x, c))
      (true :: List.replicate n true) (b :: r) []) ?_ hrun ?_
    · pair_step
    · omega

-- While reading the first component the reverse buffer stores the tagged bits
-- already read. Rejection discards all temporary data and returns the empty word.
private def parsedOutput (r : Word) : Option (Word × Word) → Word
  | none => []
  | some p => true :: (r.reverse ++ separatePair p)

private theorem split_run (n : Nat) (w r : Word) (v : Option Bool) :
    Runs (atPhase .split v w (List.replicate n true) r [])
      (halted (parsedOutput r (splitPrefix n w))) (5 * w.length + 2 * n + r.length + 6) := by
  induction n generalizing w r v with
  | zero =>
    have hcopy := parseCopy_run w (false :: r) none
    have hrev := parseReverse_run (w.reverse ++ false :: r) [] none
    have hrun := hcopy.thenRun hrev
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.append_nil, List.length_append, List.length_reverse,
      List.length_cons] at hrun
    simp only [List.replicate_zero, splitPrefix, parsedOutput, separatePair_nil]
    refine Runs.next (b := atPhase .parseCopy none w [] (false :: r) []) ?_ hrun (by omega)
    pair_step
  | succ n ih =>
    cases w with
    | nil =>
      have hr := discardLength_run (List.replicate n true) r none
      simp only [List.length_replicate] at hr
      simp only [List.replicate_succ, splitPrefix, parsedOutput, List.length_nil]
      refine Runs.next (b := atPhase .discardLength none [] (List.replicate n true) r [])
        ?_ hr (by omega)
      pair_step
    | cons b w =>
      have hr := ih w (b :: true :: r) (some b)
      have houtput :
          parsedOutput (b :: true :: r) (splitPrefix n w) =
            parsedOutput r (splitPrefix (n + 1) (b :: w)) := by
        cases h : splitPrefix n w with
        | none => simp [splitPrefix, h, parsedOutput]
        | some p =>
          obtain ⟨x, c⟩ := p
          simp [splitPrefix, h, parsedOutput, List.reverse_cons, List.append_assoc]
      rw [houtput] at hr
      simp only [List.replicate_succ, List.length_cons]
      refine Runs.next (b := atPhase .split (some b) w (List.replicate n true)
        (b :: true :: r) []) ?_ hr (by simp only [List.length_cons]; omega)
      pair_step

private def parseWithCount (n : Nat) (w : Word) : Option (Word × Word) := do
  let (len, rest) ← readUnary w
  splitPrefix (len + n) rest

private theorem prefix_run (w : Word) (n : Nat) (v : Option Bool) :
    Runs (atPhase .prefix v w (List.replicate n true) [] [])
      (halted (optionalPair (parseWithCount n w))) (8 * w.length + 2 * n + 10) := by
  induction w generalizing n v with
  | nil =>
    simp only [parseWithCount, readUnary, optionalPair]
    have hr := discardLength_run (List.replicate n true) [] none
    simp only [List.length_replicate, List.length_nil] at hr
    refine Runs.next (b := atPhase .discardLength none [] (List.replicate n true) [] [])
      ?_ hr (by simp only [List.length_nil]; omega)
    pair_step
  | cons b w ih =>
    cases b
    · have heq : parsedOutput [] (splitPrefix n w) =
          optionalPair (parseWithCount n (false :: w)) := by
        cases h : splitPrefix n w <;>
          simp [parseWithCount, readUnary, h, parsedOutput, TimeModelSpec.optionalPair]
      have hr := split_run n w [] (some false)
      rw [heq] at hr
      refine Runs.next (b := atPhase .split (some false) w (List.replicate n true) [] [])
        ?_ hr (by simp only [List.length_cons, List.length_nil]; omega)
      pair_step
    · have heq : parseWithCount (n + 1) w = parseWithCount n (true :: w) := by
        cases h : readUnary w with
        | none => simp [parseWithCount, readUnary, h]
        | some p =>
          obtain ⟨m, rest⟩ := p
          simp [parseWithCount, readUnary, h, Nat.add_left_comm, Nat.add_comm]
      have hr := ih (n + 1) (some true)
      rw [heq] at hr
      refine Runs.next (b := atPhase .prefix (some true) w (true :: List.replicate n true) [] [])
        ?_ hr ?_
      · pair_step
      · simp only [List.length_cons]; omega

private theorem init_eq (p : Phase) (w : Word) :
    Turing.initList (machine p) w = atPhase p none w [] [] [] := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (p : Phase) (w : Word) :
    Turing.haltList (machine p) w = halted w := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem polyTime_of_runs {α β : Type} (ea : α → Word) (eb : β → Word)
    (f : α → β) (p : Phase) (bound : Polynomial Nat)
    (h : ∀ a, Runs (atPhase p none (ea a) [] [] []) (halted (eb (f a)))
      (bound.eval (ea a).length)) :
    PolyTime ea eb f := by
  let m : Turing.TM2ComputableInPolyTime ea eb f := {
    tm := machine p
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun a => by
      change StateTransition.EvalsToInTime step
        (Turing.initList (machine p) ((ea a).map id))
        (some (Turing.haltList (machine p) ((eb (f a)).map id))) _
      simp only [List.map_id_fun]
      rw [init_eq, halt_eq]
      exact Classical.choice (h a)
  }
  have finiteStacks : Nonempty (∀ k, Fintype ((machine p).Γ k)) := by
    change Nonempty (Stack → Fintype Bool)
    exact ⟨fun _ => inferInstance⟩
  exact ⟨m, finiteStacks⟩

theorem assembly_time : TimeModelSpec.PairAssemblyTime := by
  refine polyTime_of_runs separatePair id (fun p => pairWords p.1 p.2)
    .assemble (8 * Polynomial.X + 10) ?_
  rintro ⟨x, c⟩
  have hr := assemble_run x c [] 0 none
  simp only [Nat.zero_add, Nat.add_zero, List.reverse_nil, List.nil_append, List.length_nil,
    List.replicate_zero] at hr
  simp only [TimeModelSpec.pairWords, id_eq, List.append_assoc, List.singleton_append]
  apply Runs.weaken hr
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_ofNat, separatePair_length]
  omega

theorem parsing_time : TimeModelSpec.PairParsingTime := by
  refine polyTime_of_runs id optionalPair unpairWords .prefix (8 * Polynomial.X + 10) ?_
  intro w
  have heq : parseWithCount 0 w = unpairWords w := by
    cases h : readUnary w with
    | none => simp [parseWithCount, TimeModelSpec.unpairWords, h]
    | some p => obtain ⟨m, rest⟩ := p; simp [parseWithCount, TimeModelSpec.unpairWords, h]
  simpa [heq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    using prefix_run w 0 none

end PairMachine

theorem pairWords_polyTime : PolyTime separatePair id (fun p => pairWords p.1 p.2) :=
  PairMachine.assembly_time

theorem unpairWords_polyTime : PolyTime id optionalPair unpairWords :=
  PairMachine.parsing_time

end TopicsUA.CSP
