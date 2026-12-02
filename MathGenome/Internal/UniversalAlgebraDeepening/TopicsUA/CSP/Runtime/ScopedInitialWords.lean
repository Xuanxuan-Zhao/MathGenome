import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ScopedInitialWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

/-!
# Initial equations from bounded quotient tables

The tag 6 machine reads and validates the ambient prime blocks. It scans each
selection mask and records which rows of its bounded local shape occur. The
finite control stores the ordered equation list for each possible row set.
A second scan of the ambient labels and mask inserts zero coefficients at
unselected coordinates of each equation's prime block.

The stack program certificates count TM2 transitions on every input bit word.
The finalizer emits the total equation count after the last scope is validated.
-/

namespace TopicsUA.CSP.Runtime.ScopedInitialWords

open ScopedInitialWordsSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec UniversalAlgebra
open TimeModelSpec (unary readUnary readIndex readTuple readList)


section TypedCodec

open private readUnary_exact readList_exact readList_length readIndex_exact readTuple_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev Reader (α : Type) := Word → Option (α × Word)

private def readCounted {α : Type} (reader : Reader α) : Reader (List α) := fun w => do
  let (n, rest) ← readUnary w
  readList reader n rest

private theorem readCounted_exact {α : Type} {read : Reader α} {write : α → Word}
    (hread : ∀ {w a rest}, read w = some (a, rest) ↔ w = write a ++ rest)
    {w rest : Word} {as : List α} :
    readCounted read w = some (as, rest) ↔ w = encodeList write as ++ rest := by
  constructor
  · intro h
    unfold readCounted at h
    cases hu : readUnary w with
    | none => simp [hu] at h
    | some v =>
      obtain ⟨n, mid⟩ := v
      have hr : readList read n mid = some (as, rest) := by simpa [hu] using h
      have hn := readList_length read hr
      subst n
      rw [readUnary_exact.mp hu, (readList_exact @hread as mid rest).mp hr]
      exact (List.append_assoc _ _ _).symm
  · rintro rfl
    have hu : readUnary (encodeList write as ++ rest) =
        some (as.length, as.flatMap write ++ rest) := by
      apply readUnary_exact.mpr
      simp [encodeList, List.append_assoc]
    simpa [readCounted, hu] using
      (readList_exact @hread as (as.flatMap write ++ rest) rest).mpr rfl


private abbrev primeOrder (P : PrimeSpace) := (Finset.univ : Finset P.primes).sort
end TypedCodec

open private readUnary_exact readList_exact readList_length readIndex_exact readTuple_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def shape (P : PrimeSpace) : List (Nat × Nat) :=
  (primeOrder P).map fun p => (p.val, P.dimension p)

private def readShapeEntry : Reader (Nat × Nat) := fun w => do
  let (p, mid) ← readUnary w
  let (d, tail) ← readUnary mid
  pure ((p, d), tail)

private def encodeShapeEntry (r : Nat × Nat) : Word := unary r.1 ++ unary r.2

private theorem readShapeEntry_exact {w tail : Word} {r : Nat × Nat} :
    readShapeEntry w = some (r, tail) ↔ w = encodeShapeEntry r ++ tail := by
  obtain ⟨p, d⟩ := r
  simp only [readShapeEntry, encodeShapeEntry, bind, Option.bind_eq_some_iff,
    List.append_assoc]
  constructor
  · rintro ⟨⟨q, mid⟩, hq, ⟨e, fin⟩, he, h⟩
    change some ((q, e), fin) = some ((p, d), tail) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    change readUnary mid = some (e, fin) at he
    rw [readUnary_exact.mp hq, readUnary_exact.mp he]
  · intro h
    exact ⟨(p, unary d ++ tail), readUnary_exact.mpr h,
      (d, tail), readUnary_exact.mpr rfl, rfl⟩

private theorem encodeSpace_shape (P : PrimeSpace) :
    encodeSpace P = encodeList encodeShapeEntry (shape P) := by
  simp only [encodeSpace, encodeList, shape, List.length_map, List.flatMap_map]
  rfl

private def shapePrimes (ds : List (Nat × Nat)) : Finset Nat := (ds.map Prod.fst).toFinset

private def shapeDimension (ds : List (Nat × Nat)) (p : Nat) : Nat :=
  ((ds.find? fun r => r.1 == p).map Prod.snd).getD 0

private def spaceFromShape (ds : List (Nat × Nat))
    (h : ∀ p ∈ shapePrimes ds, Nat.Prime p) : PrimeSpace :=
  ⟨shapePrimes ds, h, fun p => shapeDimension ds p.val⟩

private theorem unaryLength (n : Nat) : (unary n).length = n + 1 := by simp [unary]
namespace StackProgram

/-- Basic constant-time actions. A move preserves the top bit and reverses
the direction of a stream when repeated. -/
private inductive Action (K : Type)
  | skip | push (stack : K) (bit : Bool) | pop (stack : K)
  | move (source dest : K)

private inductive Code (K : Type)
  | action (a : Action K)
  | seq (a b : Code K)
  | test (k : K) (accept : Option Bool → Bool) (yes no : Code K)
  | loop (k : K) (accept : Option Bool → Bool) (body : Code K)

variable {K : Type} [DecidableEq K]

private abbrev Store (K : Type) := K → Word
private abbrev Stmt (K Λ : Type) := Turing.TM2.Stmt (fun _ : K => Bool) Λ (Option Bool)
private abbrev Config (K Λ : Type) := Turing.TM2.Cfg (fun _ : K => Bool) Λ (Option Bool)

open Turing.TM2.Stmt

private def Action.perform : Action K → Store K → Store K
  | .skip, s => s
  | .push k b, s => Function.update s k (b :: s k)
  | .pop k, s => Function.update s k (s k).tail
  | .move k j, s =>
    match s k with
    | [] => s
    | b :: rest =>
      let next := Function.update s k rest
      Function.update next j (b :: next j)

private def jump {Λ : Type} (dest : Λ) : Stmt K Λ :=
  load (fun _ => none) (goto fun _ => dest)

private def Action.compile {Λ : Type} (dest : Λ) : Action K → Stmt K Λ
  | .skip => jump dest
  | .push k b => Turing.TM2.Stmt.push k (fun _ => b) (jump dest)
  | .pop k => Turing.TM2.Stmt.pop k (fun _ _ => none) (jump dest)
  | .move k j => Turing.TM2.Stmt.pop k (fun _ b => b)
    (branch Option.isSome (Turing.TM2.Stmt.push j (fun b => b.getD false) (jump dest)) (jump dest))

private def atLabel {Λ : Type} (l : Λ) (s : Store K) : Config K Λ := ⟨some l, none, s⟩

private theorem Action.compile_perform {Λ : Type} (dest : Λ) (a : Action K) (s : Store K) :
    Turing.TM2.stepAux (a.compile dest) none s = atLabel dest (a.perform s) := by
  cases a with
  | skip | push | pop => rfl
  | move k j =>
    cases h : s k with
    | nil =>
      have he : Function.update s k [] = s := by rw [← h, Function.update_eq_self]
      simp [Action.compile, Action.perform, atLabel, h, he, jump]
    | cons b tail => simp [Action.compile, Action.perform, atLabel, h, jump]

private def Code.Label : Code K → Type
  | .action _ => Unit
  | .seq a b => a.Label ⊕ b.Label
  | .test _ _ a b => Option (a.Label ⊕ b.Label)
  | .loop _ _ body => Option body.Label

@[instance_reducible] private def Code.finiteLabels : (c : Code K) → Fintype c.Label
  | .action _ => inferInstanceAs (Fintype Unit)
  | .seq a b =>
    letI := a.finiteLabels
    letI := b.finiteLabels
    inferInstanceAs (Fintype (a.Label ⊕ b.Label))
  | .test _ _ a b =>
    letI := a.finiteLabels
    letI := b.finiteLabels
    inferInstanceAs (Fintype (Option (a.Label ⊕ b.Label)))
  | .loop _ _ body =>
    letI := body.finiteLabels
    inferInstanceAs (Fintype (Option body.Label))

private def Code.entry : (c : Code K) → c.Label
  | .action _ => ()
  | .seq a _ => Sum.inl a.entry
  | .test .. | .loop .. => none

private def Code.instruction {Λ : Type} :
    (c : Code K) → (c.Label → Λ) → Λ → c.Label → Stmt K Λ
  | .action a, _, done, _ => a.compile done
  | .seq a b, loc, _, .inl l =>
    a.instruction (loc ∘ Sum.inl) (loc (.inr b.entry)) l
  | .seq _ b, loc, done, .inr l =>
    b.instruction (loc ∘ Sum.inr) done l
  | .test k f a b, loc, _, none =>
    peek k (fun _ bit => bit)
      (branch f (jump (loc (some (.inl a.entry)))) (jump (loc (some (.inr b.entry)))))
  | .test _ _ a _, loc, done, some (.inl l) =>
    a.instruction (fun i => loc (some (.inl i))) done l
  | .test _ _ _ b, loc, done, some (.inr l) =>
    b.instruction (fun i => loc (some (.inr i))) done l
  | .loop k f body, loc, done, none =>
    peek k (fun _ bit => bit) (branch f (jump (loc (some body.entry))) (jump done))
  | .loop _ _ body, loc, _, some l =>
    body.instruction (loc ∘ some) (loc none) l

/-- Store semantics with the exact number of compiled transitions before
the continuation label is reached. Each test, including a loop exit, costs
one transition. -/
private inductive Code.Runs : Code K → Store K → Store K → Nat → Prop
  | action (a : Action K) (s : Store K) : Runs (.action a) s (a.perform s) 1
  | seq {a b : Code K} {s t u : Store K} {m n : Nat} :
    Runs a s t m → Runs b t u n → Runs (.seq a b) s u (m + n)
  | yes {k : K} {f : Option Bool → Bool} {a b : Code K} {s t : Store K} {n : Nat} :
    f (s k).head? = true → Runs a s t n → Runs (.test k f a b) s t (1 + n)
  | no {k : K} {f : Option Bool → Bool} {a b : Code K} {s t : Store K} {n : Nat} :
    f (s k).head? = false → Runs b s t n → Runs (.test k f a b) s t (1 + n)
  | stop {k : K} {f : Option Bool → Bool} {body : Code K} {s : Store K} :
    f (s k).head? = false → Runs (.loop k f body) s s 1
  | again {k : K} {f : Option Bool → Bool} {body : Code K} {s t u : Store K} {m n : Nat} :
    f (s k).head? = true → Runs body s t m → Runs (.loop k f body) t u n →
      Runs (.loop k f body) s u (1 + m + n)

private abbrev Reaches {Λ : Type} (program : Λ → Stmt K Λ) (x y : Config K Λ) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program) x (some y) n)

private theorem reaches_one {Λ : Type} {program : Λ → Stmt K Λ} {x y : Config K Λ}
    (h : Turing.TM2.step program x = some y) : Reaches program x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem reaches_seq {Λ : Type} {program : Λ → Stmt K Λ} {x y z : Config K Λ}
    {m n : Nat} (h : Reaches program x y m) (j : Reaches program y z n) :
    Reaches program x z (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans (Turing.TM2.step program) _ _ _ _ _ h j⟩

private theorem Code.Runs.sound {Λ : Type} {c : Code K} {s t : Store K} {n : Nat}
    (h : c.Runs s t n) (program : Λ → Stmt K Λ) (loc : c.Label → Λ) (done : Λ)
    (cover : ∀ l, program (loc l) = c.instruction loc done l) :
    Reaches program (atLabel (loc c.entry) s) (atLabel done t) n := by
  induction h generalizing done with
  | action a s =>
    apply reaches_one
    simp only [atLabel, Turing.TM2.step, cover, Code.instruction]
    rw [Action.compile_perform]
    rfl
  | @seq a b s t u m n h₁ h₂ ih₁ ih₂ =>
    exact reaches_seq
      (ih₁ (loc ∘ Sum.inl) (loc (.inr b.entry)) (fun l => cover (.inl l)))
      (ih₂ (loc ∘ Sum.inr) done (fun l => cover (.inr l)))
  | @yes k f a b s t n he hr ih =>
    apply reaches_seq _ (ih (fun l => loc (some (.inl l))) done (fun l => cover (some (.inl l))))
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
  | @no k f a b s t n he hr ih =>
    apply reaches_seq _ (ih (fun l => loc (some (.inr l))) done (fun l => cover (some (.inr l))))
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
  | stop he =>
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
  | @again k f body s t u m n he hb hr ihb ihr =>
    have hh := ihb (loc ∘ some) (loc none) (fun l => cover (some l))
    refine reaches_seq (reaches_seq ?_ hh) (ihr loc done cover)
    apply reaches_one
    simp [atLabel, Code.entry, Code.instruction, cover none, he, jump]
    rfl

private def Code.wholeProgram (c : Code K) : Option c.Label → Stmt K (Option c.Label)
  | none => halt
  | some l => c.instruction some none l

private def Code.machine [Fintype K] (c : Code K) (input output : K) : Turing.FinTM2 :=
  letI := c.finiteLabels
  { K := K
    k₀ := input
    k₁ := output
    Γ _ := Bool
    Λ := Option c.Label
    main := some c.entry
    σ := Option Bool
    initialState := none
    m := c.wholeProgram }

private def only (k : K) (w : Word) : Store K := fun j => if j = k then w else []

/-- Turn stack runs with a uniform length bound into the required finite
alphabet, canonical halting TM2 certificate. -/
private theorem Code.polyTime [Fintype K] {α β : Type} (c : Code K) (input output : K)
    (encoded : α → Word) (result : β → Word) (f : α → β) (bound : Polynomial Nat)
    (runs : ∀ a, ∃ n, n + 1 ≤ bound.eval (encoded a).length ∧
      c.Runs (only input (encoded a)) (only output (result (f a))) n) :
    TimeModelSpec.polyTime encoded result f := by
  let tm : Turing.TM2ComputableInPolyTime encoded result f := {
    tm := c.machine input output
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun a => by
      change Turing.TM2OutputsInTime (c.machine input output) ((encoded a).map id)
        (some ((result (f a)).map id)) (bound.eval (encoded a).length)
      simp only [List.map_id_fun]
      exact Classical.choice (by
        obtain ⟨n, hbound, hrun⟩ := runs a
        have hs := hrun.sound c.wholeProgram some none (fun _ => rfl)
        have hl : Reaches c.wholeProgram (atLabel none (only output (result (f a))))
            ⟨none, none, only output (result (f a))⟩ 1 := reaches_one rfl
        obtain ⟨h⟩ := reaches_seq hs hl
        unfold Turing.TM2OutputsInTime
        simp only [Option.map_some]
        exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hbound⟩⟩)
  }
  have hf : Nonempty (∀ k, Fintype ((c.machine input output).Γ k)) := by
    change Nonempty (K → Fintype Bool)
    exact ⟨fun _ => inferInstance⟩
  exact ⟨tm, hf⟩


/-- Move the true prefix from the input stack to a unary tally. -/
private def scanOnes (input tally : K) : Code K :=
  .loop input (· == some true) (.action (.move input tally))

private theorem scanOnes_run (input tally : K) (hne : input ≠ tally)
    (s : Store K) (n : Nat) (tail : Word) (hstop : tail.head? ≠ some true) :
    (scanOnes input tally).Runs (Function.update s input (List.replicate n true ++ tail))
      (Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally))
      (2 * n + 1) := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    have he : Function.update (Function.update s input tail) tally (s tally) =
        Function.update s input tail := by
      apply Function.update_eq_self_iff.mpr
      simp [Function.update_of_ne hne.symm]
    rw [he]
    apply Code.Runs.stop
    simp [hstop]
  | succ n ih =>
    let w := List.replicate n true ++ tail
    let u := Function.update s tally (true :: s tally)
    have hstep : (Action.move input tally).perform (Function.update s input
        (List.replicate (n + 1) true ++ tail)) = Function.update u input w := by
      simp only [Action.perform, Function.update_self, List.replicate_succ,
        List.cons_append, Function.update_idem]
      simp only [Function.update_of_ne hne.symm]
      rw [Function.update_comm hne]
    have hfirst := Code.Runs.action (Action.move input tally)
      (Function.update s input (List.replicate (n + 1) true ++ tail))
    rw [hstep] at hfirst
    have hnext := ih u
    have hout :
        Function.update (Function.update u input tail) tally (List.replicate n true ++ u tally) =
          Function.update (Function.update s input tail) tally
            (List.replicate (n + 1) true ++ s tally) := by
      funext j
      by_cases hj : j = tally
      · subst j
        simp [u, List.replicate_succ', List.append_assoc]
      · by_cases hi : j = input
        · subst j
          simp [u, Function.update_of_ne hne]
        · simp [u, Function.update_of_ne hj, Function.update_of_ne hi]
    rw [hout] at hnext
    have h := Code.Runs.again (k := input) (f := (· == some true)) (by
      simp [List.replicate_succ]) hfirst hnext
    have ht : 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 := by omega
    rw [ht] at h
    exact h

/-- Remove all bits from one stack. -/
private def clearStack (k : K) : Code K :=
  .loop k Option.isSome (.action (.pop k))

private theorem clearStack_run (k : K) (s : Store K) :
    (clearStack k).Runs s (Function.update s k []) (2 * (s k).length + 1) := by
  have run (w : Word) (s : Store K) :
      (clearStack k).Runs (Function.update s k w) (Function.update s k [])
        (2 * w.length + 1) := by
    induction w with
    | nil =>
      simpa [clearStack] using (Code.Runs.stop (body := .action (.pop k))
        (k := k) (f := Option.isSome) (s := Function.update s k []) (by simp))
    | cons b w ih =>
      have hpop := Code.Runs.action (.pop k) (Function.update s k (b :: w))
      simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hpop
      have hr := Code.Runs.again (k := k) (f := Option.isSome) (by simp) hpop ih
      convert hr using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  simpa using run (s k) s

/-- Transfer a stack onto another one, reversing the transferred prefix. -/
private def moveStack (source dest : K) : Code K :=
  .loop source Option.isSome (.action (.move source dest))

private theorem moveStack_run (source dest : K) (hne : source ≠ dest) (s : Store K) :
    (moveStack source dest).Runs s
      (Function.update (Function.update s source []) dest ((s source).reverse ++ s dest))
      (2 * (s source).length + 1) := by
  have run (w : Word) (s : Store K) :
      (moveStack source dest).Runs (Function.update s source w)
        (Function.update (Function.update s source []) dest (w.reverse ++ s dest))
        (2 * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have hs : Function.update (Function.update s source []) dest ([] ++ s dest) =
          Function.update s source [] := by
        rw [List.nil_append, ← Function.update_of_ne hne.symm _ s, Function.update_eq_self]
      simp only [List.reverse_nil, hs, List.length_nil, Nat.mul_zero, Nat.zero_add]
      exact Code.Runs.stop (by simp)
    | cons b w ih =>
      let t := Function.update s dest (b :: s dest)
      have hmove := Code.Runs.action (.move source dest) (Function.update s source (b :: w))
      simp only [Action.perform, Function.update_self, Function.update_idem,
        Function.update_of_ne hne.symm] at hmove
      rw [Function.update_comm hne] at hmove
      have ho : Function.update (Function.update t source []) dest (w.reverse ++ t dest) =
          Function.update (Function.update s source []) dest ((b :: w).reverse ++ s dest) := by
        have htd : t dest = b :: s dest := by simp [t]
        rw [htd, List.reverse_cons, List.append_assoc]
        simp only [List.singleton_append, t]
        rw [Function.update_comm hne.symm _ [] s, Function.update_idem]
      have hr := Code.Runs.again (k := source) (f := Option.isSome) (by simp) hmove (ih t)
      rw [ho] at hr
      convert hr using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  have hr := run (s source) s
  rw [Function.update_eq_self] at hr
  exact hr

/-- Copy the source prefix to two distinct stacks in reverse order and clear
the source. This is also the second pass of an order-preserving copy. -/
private def duplicateStack (source left right : K) : Code K :=
  .loop source Option.isSome
    (.seq (.test source (· == some true) (.action (.push left true))
      (.action (.push left false))) (.action (.move source right)))

private theorem duplicateStack_run (source left right : K)
    (hsl : source ≠ left) (hsr : source ≠ right) (hlr : left ≠ right) (s : Store K) :
    (duplicateStack source left right).Runs s
      (Function.update (Function.update (Function.update s source []) left
        ((s source).reverse ++ s left)) right ((s source).reverse ++ s right))
      (4 * (s source).length + 1) := by
  have run (w : Word) (s : Store K) :
      (duplicateStack source left right).Runs (Function.update s source w)
        (Function.update (Function.update (Function.update s source []) left
          (w.reverse ++ s left)) right (w.reverse ++ s right))
        (4 * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have hleft : Function.update s source [] left = s left := Function.update_of_ne hsl.symm _ _
      have hright : Function.update s source [] right = s right := Function.update_of_ne hsr.symm _ _
      simp only [List.reverse_nil, List.nil_append, ← hleft, ← hright, Function.update_eq_self,
        List.length_nil, Nat.mul_zero, Nat.zero_add]
      exact Code.Runs.stop (by simp)
    | cons b w ih =>
      let t := Function.update (Function.update s left (b :: s left)) right (b :: s right)
      let u := Function.update s source (b :: w)
      let v := Function.update u left (b :: s left)
      have hp : (Code.test source (· == some true) (.action (.push left true))
          (.action (.push left false))).Runs u v 2 := by
        have hpush := Code.Runs.action (.push left b) u
        have huv : u left = s left := Function.update_of_ne hsl.symm _ _
        simp only [Action.perform, huv] at hpush
        cases b with
        | false => exact Code.Runs.no (by simp [u]) hpush
        | true => exact Code.Runs.yes (by simp [u]) hpush
      have hm := Code.Runs.action (.move source right) v
      have hmv : (Action.move source right).perform v = Function.update t source w := by
        simp only [Action.perform, v, u, t, Function.update_of_ne hsl, Function.update_self,
          Function.update_idem, Function.update_of_ne hsr.symm, Function.update_of_ne hlr.symm]
        funext j
        by_cases h : j = source
        · subst j
          simp [hsr, hsl]
        · by_cases h' : j = left
          · subst j
            simp [hlr, h, hsl]
          · by_cases h'' : j = right
            · subst j
              simp [h, h', hsr, hlr]
            · simp [h, h', h'']
      rw [hmv] at hm
      have ho :
          Function.update (Function.update (Function.update t source []) left
            (w.reverse ++ t left)) right (w.reverse ++ t right) =
          Function.update (Function.update (Function.update s source []) left
            ((b :: w).reverse ++ s left)) right ((b :: w).reverse ++ s right) := by
        have htl : t left = b :: s left := by simp [t, hlr]
        have htr : t right = b :: s right := by simp [t]
        rw [htl, htr, List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append, t]
        funext j
        by_cases h : j = source
        · subst j
          simp [hsr, hsl]
        · by_cases h' : j = left
          · subst j
            simp [hlr, h, hsl]
          · by_cases h'' : j = right
            · subst j
              simp [h, h', hsr, hlr]
            · simp [h, h', h'']
      have hr := Code.Runs.again (k := source) (f := Option.isSome) (by simp [u])
        (Code.Runs.seq hp hm) (ih t)
      rw [ho] at hr
      convert hr using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  have hr := run (s source) s
  rw [Function.update_eq_self] at hr
  exact hr

/-- Copy a word onto another stack in its existing order, preserving the
source and leaving the scratch stack empty. -/
private def copyStack (source dest scratch : K) : Code K :=
  .seq (moveStack source scratch) (duplicateStack scratch source dest)

private theorem copyStack_run (source dest scratch : K)
    (hsd : source ≠ dest) (hss : source ≠ scratch) (hds : dest ≠ scratch) (s : Store K)
    (hempty : s scratch = []) :
    (copyStack source dest scratch).Runs s
      (Function.update s dest (s source ++ s dest)) (6 * (s source).length + 2) := by
  let t := Function.update (Function.update s source []) scratch ((s source).reverse ++ s scratch)
  have hfirst := moveStack_run source scratch hss s
  have hsecond := duplicateStack_run scratch source dest hss.symm hds.symm hsd t
  have hts : t scratch = (s source).reverse := by simp [t, hempty]
  have hsrc : t source = [] := by simp [t, hss]
  have hdest : t dest = s dest := by simp [t, hds, hsd.symm]
  rw [hts, hsrc, hdest, List.reverse_reverse, List.append_nil, List.length_reverse] at hsecond
  have hrest : Function.update (Function.update t scratch []) source (s source) = s := by
    funext j
    by_cases hj : j = source
    · subst j
      simp
    · by_cases hj' : j = scratch
      · subst j
        simp [hempty, hss.symm]
      · simp [t, hj, hj']
  rw [hrest] at hsecond
  have hr := Code.Runs.seq hfirst hsecond
  convert hr using 1 <;> first | rfl | omega

/-- Pop one true token before each iteration. The first non-true bit is
retained, so the counter may be followed by another record. -/
private def repeatOnes (k : K) (body : Code K) : Code K :=
  .loop k (· == some true) (.seq (.action (.pop k)) body)

private theorem repeatOnes_run (k : K) (body : Code K) (n B : Nat)
    (tail : Word) (htail : tail.head? ≠ some true) (s : Nat → Store K)
    (hbody : ∀ j < n, ∃ steps ≤ B,
      body.Runs (Function.update (s (j + 1)) k (List.replicate j true ++ tail))
        (Function.update (s j) k (List.replicate j true ++ tail)) steps) :
    ∃ steps ≤ (B + 2) * n + 1,
      (repeatOnes k body).Runs
        (Function.update (s n) k (List.replicate n true ++ tail))
        (Function.update (s 0) k tail) steps := by
  induction n with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    simp only [List.replicate_zero, List.nil_append]
    exact Code.Runs.stop (by simp [htail])
  | succ n ih =>
    obtain ⟨i, hi, hfirst⟩ := hbody n (Nat.lt_succ_self n)
    obtain ⟨j, hj, hrest⟩ := ih (fun k hk => hbody k (by omega))
    have hpop := Code.Runs.action (.pop k)
      (Function.update (s (n + 1)) k (List.replicate (n + 1) true ++ tail))
    simp only [Action.perform, Function.update_self, List.replicate_succ,
      List.cons_append, List.tail_cons, Function.update_idem] at hpop
    refine ⟨1 + (1 + i) + j, ?_, Code.Runs.again ?_ (Code.Runs.seq hpop hfirst) hrest⟩
    · rw [Nat.mul_succ]
      omega
    · simp [List.replicate_succ]


/-- Cancel one token from each tally while both are nonempty. The temporary
guard avoids destroying a residual tally. -/
private def cancelLoop (left right guard : K) : Code K :=
  .loop guard (· == some true)
    (.test left Option.isSome
      (.test right Option.isSome
        (.seq (.action (.pop left)) (.action (.pop right))) (.action (.pop guard)))
      (.action (.pop guard)))

private def cancelOnes (left right guard : K) : Code K :=
  .seq (.action (.push guard true)) (cancelLoop left right guard)

private def tallyPair (s : Store K) (left right : K) (a b : Nat) : Store K :=
  Function.update (Function.update s left (List.replicate a true)) right (List.replicate b true)

private theorem cancelOnes_run (left right guard : K)
    (hlr : left ≠ right) (hlg : left ≠ guard) (hrg : right ≠ guard)
    (s : Store K) (hg : (s guard).head? ≠ some true) (a b : Nat) :
    ∃ steps ≤ 5 * min a b + 6,
      (cancelOnes left right guard).Runs (tallyPair s left right a b)
        (tallyPair s left right (a - b) (b - a)) steps := by
  let pair := tallyPair s left right
  let start := fun a b => Function.update (pair a b) guard (true :: s guard)
  have hleft (a b : Nat) : start a b left = List.replicate a true := by
    simp [start, pair, tallyPair, hlr, hlg]
  have hright (a b : Nat) : start a b right = List.replicate b true := by
    simp [start, pair, tallyPair, hrg]
  have hguard (a b : Nat) : pair a b guard = s guard := by
    simp [pair, tallyPair, hlg.symm, hrg.symm]
  have hguardTop (a b : Nat) : ((start a b guard).head? == some true) = true := by simp [start]
  have hpopGuard (a b : Nat) : (Action.pop guard).perform (start a b) = pair a b := by
    simp [Action.perform, start, ← hguard a b, Function.update_eq_self]
  have hstop (a b : Nat) : (cancelLoop left right guard).Runs (pair a b) (pair a b) 1 :=
    Code.Runs.stop (by simp [hguard, hg])
  have hloop (a b : Nat) : ∃ steps ≤ 5 * min a b + 5,
      (cancelLoop left right guard).Runs (start a b)
        (pair (a - b) (b - a)) steps := by
    induction a generalizing b with
    | zero =>
      have hp := Code.Runs.action (.pop guard) (start 0 b)
      rw [hpopGuard] at hp
      have htest := Code.Runs.no (f := Option.isSome) (k := left)
        (a := .test right Option.isSome (.seq (.action (.pop left)) (.action (.pop right)))
          (.action (.pop guard))) (by simp [hleft]) hp
      have h := Code.Runs.again (hguardTop 0 b) htest (hstop 0 b)
      exact ⟨4, by simp, by simpa [cancelLoop] using h⟩
    | succ a ih =>
      cases b with
      | zero =>
        have hp := Code.Runs.action (.pop guard) (start (a + 1) 0)
        rw [hpopGuard] at hp
        have htest := Code.Runs.no (f := Option.isSome) (k := right)
          (a := .seq (.action (.pop left)) (.action (.pop right))) (by simp [hright]) hp
        have htest' := Code.Runs.yes (f := Option.isSome) (k := left)
          (b := .action (.pop guard)) (by simp [hleft, List.replicate_succ]) htest
        have h := Code.Runs.again (hguardTop (a+1) 0) htest' (hstop (a + 1) 0)
        exact ⟨5, by simp, by simpa [cancelLoop] using h⟩
      | succ b =>
        let middle := Function.update (start (a + 1) (b + 1)) left (List.replicate a true)
        have hp := Code.Runs.action (.pop left) (start (a + 1) (b + 1))
        simp only [Action.perform, hleft, List.replicate_succ, List.tail_cons] at hp
        have hp' := Code.Runs.action (.pop right) middle
        have hm : middle right = List.replicate (b + 1) true := by
          simp [middle, hlr.symm, hright]
        simp only [Action.perform, hm, List.replicate_succ, List.tail_cons] at hp'
        have he : Function.update middle right (List.replicate b true) = start a b := by
          funext j
          by_cases hj : j = left
          · subst j
            simp [middle, hlr, hleft]
          · by_cases hj' : j = right
            · subst j
              simp [hright]
            · by_cases hj'' : j = guard
              · subst j
                simp [middle, hlg.symm, hrg.symm, start]
              · simp [middle, hj, hj', hj'', start, pair, tallyPair]
        rw [he] at hp'
        have htest := Code.Runs.yes (f := Option.isSome) (k := right)
          (b := .action (.pop guard)) (by simp [hright, List.replicate_succ])
            (Code.Runs.seq hp hp')
        have htest' := Code.Runs.yes (f := Option.isSome) (k := left)
          (b := .action (.pop guard)) (by simp [hleft, List.replicate_succ]) htest
        obtain ⟨t, ht, hrest⟩ := ih b
        have h := Code.Runs.again (hguardTop (a + 1) (b + 1)) htest' hrest
        refine ⟨5 + t, ?_, ?_⟩
        · rw [Nat.succ_min_succ]
          omega
        · simpa [cancelLoop] using h
  have hp := Code.Runs.action (.push guard true) (pair a b)
  simp only [Action.perform, hguard] at hp
  obtain ⟨steps, hsteps, hrun⟩ := hloop a b
  exact ⟨1 + steps, by omega, Code.Runs.seq hp hrun⟩


/-- Parse one unary field. An unterminated field marks the error stack;
a terminated field leaves it unchanged. -/
private def readUnaryInto (input tally error : K) : Code K :=
  .seq (scanOnes input tally)
    (.test input Option.isSome (.action (.pop input)) (.action (.push error true)))

private theorem readUnaryInto_some (input tally error : K) (hit : input ≠ tally)
    (s : Store K) (n : Nat) (tail : Word) :
    (readUnaryInto input tally error).Runs (Function.update s input (unary n ++ tail))
      (Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally))
      (2 * n + 3) := by
  let u := Function.update (Function.update s input (false :: tail)) tally
    (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n (false :: tail) (by simp)
  have he : Function.update u input ((u input).tail) =
      Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally) := by
    dsimp [u]
    rw [Function.update_of_ne hit, Function.update_self, List.tail_cons,
      Function.update_comm hit.symm, Function.update_idem, Function.update_comm hit]
  have hp := Code.Runs.action (.pop input) u
  change Code.Runs (.action (.pop input)) u (Function.update u input ((u input).tail)) 1 at hp
  rw [he] at hp
  have ht : (u input).head?.isSome = true := by simp [u, Function.update_of_ne hit]
  have hr := Code.Runs.seq hs (Code.Runs.yes (b := .action (.push error true)) ht hp)
  simpa [readUnaryInto, unary, List.append_assoc, Nat.add_assoc, u] using hr

private theorem readUnaryInto_none (input tally error : K) (hit : input ≠ tally)
    (hie : input ≠ error) (hte : tally ≠ error) (s : Store K) (n : Nat) :
    (readUnaryInto input tally error).Runs (Function.update s input (List.replicate n true))
      (Function.update (Function.update (Function.update s input []) tally
        (List.replicate n true ++ s tally)) error (true :: s error))
      (2 * n + 3) := by
  let u := Function.update (Function.update s input []) tally (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n [] (by simp)
  have ht : (u input).head?.isSome = false := by simp [u, Function.update_of_ne hit]
  have hp := Code.Runs.action (.push error true) u
  simp only [Action.perform, u, Function.update_of_ne hte.symm, Function.update_of_ne hie.symm] at hp
  have hr := Code.Runs.seq hs (Code.Runs.no (a := .action (.pop input)) ht hp)
  simpa [readUnaryInto, Nat.add_assoc, u] using hr

private theorem readUnary_none_iff (w : Word) :
    readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
    cases b
    · simp [readUnary, List.replicate_succ]
    · simp [readUnary, List.replicate_succ, ih]

/-- Parse a prime/dimension pair and run the supplied handler only once
both fields are delimited. Scratch tallies are cleared if parsing fails. -/
private def readPairWith (input prime dim error : K) (after : Code K) : Code K :=
  .seq (readUnaryInto input prime error)
    (.test error Option.isSome (clearStack prime)
      (.seq (readUnaryInto input dim error)
        (.test error Option.isSome (.seq (clearStack prime) (clearStack dim)) after)))

private def pairFields (s : Store K) (input prime dim : K) (p d : Nat) (tail : Word) : Store K :=
  Function.update (Function.update (Function.update s input tail) prime (List.replicate p true))
    dim (List.replicate d true)

private theorem readPairWith_some (input prime dim error : K) (after : Code K)
    (hip : input ≠ prime) (hid : input ≠ dim) (hie : input ≠ error)
    (hpd : prime ≠ dim) (hpe : prime ≠ error) (hde : dim ≠ error)
    (s t : Store K) (hp : s prime = []) (hd : s dim = []) (he : s error = [])
    (p d : Nat) (tail : Word) (steps : Nat)
    (hr : after.Runs (pairFields s input prime dim p d tail) t steps) :
    (readPairWith input prime dim error after).Runs
      (Function.update s input (unary p ++ unary d ++ tail)) t (2 * (p + d) + 8 + steps) := by
  let u := Function.update (Function.update s input (unary d ++ tail)) prime (List.replicate p true)
  have h₁ := readUnaryInto_some input prime error hip s p (unary d ++ tail)
  rw [hp, List.append_nil] at h₁
  have hu : u dim = [] := by simp [u, hpd.symm, hid.symm, hd]
  have hui : u input = unary d ++ tail := by simp [u, hip]
  have h₂ := readUnaryInto_some input dim error hid u d tail
  rw [hu, List.append_nil, ← hui, Function.update_eq_self] at h₂
  have h₂out : Function.update (Function.update u input tail) dim (List.replicate d true) =
      pairFields s input prime dim p d tail := by
    simp only [u, pairFields]
    rw [Function.update_comm hip.symm, Function.update_idem]
  rw [h₂out] at h₂
  have herror₁ : (u error).head?.isSome = false := by simp [u, hpe.symm, hie.symm, he]
  have herror₂ : ((pairFields s input prime dim p d tail) error).head?.isSome = false := by
    simp [pairFields, hde.symm, hpe.symm, hie.symm, he]
  have h := Code.Runs.seq h₁
    (Code.Runs.no (a := clearStack prime) herror₁
      (Code.Runs.seq h₂ (Code.Runs.no (a := .seq (clearStack prime) (clearStack dim)) herror₂ hr)))
  have hcost : (2 * p + 3) + (1 + ((2 * d + 3) + (1 + steps))) =
      2 * (p + d) + 8 + steps := by omega
  rw [hcost] at h
  simpa [readPairWith, List.append_assoc] using h

private theorem readPairWith_none (input prime dim error : K) (after : Code K)
    (hip : input ≠ prime) (hid : input ≠ dim) (hie : input ≠ error)
    (hpd : prime ≠ dim) (hpe : prime ≠ error) (hde : dim ≠ error)
    (s : Store K) (hp : s prime = []) (hd : s dim = []) (he : s error = [])
    (hbad : readShapeEntry (s input) = none) :
    ∃ steps ≤ 4 * (s input).length + 11,
      (readPairWith input prime dim error after).Runs s
        (Function.update (Function.update s input []) error [true]) steps := by
  cases hread : readUnary (s input) with
  | none =>
    let n := (s input).length
    have hw : s input = List.replicate n true := (readUnary_none_iff _).mp hread
    let u := Function.update (Function.update (Function.update s input []) prime
      (List.replicate n true)) error [true]
    have hs := readUnaryInto_none input prime error hip hie hpe s n
    have hin : Function.update s input (List.replicate n true) = s := by
      rw [← hw, Function.update_eq_self]
    rw [hin, he, hp, List.append_nil] at hs
    have hc := clearStack_run prime u
    have hup : u prime = List.replicate n true := by simp [u, hpe]
    have hclean : Function.update u prime [] =
        Function.update (Function.update s input []) error [true] := by
      dsimp [u]
      rw [Function.update_comm hpe.symm, Function.update_idem]
      congr 1
      have hx : Function.update s input [] prime = [] := by simp [hip.symm, hp]
      calc
        Function.update (Function.update s input []) prime [] =
            Function.update (Function.update s input []) prime ((Function.update s input []) prime) :=
          congrArg (Function.update (Function.update s input []) prime) hx.symm
        _ = Function.update s input [] := Function.update_eq_self _ _
    rw [hup, List.length_replicate, hclean] at hc
    have ht : (u error).head?.isSome = true := by simp [u]
    have hr := Code.Runs.seq hs
      (Code.Runs.yes (b := .seq (readUnaryInto input dim error)
        (.test error Option.isSome (.seq (clearStack prime) (clearStack dim)) after)) ht hc)
    refine ⟨(2 * n + 3) + (1 + (2 * n + 1)), by dsimp [n]; omega, ?_⟩
    exact hr
  | some val =>
    obtain ⟨p, mid⟩ := val
    have hmid : readUnary mid = none := by
      cases h : readUnary mid with
      | none => rfl
      | some val =>
        obtain ⟨q, rest⟩ := val
        simp [readShapeEntry, hread, h] at hbad
    let d := mid.length
    have hword : s input = unary p ++ mid := readUnary_exact.mp hread
    have hshort : mid = List.replicate d true := (readUnary_none_iff _).mp hmid
    let u := Function.update (Function.update s input mid) prime (List.replicate p true)
    have hs := readUnaryInto_some input prime error hip s p mid
    rw [← hword, Function.update_eq_self, hp, List.append_nil] at hs
    have herror₁ : (u error).head?.isSome = false := by simp [u, hpe.symm, hie.symm, he]
    have hui : u input = List.replicate d true := by simp [u, hip, hshort]
    have hud : u dim = [] := by simp [u, hpd.symm, hid.symm, hd]
    have hue : u error = [] := by simp [u, hpe.symm, hie.symm, he]
    let v := Function.update (Function.update (Function.update u input []) dim
      (List.replicate d true)) error [true]
    have hj := readUnaryInto_none input dim error hid hie hde u d
    have hin : Function.update u input (List.replicate d true) = u := by
      rw [← hui, Function.update_eq_self]
    rw [hin, hud, List.append_nil, hue] at hj
    have hvp : v prime = List.replicate p true := by simp [v, u, hpe, hpd, hip.symm]
    have hve : (v error).head?.isSome = true := by simp [v]
    have hvd : (Function.update v prime []) dim = List.replicate d true := by
      simp [v, hpd.symm, hde]
    have hc₁ := clearStack_run prime v
    have hc₂ := clearStack_run dim (Function.update v prime [])
    have hclean : Function.update (Function.update v prime []) dim [] =
        Function.update (Function.update s input []) error [true] := by
      funext j
      by_cases hji : j = input
      · subst j
        simp [v, hip, hid, hie]
      · by_cases hjp : j = prime
        · subst j
          simp [hp, hpd, hpe, hip.symm]
        · by_cases hjd : j = dim
          · subst j
            simp [hd, hde, hid.symm]
          · by_cases hje : j = error
            · subst j
              simp [v, hpe.symm, hde.symm]
            · simp [v, u, hji, hjp, hjd, hje]
    rw [hvp, List.length_replicate] at hc₁
    rw [hvd, List.length_replicate, hclean] at hc₂
    have hr := Code.Runs.seq hs
      (Code.Runs.no (a := clearStack prime) herror₁
        (Code.Runs.seq hj (Code.Runs.yes (b := after) hve (Code.Runs.seq hc₁ hc₂))))
    refine ⟨(2 * p + 3) + (1 + ((2 * d + 3) + (1 + ((2 * p + 1) + (2 * d + 1))))),
      ?_, hr⟩
    have hlen : (s input).length = p + 1 + d := by simp [hword, unary, d, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
    omega


/-- With a unary record count, charge one loop iteration for every record.
After an error the remaining iterations drain only the count. -/
private def repeatUnlessError (count error : K) (body : Code K) : Code K :=
  repeatOnes count (.test error Option.isSome (.action .skip) body)

/-- Consume a fixed prefix and mark the first mismatch. The unmatched tail
remains available to the cleanup pass. -/
private def checkPrefix (input error : K) : Word → Code K
  | [] => .action .skip
  | b :: tail => .test input (· == some b)
      (.seq (.action (.pop input)) (checkPrefix input error tail)) (.action (.push error true))

private def prefixResult : Word → Word → Word × Bool
  | [], w => (w, true)
  | _ :: _, [] => ([], false)
  | b :: bits, a :: w => if a = b then prefixResult bits w else (a :: w, false)

private theorem prefixResult_length (bits w : Word) :
    (prefixResult bits w).1.length ≤ w.length := by
  induction bits generalizing w with
  | nil => simp [prefixResult]
  | cons b bits ih =>
    cases w with
    | nil => simp [prefixResult]
    | cons a w =>
      by_cases h : a = b
      · exact (by simpa [prefixResult, h] using (ih w).trans (Nat.le_succ w.length))
      · simp [prefixResult, h]

private theorem prefixResult_valid {bits w : Word} :
    (prefixResult bits w).2 = true ↔ w = bits ++ (prefixResult bits w).1 := by
  induction bits generalizing w with
  | nil => simp [prefixResult]
  | cons b bits ih =>
    cases w with
    | nil => simp [prefixResult]
    | cons a w =>
      by_cases h : a = b
      · subst a
        simpa [prefixResult] using (ih (w := w))
      · simp [prefixResult, h]

private theorem prefixResult_append (bits tail : Word) :
    prefixResult bits (bits ++ tail) = (tail, true) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simpa [prefixResult] using ih

private theorem checkPrefix_run (input error : K) (hie : input ≠ error)
    (bits : Word) (s : Store K) :
    let result := prefixResult bits (s input)
    ∃ steps ≤ 2 * bits.length + 1, (checkPrefix input error bits).Runs s
      (Function.update (Function.update s input result.1) error
        (if result.2 then s error else true :: s error)) steps := by
  induction bits generalizing s with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    simpa [prefixResult, Function.update_eq_self, checkPrefix, Action.perform] using
      Code.Runs.action (.skip : Action K) s
  | cons b bits ih =>
    have hfalse (hprefix : prefixResult (b :: bits) (s input) = (s input, false))
        (hguard : ((s input).head? == some b) = false) :
        ∃ steps ≤ 2 * (b :: bits).length + 1, (checkPrefix input error (b :: bits)).Runs s
          (Function.update (Function.update s input (prefixResult (b :: bits) (s input)).1) error
            (if (prefixResult (b :: bits) (s input)).2 then s error else true :: s error)) steps := by
      refine ⟨2, by simp; omega, ?_⟩
      rw [hprefix]
      simpa [Action.perform, checkPrefix, Function.update_eq_self] using
        Code.Runs.no (a := .seq (.action (.pop input)) (checkPrefix input error bits)) hguard
          (Code.Runs.action (.push error true) s)
    cases hs : s input with
    | nil => simpa only [hs] using hfalse (by simp [prefixResult, hs]) (by simp [hs])
    | cons a w =>
      by_cases hab : a = b
      · subst a
        let t := Function.update s input w
        have ht : t input = w := by simp [t]
        have he : t error = s error := by simp [t, hie.symm]
        obtain ⟨steps, hbound, hr⟩ := ih t
        rw [ht, he] at hr
        simp only [t, Function.update_idem] at hr
        have hp := Code.Runs.action (.pop input) s
        simp only [Action.perform, hs, List.tail_cons] at hp
        refine ⟨1 + (1 + steps), by simp; omega, ?_⟩
        simpa [checkPrefix, prefixResult, hs] using
          Code.Runs.yes (b := .action (.push error true)) (by simp [hs] :
            ((s input).head? == some b) = true) (Code.Runs.seq hp hr)
      · simpa only [hs] using hfalse (by simp [prefixResult, hs, hab]) (by simp [hs, hab])

/-- Clear the listed stacks, leaving every other stack unchanged. -/
private def clearKeys : List K → Code K
  | [] => .action .skip
  | k :: tail => .seq (clearStack k) (clearKeys tail)

private def withoutKeys (keys : List K) (s : Store K) : Store K :=
  fun k => if k ∈ keys then [] else s k

private theorem clearKeys_run (keys : List K) (s : Store K) (N : Nat)
    (hsize : ∀ k ∈ keys, (s k).length ≤ N) :
    ∃ steps ≤ (2 * N + 1) * keys.length + 1,
      (clearKeys keys).Runs s (withoutKeys keys s) steps := by
  induction keys generalizing s with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    have hw : withoutKeys ([] : List K) s = s := by funext j; simp [withoutKeys]
    rw [hw]
    exact Code.Runs.action .skip s
  | cons k keys ih =>
    let t := Function.update s k []
    have hfirst := clearStack_run k s
    obtain ⟨r, hr, hrest⟩ := ih t (fun j hj => by
      by_cases hjk : j = k
      · subst j
        simp [t]
      · simpa [t, hjk] using hsize j (List.mem_cons_of_mem k hj))
    have he : withoutKeys keys t = withoutKeys (k :: keys) s := by
      funext j
      by_cases h : j = k
      · subst j
        simp [withoutKeys, t]
      · simp [withoutKeys, t, h]
    rw [he] at hrest
    refine ⟨(2 * (s k).length + 1) + r, ?_, Code.Runs.seq hfirst hrest⟩
    have hk := hsize k List.mem_cons_self
    simp only [List.length_cons, Nat.mul_succ]
    omega

/-- Turn a tally into a stack of false bits, leaving the destination's
existing suffix in place. -/
private theorem only_update (k : K) (x y : Word) :
    Function.update (only k x) k y = only k y := by
  funext j
  by_cases h : j = k <;> simp [h, only]

private theorem only_other (k j : K) (x : Word) (hne : j ≠ k) : only k x j = [] := by
  simp [only, hne]

private theorem stackLength_update (s : Store K) (k : K) (w : Word) (B : Nat)
    (hs : ∀ j, (s j).length ≤ B) (hw : w.length ≤ B) :
    ∀ j, (Function.update s k w j).length ≤ B := by
  intro j
  by_cases hj : j = k
  · subst j
    simpa using hw
  · simpa [hj] using hs j

private theorem onlyLength (k : K) (w : Word) (B : Nat) (hw : w.length ≤ B) :
    ∀ j, (only k w j).length ≤ B := by
  intro j
  by_cases h : j = k <;> simp [only, h, hw]

private def readCountedPrefixBody (input count error : K) (middle : Code K) : Code K :=
  .test error Option.isSome (.action .skip)
    (.seq (readUnaryInto input count error)
      (.test error Option.isSome (.action .skip) middle))
private def appendCoordinateLabels (prime remaining labels scratch : K) : Code K :=
  repeatOnes remaining (.seq (copyStack prime labels scratch) (.action (.push labels false)))

private theorem appendCoordinateLabels_run (prime remaining labels scratch : K)
    (hpr : prime ≠ remaining) (hpl : prime ≠ labels) (hps : prime ≠ scratch)
    (hrl : remaining ≠ labels) (hrs : remaining ≠ scratch) (hls : labels ≠ scratch)
    (s : Store K) (p d : Nat) (hp : s prime = List.replicate p true) (hs : s scratch = []) :
    ∃ steps ≤ (6 * p + 5) * d + 1,
      (appendCoordinateLabels prime remaining labels scratch).Runs
        (Function.update s remaining (List.replicate d true))
        (Function.update (Function.update s labels (((List.replicate d p).flatMap unary).reverse ++ s labels))
          remaining []) steps := by
  let block := fun n => ((List.replicate n p).flatMap unary).reverse
  have hblock (n : Nat) : block (n + 1) = false :: (List.replicate p true ++ block n) := by
    simp [block, List.replicate_succ', unary, List.flatMap_append, List.reverse_append]
  let states := fun j => Function.update s labels (block (d - j) ++ s labels)
  let body := Code.seq (copyStack prime labels scratch) (.action (.push labels false))
  have hrun (j : Nat) (hj : j < d) :
      ∃ steps ≤ 6 * p + 3,
        body.Runs (Function.update (states (j + 1)) remaining (List.replicate j true ++ []))
          (Function.update (states j) remaining (List.replicate j true ++ [])) steps := by
    let u := Function.update (states (j + 1)) remaining (List.replicate j true ++ [])
    have hup : u prime = List.replicate p true := by simp [u, states, hpr, hpl, hp]
    have hus : u scratch = [] := by simp [u, states, hrs.symm, hls.symm, hs]
    have hul : u labels = block (d - (j + 1)) ++ s labels := by simp [u, states, hrl.symm]
    have hc := copyStack_run prime labels scratch hpl hps hls u hus
    rw [hup, List.length_replicate, hul] at hc
    let v := Function.update u labels (List.replicate p true ++ (block (d - (j + 1)) ++ s labels))
    have hpush := Code.Runs.action (.push labels false) v
    simp only [Action.perform, v, Function.update_self, Function.update_idem] at hpush
    have he : Function.update u labels
        (false :: (List.replicate p true ++ (block (d - (j + 1)) ++ s labels))) =
        Function.update (states j) remaining (List.replicate j true ++ []) := by
      have hindex : d - j = d - (j + 1) + 1 := by omega
      unfold u states
      rw [hindex, hblock, List.cons_append, List.append_assoc]
      rw [Function.update_comm hrl, Function.update_idem]
    rw [he] at hpush
    have h := Code.Runs.seq hc hpush
    exact ⟨6 * p + 3, le_rfl, h⟩
  obtain ⟨steps, hsteps, hr⟩ := repeatOnes_run remaining body d (6 * p + 3) []
    (by simp) states hrun
  have hstart : states d = s := by simp [states, block, Function.update_eq_self]
  have hstop : states 0 = Function.update s labels
      (((List.replicate d p).flatMap unary).reverse ++ s labels) := by simp [states, block]
  rw [hstart, hstop, List.append_nil] at hr
  exact ⟨steps, hsteps, hr⟩

/-- Append one expanded block and preserve the original dimension tally so
the same pair can still be checked by the header validator. -/
private def expandEntryLabels (prime dim remaining labels scratch : K) : Code K :=
  .seq (copyStack dim remaining scratch) (appendCoordinateLabels prime remaining labels scratch)

private theorem expandEntryLabels_run (prime dim remaining labels scratch : K)
    (hpr : prime ≠ remaining) (hpl : prime ≠ labels) (hps : prime ≠ scratch)
    (hrl : remaining ≠ labels) (hrs : remaining ≠ scratch) (hls : labels ≠ scratch)
    (hdr : dim ≠ remaining) (hds : dim ≠ scratch)
    (s : Store K) (p d : Nat) (hp : s prime = List.replicate p true)
    (hd : s dim = List.replicate d true) (hr : s remaining = []) (hs : s scratch = []) :
    ∃ steps ≤ (6 * p + 5) * d + 6 * d + 3,
      (expandEntryLabels prime dim remaining labels scratch).Runs s
        (Function.update s labels (((List.replicate d p).flatMap unary).reverse ++ s labels))
        steps := by
  have hcopy := copyStack_run dim remaining scratch hdr hds hrs s hs
  rw [hd, hr, List.append_nil, List.length_replicate] at hcopy
  obtain ⟨steps, hsteps, hemit⟩ :=
    appendCoordinateLabels_run prime remaining labels scratch hpr hpl hps hrl hrs hls s p d hp hs
  let t := Function.update s labels (((List.replicate d p).flatMap unary).reverse ++ s labels)
  have ht : t remaining = [] := by simp [t, hrl, hr]
  have he : Function.update t remaining [] = t := by
    calc
      _ = Function.update t remaining (t remaining) := congrArg (Function.update t remaining) ht.symm
      _ = _ := Function.update_eq_self _ _
  change (appendCoordinateLabels prime remaining labels scratch).Runs _ (Function.update t remaining []) _ at hemit
  rw [he] at hemit
  exact ⟨(6 * d + 2) + steps, by omega, Code.Runs.seq hcopy hemit⟩

end StackProgram

section PrimeValidation

/-- Trial division for a unary prime label. The trial range is bounded by
the length of that label. Positive-dimensional labels are checked separately
against the fixed set of prime divisors of the arity minus one. -/
def trialPrime (p : Nat) : Bool :=
  (decide (2 ≤ p)) && (List.range p).all (fun q => decide (2 ≤ q → p % q ≠ 0))

theorem trialPrime_eq (p : Nat) : trialPrime p = decide p.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rw [Nat.prime_def_lt']
  exact and_congr_right fun _ => forall_congr' fun q => by
    rw [Nat.dvd_iff_mod_eq_zero]
    tauto

end PrimeValidation

namespace StackProgram

/-- Scratch registers for trial division without a bound on zero-dimensional
prime labels. The input register is retained and the answer is a single bit. -/
private inductive PrimeRegister
  | value | trials | divisor | beads | countdown | scratch | answer
  deriving DecidableEq

private abbrev PrimeFrame := PrimeRegister → Word
private abbrev tally (n : Nat) : Word := List.replicate n true

variable {K : Type} [DecidableEq K]

section RegisterFrame

variable {R : Type} (reg : R → K) (hinj : Function.Injective reg) (base : Store K)

private noncomputable def withFrame (v : R → Word) : Store K := by
  classical
  exact fun j => if h : ∃ i, reg i = j then v (Classical.choose h) else base j

include hinj

omit [DecidableEq K] in
@[simp] private theorem withFrame_get (v : R → Word) (i : R) :
    withFrame reg base v (reg i) = v i := by
  classical
  have h : ∃ j, reg j = reg i := ⟨i, rfl⟩
  exact (dite_eq_left h).trans (congrArg v (hinj (Classical.choose_spec h)))

variable [DecidableEq R]

private theorem withFrame_update (v : R → Word) (i : R) (w : Word) :
    Function.update (withFrame reg base v) (reg i) w =
      withFrame reg base (Function.update v i w) := by
  funext j
  classical
  by_cases h : ∃ k, reg k = j
  · obtain ⟨k, rfl⟩ := h
    by_cases hki : k = i
    · subst k
      simp [withFrame_get reg hinj]
    · simp [Function.update_of_ne hki, Function.update_of_ne (hinj.ne hki),
        withFrame_get reg hinj]
  · have hj : j ≠ reg i := fun e => h ⟨i, e.symm⟩
    simp [Function.update_of_ne hj, withFrame, h]

omit [DecidableEq K] [DecidableEq R] in
private theorem withFrame_initial (v : R → Word)
    (hv : ∀ i, base (reg i) = v i) :
    withFrame reg base v = base := by
  funext j
  classical
  by_cases h : ∃ k, reg k = j
  · obtain ⟨k, rfl⟩ := h
    rw [withFrame_get reg hinj, hv]
  · simp [withFrame, h]

end RegisterFrame

section RegisterActions

variable {R : Type} [DecidableEq R] (reg : R → K) (hinj : Function.Injective reg) (base : Store K)

include hinj

private theorem framePush_run (v : R → Word) (i : R) (b : Bool) :
    (Code.action (.push (reg i) b)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v i (b :: v i))) 1 := by
  simpa only [Action.perform, withFrame_get reg hinj, withFrame_update reg hinj] using
    Code.Runs.action (.push (reg i) b) (withFrame reg base v)

private theorem framePop_run (v : R → Word) (i : R) :
    (Code.action (.pop (reg i))).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v i (v i).tail)) 1 := by
  simpa only [Action.perform, withFrame_get reg hinj, withFrame_update reg hinj] using
    Code.Runs.action (.pop (reg i)) (withFrame reg base v)

private theorem frameClear_run (v : R → Word) (i : R) :
    (clearStack (reg i)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v i [])) (2 * (v i).length + 1) := by
  simpa only [withFrame_get reg hinj, withFrame_update reg hinj] using
    clearStack_run (reg i) (withFrame reg base v)

end RegisterActions

variable (reg : PrimeRegister → K) (hinj : Function.Injective reg) (base : Store K)

include hinj

private def modCountdown (q i : Nat) : Nat :=
  if i % q = 0 then 0 else q - i % q

omit [DecidableEq K] hinj in
private theorem modCountdown_lt {q : Nat} (hq : 0 < q) (i : Nat) :
    modCountdown q i < q := by
  unfold modCountdown
  split <;> omega

omit [DecidableEq K] hinj in
private theorem modCountdown_zero {q : Nat} (hq : 0 < q) (i : Nat) :
    modCountdown q i = 0 ↔ i % q = 0 := by
  have h := Nat.mod_lt i hq
  unfold modCountdown
  split <;> omega

omit [DecidableEq K] hinj in
private theorem modCountdown_succ {q : Nat} (hq : 2 ≤ q) (i : Nat) :
    modCountdown q (i + 1) =
      (if modCountdown q i = 0 then q else modCountdown q i) - 1 := by
  have hi : i % q < q := Nat.mod_lt _ (by omega)
  have hmod : (i + 1) % q = (i % q + 1) % q := by
    rw [Nat.add_mod i 1 q, Nat.mod_eq_of_lt (show 1 < q by omega)]
  by_cases he : i % q = 0
  · simp [modCountdown, hmod, he, Nat.mod_eq_of_lt (show 1 < q by omega)]
  · by_cases hs : i % q + 1 = q
    · simp only [modCountdown, hmod, hs, Nat.mod_self, ite_eq_right he]
      have hh : q - i % q = 1 := by omega
      simp [hh]
    · have ht : i % q + 1 < q := by omega
      simp only [modCountdown, hmod, Nat.mod_eq_of_lt ht, ite_eq_right he]
      have hu : q - i % q ≠ 0 := by omega
      simp [hu]
      omega

/-- Advance a cyclic unary countdown by one mark. An empty tally is refilled
from the divisor before the mark is removed. -/
private def countdownStep : Code K :=
  .seq (.test (reg .countdown) Option.isSome (.action .skip)
      (copyStack (reg .divisor) (reg .countdown) (reg .scratch)))
    (.action (.pop (reg .countdown)))

omit [DecidableEq K] hinj in
private theorem tally_tail (n : Nat) : (tally n).tail = tally (n - 1) := by
  cases n <;> simp [List.replicate_succ]

omit [DecidableEq K] hinj in
private theorem tally_head (n : Nat) : (tally n).head?.isSome = decide (n ≠ 0) := by
  cases n <;> simp [List.replicate_succ]

private theorem countdownStep_run (v : PrimeFrame) {q : Nat} (hq : 2 ≤ q) (i : Nat)
    (hv : v .divisor = tally q) (hs : v .scratch = [])
    (hc : v .countdown = tally (modCountdown q i)) :
    ∃ steps ≤ 6 * q + 4,
      (countdownStep reg).Runs (withFrame reg base v)
        (withFrame reg base
          (Function.update v .countdown (tally (modCountdown q (i + 1))))) steps := by
  let s := withFrame reg base v
  let d := modCountdown q i
  change v .countdown = tally d at hc
  have hg : (s (reg .countdown)).head?.isSome = decide (d ≠ 0) := by
    change ((withFrame reg base v) (reg .countdown)).head?.isSome = _
    rw [withFrame_get reg hinj, hc, tally_head]
  have hnext := modCountdown_succ hq i
  change modCountdown q (i + 1) = (if d = 0 then q else d) - 1 at hnext
  rw [hnext]
  by_cases hzero : d = 0
  · simp only [hzero, ite_eq_left]
    have hcopy := copyStack_run (reg .divisor) (reg .countdown) (reg .scratch)
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) s
      (by simp [s, withFrame_get reg hinj, hs])
    simp only [s, withFrame_get reg hinj, hv, hc, hzero, List.replicate_zero,
      List.append_nil, List.length_replicate, withFrame_update reg hinj] at hcopy
    have htest := Code.Runs.no (k := reg .countdown) (f := Option.isSome) (a := .action .skip) (by simpa [hzero] using hg) hcopy
    have hpop := Code.Runs.action (.pop (reg .countdown))
      (withFrame reg base (Function.update v .countdown (tally q)))
    simp only [Action.perform, withFrame_get reg hinj, Function.update_self,
      tally_tail, withFrame_update reg hinj, Function.update_idem] at hpop
    exact ⟨1 + (6 * q + 2) + 1, by omega, Code.Runs.seq htest hpop⟩
  · simp only [hzero]
    have htest := Code.Runs.yes (k := reg .countdown) (f := Option.isSome) (b := copyStack (reg .divisor) (reg .countdown) (reg .scratch))
      (by simpa [hzero] using hg) (Code.Runs.action .skip s)
    have hpop := Code.Runs.action (.pop (reg .countdown)) s
    simp only [s, Action.perform, withFrame_get reg hinj, hc, tally_tail,
      withFrame_update reg hinj] at hpop
    exact ⟨1 + 1 + 1, by omega, Code.Runs.seq htest hpop⟩

private def measureRemainder : Code K := repeatOnes (reg .beads) (countdownStep reg)

private theorem measureRemainder_run (v : PrimeFrame) {q : Nat} (hq : 2 ≤ q) (p : Nat)
    (hv : v .divisor = tally q) (hs : v .scratch = []) :
    ∃ steps ≤ (6 * q + 6) * p + 1,
      (measureRemainder reg).Runs
        (withFrame reg base (Function.update (Function.update v .countdown []) .beads (tally p)))
        (withFrame reg base (Function.update
          (Function.update v .countdown (tally (modCountdown q p))) .beads [])) steps := by
  let vj := fun j => Function.update v .countdown (tally (modCountdown q (p - j)))
  let sj := fun j => withFrame reg base (vj j)
  have body (j : Nat) (hj : j < p) : ∃ steps ≤ 6 * q + 4,
      (countdownStep reg).Runs (Function.update (sj (j + 1)) (reg .beads) (tally j ++ []))
        (Function.update (sj j) (reg .beads) (tally j ++ [])) steps := by
    let w := Function.update (vj (j + 1)) .beads (tally j)
    have hidx : p - (j + 1) + 1 = p - j := by omega
    obtain ⟨steps, hsteps, hrun⟩ :=
      countdownStep_run reg hinj base w hq (p - (j + 1))
        (by simpa [w, vj] using hv) (by simpa [w, vj] using hs) (by simp [w, vj])
    have hswap : Function.update w .countdown (tally (modCountdown q (p - j))) =
        Function.update (vj j) .beads (tally j) := by
      dsimp [w, vj]
      rw [Function.update_comm (by decide : PrimeRegister.beads ≠ .countdown),
        Function.update_idem]
    rw [hidx, hswap] at hrun
    exact ⟨steps, hsteps, by simpa [sj, List.append_nil, withFrame_update reg hinj, w] using hrun⟩
  obtain ⟨steps, hsteps, hrun⟩ :=
    repeatOnes_run (reg .beads) (countdownStep reg) p (6 * q + 4) [] (by simp) sj body
  exact ⟨steps, hsteps, by
    simpa [sj, vj, measureRemainder, List.append_nil, withFrame_update reg hinj,
      modCountdown] using hrun⟩


private theorem primeCopy_run (v : PrimeFrame) (i j : PrimeRegister)
    (hij : i ≠ j) (his : i ≠ .scratch) (hjs : j ≠ .scratch) (hs : v .scratch = []) :
    (copyStack (reg i) (reg j) (reg .scratch)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v j (v i ++ v j))) (6 * (v i).length + 2) := by
  simpa only [withFrame_get reg hinj, withFrame_update reg hinj] using
    copyStack_run (reg i) (reg j) (reg .scratch) (hinj.ne hij) (hinj.ne his) (hinj.ne hjs)
      (withFrame reg base v) (by rw [withFrame_get reg hinj, hs])

private def testDivisor : Code K :=
  .seq (copyStack (reg .value) (reg .beads) (reg .scratch)) (.seq (measureRemainder reg)
    (.test (reg .countdown) Option.isSome (clearStack (reg .countdown))
      (.seq (.action (.pop (reg .answer))) (.action (.push (reg .answer) false)))))

private def divisorCost (p q : Nat) : Nat := 6 * p + (6 * q + 6) * p + 2 * q + 6

private theorem testDivisor_run (v : PrimeFrame) {p q : Nat} (hq : 2 ≤ q) (ok : Bool)
    (hv : v .value = tally p) (hd : v .divisor = tally q)
    (hb : v .beads = []) (hc : v .countdown = []) (hs : v .scratch = [])
    (ho : v .answer = [ok]) :
    ∃ steps ≤ divisorCost p q,
      (testDivisor reg).Runs (withFrame reg base v)
        (withFrame reg base
          (Function.update v .answer [ok && decide (p % q ≠ 0)])) steps := by
  have hcopy := primeCopy_run reg hinj base v .value .beads
    (by decide) (by decide) (by decide) hs
  rw [hv, hb, List.append_nil, List.length_replicate] at hcopy
  obtain ⟨steps, ht, hrun⟩ := measureRemainder_run reg hinj base v hq p hd hs
  have hcId : Function.update v .countdown [] = v := Function.update_eq_self_iff.mpr hc.symm
  rw [hcId] at hrun
  let rem := modCountdown q p
  let w := Function.update v .countdown (tally rem)
  have hw : Function.update w .beads [] = w := by
    apply Function.update_eq_self_iff.mpr
    simpa [w] using hb.symm
  change (measureRemainder reg).Runs _ (withFrame reg base (Function.update w .beads [])) _ at hrun
  rw [hw] at hrun
  have hsq : 0 < q := by omega
  have hguard : ((withFrame reg base w) (reg .countdown)).head?.isSome = decide (rem ≠ 0) := by
    simp only [w, withFrame_get reg hinj, Function.update_self, tally_head]
  by_cases h : p % q = 0
  · have hr : rem = 0 := (modCountdown_zero hsq p).mpr h
    have he : w = v := by simp [w, hr, hcId]
    rw [he] at hrun hguard
    have hpop := framePop_run reg hinj base v .answer
    rw [ho, List.tail_cons] at hpop
    have hpush := framePush_run reg hinj base (Function.update v .answer []) .answer false
    simp only [Function.update_self, Function.update_idem] at hpush
    have hstop := Code.Runs.no (k := reg .countdown) (f := Option.isSome) (a := clearStack (reg .countdown))
      (by simpa [hr] using hguard) (Code.Runs.seq hpop hpush)
    refine ⟨6 * p + 2 + (steps + (1 + (1 + 1))), ?_, ?_⟩
    · unfold divisorCost
      omega
    · simpa [testDivisor, h] using Code.Runs.seq hcopy (Code.Runs.seq hrun hstop)
  · have hr : rem ≠ 0 := mt (modCountdown_zero hsq p).mp h
    have hclear := frameClear_run reg hinj base w .countdown
    simp only [w, Function.update_self, List.length_replicate, Function.update_idem, hcId] at hclear
    have hstop := Code.Runs.yes (k := reg .countdown) (f := Option.isSome)
      (b := .seq (.action (.pop (reg .answer))) (.action (.push (reg .answer) false)))
      (by simpa [hr] using hguard) (by simpa [w] using hclear)
    have hout : Function.update v .answer [ok && decide (p % q ≠ 0)] = v := by
      rw [decide_eq_true h, Bool.and_true]
      exact Function.update_eq_self_iff.mpr ho.symm
    refine ⟨6 * p + 2 + (steps + (1 + (2 * rem + 1))), ?_, ?_⟩
    · have hh := modCountdown_lt hsq p
      unfold divisorCost
      change rem < q at hh
      omega
    · rw [hout]
      exact Code.Runs.seq hcopy (Code.Runs.seq hrun hstop)


private def nondivisors (p : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => nondivisors p n && decide (p % (2 + n) ≠ 0)

omit [DecidableEq K] hinj in
private theorem nondivisors_true (p n : Nat) :
    nondivisors p n = true ↔ ∀ q, 2 ≤ q → q < 2 + n → p % q ≠ 0 := by
  induction n with
  | zero =>
    simp [nondivisors]
    intro q hq hlt
    omega
  | succ n ih =>
    rw [nondivisors, Bool.and_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro ⟨hprev, hlast⟩ q hlow hhigh
      by_cases hq : q = 2 + n
      · simpa [hq] using hlast
      · exact hprev q hlow (by omega)
    · intro h
      exact ⟨fun q hq hqn => h q hq (by omega), h (2 + n) (by omega) (by omega)⟩

omit [DecidableEq K] hinj in
private theorem nondivisors_prime (p : Nat) :
    (decide (2 ≤ p) && nondivisors p (p - 2)) = decide p.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, nondivisors_true, Nat.prime_def_lt']
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp, fun q hq hlt => Nat.dvd_iff_mod_eq_zero.not.mpr (hd q hq (by omega))⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, fun q hq hlt => Nat.dvd_iff_mod_eq_zero.not.mp (hd q hq (by omega))⟩

private def allDivisors : Code K :=
  repeatOnes (reg .trials) (.seq (testDivisor reg) (.action (.push (reg .divisor) true)))

private def divisorLoopFrame (v : PrimeFrame) (p i : Nat) (ok : Bool) : PrimeFrame :=
  Function.update (Function.update v .divisor (tally (2 + i)))
    .answer [ok && nondivisors p i]

private theorem allDivisors_run (v : PrimeFrame) (p n : Nat) (ok : Bool)
    (hv : v .value = tally p) (hb : v .beads = []) (hc : v .countdown = [])
    (hs : v .scratch = []) :
    ∃ steps ≤ (divisorCost p (2 + n) + 3) * n + 1,
      (allDivisors reg).Runs
        (withFrame reg base (Function.update (divisorLoopFrame v p 0 ok) .trials (tally n)))
        (withFrame reg base (Function.update (divisorLoopFrame v p n ok) .trials [])) steps := by
  let vj := fun j => divisorLoopFrame v p (n - j) ok
  let sj := fun j => withFrame reg base (vj j)
  let B := divisorCost p (2 + n) + 1
  have body (j : Nat) (hj : j < n) : ∃ steps ≤ B,
      (Code.seq (testDivisor reg) (.action (.push (reg .divisor) true))).Runs
        (Function.update (sj (j + 1)) (reg .trials) (tally j ++ []))
        (Function.update (sj j) (reg .trials) (tally j ++ [])) steps := by
    let i := n - (j + 1)
    let w := Function.update (vj (j + 1)) .trials (tally j)
    have hi : n - j = i + 1 := by dsimp [i]; omega
    obtain ⟨steps, hcost, hrun⟩ :=
      testDivisor_run reg hinj base w (p := p) (q := 2 + i) (by omega)
        (ok && nondivisors p i)
        (by simpa [w, vj, divisorLoopFrame] using hv) (by simp [w, vj, divisorLoopFrame, i])
        (by simpa [w, vj, divisorLoopFrame] using hb)
        (by simpa [w, vj, divisorLoopFrame] using hc)
        (by simpa [w, vj, divisorLoopFrame] using hs) (by simp [w, vj, divisorLoopFrame, i])
    let u := Function.update w .answer [ok && nondivisors p i && decide (p % (2 + i) ≠ 0)]
    change (testDivisor reg).Runs _ (withFrame reg base u) _ at hrun
    have hpush := framePush_run reg hinj base u .divisor true
    have hu : u .divisor = tally (2 + i) := by simp [u, w, vj, divisorLoopFrame, i]
    rw [hu, ← List.replicate_succ] at hpush
    have hfin : Function.update u .divisor (tally ((2 + i) + 1)) =
        Function.update (vj j) .trials (tally j) := by
      dsimp [u, w, vj]
      rw [hi]
      funext k
      cases k <;> simp [divisorLoopFrame, nondivisors, i, Bool.and_assoc, Nat.add_assoc]
    rw [hfin] at hpush
    have hmono : divisorCost p (2 + i) ≤ divisorCost p (2 + n) := by
      unfold divisorCost
      have hle : 2 + i ≤ 2 + n := by dsimp [i]; omega
      have hmul := Nat.mul_le_mul_right p (show 6 * (2 + i) + 6 ≤ 6 * (2 + n) + 6 by omega)
      omega
    exact ⟨steps + 1, by dsimp [B]; omega, by
      simpa [sj, withFrame_update reg hinj, w] using Code.Runs.seq hrun hpush⟩
  obtain ⟨steps, hcost, hrun⟩ := repeatOnes_run (reg .trials) _ n B [] (by simp) sj body
  refine ⟨steps, ?_, ?_⟩
  · simpa [B, Nat.add_assoc] using hcost
  · simpa [allDivisors, sj, vj, withFrame_update reg hinj] using hrun

private def startDivisors : Code K :=
  .seq (copyStack (reg .value) (reg .trials) (reg .scratch))
    (.seq (.action (.pop (reg .trials)))
      (.test (reg .trials) Option.isSome
        (.seq (.action (.pop (reg .trials))) (.action (.push (reg .answer) true)))
        (.action (.push (reg .answer) false))))

private theorem startDivisors_run (v : PrimeFrame) (p : Nat)
    (hv : v .value = tally p) (ht : v .trials = []) (hs : v .scratch = []) (ha : v .answer = []) :
    ∃ steps ≤ 6 * p + 6,
      (startDivisors reg).Runs (withFrame reg base v)
        (withFrame reg base (Function.update
          (Function.update v .trials (tally (p - 2))) .answer [decide (2 ≤ p)])) steps := by
  have hcopy := primeCopy_run reg hinj base v .value .trials
    (by decide) (by decide) (by decide) hs
  rw [hv, ht, List.append_nil, List.length_replicate] at hcopy
  let v₁ := Function.update v .trials (tally p)
  let v₂ := Function.update v .trials (tally (p - 1))
  have hp := framePop_run reg hinj base v₁ .trials
  simp only [v₁, Function.update_self, tally_tail, Function.update_idem] at hp
  change (Code.action (.pop (reg .trials))).Runs _ (withFrame reg base v₂) _ at hp
  have hg : ((withFrame reg base v₂) (reg .trials)).head?.isSome =
      decide (p - 1 ≠ 0) := by
    simp only [withFrame_get reg hinj, v₂, Function.update_self, tally_head]
  by_cases hlarge : 2 ≤ p
  · have hne : p - 1 ≠ 0 := by omega
    have hpop := framePop_run reg hinj base v₂ .trials
    have hsub : p - 1 - 1 = p - 2 := by omega
    simp only [v₂, Function.update_self, tally_tail, Function.update_idem, hsub] at hpop
    have hpush := framePush_run reg hinj base
      (Function.update v .trials (tally (p - 2))) .answer true
    simp only [Function.update_of_ne (by decide : PrimeRegister.answer ≠ .trials), ha] at hpush
    have htest := Code.Runs.yes (k := reg .trials) (f := Option.isSome)
      (b := .action (.push (reg .answer) false))
      (by simpa [hne] using hg) (Code.Runs.seq hpop hpush)
    refine ⟨6 * p + 2 + (1 + (1 + (1 + 1))), by omega, ?_⟩
    simpa [startDivisors, hlarge] using Code.Runs.seq hcopy (Code.Runs.seq hp htest)
  · have hzero : p - 1 = p - 2 := by omega
    have hguard : p - 1 = 0 := by omega
    have hpush := framePush_run reg hinj base v₂ .answer false
    have hv₂ : v₂ .answer = [] := by simpa [v₂] using ha
    rw [hv₂] at hpush
    have htest := Code.Runs.no (k := reg .trials) (f := Option.isSome)
      (a := .seq (.action (.pop (reg .trials))) (.action (.push (reg .answer) true)))
      (by simpa [hguard] using hg) hpush
    refine ⟨6 * p + 2 + (1 + (1 + 1)), by omega, ?_⟩
    simpa [startDivisors, hlarge, hzero, v₂] using Code.Runs.seq hcopy (Code.Runs.seq hp htest)


/-- Trial division from 2 through the input prime label minus one. Every
trial counts the input marks once, cyclically reloading a unary divisor.
All scratch registers are returned empty. -/
private def primeCode : Code K :=
  .seq (startDivisors reg)
    (.seq (.action (.push (reg .divisor) true))
      (.seq (.action (.push (reg .divisor) true))
        (.seq (allDivisors reg) (clearStack (reg .divisor)))))

private def primeTimeBound (p : Nat) : Nat := (divisorCost p (p + 2) + 3) * p + 8 * p + 16

omit [DecidableEq K] hinj in
private theorem primeTimeBound_eq (p : Nat) :
    primeTimeBound p = 6 * p ^ 3 + 26 * p ^ 2 + 21 * p + 16 := by
  unfold primeTimeBound divisorCost
  ring

omit [DecidableEq K] hinj in
private theorem primeTimeBound_mono : Monotone primeTimeBound := by
  intro p q hpq
  rw [primeTimeBound_eq, primeTimeBound_eq]
  gcongr

private theorem primeCode_run (p : Nat) (hvalue : base (reg .value) = tally p)
    (hscratch : ∀ i ≠ .value, base (reg i) = []) :
    ∃ steps ≤ primeTimeBound p,
      (primeCode reg).Runs base (Function.update base (reg .answer) [decide p.Prime]) steps := by
  let v : PrimeFrame := fun | .value => tally p | _ => []
  let n := p - 2
  let ok : Bool := decide (2 ≤ p)
  let started := Function.update (Function.update v .trials (tally n)) .answer [ok]
  let one := Function.update started .divisor [true]
  let ready := Function.update (divisorLoopFrame v p 0 ok) .trials (tally n)
  let divided := Function.update (divisorLoopFrame v p n ok) .trials []
  have hb : withFrame reg base v = base := by
    apply withFrame_initial reg hinj
    intro i
    cases i
    · exact hvalue
    all_goals exact hscratch _ (by decide)
  obtain ⟨tstart, hstart, initial⟩ := startDivisors_run reg hinj base v p rfl rfl rfl rfl
  change (startDivisors reg).Runs (withFrame reg base v) (withFrame reg base started) _ at initial
  rw [hb] at initial
  have hpush₁ := framePush_run reg hinj base started .divisor true
  have hds : started .divisor = [] := by simp [started, v]
  rw [hds] at hpush₁
  change (Code.action (.push (reg .divisor) true)).Runs _ (withFrame reg base one) _ at hpush₁
  have hpush₂ := framePush_run reg hinj base one .divisor true
  have hone : one .divisor = [true] := Function.update_self _ _ _
  rw [hone] at hpush₂
  have hready : Function.update one .divisor [true, true] = ready := by
    funext i
    cases i <;> simp [one, started, ready, v, divisorLoopFrame, nondivisors, List.replicate_succ]
  rw [hready] at hpush₂
  obtain ⟨tloop, htloop, hloop⟩ := allDivisors_run reg hinj base v p n ok rfl rfl rfl rfl
  change (allDivisors reg).Runs (withFrame reg base ready) (withFrame reg base divided) _ at hloop
  have hclear := frameClear_run reg hinj base divided .divisor
  have hlen : (divided .divisor).length = 2 + n := by simp [divided, divisorLoopFrame]
  rw [hlen] at hclear
  have he : Function.update divided .divisor [] =
      Function.update v .answer [decide p.Prime] := by
    have hprime : (ok && nondivisors p n) = decide p.Prime := nondivisors_prime p
    funext i
    cases i <;> simp [divided, v, divisorLoopFrame, hprime]
  rw [he, ← withFrame_update reg hinj base v .answer, hb] at hclear
  refine ⟨tstart + (1 + (1 + (tloop + (2 * (2 + n) + 1)))), ?_,
    Code.Runs.seq initial (Code.Runs.seq hpush₁ (Code.Runs.seq hpush₂ (Code.Runs.seq hloop hclear)))⟩
  have hn : n ≤ p := by dsimp [n]; omega
  have hmono : divisorCost p (2 + n) ≤ divisorCost p (p + 2) := by
    unfold divisorCost
    have hmul := Nat.mul_le_mul_right p (show 6 * (2 + n) + 6 ≤ 6 * (p + 2) + 6 by omega)
    omega
  have hprod := Nat.mul_le_mul (Nat.add_le_add_right hmono 3) hn
  unfold primeTimeBound
  omega

end StackProgram

namespace StackProgram

variable {K : Type} [DecidableEq K]

/-- Read one raw selection bit for each unary mark. Missing bits are counted
on the error stack. The selected bits accumulate in reverse order. -/
private def collectMask (input count reverseMask error : K) : Code K :=
  repeatOnes count (.test input Option.isSome (.action (.move input reverseMask))
    (.action (.push error true)))

private def maskStore (input count reverseMask error : K) (s : Store K)
    (w mask errors : Word) (d : Nat) : Store K :=
  Function.update (Function.update (Function.update (Function.update s input w)
    reverseMask mask) error errors) count (List.replicate d true)

private theorem collectMask_run (input count reverseMask error : K)
    (hic : input ≠ count) (hir : input ≠ reverseMask) (hie : input ≠ error)
    (hcr : count ≠ reverseMask) (hce : count ≠ error) (hre : reverseMask ≠ error)
    (s : Store K) (w mask errors : Word) (d : Nat) :
    (collectMask input count reverseMask error).Runs
      (maskStore input count reverseMask error s w mask errors d)
      (maskStore input count reverseMask error s (w.drop d) ((w.take d).reverse ++ mask)
        (List.replicate (d - w.length) true ++ errors) 0) (4 * d + 1) := by
  induction d generalizing w mask errors with
  | zero =>
    simp only [collectMask, repeatOnes, Nat.mul_zero, Nat.zero_add, Nat.zero_sub,
      List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, List.replicate_zero]
    apply Code.Runs.stop
    simp [maskStore]
  | succ d ih =>
    let t := maskStore input count reverseMask error s w mask errors d
    have hpop := Code.Runs.action (.pop count)
      (maskStore input count reverseMask error s w mask errors (d + 1))
    simp only [Action.perform, maskStore, Function.update_self, Function.update_idem,
      List.replicate_succ, List.tail_cons] at hpop
    have hg : ((maskStore input count reverseMask error s w mask errors (d + 1) count).head?
        == some true) = true := by simp [maskStore, List.replicate_succ]
    cases w with
    | nil =>
      have hcond : (t input).head?.isSome = false := by
        simp [t, maskStore, hic, hir, hie]
      have hpush := Code.Runs.action (.push error true) t
      have he : (Action.push error true).perform t =
          maskStore input count reverseMask error s [] mask (true :: errors) d := by
        have ht : t error = errors := by simp [t, maskStore, hce.symm]
        simp only [Action.perform, ht]
        simp only [t, maskStore]
        rw [Function.update_comm hce, Function.update_idem]
      rw [he] at hpush
      have hstep := Code.Runs.no (k := input) (f := Option.isSome)
        (a := .action (.move input reverseMask)) hcond hpush
      have hrest := ih [] mask (true :: errors)
      have hrun := Code.Runs.again (k := count) (f := (· == some true)) hg (Code.Runs.seq hpop hstep) hrest
      have hcost : 1 + (1 + (1 + 1)) + (4 * d + 1) = 4 * (d + 1) + 1 := by omega
      rw [hcost] at hrun
      simpa [collectMask, repeatOnes, List.replicate_succ', List.append_assoc] using hrun
    | cons b rest =>
      have hcond : (t input).head?.isSome = true := by simp [t, maskStore, hic, hir, hie]
      have hmove := Code.Runs.action (.move input reverseMask) t
      have he : (Action.move input reverseMask).perform t =
          maskStore input count reverseMask error s rest (b :: mask) errors d := by
        have ht : t input = b :: rest := by simp [t, maskStore, hic, hir, hie]
        have hm : (Function.update t input rest) reverseMask = mask := by
          simp [t, maskStore, hir.symm, hcr.symm, hre]
        simp only [Action.perform, ht, hm]
        simp only [t, maskStore]
        rw [Function.update_comm hic.symm, Function.update_comm hie.symm,
          Function.update_comm hir.symm, Function.update_idem]
        rw [Function.update_comm hcr, Function.update_comm hre.symm, Function.update_idem]
      rw [he] at hmove
      have hstep := Code.Runs.yes (k := input) (f := Option.isSome)
        (b := .action (.push error true)) hcond hmove
      have hrest := ih rest (b :: mask) errors
      have hrun := Code.Runs.again (k := count) (f := (· == some true)) hg (Code.Runs.seq hpop hstep) hrest
      have hcost : 1 + (1 + (1 + 1)) + (4 * d + 1) = 4 * (d + 1) + 1 := by omega
      rw [hcost] at hrun
      simpa [collectMask, repeatOnes, List.append_assoc] using hrun

/-- Extract a raw membership mask into its own stack in coordinate order. -/
private def copyMask (input count dest reverseMask error : K) : Code K :=
  .seq (collectMask input count reverseMask error) (moveStack reverseMask dest)

private theorem copyMask_run (input count dest reverseMask error : K)
    (hic : input ≠ count) (hir : input ≠ reverseMask) (hie : input ≠ error)
    (hcr : count ≠ reverseMask) (hce : count ≠ error) (hre : reverseMask ≠ error)
    (hid : input ≠ dest) (hcd : count ≠ dest) (hrd : reverseMask ≠ dest) (hed : error ≠ dest)
    (s : Store K) (d : Nat) (hcount : s count = List.replicate d true)
    (hrev : s reverseMask = []) (herr : s error = []) (hdest : s dest = []) :
    ∃ cost ≤ 6 * d + 2,
      (copyMask input count dest reverseMask error).Runs s
        (Function.update (Function.update (Function.update (Function.update s input
          ((s input).drop d)) count []) error (List.replicate (d - (s input).length) true))
          dest ((s input).take d)) cost := by
  let w := s input
  let missing := List.replicate (d - w.length) true
  let v := maskStore input count reverseMask error s (w.drop d) ((w.take d).reverse) missing 0
  have hscan := collectMask_run input count reverseMask error hic hir hie hcr hce hre s w [] [] d
  simp only [List.append_nil] at hscan
  change (collectMask input count reverseMask error).Runs
    (maskStore input count reverseMask error s w [] [] d) v (4 * d + 1) at hscan
  have hinit : maskStore input count reverseMask error s w [] [] d = s := by
    have hr : Function.update s reverseMask [] = s := Function.update_eq_self_iff.mpr hrev.symm
    have he : Function.update s error [] = s := Function.update_eq_self_iff.mpr herr.symm
    have hc : Function.update s count (List.replicate d true) = s :=
      Function.update_eq_self_iff.mpr hcount.symm
    rw [maskStore, Function.update_eq_self, hr, he, hc]
  rw [hinit] at hscan
  have hmove := moveStack_run reverseMask dest hrd v
  have hr : v reverseMask = (w.take d).reverse := by simp [v, maskStore, hcr.symm, hre]
  have hd : v dest = [] := by
    simp [v, maskStore, hid.symm, hcd.symm, hrd.symm, hed.symm, hdest]
  rw [hr, hd, List.length_reverse, List.reverse_reverse, List.append_nil] at hmove
  have hfin : Function.update v reverseMask [] =
      Function.update (Function.update (Function.update s input (w.drop d)) count []) error missing := by
    simp only [v, maskStore, List.replicate_zero]
    have hclean : Function.update (Function.update s input (w.drop d)) reverseMask [] =
        Function.update s input (w.drop d) :=
      Function.update_eq_self_iff.mpr (by simp [hir.symm, hrev])
    rw [Function.update_comm hcr, Function.update_comm hre.symm, Function.update_idem,
      hclean, Function.update_comm hce.symm]
  rw [hfin] at hmove
  refine ⟨(4 * d + 1) + (2 * (w.take d).length + 1), ?_, Code.Runs.seq hscan hmove⟩
  have ht : (w.take d).length ≤ d := by simp
  omega

end StackProgram
namespace StackProgram

/-- Dispatch on the length of a unary tally using a finite Boolean table.
A length beyond the end of the table has answer false. -/
private def tableTest {K : Type} (input output : K) : List Bool → Code K
  | [] => .seq (clearStack input) (.action (.push output false))
  | b :: bs => .test input Option.isSome
      (.seq (.action (.pop input)) (tableTest input output bs))
      (.action (.push output b))

private theorem tableTest_run {K : Type} [DecidableEq K] (input output : K)
    (hne : input ≠ output) (table : List Bool) (s : Store K) :
    ∃ steps ≤ 2 * (s input).length + 2, (tableTest input output table).Runs s
      (Function.update (Function.update s input []) output
        ((table[(s input).length]?.getD false) :: s output)) steps := by
  induction table generalizing s with
  | nil =>
    have hc := clearStack_run input s
    have hp := Code.Runs.action (.push output false) (Function.update s input [])
    simp only [Action.perform, Function.update_of_ne hne.symm] at hp
    refine ⟨(2 * (s input).length + 1) + 1, by omega, ?_⟩
    simpa [tableTest] using Code.Runs.seq hc hp
  | cons b bs ih =>
    cases hw : s input with
    | nil =>
      have ht : (s input).head?.isSome = false := by simp [hw]
      have he : Function.update s input [] = s := by rw [← hw, Function.update_eq_self]
      refine ⟨2, by simp [hw], ?_⟩
      simpa [tableTest, he, hw, Action.perform] using
        Code.Runs.no (a := .seq (.action (.pop input)) (tableTest input output bs)) ht
          (Code.Runs.action (.push output b) s)
    | cons v vs =>
      let u := Function.update s input vs
      have hu : u input = vs := by simp [u]
      have hy : u output = s output := by simp [u, Function.update_of_ne hne.symm]
      obtain ⟨n, hn, hr⟩ := ih u
      have ht : (s input).head?.isSome = true := by simp [hw]
      have hp := Code.Runs.action (.pop input) s
      simp only [Action.perform, hw, List.tail_cons] at hp
      change (Code.action (.pop input)).Runs s u 1 at hp
      rw [hu, hy] at hr
      have he : Function.update u input [] = Function.update s input [] := by
        simp [u, Function.update_idem]
      rw [he] at hr
      refine ⟨1 + (1 + n), by rw [hu] at hn; simp [hw]; omega, ?_⟩
      simpa [tableTest, hw] using Code.Runs.yes (b := .action (.push output b)) ht
        (Code.Runs.seq hp hr)

private def arityDivisors (m : Nat) : List Bool :=
  (List.range m).map fun p => decide (p ∣ m - 1)

private theorem arityDivisors_apply {m : Nat} (hm : 3 ≤ m) (p : Nat) :
    ((arityDivisors m)[p]?.getD false) = decide (p ∣ m - 1) := by
  by_cases h : p < m
  · simp [arityDivisors, List.getElem?_map, List.getElem?_range, h]
  · have hn : ¬p ∣ m - 1 := fun hdiv => h (by
      have hd := Nat.le_of_dvd (by omega) hdiv
      omega)
    simp [arityDivisors, List.getElem?_map, List.getElem?_range, h, hn]

end StackProgram

namespace StackProgram

private def discardOnes {K : Type} (input : K) : Code K :=
  .loop input (· == some true) (.action (.pop input))

private theorem discardOnes_run {K : Type} [DecidableEq K] (input : K)
    (s : Store K) (n : Nat) (tail : Word) (ht : tail.head? ≠ some true) :
    (discardOnes input).Runs (Function.update s input (List.replicate n true ++ tail))
      (Function.update s input tail) (2 * n + 1) := by
  induction n with
  | zero =>
    simpa [discardOnes] using
      (Code.Runs.stop (k := input) (f := (· == some true)) (body := .action (.pop input))
        (s := Function.update s input tail) (by simp [ht]))
  | succ n ih =>
    have hp := Code.Runs.action (.pop input)
      (Function.update s input (List.replicate (n + 1) true ++ tail))
    simp only [Action.perform, Function.update_self, List.replicate_succ,
      List.cons_append, List.tail_cons, Function.update_idem] at hp
    have hr := Code.Runs.again (k := input) (f := (· == some true))
      (by simp [List.replicate_succ]) hp ih
    simpa only [discardOnes, List.replicate_succ, List.cons_append, show 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 by omega] using hr

private def takeCell {K : Type} (input out : K) (keep : Bool) : Code K :=
  if keep then .seq (scanOnes input out)
    (.seq (.action (.pop input)) (.action (.push out false)))
  else .seq (discardOnes input) (.action (.pop input))

private theorem takeCell_run {K : Type} [DecidableEq K] (input out : K)
    (hio : input ≠ out) (keep : Bool) (s : Store K) (n : Nat) (tail : Word) :
    ∃ steps ≤ 2 * n + 3, (takeCell input out keep).Runs
      (Function.update s input (unary n ++ tail))
      (Function.update (Function.update s input tail) out
        ((if keep then (unary n).reverse else []) ++ s out)) steps := by
  cases keep with
  | false =>
    have hs := discardOnes_run input s n (false :: tail) (by simp)
    have hp := Code.Runs.action (.pop input) (Function.update s input (false :: tail))
    simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
    have he : Function.update (Function.update s input tail) out (s out) =
        Function.update s input tail := by
      rw [← Function.update_of_ne hio.symm _ s, Function.update_eq_self]
    refine ⟨2 * n + 1 + 1, by omega, ?_⟩
    simpa [takeCell, unary, List.append_assoc, he] using Code.Runs.seq hs hp
  | true =>
    let u := Function.update (Function.update s input (false :: tail)) out
      (List.replicate n true ++ s out)
    have hs := scanOnes_run input out hio s n (false :: tail) (by simp)
    have hp := Code.Runs.action (.pop input) u
    have hu : (Action.pop input).perform u =
        Function.update (Function.update s input tail) out (List.replicate n true ++ s out) := by
      simp only [Action.perform, u, Function.update_of_ne hio, Function.update_self, List.tail_cons]
      rw [Function.update_comm hio.symm, Function.update_idem, Function.update_comm hio]
    rw [hu] at hp
    have hq := Code.Runs.action (.push out false)
      (Function.update (Function.update s input tail) out (List.replicate n true ++ s out))
    simp only [Action.perform, Function.update_self, Function.update_idem] at hq
    refine ⟨2 * n + 3, le_rfl, ?_⟩
    simpa [takeCell, u, unary, List.append_assoc, List.reverse_append, List.reverse_replicate,
      Nat.add_assoc] using Code.Runs.seq hs (Code.Runs.seq hp hq)

/-- Traverse the mask and the scalar records in their existing order. Kept
records are accumulated in reverse order for a final stack transfer. -/
private def selectCells {K : Type} (input mask out : K) : Code K :=
  .loop mask Option.isSome
    (.seq (.test mask (· == some true) (takeCell input out true) (takeCell input out false))
      (.action (.pop mask)))

private def selectedCells (xs : List (Bool × Nat)) : Word :=
  (xs.filter Prod.fst).flatMap (unary ∘ Prod.snd)

private theorem selectCells_run {K : Type} [DecidableEq K] (input mask out : K)
    (him : input ≠ mask) (hio : input ≠ out) (hmo : mask ≠ out)
    (xs : List (Bool × Nat)) (s : Store K) (tail : Word) :
    ∃ steps ≤ 2 * (xs.flatMap (unary ∘ Prod.snd)).length + 4 * xs.length + 1,
      (selectCells input mask out).Runs
        (Function.update (Function.update s input (xs.flatMap (unary ∘ Prod.snd) ++ tail))
          mask (xs.map Prod.fst))
        (Function.update (Function.update (Function.update s input tail) mask []) out
          ((selectedCells xs).reverse ++ s out)) steps := by
  induction xs generalizing s with
  | nil =>
    have he : Function.update (Function.update (Function.update s input tail) mask []) out
        (s out) = Function.update (Function.update s input tail) mask [] := by
      apply Function.update_eq_self_iff.mpr
      simp [Function.update_of_ne hmo.symm, Function.update_of_ne hio.symm]
    refine ⟨1, by simp, ?_⟩
    simpa [selectCells, selectedCells, he] using
      (Code.Runs.stop (k := mask) (f := Option.isSome)
        (body := .seq (.test mask (· == some true) (takeCell input out true)
          (takeCell input out false)) (.action (.pop mask)))
        (s := Function.update (Function.update s input tail) mask []) (by simp))
  | cons a xs ih =>
    obtain ⟨b, n⟩ := a
    let mid := xs.flatMap (unary ∘ Prod.snd) ++ tail
    let s₀ := Function.update s mask (b :: xs.map Prod.fst)
    let emitted := (if b then (unary n).reverse else []) ++ s out
    let s₁ := Function.update s out emitted
    let u := Function.update (Function.update s₀ input mid) out emitted
    obtain ⟨i, hi, hcell⟩ := takeCell_run input out hio b s₀ n mid
    have hs₀ : s₀ out = s out := by simp [s₀, Function.update_of_ne hmo.symm]
    rw [hs₀] at hcell
    have hstart : Function.update s₀ input (unary n ++ mid) =
        Function.update (Function.update s input
          (((b, n) :: xs).flatMap (unary ∘ Prod.snd) ++ tail)) mask
            (((b, n) :: xs).map Prod.fst) := by
      simp [s₀, mid, List.append_assoc, Function.update_comm him.symm]
    have hmask : u mask = b :: xs.map Prod.fst := by
      simp [u, s₀, Function.update_of_ne hmo, Function.update_of_ne him.symm]
    have hpop : (Action.pop mask).perform u =
        Function.update (Function.update s₁ input mid) mask (xs.map Prod.fst) := by
      simp only [Action.perform, hmask, List.tail_cons]
      funext k
      by_cases hm : k = mask
      · subst k
        simp
      · by_cases hi : k = input
        · subst k
          simp [u, him, hio]
        · by_cases ho : k = out
          · subst k
            simp [s₁, u, hmo.symm, hio.symm]
          · simp [u, s₀, s₁, hm, hi, ho]
    have ho : Function.update (Function.update (Function.update s₁ input tail) mask []) out
        ((selectedCells xs).reverse ++ s₁ out) =
        Function.update (Function.update (Function.update s input tail) mask []) out
          ((selectedCells ((b, n) :: xs)).reverse ++ s out) := by
      funext k
      by_cases hk : k = out
      · subst k
        cases b <;> simp [s₁, emitted, selectedCells, List.reverse_append, List.append_assoc]
      · by_cases hi : k = input
        · subst k
          simp [hio, him]
        · by_cases hm : k = mask
          · subst k
            simp [hmo]
          · simp [s₁, hk, hi, hm]
    have htest :
        (Code.test mask (· == some true) (takeCell input out true)
          (takeCell input out false)).Runs (Function.update s₀ input (unary n ++ mid)) u (1 + i) := by
      cases b
      · apply Code.Runs.no _ hcell
        simp [s₀, Function.update_of_ne him.symm]
      · apply Code.Runs.yes _ hcell
        simp [s₀, Function.update_of_ne him.symm]
    have hnext := Code.Runs.action (.pop mask) u
    rw [hpop] at hnext
    obtain ⟨j, hj, htail⟩ := ih s₁
    rw [ho] at htail
    have hnonempty : (Function.update s₀ input (unary n ++ mid) mask).head?.isSome = true := by
      simp [s₀, Function.update_of_ne him.symm]
    have hl := Code.Runs.again (k := mask) (f := Option.isSome) hnonempty
      (Code.Runs.seq htest hnext) htail
    rw [hstart] at hl
    refine ⟨1 + (1 + i + 1) + j, ?_, hl⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Function.comp_apply,
      Prod.snd, unaryLength]
    omega

end StackProgram

namespace StackProgram

section FinitePrefixDictionary

variable {K : Type} [DecidableEq K]

/-- A finite prefix dictionary dispatches on one input cell at a time. Its
leaves are selected at machine construction, including a possible empty key. -/
private inductive PrefixTrie (α : Type)
  | reject
  | accept (value : α)
  | branch (onFalse onTrue : PrefixTrie α)

private def PrefixTrie.scan {α : Type} : PrefixTrie α → Word → Option α × Word
  | .reject, w => (none, w)
  | .accept a, w => (some a, w)
  | .branch _ _, [] => (none, [])
  | .branch f t, b :: w => (if b then t else f).scan w

private def PrefixTrie.height {α : Type} : PrefixTrie α → Nat
  | .reject | .accept _ => 0
  | .branch f t => 1 + max f.height t.height

private def PrefixTrie.code {α : Type} (input : K) (success : α → Code K) (failure : Code K) :
    PrefixTrie α → Code K
  | .reject => failure
  | .accept a => success a
  | .branch f t =>
    .test input Option.isSome
      (.test input (· == some true)
        (.seq (.action (.pop input)) (t.code input success failure))
        (.seq (.action (.pop input)) (f.code input success failure)))
      failure

private theorem PrefixTrie.code_runs {α : Type} (trie : PrefixTrie α) (s : Store K)
    (input : K) (success : α → Code K) (failure : Code K)
    (out : Option α → Store K → Store K) (B : Nat) (eval : ∀ (o : Option α) (v : Store K),
      ∃ n ≤ B, ((o.map success).getD failure).Runs v (out o v) n) :
    let result := trie.scan (s input)
    ∃ n ≤ 3 * trie.height + B,
      (trie.code input success failure).Runs s
        (out result.1 (Function.update s input result.2)) n := by
  induction trie generalizing s with
  | reject =>
    simpa [PrefixTrie.scan, PrefixTrie.code, PrefixTrie.height, Function.update_eq_self] using eval none s
  | accept v =>
    simpa [PrefixTrie.scan, PrefixTrie.code, PrefixTrie.height, Function.update_eq_self] using eval (some v) s
  | branch f t ihf iht =>
    cases hs : s input with
    | nil =>
      have he : Function.update s input [] = s := by rw [← hs, Function.update_eq_self]
      obtain ⟨n, hn, hr⟩ := eval none s
      refine ⟨1 + n, ?_, ?_⟩
      · simp only [PrefixTrie.height]; omega
      · simp only [hs, PrefixTrie.scan, he, PrefixTrie.code]
        apply Code.Runs.no
        · simp [hs]
        · exact hr
    | cons b tail =>
      let v := Function.update s input tail
      have hv : v input = tail := Function.update_self _ _ _
      have hp : (Action.pop input).perform s = v := by
        simp [Action.perform, hs, v]
      have hp' : (Code.action (.pop input)).Runs s v 1 := by
        simpa only [hp] using Code.Runs.action (.pop input) s
      cases b
      · obtain ⟨n, hn, hr⟩ := ihf v
        simp only [hv, v, Function.update_idem] at hr
        refine ⟨1 + (1 + (1 + n)), ?_, ?_⟩
        · have hmax := Nat.le_max_left f.height t.height
          simp only [PrefixTrie.height]; omega
        · simp only [hs, PrefixTrie.scan, Bool.false_eq_true, ite_false, PrefixTrie.code]
          apply Code.Runs.yes
          · simp [hs]
          · apply Code.Runs.no
            · simp [hs]
            · exact Code.Runs.seq hp' hr
      · obtain ⟨n, hn, hr⟩ := iht v
        simp only [hv, v, Function.update_idem] at hr
        refine ⟨1 + (1 + (1 + n)), ?_, ?_⟩
        · have hmax := Nat.le_max_right f.height t.height
          simp only [PrefixTrie.height]; omega
        · simp only [hs, PrefixTrie.scan, ite_true, PrefixTrie.code]
          apply Code.Runs.yes
          · simp [hs]
          · apply Code.Runs.yes
            · simp [hs]
            · exact Code.Runs.seq hp' hr

private def prefixBranch {α : Type} (bit : Bool) (entries : List (Word × α)) :
    List (Word × α) :=
  entries.filterMap fun
    | (b :: rest, a) => if b = bit then some (rest, a) else none
    | ([], _) => none

private theorem mem_prefixBranch {α : Type} {bit : Bool} {entries : List (Word × α)}
    {key : Word} {a : α} :
    (key, a) ∈ prefixBranch bit entries ↔ (bit :: key, a) ∈ entries := by
  constructor
  · intro h
    obtain ⟨⟨word, value⟩, hm, he⟩ := List.mem_filterMap.mp h
    cases word with
    | nil => simp at he
    | cons b rest =>
      by_cases hb : b = bit
      · simp [hb] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hb ▸ hm
      · simp [hb] at he
  · intro h
    apply List.mem_filterMap.mpr
    exact ⟨(bit :: key, a), h, by simp⟩

private def prefixTerminal {α : Type} (entries : List (Word × α)) : Option α :=
  (entries.find? fun e => e.1.isEmpty).map Prod.snd

private theorem prefixTerminal_mem {α : Type} {entries : List (Word × α)} {a : α}
    (h : prefixTerminal entries = some a) : ([], a) ∈ entries := by
  obtain ⟨⟨key, v⟩, hs, hv⟩ := Option.map_eq_some_iff.mp h
  dsimp at hv
  subst v
  have hk := List.find?_some (p := fun e : Word × α => e.1.isEmpty) hs
  have hm := List.mem_of_find?_eq_some hs
  cases key with
  | nil => exact hm
  | cons b rest => simp at hk

private theorem prefixTerminal_none {α : Type} {entries : List (Word × α)}
    (h : prefixTerminal entries = none) {a : α} : ([], a) ∉ entries := by
  intro hm
  obtain ⟨e, hs⟩ := Option.isSome_iff_exists.mp <|
    (List.find?_isSome (p := fun e : Word × α => e.1.isEmpty)).mpr ⟨([], a), hm, rfl⟩
  simp [prefixTerminal, hs] at h

private def PrefixTrie.build {α : Type} : Nat → List (Word × α) → PrefixTrie α
  | 0, entries =>
    match prefixTerminal entries with
    | some a => .accept a
    | none => .reject
  | n + 1, entries =>
    match prefixTerminal entries with
    | some a => .accept a
    | none => .branch (.build n (prefixBranch false entries)) (.build n (prefixBranch true entries))

private theorem PrefixTrie.build_height {α : Type} (n : Nat) (entries : List (Word × α)) :
    (PrefixTrie.build n entries).height ≤ n := by
  induction n generalizing entries with
  | zero =>
    unfold PrefixTrie.build
    split <;> rfl
  | succ n ih =>
    unfold PrefixTrie.build
    split
    · exact Nat.zero_le _
    · have h := max_le (ih (prefixBranch false entries)) (ih (prefixBranch true entries))
      simp only [PrefixTrie.height]
      omega

private def CompatibleKeys {α : Type} (entries : List (Word × α)) : Prop :=
  ∀ {key other : Word} {a b : α} {suffix tail : Word},
    (key, a) ∈ entries → (other, b) ∈ entries → key ++ suffix = other ++ tail →
      a = b ∧ suffix = tail

private theorem compatibleKeys_branch {α : Type} {entries : List (Word × α)}
    (keys : CompatibleKeys entries) (bit : Bool) :
    CompatibleKeys (prefixBranch bit entries) := by
  intro key other a b suffix tail ha hb he
  exact keys (mem_prefixBranch.mp ha) (mem_prefixBranch.mp hb) (congrArg (List.cons bit) he)

private theorem PrefixTrie.build_sound {α : Type} (n : Nat) {entries : List (Word × α)}
    {w rest : Word} {a : α} (h : (PrefixTrie.build n entries).scan w = (some a, rest)) :
    ∃ key, (key, a) ∈ entries ∧ w = key ++ rest := by
  induction n generalizing entries w with
  | zero =>
    unfold PrefixTrie.build at h
    split at h
    · rename_i value hv
      simp only [PrefixTrie.scan, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], prefixTerminal_mem hv, rfl⟩
    · simp [PrefixTrie.scan] at h
  | succ n ih =>
    unfold PrefixTrie.build at h
    split at h
    · rename_i value hv
      simp only [PrefixTrie.scan, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], prefixTerminal_mem hv, rfl⟩
    · cases w with
      | nil => simp [PrefixTrie.scan] at h
      | cons bit tail =>
        have ht : (PrefixTrie.build n (prefixBranch bit entries)).scan tail = (some a, rest) := by
          cases bit <;> exact h
        obtain ⟨key, hk, he⟩ := ih ht
        exact ⟨bit :: key, mem_prefixBranch.mp hk, congrArg (List.cons bit) he⟩

private theorem PrefixTrie.build_complete {α : Type} (n : Nat) {entries : List (Word × α)}
    (keys : CompatibleKeys entries) {key rest : Word} {a : α}
    (hkey : (key, a) ∈ entries) (hsize : key.length ≤ n) :
    (PrefixTrie.build n entries).scan (key ++ rest) = (some a, rest) := by
  induction n generalizing entries key with
  | zero =>
    have hn : key = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsize)
    subst key
    unfold PrefixTrie.build
    split
    · rename_i v hv
      have he := keys (prefixTerminal_mem hv) hkey (rfl : [] ++ rest = [] ++ rest)
      simp only [PrefixTrie.scan, he.1, List.nil_append]
    · rename_i h
      exact (prefixTerminal_none h hkey).elim
  | succ n ih =>
    unfold PrefixTrie.build
    split
    · rename_i v hv
      have he := keys (prefixTerminal_mem hv) hkey (rfl : [] ++ (key ++ rest) = key ++ rest)
      simp only [PrefixTrie.scan, he.1, he.2]
    · rename_i ht
      cases key with
      | nil => exact (prefixTerminal_none ht hkey).elim
      | cons bit front =>
        have hrec := ih (compatibleKeys_branch keys bit) (mem_prefixBranch.mpr hkey) (by
          simpa only [List.length_cons, Nat.add_le_add_iff_right] using hsize)
        cases bit <;> exact hrec


end FinitePrefixDictionary
end StackProgram

private theorem encodeVector_flat {P : PrimeSpace} (x : P.Point) :
    encodeVector x = (MembershipQuerySpec.coordinates P).flatMap (fun c => unary (x c.1 c.2).val) := by
  simp [encodeVector, MembershipQuerySpec.coordinates, List.flatMap_assoc, List.flatMap_map]


private theorem sorted_block {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes) :
    (blockCoordinates P s p).sort =
      (List.finRange (P.dimension p)).filter fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s) := by
  apply (blockCoordinates P s p).sortedLT_sort.eq_of_mem_iff
    (((List.sortedLT_finRange (P.dimension p)).pairwise.sublist (List.filter_sublist)).sortedLT)
  simp [blockCoordinates]

private def ambientCoordinate {P : PrimeSpace} (s : Finset P.Coordinate) :
    (projectionSpace P s).Coordinate → P.Coordinate :=
  fun c => ⟨c.1, (selectIndex P s c.1 c.2).val⟩

private theorem ambientCoordinate_sort {P : PrimeSpace} (s : Finset P.Coordinate) :
    (MembershipQuerySpec.coordinates (projectionSpace P s)).map (ambientCoordinate s) =
      (MembershipQuerySpec.coordinates P).filter fun c => decide (c ∈ s) := by
  simp only [MembershipQuerySpec.coordinates, List.map_flatMap, List.filter_flatMap]
  apply List.flatMap_congr
  intro p _
  rw [List.map_map, List.filter_map]
  change ((List.finRange (blockCoordinates P s p).card).map fun i =>
     (⟨p, (blockCoordinates P s p).orderEmbOfFin rfl i⟩ : P.Coordinate)) =
     ((List.finRange (P.dimension p)).filter fun i =>
       decide ((⟨p, i⟩ : P.Coordinate) ∈ s)).map (fun i => ⟨p, i⟩)
  rw [← sorted_block s p, ← Finset.listMap_orderEmbOfFin_finRange _ rfl, List.map_map]
  rfl


private theorem coordinates_complete (P : PrimeSpace) (c : P.Coordinate) :
    c ∈ MembershipQuerySpec.coordinates P := by
  obtain ⟨p, i⟩ := c
  exact List.mem_flatMap.mpr ⟨p, by simp, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩

private theorem coordinates_nodup (P : PrimeSpace) :
    (MembershipQuerySpec.coordinates P).Nodup :=
  List.Nodup.sigma (Finset.sort_nodup _ _) (fun p => List.nodup_finRange (P.dimension p))



theorem coordinateCount (P : PrimeSpace) :
    (MembershipQuerySpec.coordinates P).length = Fintype.card P.Coordinate := by
  have he : (MembershipQuerySpec.coordinates P).toFinset = Finset.univ := by
    ext c
    simp [coordinates_complete P c]
  rw [← List.toFinset_card_of_nodup (coordinates_nodup P), he, Finset.card_univ]

theorem selectedCoordinateCount {P : PrimeSpace} (s : Finset P.Coordinate) :
    Fintype.card (projectionSpace P s).Coordinate = s.card := by
  let cs := (MembershipQuerySpec.coordinates P).filter fun c => decide (c ∈ s)
  have hcs : cs.toFinset = s := by
    ext c
    simp [cs, coordinates_complete P c]
  have hn : cs.Nodup := (coordinates_nodup P).filter _
  have hl := congrArg List.length (ambientCoordinate_sort s)
  simp only [List.length_map, coordinateCount] at hl
  change _ = cs.length at hl
  rw [hl, ← List.toFinset_card_of_nodup hn, hcs]

private theorem blockProject_single {P : PrimeSpace}
    (s : Finset P.Coordinate) (p : P.primes) (i : Fin (P.dimension p)) :
    blockProject P s p (Pi.single i 1) =
      if h : i ∈ blockCoordinates P s p then
        Pi.single ((selectIndex P s p).symm ⟨i, h⟩) 1 else 0 := by
  funext j
  change Pi.single i 1 (selectIndex P s p j).val = _
  by_cases h : i ∈ blockCoordinates P s p
  · rw [dite_eq_left h]
    have he : (selectIndex P s p j).val = i ↔ j = (selectIndex P s p).symm ⟨i, h⟩ := by
      rw [← (selectIndex P s p).apply_eq_iff_eq]
      rw [OrderIso.apply_symm_apply]
      exact ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
    simp only [Pi.single_apply, he]
  · rw [dite_eq_right h]
    have he : (selectIndex P s p j).val ≠ i := fun h' =>
      h (h' ▸ (selectIndex P s p j).property)
    simp only [Pi.single_apply, he, ite_false, Pi.zero_apply]

/-- An extended linear row writes the original right-hand side. Its scalar
stream inserts one zero exactly where the mask deletes an ambient coordinate. -/
theorem encodeExtendLinear {P : PrimeSpace} (s : Finset P.Coordinate)
    (p : P.primes) (f : (projectionSpace P s).Block p →ₗ[P.Scalar p] P.Scalar p)
    (hf : f ≠ 0) (rhs : P.Scalar p) :
    encodeEquation (extendEquation s (.linear p f hf rhs)) =
      true :: (unary p.val ++ unary rhs.val ++
        (List.finRange (P.dimension p)).flatMap fun i =>
          if h : i ∈ blockCoordinates P s p then
            unary (f (Pi.single ((selectIndex P s p).symm ⟨i, h⟩) 1)).val
          else unary 0) := by
  simp only [extendEquation, encodeEquation, LinearMap.comp_apply, blockProject_single]
  congr 3
  funext i
  by_cases h : i ∈ blockCoordinates P s p <;> simp [h]


namespace LocalTableDictionary

open scoped BigOperators

/-- Delete the dimension-zero entries from the scalar header. -/
def activeShape (P : PrimeSpace) : List (Nat × Nat) :=
  ((Finset.univ : Finset P.primes).sort.filter fun p => P.dimension p != 0).map
    fun p => (p.val, P.dimension p)

private theorem dimension_le_coordinate_card (P : PrimeSpace) (p : P.primes) :
    P.dimension p ≤ Fintype.card P.Coordinate := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using Finset.single_le_sum
    (s := (Finset.univ : Finset P.primes))
    (f := fun q : P.primes => Fintype.card (Fin (P.dimension q)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

private theorem activeShapeLength (P : PrimeSpace) :
    (activeShape P).length ≤ Fintype.card P.Coordinate := by
  have h (l : List P.primes) :
      (l.filter fun p => P.dimension p != 0).length ≤ (l.map P.dimension).sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      by_cases hp : P.dimension p = 0
      · simpa [hp]
      · simp only [List.filter_cons, hp, bne_iff_ne, ne_eq, not_false_eq_true,
          ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons]
        have hpos := Nat.pos_of_ne_zero hp
        omega
  simp only [activeShape, List.length_map, Fintype.card_sigma, Fintype.card_fin]
  refine (h _).trans_eq ?_
  let l := (Finset.univ : Finset P.primes).sort
  have ht : l.toFinset = Finset.univ := Finset.sort_toFinset _ _
  rw [← List.sum_toFinset P.dimension (Finset.sort_nodup _ _), ht]

/-- A constant finite index for ordered active prime/dimension data. -/
abbrev ActiveShapes (m k : Nat) := Σ n : Fin (k + 1), Fin n → (Fin m × Fin (k + 1))

def ActiveShapes.header {m k : Nat} (a : ActiveShapes m k) : List (Nat × Nat) :=
  List.ofFn fun i => ((a.2 i).1.val, (a.2 i).2.val)

/-- Every legal bounded scalar header indexes one fixed finite shape. -/
def indexActiveShape {m k : Nat} {P : PrimeSpace} (ha : validArity P m)
    (hs : Fintype.card P.Coordinate ≤ k) : ActiveShapes m k :=
  ⟨⟨(activeShape P).length, Nat.lt_succ_of_le ((activeShapeLength P).trans hs)⟩, fun i =>
    let a := (activeShape P).get i
    have ha' : a ∈ activeShape P := List.get_mem ..
    ⟨⟨a.1, by
      obtain ⟨p, hp, hp'⟩ := List.mem_map.mp ha'
      rw [← hp']
      obtain ⟨_, hpos⟩ := List.mem_filter.mp hp
      have h₁ := ha.1
      have h₂ := Nat.le_of_dvd (show 0 < m - 1 by omega) (ha.2 p (bne_iff_ne.mp hpos))
      omega⟩,
     ⟨a.2, by
      obtain ⟨p, _, h⟩ := List.mem_map.mp ha'
      rw [← h]
      exact Nat.lt_succ_of_le ((dimension_le_coordinate_card P p).trans hs)⟩⟩⟩

theorem indexActiveShape_header {m k : Nat} {P : PrimeSpace} (ha : validArity P m)
    (hs : Fintype.card P.Coordinate ≤ k) : (indexActiveShape ha hs).header = activeShape P := by
  unfold ActiveShapes.header indexActiveShape
  exact List.ofFn_get _


section RestrictPrimes

variable (P : PrimeSpace) (keep : P.primes → Bool)

def retainedPrimes : Finset Nat :=
  P.primes.filter fun p => ∃ h : p ∈ P.primes, keep ⟨p, h⟩ = true

abbrev retainedPrime (p : retainedPrimes P keep) : P.primes :=
  ⟨p.val, (Finset.mem_filter.mp p.property).1⟩

private theorem keep_retainedPrime (p : retainedPrimes P keep) :
    keep (retainedPrime P keep p) = true :=
  (Finset.mem_filter.mp p.property).2.elim fun _ h => h

abbrev restrictPrimes : PrimeSpace where
  primes := retainedPrimes P keep
  isPrime p hp := P.isPrime p (Finset.mem_filter.mp hp).1
  dimension p := P.dimension (retainedPrime P keep p)

def restrictPoint (x : P.Point) : (restrictPrimes P keep).Point :=
  fun p => x (retainedPrime P keep p)

abbrev liftPrime (p : P.primes) (hp : keep p = true) : (restrictPrimes P keep).primes :=
  ⟨p.val, Finset.mem_filter.mpr ⟨p.property, p.property, hp⟩⟩

@[simp] theorem retainedPrime_liftPrime (p : P.primes) (hp : keep p = true) :
    retainedPrime P keep (liftPrime P keep p hp) = p := by rfl

@[simp] theorem liftPrime_retainedPrime (p : (restrictPrimes P keep).primes) :
    liftPrime P keep (retainedPrime P keep p) (keep_retainedPrime P keep p) = p := by rfl

abbrev restrictCoordinate : (restrictPrimes P keep).Coordinate ↪ P.Coordinate where
  toFun c := ⟨retainedPrime P keep c.1, c.2⟩
  inj' := by
    rintro ⟨p, i⟩ ⟨q, j⟩ he
    obtain ⟨hq, he⟩ := (Sigma.mk.injEq ..).mp he
    have hpq : p = q := Subtype.ext (congrArg (fun a : P.primes => a.val) hq)
    subst q
    exact (Sigma.mk.injEq ..).mpr ⟨rfl, he⟩

def extendPoint (x : (restrictPrimes P keep).Point) : P.Point :=
  fun p => if h : keep p = true then x (liftPrime P keep p h) else 0

theorem extendPoint_restrictPoint (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (x : P.Point) : extendPoint P keep (restrictPoint P keep x) = x := by
  funext p i
  by_cases hp : keep p = true
  · unfold extendPoint
    rw [dite_eq_left hp]
    rfl
  · have hz := hkeep p (Bool.eq_false_iff.mpr hp)
    have hi := i.isLt
    omega

theorem restrictPoint_extendPoint (x : (restrictPrimes P keep).Point) :
    restrictPoint P keep (extendPoint P keep x) = x := by
  funext p i
  change (if h : keep (retainedPrime P keep p) = true then
    x (liftPrime P keep (retainedPrime P keep p) h)
    else (0 : P.Block (retainedPrime P keep p))) i = x p i
  rw [dite_eq_left (keep_retainedPrime P keep p)]

/-- Removing dimension-zero blocks preserves all scalar data. -/
def restrictPointEquiv (hkeep : ∀ p, keep p = false → P.dimension p = 0) :
    P.Point ≃ (restrictPrimes P keep).Point where
  toFun := restrictPoint P keep
  invFun := extendPoint P keep
  left_inv := extendPoint_restrictPoint P keep hkeep
  right_inv := restrictPoint_extendPoint P keep

private theorem retainedPrimeOrder :
    ((Finset.univ : Finset (restrictPrimes P keep).primes).sort).map (retainedPrime P keep) =
      ((Finset.univ : Finset P.primes).sort).filter keep := by
  have hlt : StrictMono (retainedPrime P keep) := fun _ _ h => h
  have hs := (Finset.univ : Finset (restrictPrimes P keep).primes).sortedLT_sort
  have ht := (Finset.univ : Finset P.primes).sortedLT_sort
  apply List.SortedLT.eq_of_mem_iff
  · exact (List.pairwise_map.mpr (hs.pairwise.imp fun h => hlt h)).sortedLT
  · exact (ht.pairwise.filter keep).sortedLT
  · intro p
    simp only [List.mem_map, List.mem_filter, Finset.mem_sort, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      exact keep_retainedPrime P keep q
    · intro hp
      exact ⟨liftPrime P keep p hp, rfl⟩

private theorem restrictCoordinates_list (hkeep : ∀ p, keep p = false → P.dimension p = 0) :
    (MembershipQuerySpec.coordinates (restrictPrimes P keep)).map (restrictCoordinate P keep) =
      MembershipQuerySpec.coordinates P := by
  simp only [MembershipQuerySpec.coordinates, List.map_flatMap, List.map_map]
  have hs (l : List P.primes) :
      (l.filter keep).flatMap (fun p => (List.finRange (P.dimension p)).map
        fun i => (⟨p, i⟩ : P.Coordinate)) =
      l.flatMap (fun p => (List.finRange (P.dimension p)).map fun i => ⟨p, i⟩) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      cases hp : keep p
      · simp [hp, hkeep p hp, ih]
      · simp [hp, ih]
  rw [← hs, ← retainedPrimeOrder, List.flatMap_map]
  rfl

theorem encodeVector_restrictPoint (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (x : P.Point) : encodeVector (restrictPoint P keep x) = encodeVector x := by
  have he {R : PrimeSpace} (y : R.Point) :
      encodeVector y = (MembershipQuerySpec.coordinates R).flatMap
        (fun c => TimeModelSpec.unary (y c.1 c.2).val) := by
    simp [encodeVector, MembershipQuerySpec.coordinates, List.flatMap_assoc, List.flatMap_map]
  rw [he, he, ← restrictCoordinates_list P keep hkeep, List.flatMap_map]
  rfl

private theorem keep_of_coordinate (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (c : P.Coordinate) : keep c.1 = true := by
  by_contra hc
  have hz := hkeep c.1 (Bool.eq_false_iff.mpr hc)
  have hi := c.2.isLt
  omega

def restrictCoordinateEquiv (hkeep : ∀ p, keep p = false → P.dimension p = 0) :
    (restrictPrimes P keep).Coordinate ≃ P.Coordinate where
  toFun := restrictCoordinate P keep
  invFun c := ⟨liftPrime P keep c.1 (keep_of_coordinate P keep hkeep c), c.2⟩
  left_inv := by rintro ⟨p, i⟩; rfl
  right_inv := by rintro ⟨p, i⟩; rfl

theorem restricted_blockCoordinates (s : Finset (restrictPrimes P keep).Coordinate)
    (p : (restrictPrimes P keep).primes) :
    blockCoordinates (restrictPrimes P keep) s p =
      blockCoordinates P (s.map (restrictCoordinate P keep)) (retainedPrime P keep p) := by
  ext i
  simp only [blockCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  change (⟨p, i⟩ : (restrictPrimes P keep).Coordinate) ∈ s ↔
    (restrictCoordinate P keep) ⟨p, i⟩ ∈ s.map (restrictCoordinate P keep)
  rw [Finset.mem_map']

theorem restrictPrimes_projectionSpace (s : Finset (restrictPrimes P keep).Coordinate) :
    restrictPrimes (projectionSpace P (s.map (restrictCoordinate P keep))) keep =
      projectionSpace (restrictPrimes P keep) s := by
  change PrimeSpace.mk _ _ _ = PrimeSpace.mk _ _ _
  congr 1
  funext p
  exact congrArg Finset.card (restricted_blockCoordinates P keep s p).symm

theorem keep_covers_projection
    (hkeep : ∀ p, keep p = false → P.dimension p = 0) (s : Finset P.Coordinate) :
    ∀ p, keep p = false → (projectionSpace P s).dimension p = 0 := by
  intro p hp
  change (blockCoordinates P s p).card = 0
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i _
  have hi := i.isLt
  have hz := hkeep p hp
  omega

def restrictProjectedPoint (s : Finset (restrictPrimes P keep).Coordinate)
    (x : (projectionSpace P (s.map (restrictCoordinate P keep))).Point) :
    (projectionSpace (restrictPrimes P keep) s).Point :=
  fun p i => x (retainedPrime P keep p)
    (Fin.cast (congrArg Finset.card (restricted_blockCoordinates P keep s p)) i)

private theorem orderEmbOfFin_cast {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t)
    (i : Fin s.card) :
    t.orderEmbOfFin rfl (Fin.cast (congrArg Finset.card h) i) = s.orderEmbOfFin rfl i := by
  subst t
  rfl

theorem restrictProjectedPoint_project (s : Finset (restrictPrimes P keep).Coordinate)
    (x : P.Point) :
    restrictProjectedPoint P keep s (project (s.map (restrictCoordinate P keep)) x) =
      project s (restrictPoint P keep x) := by
  funext p i
  unfold project restrictProjectedPoint restrictPoint
  exact congrArg (x (retainedPrime P keep p)) (orderEmbOfFin_cast (restricted_blockCoordinates P keep s p) i)

theorem restrictProjectedPoint_injective
    (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (s : Finset (restrictPrimes P keep).Coordinate) :
    Function.Injective (restrictProjectedPoint P keep s) := by
  intro x y h
  funext p i
  have hp := keep_of_coordinate (projectionSpace P (s.map (restrictCoordinate P keep))) keep
    (keep_covers_projection P keep hkeep _) ⟨p, i⟩
  have h' := congrFun (congrFun h (liftPrime P keep p hp))
    (Fin.cast (congrArg Finset.card (restricted_blockCoordinates P keep s
      (liftPrime P keep p hp))).symm i)
  simpa only [restrictProjectedPoint, Fin.cast_cast, Fin.cast_eq_self] using h'

private theorem retainedPrime_injective : Function.Injective (retainedPrime P keep) :=
  fun _ _ h => Subtype.ext (congrArg (fun p : P.primes => p.val) h)

/-- A coordinate update is unchanged by removing unused blocks. -/
theorem restrictPoint_replace (x : P.Point) (c : (restrictPrimes P keep).Coordinate)
    (a : (restrictPrimes P keep).Scalar c.1) :
    restrictPoint P keep (MembershipQuerySpec.replace x (restrictCoordinate P keep c) a) =
      MembershipQuerySpec.replace (restrictPoint P keep x) c a := by
  obtain ⟨c, i⟩ := c
  funext p j
  change (Function.update x (retainedPrime P keep c)
      (Function.update (x (retainedPrime P keep c)) i a)) (retainedPrime P keep p) j =
    (Function.update (restrictPoint P keep x) c
      (Function.update ((restrictPoint P keep x) c) i a)) p j
  by_cases hp : p = c
  · subst p
    simp only [Function.update_self]
    rfl
  · rw [Function.update_of_ne hp, Function.update_of_ne (fun h => hp (retainedPrime_injective P keep h))]
    rfl

theorem restrictPoint_unit (c : (restrictPrimes P keep).Coordinate) :
    restrictPoint P keep (unit P (restrictCoordinate P keep c)) = unit (restrictPrimes P keep) c := by
  obtain ⟨c, i⟩ := c
  funext p j
  change Pi.single (M := P.Block) (retainedPrime P keep c) (Pi.single i 1)
      (retainedPrime P keep p) j =
    Pi.single (M := (restrictPrimes P keep).Block) c (Pi.single i 1) p j
  by_cases hp : p = c
  · subst p
    simp
  · rw [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (fun h => hp (retainedPrime_injective P keep h))]

theorem restrictPoint_seeds (hkeep : ∀ p, keep p = false → P.dimension p = 0) :
    (MembershipQuerySpec.seeds P).map (restrictPoint P keep) =
      MembershipQuerySpec.seeds (restrictPrimes P keep) := by
  simp only [MembershipQuerySpec.seeds, List.map_cons, List.map_map]
  rw [← restrictCoordinates_list P keep hkeep, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact restrictPoint_unit P keep c

theorem restrictProjectedPoint_query (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (rows : Finset P.Point) (s : Finset (restrictPrimes P keep).Coordinate)
    (t : (projectionSpace P (s.map (restrictCoordinate P keep))).Point) :
    decide (∃ x ∈ rows, project (s.map (restrictCoordinate P keep)) x = t) =
    decide (∃ x ∈ rows.map (restrictPointEquiv P keep hkeep).toEmbedding,
      project s x = restrictProjectedPoint P keep s t) := by
  apply Bool.decide_congr
  constructor
  · rintro ⟨x, hx, ht⟩
    exact ⟨restrictPoint P keep x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
      (restrictProjectedPoint_project P keep s x).symm.trans
        (congrArg (restrictProjectedPoint P keep s) ht)⟩
  · rintro ⟨x, hx, ht⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    refine ⟨y, hy, restrictProjectedPoint_injective P keep hkeep s ?_⟩
    rw [restrictProjectedPoint_project]
    exact ht

def restrictMove (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (e : P.Coordinate × P.Point) :
    (restrictPrimes P keep).Coordinate × (restrictPrimes P keep).Point :=
  ((restrictCoordinateEquiv P keep hkeep).symm e.1, restrictPoint P keep e.2)

theorem restrictPoint_moves (hkeep : ∀ p, keep p = false → P.dimension p = 0) (x : P.Point) :
    (MembershipQuerySpec.moves x).map (restrictMove P keep hkeep) =
      MembershipQuerySpec.moves (restrictPoint P keep x) := by
  simp only [MembershipQuerySpec.moves, List.map_flatMap]
  rw [← restrictCoordinates_list P keep hkeep, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨p, i⟩ _
  change List.map (restrictMove P keep hkeep)
    (((MembershipQuerySpec.scalars P (retainedPrime P keep p)).erase
      (x (retainedPrime P keep p) i)).map
      fun a => (restrictCoordinate P keep ⟨p, i⟩,
        MembershipQuerySpec.replace x (restrictCoordinate P keep ⟨p, i⟩) a)) =
    (((MembershipQuerySpec.scalars (restrictPrimes P keep) p).erase
      ((restrictPoint P keep x) p i)).map
        fun a => (⟨p, i⟩, MembershipQuerySpec.replace (restrictPoint P keep x) ⟨p, i⟩ a))
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  change ((restrictCoordinateEquiv P keep hkeep).symm
      ((restrictCoordinateEquiv P keep hkeep) ⟨p, i⟩),
    restrictPoint P keep (MembershipQuerySpec.replace x (restrictCoordinate P keep ⟨p, i⟩) a)) = _
  rw [Equiv.symm_apply_apply, restrictPoint_replace]

private theorem collect_result {R : PrimeSpace} {α β : Type} (oracle : R.Point → Bool)
    (point : α → R.Point) (answer : Bool) (entries : List α)
    (next : List α → MembershipQuerySpec.Program R β) :
    ((MembershipQuerySpec.collect point answer entries next).run oracle).1 =
      ((next (entries.filter fun a => oracle (point a) == answer)).run oracle).1 := by
  induction entries generalizing next with
  | nil => rfl
  | cons a as ih =>
    simp only [MembershipQuerySpec.collect, MembershipQuerySpec.Program.run]
    rw [ih]
    by_cases h : oracle (point a) == answer
    · simp [h]
    · simp [h]

theorem recovery_value {R : PrimeSpace} (oracle : R.Point → Bool) :
    ((MembershipQuerySpec.recoveryProgram R).run oracle).1 =
      (match ((MembershipQuerySpec.seeds R).filter fun x => !oracle x) with
      | [] => none
      | t :: _ => MembershipQuerySpec.readEquation t
          ((MembershipQuerySpec.moves t).filter fun e => oracle e.2)) := by
  have hf (b : Bool) : (b == false) = !b := by cases b <;> rfl
  have ht (b : Bool) : (b == true) = b := by cases b <;> rfl
  simp only [MembershipQuerySpec.recoveryProgram, collect_result, id_eq, hf]
  cases ((MembershipQuerySpec.seeds R).filter fun a => !oracle a) with
  | nil => rfl
  | cons a as =>
    simp only [collect_result, MembershipQuerySpec.Program.run, ht]

def extendRecoveredEquation (e : MembershipQuerySpec.RecoveredEquation (restrictPrimes P keep)) :
    MembershipQuerySpec.RecoveredEquation P :=
  ⟨retainedPrime P keep e.prime, e.coefficient, e.anchor⟩

private theorem restrict_readCoefficient (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (x : P.Point) (hits : List (P.Coordinate × P.Point))
    (p : (restrictPrimes P keep).primes) (i : Fin ((restrictPrimes P keep).dimension p)) :
    MembershipQuerySpec.readCoefficient x hits (retainedPrime P keep p) i =
      MembershipQuerySpec.readCoefficient (restrictPoint P keep x)
        (hits.map (restrictMove P keep hkeep)) p i := by
  have hpred : (fun (h : (restrictPrimes P keep).Coordinate × (restrictPrimes P keep).Point) =>
      decide (h.1 = ⟨p, i⟩)) ∘ restrictMove P keep hkeep =
      fun h => decide (h.1 = (⟨retainedPrime P keep p, i⟩ : P.Coordinate)) := by
    funext e
    apply Bool.decide_congr
    exact Equiv.symm_apply_eq (restrictCoordinateEquiv P keep hkeep)
  simp only [MembershipQuerySpec.readCoefficient, List.find?_map, hpred]
  cases (hits.find? fun h => decide (h.1 = (⟨retainedPrime P keep p, i⟩ : P.Coordinate))) <;> rfl

private theorem restrict_readEquation (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (x : P.Point) (hits : List (P.Coordinate × P.Point)) :
    MembershipQuerySpec.readEquation x hits =
      (MembershipQuerySpec.readEquation (restrictPoint P keep x)
        (hits.map (restrictMove P keep hkeep))).map (extendRecoveredEquation P keep) := by
  cases hits with
  | nil => rfl
  | cons first rest =>
    obtain ⟨⟨p, i⟩, y⟩ := first
    simp only [MembershipQuerySpec.readEquation, List.map_cons, Option.map_some,
      extendRecoveredEquation]
    congr 2
    exact funext fun j => restrict_readCoefficient P keep hkeep x ((⟨p, i⟩, y) :: rest)
      ((restrictMove P keep hkeep (⟨p, i⟩, y)).1.1) j

theorem restrict_recovery (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (oracle : P.Point → Bool) (query : (restrictPrimes P keep).Point → Bool)
    (agree : ∀ x, oracle x = query (restrictPoint P keep x)) :
    ((MembershipQuerySpec.recoveryProgram P).run oracle).1 =
      (((MembershipQuerySpec.recoveryProgram (restrictPrimes P keep)).run query).1).map
        (extendRecoveredEquation P keep) := by
  have hs :
      ((MembershipQuerySpec.seeds P).filter fun x => !oracle x).map (restrictPoint P keep) =
        ((MembershipQuerySpec.seeds (restrictPrimes P keep)).filter fun x => !query x) := by
    rw [← restrictPoint_seeds P keep hkeep, List.filter_map]
    simp only [Function.comp_def, ← agree]
  have hm (x : P.Point) :
      ((MembershipQuerySpec.moves x).filter fun e => oracle e.2).map
          (restrictMove P keep hkeep) =
        (MembershipQuerySpec.moves (restrictPoint P keep x)).filter fun e => query e.2 := by
    rw [← restrictPoint_moves P keep hkeep, List.filter_map]
    simp only [Function.comp_def, restrictMove, ← agree]
  simp only [recovery_value, ← hs]
  cases ((MembershipQuerySpec.seeds P).filter fun x => !oracle x) with
  | nil => rfl
  | cons t rest =>
    simp only [List.map_cons, ← hm]
    exact restrict_readEquation P keep hkeep t _

private theorem castPoint_dimension (ps : Finset Nat) (hp : ∀ p ∈ ps, Nat.Prime p)
    (d e : ps → Nat) (h : ∀ p, e p = d p)
    (he : (⟨ps, hp, d⟩ : PrimeSpace) = (⟨ps, hp, e⟩ : PrimeSpace))
    (x : (⟨ps, hp, d⟩ : PrimeSpace).Point) :
    cast (congrArg PrimeSpace.Point he) x = fun p i => x p (Fin.cast (h p) i) := by
  have hd : e = d := funext h
  subst e
  rfl

private theorem restrictProjectedPoint_cast (s : Finset (restrictPrimes P keep).Coordinate)
    (x : (projectionSpace P (s.map (restrictCoordinate P keep))).Point) :
    cast (congrArg PrimeSpace.Point (restrictPrimes_projectionSpace P keep s))
      (restrictPoint (projectionSpace P (s.map (restrictCoordinate P keep))) keep x) =
    restrictProjectedPoint P keep s x := by
  exact castPoint_dimension _ _ _ _
    (fun p => congrArg Finset.card (restricted_blockCoordinates P keep s p))
    (restrictPrimes_projectionSpace P keep s) _

private theorem cast_seeds {R S : PrimeSpace} (h : R = S) :
    (MembershipQuerySpec.seeds R).map (cast (congrArg PrimeSpace.Point h)) =
      MembershipQuerySpec.seeds S := by
  subst S
  exact List.map_id _

private theorem cast_recovery {R S : PrimeSpace} (h : R = S)
    (oracle : R.Point → Bool) (query : S.Point → Bool)
    (agree : ∀ x, oracle x = query (cast (congrArg PrimeSpace.Point h) x)) :
    ((MembershipQuerySpec.recoveryProgram R).run oracle).1 =
      (((MembershipQuerySpec.recoveryProgram S).run query).1).map
        (cast (congrArg MembershipQuerySpec.RecoveredEquation h.symm)) := by
  subst S
  simp only [cast_eq] at agree ⊢
  rw [funext agree]
  cases ((MembershipQuerySpec.recoveryProgram R).run query).1 <;> rfl

open MembershipQuerySpec (RecoveredEquation)

def extendProjectedRecovery (s : Finset (restrictPrimes P keep).Coordinate)
    (e : RecoveredEquation (projectionSpace (restrictPrimes P keep) s)) :
    RecoveredEquation (projectionSpace P (s.map (restrictCoordinate P keep))) :=
  extendRecoveredEquation (projectionSpace P (s.map (restrictCoordinate P keep))) keep
    (cast (congrArg RecoveredEquation (restrictPrimes_projectionSpace P keep s).symm) e)

def extendProjectedEquation (e : ProjectedEquation (restrictPrimes P keep)) :
    ProjectedEquation P :=
  ⟨e.selected.map (restrictCoordinate P keep), extendProjectedRecovery P keep e.selected e.equation⟩

private theorem restrictProjectedPoint_seeds (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (s : Finset (restrictPrimes P keep).Coordinate) :
    (MembershipQuerySpec.seeds (projectionSpace P (s.map (restrictCoordinate P keep)))).map
      (restrictProjectedPoint P keep s) =
    MembershipQuerySpec.seeds (projectionSpace (restrictPrimes P keep) s) := by
  let R := projectionSpace P (s.map (restrictCoordinate P keep))
  have hh := restrictPoint_seeds R keep (keep_covers_projection P keep hkeep _)
  have hs := cast_seeds (restrictPrimes_projectionSpace P keep s)
  rw [← hh, List.map_map] at hs
  rw [← hs]
  apply List.map_congr_left
  intro x _
  exact (restrictProjectedPoint_cast P keep s x).symm

private theorem restrictProjectedPoint_recovery (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (s : Finset (restrictPrimes P keep).Coordinate)
    (oracle : (projectionSpace P (s.map (restrictCoordinate P keep))).Point → Bool)
    (query : (projectionSpace (restrictPrimes P keep) s).Point → Bool)
    (agree : ∀ x, oracle x = query (restrictProjectedPoint P keep s x)) :
    ((MembershipQuerySpec.recoveryProgram _).run oracle).1 =
      (((MembershipQuerySpec.recoveryProgram _).run query).1).map
        (extendProjectedRecovery P keep s) := by
  let R := projectionSpace P (s.map (restrictCoordinate P keep))
  let ho := restrictPrimes_projectionSpace P keep s
  let q (x : (restrictPrimes R keep).Point) := query (cast (congrArg PrimeSpace.Point ho) x)
  rw [restrict_recovery R keep (keep_covers_projection P keep hkeep _) oracle q
      (fun x => (agree x).trans (congrArg query (restrictProjectedPoint_cast P keep s x).symm)),
    cast_recovery ho q query (fun _ => rfl), Option.map_map]
  rfl

private def finiteRowsQuery {R : PrimeSpace} (rows : Finset R.Point) : ProjectionOracle R :=
  fun s t => decide (∃ x ∈ rows, project s x = t)

theorem restrict_reconstructFrom
    (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (rows : Finset P.Point) (cs : List (restrictPrimes P keep).Coordinate)
    (s : Finset (restrictPrimes P keep).Coordinate)
    (acc : List (ProjectedEquation (restrictPrimes P keep))) :
    reconstructFrom (finiteRowsQuery rows) (cs.map (restrictCoordinate P keep))
      (s.map (restrictCoordinate P keep)) (acc.map (extendProjectedEquation P keep)) =
    (reconstructFrom (finiteRowsQuery (rows.map (restrictPointEquiv P keep hkeep).toEmbedding))
      cs s acc).map (List.map (extendProjectedEquation P keep)) := by
  let E := restrictPointEquiv P keep hkeep
  let q := finiteRowsQuery (rows.map E.toEmbedding)
  let qp := finiteRowsQuery rows
  let emb := restrictCoordinate P keep
  change reconstructFrom qp (cs.map emb) (s.map emb) (acc.map (extendProjectedEquation P keep)) =
    (reconstructFrom q cs s acc).map (List.map (extendProjectedEquation P keep))
  induction cs generalizing s acc with
  | nil => rfl
  | cons c cs ih =>
    let t := insert c s
    have hmap : t.map emb = insert (emb c) (s.map emb) := Finset.map_insert ..
    have hq : ∀ x, qp (t.map emb) x = q t (restrictProjectedPoint P keep t x) :=
      restrictProjectedPoint_query P keep hkeep rows t
    have hs : (MembershipQuerySpec.seeds (projectionSpace P (t.map emb))).all (qp (t.map emb)) =
        (MembershipQuerySpec.seeds (projectionSpace (restrictPrimes P keep) t)).all (q t) := by
      rw [← restrictProjectedPoint_seeds P keep hkeep t, List.all_map]
      congr 1
      exact funext hq
    have hr := restrictProjectedPoint_recovery P keep hkeep t (qp (t.map emb)) (q t) hq
    simp only [List.map_cons, reconstructFrom]
    rw [← hmap]
    change (if (MembershipQuerySpec.seeds (projectionSpace P (t.map emb))).all (qp (t.map emb)) then _ else _) =
      Option.map (List.map (extendProjectedEquation P keep))
        (if (MembershipQuerySpec.seeds (projectionSpace (restrictPrimes P keep) t)).all (q t) then _ else _)
    rw [hs]
    split
    · exact ih t acc
    · rw [hr]
      cases h : ((MembershipQuerySpec.recoveryProgram _).run (q t)).1 with
      | none => rfl
      | some eqn =>
        exact ih s (⟨t, eqn⟩ :: acc)

theorem restrict_reconstruct
    (hkeep : ∀ p, keep p = false → P.dimension p = 0) (rows : Finset P.Point) :
    reconstruct (finiteRowsQuery rows) =
      (reconstruct (finiteRowsQuery (rows.map (restrictPointEquiv P keep hkeep).toEmbedding))).map
        (List.map (extendProjectedEquation P keep)) := by
  have hq : finiteRowsQuery rows ∅ 0 =
      finiteRowsQuery (rows.map (restrictPointEquiv P keep hkeep).toEmbedding) ∅ 0 := by
    have hz {R : PrimeSpace} (x : R.Point) : project ∅ x = 0 := by
      funext p i
      have hi := i.isLt
      simp [blockCoordinates] at hi
    unfold finiteRowsQuery
    apply Bool.decide_congr
    simp only [hz, and_true]
    change rows.Nonempty ↔ (rows.map (restrictPointEquiv P keep hkeep).toEmbedding).Nonempty
    simp only [Finset.nonempty_iff_ne_empty, ne_eq, Finset.map_eq_empty]
  unfold reconstruct
  rw [hq]
  split
  · rw [← restrictCoordinates_list P keep hkeep]
    have h := restrict_reconstructFrom P keep hkeep rows
      (MembershipQuerySpec.coordinates (restrictPrimes P keep)) ∅ []
    simpa only [Finset.map_empty, List.map_nil] using h
  · rfl

private theorem castRecovered_dimension (ps : Finset Nat) (hp : ∀ p ∈ ps, Nat.Prime p)
    (d e : ps → Nat) (h : ∀ p, e p = d p)
    (he : (⟨ps, hp, d⟩ : PrimeSpace) = (⟨ps, hp, e⟩ : PrimeSpace))
    (x : RecoveredEquation (⟨ps, hp, d⟩ : PrimeSpace)) :
    cast (congrArg RecoveredEquation he) x =
      ⟨x.prime, fun i => x.coefficient (Fin.cast (h x.prime) i),
        fun i => x.anchor (Fin.cast (h x.prime) i)⟩ := by
  have hd : e = d := funext h
  subst e
  cases x
  rfl

private theorem extendProjectedRecovery_eq (s : Finset (restrictPrimes P keep).Coordinate)
    (e : RecoveredEquation (projectionSpace (restrictPrimes P keep) s)) :
    extendProjectedRecovery P keep s e =
      ⟨retainedPrime P keep e.prime,
        fun i => e.coefficient (Fin.cast (congrArg Finset.card
          (restricted_blockCoordinates P keep s e.prime).symm) i),
        fun i => e.anchor (Fin.cast (congrArg Finset.card
          (restricted_blockCoordinates P keep s e.prime).symm) i)⟩ := by
  exact congrArg (extendRecoveredEquation
      (projectionSpace P (s.map (restrictCoordinate P keep))) keep)
    (castRecovered_dimension _ _ _ _
      (fun p => congrArg Finset.card (restricted_blockCoordinates P keep s p).symm)
      (restrictPrimes_projectionSpace P keep s).symm e)

private theorem dot_project_cast {α : Type*} [LinearOrder α] {K : Type*} [Semiring K]
    {s t : Finset α} (h : s = t) (a : Fin s.card → K) (x : α → K) :
    (∑ i : Fin t.card, a (Fin.cast (congrArg Finset.card h.symm) i) * x (t.orderEmbOfFin rfl i)) =
      ∑ i : Fin s.card, a i * x (s.orderEmbOfFin rfl i) := by
  subst t
  rfl

private theorem dot_cast {K : Type*} [Semiring K] {d n : Nat} (h : d = n)
    (a b : Fin d → K) :
    (∑ i : Fin n, a (Fin.cast h.symm i) * b (Fin.cast h.symm i)) =
      ∑ i : Fin d, a i * b i := by
  subst n
  rfl

private theorem encode_embedLearned {R : PrimeSpace} (e : ProjectedEquation R) :
    encodeEquation (embedLearnedEquation e) =
      let p := e.equation.prime
      let f := rowFunctional p e.equation.coefficient
      let g := f.comp (blockProject R e.selected p)
      let b := 1 + f e.equation.anchor
      if (findPivot R Finset.univ p g).isSome then
        true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary b.val ++
          (List.finRange (R.dimension p)).flatMap
            fun i => TimeModelSpec.unary (g (Pi.single i 1)).val)
      else if b = 0 then [false, false] else [false, true] := by
  unfold embedLearnedEquation
  dsimp only
  split
  · rename_i h
    simp only [h, Option.isSome_none, Bool.false_eq_true, ite_false]
    split <;> rfl
  · rename_i i h
    simp only [h, Option.isSome_some, ite_true, encodeEquation]

theorem encodeEquation_extendProjected (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (e : ProjectedEquation (restrictPrimes P keep)) :
    encodeEquation (embedLearnedEquation (extendProjectedEquation P keep e)) =
      encodeEquation (embedLearnedEquation e) := by
  obtain ⟨s, e⟩ := e
  let Q := restrictPrimes P keep
  let emb := restrictCoordinate P keep
  let p := e.prime
  let q := retainedPrime P keep p
  have hBlock := restricted_blockCoordinates P keep s p
  let b := 1 + rowFunctional p e.coefficient e.anchor
  let fp := rowFunctional p e.coefficient
  let gp := fp.comp (blockProject Q s p)
  let coeff : (projectionSpace P (s.map emb)).Block q :=
    fun i => e.coefficient (Fin.cast (congrArg Finset.card hBlock.symm) i)
  let anchor : (projectionSpace P (s.map emb)).Block q :=
    fun i => e.anchor (Fin.cast (congrArg Finset.card hBlock.symm) i)
  let fq := rowFunctional (P := projectionSpace P (s.map emb)) q coeff
  let gq := fq.comp (blockProject P (s.map emb) q)
  have hb : 1 + fq anchor = b := by
    change 1 + (∑ i : Fin ((projectionSpace P (s.map emb)).dimension q), coeff i * anchor i) =
      1 + (∑ i : Fin ((projectionSpace Q s).dimension p), e.coefficient i * e.anchor i)
    dsimp only [coeff, anchor]
    rw [dot_cast (congrArg Finset.card hBlock) e.coefficient e.anchor]
  have hg : gq = gp := by
    apply LinearMap.ext
    intro x
    exact dot_project_cast hBlock e.coefficient x
  have hUniv : (Finset.univ : Finset Q.Coordinate).map emb = Finset.univ :=
    Finset.map_univ_equiv (restrictCoordinateEquiv P keep hkeep)
  have hPivot : findPivot P Finset.univ q gq = findPivot Q Finset.univ p gp := by
    rw [← hUniv]
    unfold findPivot
    rw [← hg, ← restricted_blockCoordinates P keep Finset.univ p]
  simp only [encode_embedLearned, extendProjectedEquation, extendProjectedRecovery_eq]
  change (if (findPivot P Finset.univ q gq).isSome then
      true :: (TimeModelSpec.unary q.val ++ TimeModelSpec.unary (1 + fq anchor).val ++
        (List.finRange (P.dimension q)).flatMap
          fun i => TimeModelSpec.unary (gq (Pi.single i 1)).val)
      else if 1 + fq anchor = 0 then [false, false] else [false, true]) =
    (if (findPivot Q Finset.univ p gp).isSome then
      true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary b.val ++
        (List.finRange (Q.dimension p)).flatMap
          fun i => TimeModelSpec.unary (gp (Pi.single i 1)).val)
      else if b = 0 then [false, false] else [false, true])
  rw [hPivot, hb, hg]

private theorem finiteRowEquations_query {R : PrimeSpace} (rows : Finset R.Point) :
    finiteRowEquations rows = (match reconstruct (finiteRowsQuery rows) with
      | none => [Equation.contradiction (P := R)]
      | some out => out.map embedLearnedEquation) := rfl

theorem encodeFiniteRowEquations_restrict (hkeep : ∀ p, keep p = false → P.dimension p = 0)
    (rows : Finset P.Point) :
    (finiteRowEquations rows).map encodeEquation =
      (finiteRowEquations (rows.map (restrictPointEquiv P keep hkeep).toEmbedding)).map
        encodeEquation := by
  simp only [finiteRowEquations_query]
  rw [restrict_reconstruct P keep hkeep rows]
  cases reconstruct (finiteRowsQuery (rows.map (restrictPointEquiv P keep hkeep).toEmbedding)) with
  | none => rfl
  | some out =>
    simp only [Option.map_some, List.map_map]
    apply List.map_congr_left
    intro e _
    exact encodeEquation_extendProjected P keep hkeep e

end RestrictPrimes

private def positiveBlock (P : PrimeSpace) (p : P.primes) : Bool := P.dimension p != 0

/-- Keep exactly the positive-dimensional prime blocks. -/
abbrev activeSpace (P : PrimeSpace) : PrimeSpace := restrictPrimes P (positiveBlock P)

private theorem positiveBlock_covers (P : PrimeSpace) :
    ∀ p, positiveBlock P p = false → P.dimension p = 0 := by
  intro p h
  simpa [positiveBlock] using h

theorem activeSpace_positive (P : PrimeSpace) (p : (activeSpace P).primes) :
    (activeSpace P).dimension p ≠ 0 :=
  bne_iff_ne.mp (keep_retainedPrime P (positiveBlock P) p)

theorem activeSpace_shape (P : PrimeSpace) : activeShape (activeSpace P) = activeShape P := by
  simp only [activeShape]
  rw [List.filter_eq_self.mpr (fun p _ => bne_iff_ne.mpr (activeSpace_positive P p))]
  have h := congrArg (List.map fun (p : P.primes) => (p.val, P.dimension p))
    (retainedPrimeOrder P (positiveBlock P))
  rw [List.map_map] at h
  exact h

private theorem activeShape_mem (P : PrimeSpace) (p : P.primes)
    (h : P.dimension p ≠ 0) : (p.val, P.dimension p) ∈ activeShape P := by
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨by simp, bne_iff_ne.mpr h⟩, rfl⟩

private theorem activeShape_prime {P : PrimeSpace} {p d : Nat}
    (h : (p, d) ∈ activeShape P) :
    ∃ q : P.primes, (q.val, P.dimension q) = (p, d) :=
  (List.mem_map.mp h).imp (fun _ h' => h'.2)

private theorem activeShape_same_primes {P Q : PrimeSpace}
    (hp : ∀ p, P.dimension p ≠ 0) (hq : ∀ p, Q.dimension p ≠ 0)
    (h : activeShape P = activeShape Q) : P.primes = Q.primes := by
  ext p
  constructor
  · intro hP
    have hm := activeShape_mem P ⟨p, hP⟩ (hp ⟨p, hP⟩)
    rw [h] at hm
    obtain ⟨q, he⟩ := activeShape_prime hm
    have hqv : q.val = p := congrArg Prod.fst he
    exact hqv ▸ q.property
  · intro hQ
    have hm := activeShape_mem Q ⟨p, hQ⟩ (hq ⟨p, hQ⟩)
    rw [← h] at hm
    obtain ⟨q, he⟩ := activeShape_prime hm
    have hqv : q.val = p := congrArg Prod.fst he
    exact hqv ▸ q.property

private theorem activeShape_injective {P Q : PrimeSpace}
    (hp : ∀ p, P.dimension p ≠ 0) (hq : ∀ p, Q.dimension p ≠ 0)
    (h : activeShape P = activeShape Q) : P = Q := by
  have hpr := activeShape_same_primes hp hq h
  cases P with
  | mk pp hp' pd =>
    cases Q with
    | mk qp hq' qd =>
      change pp = qp at hpr
      subst qp
      congr 1
      funext p
      have hm := activeShape_mem ⟨pp, hp', pd⟩ p (hp p)
      rw [h] at hm
      obtain ⟨q, he⟩ := activeShape_prime hm
      have hqv : q = p := Subtype.ext (congrArg Prod.fst he)
      subst q
      exact (congrArg Prod.snd he).symm

/-- The fixed family of spaces represented by a finite dictionary. -/
def BoundedLocalSpace (m k : Nat) :=
  {P : PrimeSpace // validArity P m ∧ Fintype.card P.Coordinate ≤ k ∧
    ∀ p, P.dimension p ≠ 0}

instance (m k : Nat) : Finite (BoundedLocalSpace m k) :=
  Finite.of_injective (fun P => indexActiveShape P.property.1 P.property.2.1) (by
    intro P Q h
    apply Subtype.ext
    apply activeShape_injective P.property.2.2 Q.property.2.2
    simpa only [indexActiveShape_header] using congrArg ActiveShapes.header h)

def indexLocalSpace {m k : Nat} {P : PrimeSpace} (ha : validArity P m)
    (hs : Fintype.card P.Coordinate ≤ k) : BoundedLocalSpace m k :=
  ⟨activeSpace P, ⟨ha.1, fun p hp => ha.2 (retainedPrime P _ p) hp⟩,
    (Fintype.card_congr (restrictCoordinateEquiv P _ (positiveBlock_covers P))).trans_le hs,
    activeSpace_positive P⟩

private abbrev LocalTableIndex (m k : Nat) :=
  Σ P : BoundedLocalSpace m k, Finset P.val.Point

private theorem encodedScalars_injective : Function.Injective (List.flatMap unary) := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c bs => simp [unary] at h
  | cons c as ih =>
    cases b with
    | nil => simp [unary] at h
    | cons d bs =>
      simp only [List.flatMap_cons] at h
      have h₁ : readUnary (unary c ++ as.flatMap unary) = some (c, as.flatMap unary) :=
        readUnary_exact.mpr rfl
      have h₂ : readUnary (unary c ++ as.flatMap unary) = some (d, bs.flatMap unary) :=
        readUnary_exact.mpr h
      have he := Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))
      rw [he.1, ih he.2]

private theorem encodeVector_injective (P : PrimeSpace) :
    Function.Injective (encodeVector (P := P) (n := P.dimension)) := by
  intro x y h
  let cs := MembershipQuerySpec.coordinates P
  have he (z : P.Point) :
      encodeVector z = (cs.map fun c => (z c.1 c.2).val).flatMap unary := by
    simp [cs, encodeVector, MembershipQuerySpec.coordinates, List.flatMap_assoc, List.flatMap_map]
  rw [he, he] at h
  have hm := List.map_inj_left.mp (encodedScalars_injective h)
  funext p i
  apply ZMod.val_injective p.val
  have hs : (⟨p, i⟩ : P.Coordinate) ∈ cs := by
    exact List.mem_flatMap.mpr ⟨p, by simp, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩
  exact hm _ hs

end LocalTableDictionary

namespace LocalTableDictionary

private def zeroFill : List Bool → Word → Option Word
  | [], [] => some []
  | [], _ :: _ => none
  | false :: bits, w => (zeroFill bits w).map fun rest => unary 0 ++ rest
  | true :: bits, w => do
    let (value, next) ← readUnary w
    let rest ← zeroFill bits next
    pure (unary value ++ rest)

/-- Expand the encoded coefficients only in the indicated ambient prime block.
The input word is an equation obtained from the local dictionary. -/
def extendEncodedEquation (mask : Nat → List Bool) : Word → Option Word
  | [false, false] => some [false, false]
  | [false, true] => some [false, true]
  | true :: w => do
    let (prime, afterPrime) ← readUnary w
    let (rhs, coeff) ← readUnary afterPrime
    let extended ← zeroFill (mask prime) coeff
    pure (true :: (unary prime ++ unary rhs ++ extended))
  | _ => none

private theorem zeroFill_filter {α : Type} (xs : List α) (s : α → Bool) (value : α → Nat) :
    zeroFill (xs.map s) ((xs.filter s).flatMap fun i => unary (value i)) =
      some (xs.flatMap fun i => if s i then unary (value i) else unary 0) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : s i with
    | false =>
      simp only [List.map_cons, h, List.filter_cons, Bool.false_eq_true, ite_false,
        List.flatMap_cons, zeroFill, ih, Option.map_some]
    | true =>
      have hr : readUnary (unary (value i) ++ ((xs.filter s).flatMap (fun i => unary (value i)))) =
          some (value i, ((xs.filter s).flatMap (fun i => unary (value i)))) := readUnary_exact.mpr rfl
      simp only [List.map_cons, h, List.filter_cons, ite_true, List.flatMap_cons, zeroFill]
      rw [hr]
      simp only [bind, Option.bind_some, ih, pure]

def blockMask {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes) : List Bool :=
  (List.finRange (P.dimension p)).map fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s)

theorem extendEncodedEquation_correct {P : PrimeSpace} (s : Finset P.Coordinate)
    (mask : Nat → List Bool) (mask_eq : ∀ p : P.primes, mask p.val = blockMask s p)
    (e : Equation (projectionSpace P s)) :
    extendEncodedEquation mask (encodeEquation e) =
      some (encodeEquation (extendEquation s e)) := by
  cases e with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf rhs =>
    let keep := fun i : Fin (P.dimension p) => decide ((⟨p, i⟩ : P.Coordinate) ∈ s)
    let coeff := fun i : Fin (P.dimension p) =>
      if h : i ∈ blockCoordinates P s p then
        (f (Pi.single ((selectIndex P s p).symm ⟨i, h⟩) 1)).val
      else 0
    let sparse := (List.finRange ((projectionSpace P s).dimension p)).flatMap
      fun i => unary (f (Pi.single i 1)).val
    have hs : sparse =
        ((List.finRange (P.dimension p)).filter keep).flatMap (fun i => unary (coeff i)) := by
      rw [← sorted_block s p, ← Finset.listMap_orderEmbOfFin_finRange _ rfl, List.flatMap_map]
      unfold sparse
      apply List.flatMap_congr
      intro i _
      change unary (f (Pi.single i 1)).val =
        unary (coeff (selectIndex P s p i).val)
      have he : (⟨(selectIndex P s p i).val, (selectIndex P s p i).property⟩ :
          blockCoordinates P s p) = selectIndex P s p i := Subtype.ext rfl
      simp only [coeff, dite_eq_left (selectIndex P s p i).property, he, OrderIso.symm_apply_apply]
    have hfill := zeroFill_filter (List.finRange (P.dimension p)) keep coeff
    have hr₁ : readUnary (unary p.val ++ unary rhs.val ++ sparse) =
        some (p.val, unary rhs.val ++ sparse) := readUnary_exact.mpr (List.append_assoc ..)
    have hr₂ : readUnary (unary rhs.val ++ sparse) = some (rhs.val, sparse) := readUnary_exact.mpr rfl
    rw [encodeExtendLinear s p f hf rhs]
    change (do
      let (prime, afterPrime) ← readUnary (unary p.val ++ unary rhs.val ++ sparse)
      let (b, w) ← readUnary afterPrime
      let extended ← zeroFill (mask prime) w
      pure (true :: (unary prime ++ unary b ++ extended))) = _
    rw [hr₁]
    simp only [bind, Option.bind_some, hr₂, mask_eq p, pure]
    change zeroFill (blockMask s p) _ = _ at hfill
    rw [hs, hfill]
    simp only [Option.bind_some]
    congr 4
    funext i
    by_cases h : i ∈ blockCoordinates P s p
    · have hk : keep i = true := by simpa [keep, blockCoordinates] using h
      simp [hk, coeff, h]
    · have hk : keep i = false := by simpa [keep, blockCoordinates] using h
      simp [hk, h]

end LocalTableDictionary

section NumericHeader

private abbrev Shape := List (Nat × Nat)

private def orderedShape (entries : Shape) : Bool :=
  (entries.zip entries.tail).all fun (a, b) => decide (a.1 < b.1)

private theorem orderedShape_eq_true (ds : Shape) :
    orderedShape ds = true ↔ ds.Pairwise (fun a b => a.1 < b.1) := by
  induction ds with
  | nil => simp [orderedShape]
  | cons a ds ih =>
    cases ds with
    | nil => simp [orderedShape]
    | cons b ds =>
      change (decide (a.1 < b.1) && orderedShape (b :: ds)) = true ↔ _
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      conv_rhs => rw [List.pairwise_cons]
      refine and_congr_left ?_
      intro hrest
      rw [List.forall_mem_cons]
      exact ⟨fun h => ⟨h, fun c hc => lt_trans h (List.pairwise_cons.mp hrest |>.1 c hc)⟩,
        And.left⟩

private theorem shape_ordered (P : PrimeSpace) :
    (shape P).Pairwise (fun a b => a.1 < b.1) := by
  rw [shape, List.pairwise_map]
  exact ((Finset.univ : Finset P.primes).sortedLT_sort).pairwise

private theorem shapeDimension_of_mem {ds : Shape} {r : Nat × Nat}
    (hs : ds.Pairwise (fun a b => a.1 < b.1)) (hr : r ∈ ds) :
    shapeDimension ds r.1 = r.2 := by
  induction ds with
  | nil => simp at hr
  | cons a ds ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [shapeDimension]
    · have hne := Nat.ne_of_lt (ha r hr)
      simpa [shapeDimension, hne] using ih ht hr

private theorem shapeFromShape_ordered {ds : Shape}
    (hp : ∀ p ∈ shapePrimes ds, Nat.Prime p)
    (hs : ds.Pairwise (fun a b => a.1 < b.1)) :
    shape (spaceFromShape ds hp) = ds := by
  let Q := spaceFromShape ds hp
  let r : (Nat × Nat) → (Nat × Nat) → Prop := fun a b => a.1 < b.1
  let _ : Std.Irrefl r := ⟨fun a => Nat.lt_irrefl a.1⟩
  let _ : Std.Antisymm r := ⟨fun a b h₁ h₂ => False.elim (Nat.lt_asymm h₁ h₂)⟩
  apply List.Pairwise.eq_of_mem_iff (r := r) (shape_ordered Q) hs
  rintro ⟨p, d⟩
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := List.mem_map.mp h
    have hqp : q.val = p := congrArg Prod.fst hq
    have hqd : Q.dimension q = d := congrArg Prod.snd hq
    have hmem : p ∈ shapePrimes ds := hqp ▸ q.property
    obtain ⟨a, ha, hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have had := shapeDimension_of_mem hs ha
    have hab : a.2 = d := by
      change shapeDimension ds q.val = d at hqd
      rwa [hqp, ← hpa, had] at hqd
    have he : a = (p, d) := Prod.ext hpa hab
    exact he ▸ ha
  · intro h
    have hmem : p ∈ shapePrimes ds :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p, d), h, rfl⟩)
    let q : Q.primes := ⟨p, hmem⟩
    refine List.mem_map.mpr ⟨q, by simp, Prod.ext rfl ?_⟩
    exact shapeDimension_of_mem hs h

/-- Every header entry is validated, including the prime labels of empty
blocks. The divisibility check applies to the blocks that carry scalars. -/
private def checkShape (m : Nat) (ds : Shape) : Bool :=
  orderedShape ds && ds.all (fun (p, d) =>
    trialPrime p && (d == 0 || decide ((m - 1) % p = 0)))

private theorem checkShape_eq_true (m : Nat) (ds : Shape) :
    checkShape m ds = true ↔ ∃ P : PrimeSpace, shape P = ds ∧
      (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) := by
  simp only [checkShape, Bool.and_eq_true, orderedShape_eq_true, List.all_eq_true,
    trialPrime_eq, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hs, hv⟩
    have hp (p : Nat) (h : p ∈ shapePrimes ds) : p.Prime := by
      obtain ⟨a, ha, hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      simpa [← hpa] using (hv a ha).1
    let P := spaceFromShape ds hp
    have he := shapeFromShape_ordered hp hs
    refine ⟨P, he, ?_⟩
    intro p hn
    have hr : (p.val, P.dimension p) ∈ ds := by
      rw [← he]
      exact List.mem_map.mpr ⟨p, by simp, rfl⟩
    exact (hv _ hr).2.resolve_left hn
  · rintro ⟨P, rfl, hd⟩
    refine ⟨shape_ordered P, ?_⟩
    intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨P.isPrime p.val p.property, or_iff_not_imp_left.mpr (hd p)⟩

end NumericHeader

namespace MachineSubroutine

variable {K J : Type} [DecidableEq K] [DecidableEq J]

private noncomputable def embedStore (stack : K ↪ J) (outside : J → Word) (inside : K → Word) :
    J → Word := fun j => by
  classical
  exact if h : ∃ k, stack k = j then inside (Classical.choose h) else outside j

@[simp] private theorem embedStore_apply (stack : K ↪ J) (outside : J → Word)
    (inside : K → Word) (k : K) :
    embedStore stack outside inside (stack k) = inside k := by
  classical
  have hex : ∃ i, stack i = stack k := ⟨k, rfl⟩
  rw [embedStore, dite_eq_left hex, stack.injective (Classical.choose_spec hex)]

private theorem embedStore_update (stack : K ↪ J) (outside : J → Word)
    (inside : K → Word) (k : K) (w : Word) :
    embedStore stack outside (Function.update inside k w) =
      Function.update (embedStore stack outside inside) (stack k) w := by
  classical
  funext j
  by_cases h : ∃ i, stack i = j
  · obtain ⟨i, rfl⟩ := h
    simp only [embedStore_apply]
    by_cases hi : i = k
    · subst i
      simp
    · simp [Function.update_of_ne hi, Function.update_of_ne (fun he => hi (stack.injective he))]
  · have hne : j ≠ stack k := fun he => h ⟨k, he.symm⟩
    rw [Function.update_of_ne hne]
    simp [embedStore, h]

end MachineSubroutine

namespace HeaderEntry

open StackProgram MachineSubroutine

private inductive EntryRegister
  | prime (slot : PrimeRegister)
  | dim | previous | total | error | work | allowed
  deriving DecidableEq

private instance : Fintype EntryRegister :=
  ⟨{.prime .value, .prime .trials, .prime .divisor, .prime .beads,
    .prime .countdown, .prime .scratch, .prime .answer, .dim, .previous,
    .total, .error, .work, .allowed}, by
      intro k
      cases k with
      | prime p => cases p <;> simp
      | _ => simp⟩

private def entryOK (m previous p d : Nat) : Bool :=
  decide (previous < p) && trialPrime p && (d == 0 || decide ((m - 1) % p = 0))

private def checkEntries (m : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | previous, (p, d) :: rest => entryOK m previous p d && checkEntries m p rest

private theorem checkEntries_spec (m previous : Nat) (ds : List (Nat × Nat)) :
    checkEntries m previous ds = true ↔
      ds.Pairwise (fun a b => a.1 < b.1) ∧ (∀ a ∈ ds, previous < a.1) ∧
      ∀ a ∈ ds, trialPrime a.1 = true ∧ (a.2 = 0 ∨ (m - 1) % a.1 = 0) := by
  induction ds generalizing previous with
  | nil => simp [checkEntries]
  | cons a ds ih =>
    obtain ⟨p, d⟩ := a
    simp only [checkEntries, entryOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, ih, List.pairwise_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨⟨hprev, hp⟩, hd⟩, hsorted, hlt, ht⟩
      exact ⟨⟨hlt, hsorted⟩, ⟨hprev, fun a ha => hprev.trans (hlt a ha)⟩, ⟨hp, hd⟩, ht⟩
    · rintro ⟨⟨hlt, hsorted⟩, ⟨hprev, _⟩, ⟨hp, hd⟩, ht⟩
      exact ⟨⟨⟨hprev, hp⟩, hd⟩, hsorted, hlt, ht⟩

private theorem checkEntries_checkShape (m : Nat) (ds : List (Nat × Nat)) :
    checkEntries m 0 ds = checkShape m ds := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkEntries_spec, checkShape, Bool.and_eq_true, orderedShape_eq_true,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ ha =>
    (of_decide_eq_true (by simpa only [trialPrime_eq] using (h.2 _ ha).1) : Nat.Prime _).pos, h.2⟩⟩

private def checkGates {K : Type} (error : K) : List (K × (Option Bool → Bool)) → Code K
  | [] => .action .skip
  | (r, pass) :: xs => .test r pass (checkGates error xs) (.action (.push error true))

private theorem checkGates_run {K : Type} [DecidableEq K] (error : K) (s : Store K)
    (checks : List (K × (Option Bool → Bool))) :
    ∃ t ≤ checks.length + 1, (checkGates error checks).Runs s
      (if checks.all (fun (r, pass) => pass (s r).head?) then s
       else Function.update s error (true :: s error)) t := by
  induction checks with
  | nil => exact ⟨1, le_rfl, Code.Runs.action .skip s⟩
  | cons a xs ih =>
    obtain ⟨r, pass⟩ := a
    cases h : pass (s r).head?
    · refine ⟨2, by simp, ?_⟩
      simpa [checkGates, h, Action.perform] using
        Code.Runs.no (a := checkGates error xs) h (Code.Runs.action (.push error true) s)
    · obtain ⟨t, ht, hr⟩ := ih
      refine ⟨1 + t, by simp; omega, ?_⟩
      simpa only [checkGates, List.all_cons, h, Bool.true_and] using
        Code.Runs.yes (b := .action (.push error true)) h hr

private def primeSlots {K : Type} (reg : EntryRegister ↪ K) : PrimeRegister → K :=
  fun i => reg (.prime i)

private def divisibilityCode {K : Type} (reg : EntryRegister ↪ K) (m : Nat) : Code K :=
  .test (reg .dim) Option.isSome
    (.seq (copyStack (reg (.prime .value)) (reg (.prime .trials)) (reg (.prime .scratch)))
      (tableTest (reg (.prime .trials)) (reg .allowed) (arityDivisors m)))
    (.action (.push (reg .allowed) true))

private def orderCode {K : Type} (reg : EntryRegister ↪ K) : Code K :=
  .seq (copyStack (reg (.prime .value)) (reg .work) (reg (.prime .scratch)))
    (cancelOnes (reg .previous) (reg .work) (reg (.prime .scratch)))

private def entryGates {K : Type} (reg : EntryRegister ↪ K) : List (K × (Option Bool → Bool)) :=
  [(reg (.prime .answer), (· == some true)), (reg .allowed, (· == some true)),
    (reg .work, Option.isSome)]

private def cleanupEntry {K : Type} (reg : EntryRegister ↪ K) : Code K :=
  .seq (clearStack (reg (.prime .answer)))
    (.seq (clearStack (reg .allowed))
      (.seq (clearStack (reg .work))
        (.seq (clearStack (reg .previous))
          (.seq (moveStack (reg (.prime .value)) (reg .previous))
            (moveStack (reg .dim) (reg .total))))))

/-- Validate one prime/dimension record and accumulate its dimension.
Every prime is tested, including when the dimension is zero. -/
private def checkEntry {K : Type} (reg : EntryRegister ↪ K) (m : Nat) : Code K :=
  .seq (primeCode (primeSlots reg))
    (.seq (divisibilityCode reg m)
      (.seq (orderCode reg)
        (.seq (checkGates (reg .error) (entryGates reg)) (cleanupEntry reg))))


variable {K : Type} [DecidableEq K]

private theorem slot_ne (reg : EntryRegister ↪ K) {a b : EntryRegister} (h : a ≠ b) :
    reg a ≠ reg b := fun he => h (reg.injective he)

private abbrev Tally (n : Nat) : Word := List.replicate n true

private theorem divisibilityCode_run (reg : EntryRegister ↪ K) (s : Store K)
    {m n d : Nat} (hm : 3 ≤ m)
    (hv : s (reg (.prime .value)) = Tally n) (hd : s (reg .dim) = Tally d)
    (ht : s (reg (.prime .trials)) = [])
    (hs : s (reg (.prime .scratch)) = [])
    (ha : s (reg .allowed) = []) :
    ∃ t ≤ 8 * n + 5, (divisibilityCode reg m).Runs s
      (Function.update s (reg .allowed) [decide (d = 0 ∨ n ∣ m - 1)]) t := by
  cases d with
  | zero =>
    have hh : (s (reg .dim)).head?.isSome = false := by simp [hd]
    refine ⟨2, by omega, ?_⟩
    simpa [divisibilityCode, Action.perform, ha] using
      Code.Runs.no (a := .seq (copyStack (reg (.prime .value)) (reg (.prime .trials))
        (reg (.prime .scratch)))
        (tableTest (reg (.prime .trials)) (reg .allowed) (arityDivisors m))) hh
        (Code.Runs.action (.push (reg .allowed) true) s)
  | succ d =>
    let u := Function.update s (reg (.prime .trials)) (Tally n)
    have hc := copyStack_run (reg (.prime .value)) (reg (.prime .trials)) (reg (.prime .scratch))
      (slot_ne reg (by decide)) (slot_ne reg (by decide)) (slot_ne reg (by decide)) s hs
    rw [hv, ht, List.append_nil, List.length_replicate] at hc
    have hu : u (reg (.prime .trials)) = Tally n := by simp [u]
    have hue : u (reg .allowed) = [] := by
      simp [u, Function.update_of_ne (slot_ne reg (by decide : .allowed ≠ .prime .trials)), ha]
    obtain ⟨t, hb, hrun⟩ := tableTest_run (reg (.prime .trials)) (reg .allowed)
      (slot_ne reg (by decide)) (arityDivisors m) u
    rw [hu, List.length_replicate, arityDivisors_apply hm, hue] at hrun
    rw [hu, List.length_replicate] at hb
    have he : Function.update u (reg (.prime .trials)) [] = s := by
      dsimp [u]
      rw [Function.update_idem, ← ht, Function.update_eq_self]
    rw [he] at hrun
    have hh : (s (reg .dim)).head?.isSome = true := by simp [hd, List.replicate_succ]
    refine ⟨1 + (6 * n + 2 + t), by omega, ?_⟩
    simpa [divisibilityCode, u] using Code.Runs.yes
      (b := .action (.push (reg .allowed) true)) hh (Code.Runs.seq hc hrun)

private theorem orderCode_run (reg : EntryRegister ↪ K) (s : Store K)
    (p prev : Nat) (hv : s (reg (.prime .value)) = Tally p)
    (hp : s (reg .previous) = Tally prev) (hw : s (reg .work) = [])
    (hs : s (reg (.prime .scratch)) = []) :
    ∃ t ≤ 11 * p + 8, (orderCode reg).Runs s
      (tallyPair s (reg .previous) (reg .work) (prev - p) (p - prev)) t := by
  have hc := copyStack_run (reg (.prime .value)) (reg .work) (reg (.prime .scratch))
    (slot_ne reg (by decide)) (slot_ne reg (by decide)) (slot_ne reg (by decide)) s hs
  rw [hv, hw, List.append_nil, List.length_replicate] at hc
  have he : tallyPair s (reg .previous) (reg .work) prev p =
      Function.update s (reg .work) (Tally p) := by
    simp only [tallyPair, ← hp, Function.update_eq_self]
  obtain ⟨t, ht, hr⟩ := cancelOnes_run (reg .previous) (reg .work) (reg (.prime .scratch))
    (slot_ne reg (by decide)) (slot_ne reg (by decide)) (slot_ne reg (by decide))
    s (by simp [hs]) prev p
  rw [he] at hr
  refine ⟨6 * p + 2 + t, ?_, Code.Runs.seq hc hr⟩
  have hmin : min prev p ≤ p := min_le_right _ _
  omega

private def entryFrame (p d last count work : Nat) (answer allowed error : Word) :
    EntryRegister → Word
  | .prime .value => Tally p
  | .prime .answer => answer
  | .dim => Tally d
  | .previous => Tally last
  | .total => Tally count
  | .work => Tally work
  | .allowed => allowed
  | .error => error
  | _ => []

variable (reg : EntryRegister ↪ K) (base : Store K)

private noncomputable def entryStore (p d last count work : Nat) (answer allowed error : Word) :
    Store K := embedStore reg base (entryFrame p d last count work answer allowed error)

@[simp] private theorem entryStore_get (p d last count work : Nat) (answer allowed error : Word)
    (r : EntryRegister) :
    entryStore reg base p d last count work answer allowed error (reg r) =
      entryFrame p d last count work answer allowed error r :=
  embedStore_apply reg base _ r

private theorem clearAnswer (p d prev count work : Nat) (answer allowed error : Word) :
    (clearStack (reg (.prime .answer))).Runs
      (entryStore reg base p d prev count work answer allowed error)
      (entryStore reg base p d prev count work [] allowed error)
      (2 * answer.length + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, ← embedStore_update,
    show Function.update (entryFrame p d prev count work answer allowed error)
      (.prime .answer) [] = entryFrame p d prev count work [] allowed error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg (.prime .answer)) (entryStore reg base p d prev count work answer allowed error)

private theorem clearAllowed (p d prev count work : Nat) (allowed error : Word) :
    (clearStack (reg .allowed)).Runs
      (entryStore reg base p d prev count work [] allowed error)
      (entryStore reg base p d prev count work [] [] error)
      (2 * allowed.length + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, ← embedStore_update,
    show Function.update (entryFrame p d prev count work [] allowed error)
      .allowed [] = entryFrame p d prev count work [] [] error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg .allowed) (entryStore reg base p d prev count work [] allowed error)

private theorem clearWork (p d prev count work : Nat) (error : Word) :
    (clearStack (reg .work)).Runs
      (entryStore reg base p d prev count work [] [] error)
      (entryStore reg base p d prev count 0 [] [] error)
      (2 * work + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, List.length_replicate, ← embedStore_update,
    show Function.update (entryFrame p d prev count work [] [] error)
      .work [] = entryFrame p d prev count 0 [] [] error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg .work) (entryStore reg base p d prev count work [] [] error)

private theorem clearPrev (p d prev count : Nat) (error : Word) :
    (clearStack (reg .previous)).Runs
      (entryStore reg base p d prev count 0 [] [] error)
      (entryStore reg base p d 0 count 0 [] [] error)
      (2 * prev + 1) := by
  simpa only [entryStore, embedStore_apply, entryFrame, List.length_replicate, ← embedStore_update,
    show Function.update (entryFrame p d prev count 0 [] [] error)
      .previous [] = entryFrame p d 0 count 0 [] [] error by
      funext r; cases r with
      | prime k => cases k <;> rfl
      | _ => rfl] using
    clearStack_run (reg .previous) (entryStore reg base p d prev count 0 [] [] error)

private theorem advancePrime (p d count : Nat) (error : Word) :
    (moveStack (reg (.prime .value)) (reg .previous)).Runs
      (entryStore reg base p d 0 count 0 [] [] error)
      (entryStore reg base 0 d p count 0 [] [] error) (2 * p + 1) := by
  have hr := moveStack_run (reg (.prime .value)) (reg .previous) (slot_ne reg (by decide))
    (entryStore reg base p d 0 count 0 [] [] error)
  simp only [entryStore, embedStore_apply, entryFrame, List.reverse_replicate,
    List.length_replicate, List.replicate_zero, List.append_nil, ← embedStore_update] at hr
  have he : Function.update (Function.update (entryFrame p d 0 count 0 [] [] error)
      (.prime .value) []) .previous (Tally p) = entryFrame 0 d p count 0 [] [] error := by
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [he] at hr
  exact hr

private theorem advanceDimension (p d count : Nat) (error : Word) :
    (moveStack (reg .dim) (reg .total)).Runs
      (entryStore reg base 0 d p count 0 [] [] error)
      (entryStore reg base 0 0 p (d + count) 0 [] [] error) (2 * d + 1) := by
  have hr := moveStack_run (reg .dim) (reg .total) (slot_ne reg (by decide))
    (entryStore reg base 0 d p count 0 [] [] error)
  simp only [entryStore, embedStore_apply, entryFrame, List.reverse_replicate, List.length_replicate,
    ← List.replicate_add, ← embedStore_update] at hr
  have he : Function.update (Function.update (entryFrame 0 d p count 0 [] [] error)
      .dim []) .total (Tally (d + count)) = entryFrame 0 0 p (d + count) 0 [] [] error := by
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [he] at hr
  exact hr

private theorem cleanupEntry_run (p d prev count work : Nat) (a b : Bool) (error : Word) :
    ∃ t ≤ 2 * (prev + work + p + d) + 10, (cleanupEntry reg).Runs
      (entryStore reg base p d prev count work [a] [b] error)
      (entryStore reg base 0 0 p (d + count) 0 [] [] error) t := by
  refine ⟨3 + (3 + ((2 * work + 1) + ((2 * prev + 1) + ((2 * p + 1) + (2 * d + 1))))),
    by omega, ?_⟩
  exact Code.Runs.seq (clearAnswer reg base _ _ _ _ _ _ _ _)
    (Code.Runs.seq (clearAllowed reg base _ _ _ _ _ _ _)
      (Code.Runs.seq (clearWork reg base _ _ _ _ _ _)
        (Code.Runs.seq (clearPrev reg base _ _ _ _ _)
          (Code.Runs.seq (advancePrime reg base _ _ _ _) (advanceDimension reg base _ _ _ _)))))

private theorem checkEntry_run {m : Nat} (hm : 3 ≤ m) (p d prev n : Nat) :
    ∃ t ≤ primeTimeBound p + 30 * (p + d + prev) + 30, (checkEntry reg m).Runs
      (entryStore reg base p d prev n 0 [] [] [])
      (entryStore reg base 0 0 p (d + n) 0 [] [] (if entryOK m prev p d then [] else [true])) t := by
  let a : Bool := decide p.Prime
  let b : Bool := decide (d = 0 ∨ p ∣ m - 1)
  let err : Word := if entryOK m prev p d then [] else [true]
  let s₀ := entryStore reg base p d prev n 0 [] [] []
  let s₁ := entryStore reg base p d prev n 0 [a] [] []
  let s₂ := entryStore reg base p d prev n 0 [a] [b] []
  let s₃ := entryStore reg base p d (prev - p) n (p - prev) [a] [b] []
  let s₄ := entryStore reg base p d (prev - p) n (p - prev) [a] [b] err
  have hinj : Function.Injective (primeSlots reg) := by
    intro x y h
    exact EntryRegister.prime.inj (reg.injective h)
  obtain ⟨t₁, hb₁, h₁⟩ := primeCode_run (primeSlots reg) hinj s₀ p
    (by simp [primeSlots, s₀, entryFrame, tally]) (fun i hi => by
      cases i <;> simp_all [primeSlots, s₀, entryFrame])
  have e₁ : Function.update s₀ (primeSlots reg .answer) [decide p.Prime] = s₁ := by
    unfold s₀ s₁ primeSlots entryStore
    rw [← embedStore_update]
    congr 1
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [e₁] at h₁
  obtain ⟨t₂, hb₂, h₂⟩ := divisibilityCode_run reg s₁ hm (n := p) (d := d)
    (by simp [s₁, entryFrame]) (by simp [s₁, entryFrame])
    (by simp [s₁, entryFrame]) (by simp [s₁, entryFrame]) (by simp [s₁, entryFrame])
  have e₂ : Function.update s₁ (reg .allowed) [b] = s₂ := by
    unfold s₁ s₂ entryStore
    rw [← embedStore_update]
    congr 1
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [e₂] at h₂
  obtain ⟨t₃, hb₃, h₃⟩ := orderCode_run reg s₂ p prev
    (by simp [s₂, entryFrame]) (by simp [s₂, entryFrame])
    (by simp [s₂, entryFrame]) (by simp [s₂, entryFrame])
  have e₃ : tallyPair s₂ (reg .previous) (reg .work) (prev - p) (p - prev) = s₃ := by
    unfold s₂ s₃ tallyPair entryStore
    rw [← embedStore_update, ← embedStore_update]
    congr 1
    funext r
    cases r with
    | prime k => cases k <;> rfl
    | _ => rfl
  rw [e₃] at h₃
  obtain ⟨t₄, hb₄, h₄⟩ := checkGates_run (reg .error) s₃ (entryGates reg)
  have he₄ : ((entryGates reg).all fun (r, pass) => pass (s₃ r).head?) = entryOK m prev p d := by
    apply Bool.eq_iff_iff.mpr
    simp only [entryGates, List.all_cons, List.all_nil, Bool.and_true, s₃, entryStore_get,
      entryFrame, List.head?_cons, Option.some.injEq, beq_iff_eq, entryOK, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, a, b, trialPrime_eq, ← Nat.dvd_iff_mod_eq_zero,
      tally_head, decide_eq_true_eq, Nat.sub_ne_zero_iff_lt]
    tauto
  rw [he₄] at h₄
  have e₄ : (if entryOK m prev p d then s₃ else
      Function.update s₃ (reg .error) (true :: s₃ (reg .error))) = s₄ := by
    cases he : entryOK m prev p d
    · simp only [he, Bool.false_eq_true, ite_false, s₃, s₄, err, entryStore_get, entryFrame]
      unfold entryStore
      rw [← embedStore_update]
      congr 1
      funext r
      cases r with
      | prime k => cases k <;> rfl
      | _ => rfl
    · simp [he, s₃, s₄, err]
  rw [e₄] at h₄
  obtain ⟨t₅, hb₅, h₅⟩ := cleanupEntry_run reg base p d (prev - p) n (p - prev) a b err
  refine ⟨t₁ + (t₂ + (t₃ + (t₄ + t₅))), ?_, ?_⟩
  · simp only [entryGates, List.length_cons, List.length_nil] at hb₄
    omega
  · exact Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ (Code.Runs.seq h₄ h₅)))


private structure HeaderState where
  previous : Nat
  total : Nat
  remaining : Word
  ok : Bool

private def HeaderState.advance (m : Nat) (s : HeaderState) : HeaderState :=
  if s.ok then
    match readShapeEntry s.remaining with
    | none => {s with remaining := [], ok := false}
    | some ((p, d), tail) => ⟨p, d + s.total, tail, entryOK m s.previous p d⟩
  else s

private def HeaderState.bounded (s : HeaderState) (N : Nat) : Prop :=
  s.previous ≤ N ∧ s.total + s.remaining.length ≤ N

private theorem advance_bounded (m N : Nat) (s : HeaderState) (hs : s.bounded N) :
    (s.advance m).bounded N := by
  cases h : s.ok
  · simpa [HeaderState.advance, h] using hs
  · unfold HeaderState.bounded at hs
    cases hp : readShapeEntry s.remaining with
    | none =>
      simp [HeaderState.advance, HeaderState.bounded, h, hp]
      omega
    | some r =>
      obtain ⟨⟨p, d⟩, tail⟩ := r
      have hlen := congrArg List.length (readShapeEntry_exact.mp hp)
      simp only [encodeShapeEntry, List.length_append, unaryLength] at hlen
      simp only [HeaderState.advance, HeaderState.bounded, h, ite_true, hp]
      omega

private theorem embedStore_outside (reg : EntryRegister ↪ K) (base : Store K)
    (v : EntryRegister → Word) (r : K) (hr : ∀ i, reg i ≠ r) :
    embedStore reg base v r = base r := by
  classical
  simp [embedStore, show ¬ ∃ i, reg i = r by simpa using hr]

private theorem embedStore_update_outside (reg : EntryRegister ↪ K) (base : Store K)
    (v : EntryRegister → Word) (r : K) (hr : ∀ i, reg i ≠ r) (w : Word) :
    Function.update (embedStore reg base v) r w =
      embedStore reg (Function.update base r w) v := by
  classical
  funext j
  by_cases he : ∃ i, reg i = j
  · obtain ⟨i, rfl⟩ := he
    simp [hr i]
  · have hne (i : EntryRegister) : reg i ≠ j := fun hi => he ⟨i, hi⟩
    simp only [embedStore_outside reg _ _ j hne]
    by_cases hj : j = r <;> simp [Function.update_apply, hj,
      embedStore_outside reg base v j hne]

private def HeaderState.error (s : HeaderState) : Word :=
  if s.ok then [] else [true]

private noncomputable def headerStateStore (reg : EntryRegister ↪ K) (base : Store K)
    (input : K) (s : HeaderState) : Store K :=
  entryStore reg (Function.update base input s.remaining)
    0 0 s.previous s.total 0 [] [] s.error


end HeaderEntry

namespace HeaderEntry

open StackProgram MachineSubroutine

private def expandedShape (entries : List (Nat × Nat)) : List Nat :=
  entries.flatMap fun (p, d) => List.replicate d p

private abbrev reversedBlock (p d : Nat) : Word :=
  ((List.replicate d p).flatMap unary).reverse

private structure LabelledState where
  header : HeaderState
  labels : Word

private def LabelledState.advance (m : Nat) (s : LabelledState) : LabelledState :=
  ⟨s.header.advance m,
    if s.header.ok then
      match readShapeEntry s.header.remaining with
      | none => s.labels
      | some ((p, d), _) => reversedBlock p d ++ s.labels
    else s.labels⟩

private def LabelledState.after (m : Nat) : Nat → LabelledState → LabelledState
  | 0, s => s
  | n + 1, s => LabelledState.after m n (s.advance m)

private def LabelledState.bounded (s : LabelledState) (N : Nat) : Prop :=
  s.header.bounded N ∧ s.labels.length ≤ (N + 1) * s.header.total

private theorem advanceLabelled_bounded (m N : Nat) (s : LabelledState) (hs : s.bounded N) :
    (s.advance m).bounded N := by
  refine ⟨advance_bounded m N s.header hs.1, ?_⟩
  have hb := hs.2
  cases h : s.header.ok
  · simpa [LabelledState.advance, HeaderState.advance, h] using hb
  · cases hr : readShapeEntry s.header.remaining with
    | none => simpa [LabelledState.advance, HeaderState.advance, h, hr] using hb
    | some r =>
      obtain ⟨⟨p, d⟩, tail⟩ := r
      have hp : p ≤ N := by
        have hlen := congrArg List.length (readShapeEntry_exact.mp hr)
        have hN := hs.1.2
        simp only [encodeShapeEntry, List.length_append, unaryLength] at hlen
        omega
      have hl : (reversedBlock p d).length = d * (p + 1) := by
        simp [List.length_flatMap, unaryLength]
      simp only [LabelledState.advance, HeaderState.advance, h, ite_true, hr,
        List.length_append, hl]
      calc
        d * (p + 1) + s.labels.length ≤ (N + 1) * d + (N + 1) * s.header.total :=
          Nat.add_le_add (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right d (by omega)) hb
        _ = _ := (Nat.mul_add _ _ _).symm

private theorem afterLabelled_bounded (m n N : Nat) (s : LabelledState) (hs : s.bounded N) :
    (s.after m n).bounded N := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (advanceLabelled_bounded m N s hs)

private def LabelledState.result (s : LabelledState) : Option (Word × Nat × Word) :=
  if s.header.ok then some (s.labels, s.header.total, s.header.remaining) else none

private theorem labelledAfter_result (m n : Nat) (s : LabelledState) :
    (s.after m n).result = (if s.header.ok then do
      let (ds, tail) ← readList readShapeEntry n s.header.remaining
      if checkEntries m s.header.previous ds then
        some (((expandedShape ds).flatMap unary).reverse ++ s.labels, (ds.map Prod.snd).sum + s.header.total, tail)
      else none
    else none) := by
  induction n generalizing s with
  | zero =>
    cases h : s.header.ok <;>
      simp [LabelledState.after, LabelledState.result, checkEntries, readList, expandedShape, h]
  | succ n ih =>
    change (LabelledState.after m n (s.advance m)).result = _
    rw [ih]
    cases h : s.header.ok
    · simp [LabelledState.advance, HeaderState.advance, h]
    · cases he : readShapeEntry s.header.remaining with
      | none => simp [LabelledState.advance, HeaderState.advance, h, he, readList]
      | some row =>
        obtain ⟨⟨p, d⟩, tail⟩ := row
        cases hb : entryOK m s.header.previous p d
        · cases hl : readList readShapeEntry n tail <;>
            simp [LabelledState.advance, HeaderState.advance, readList, h, he, hb, hl, checkEntries]
        · cases hl : readList readShapeEntry n tail with
          | none => simp [LabelledState.advance, HeaderState.advance, readList, h, he, hb, hl, checkEntries]
          | some result =>
            obtain ⟨ds, rest⟩ := result
            simp [LabelledState.advance, HeaderState.advance, readList, h, he, hb, hl, checkEntries,
              expandedShape, List.flatMap_append, List.reverse_append, List.append_assoc,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private def labelPayload (m n : Nat) (w : Word) : Option (Word × Nat × Word) := do
  let (ds, tail) ← readList readShapeEntry n w
  if checkShape m ds then
    some (((expandedShape ds).flatMap unary).reverse, (ds.map Prod.snd).sum, tail)
  else none

private theorem labelledAfter_result_initial (m n : Nat) (w : Word) :
    (LabelledState.after m n ⟨⟨0, 0, w, true⟩, []⟩).result = labelPayload m n w := by
  rw [labelledAfter_result]
  simp [labelPayload, checkEntries_checkShape]

variable {K : Type} [DecidableEq K]

private noncomputable def labelStateStore (reg : EntryRegister ↪ K) (base : Store K)
    (input labels : K) (s : LabelledState) : Store K :=
  headerStateStore reg (Function.update base labels s.labels) input s.header

private def readLabelEntry (reg : EntryRegister ↪ K) (m : Nat) (input labels buffer : K) : Code K :=
  readPairWith input (reg (.prime .value)) (reg .dim) (reg .error)
    (.seq (expandEntryLabels (reg (.prime .value)) (reg .dim) buffer labels (reg (.prime .scratch)))
      (checkEntry reg m))

private theorem readLabelEntry_run (reg : EntryRegister ↪ K) (base : Store K)
    (input labels buffer : K) (hil : input ≠ labels) (hib : input ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hl : ∀ i, reg i ≠ labels) (hb : ∀ i, reg i ≠ buffer)
    (hempty : base buffer = []) {m : Nat} (hm : 3 ≤ m) (s : LabelledState) (hs : s.header.ok = true)
    (N : Nat) (hN : s.header.bounded N) :
    ∃ t ≤ primeTimeBound N + (6 * N + 5) * N + 126 * N + 53,
      (readLabelEntry reg m input labels buffer).Runs
        (labelStateStore reg base input labels s)
        (labelStateStore reg base input labels (s.advance m)) t := by
  let framed := Function.update base labels s.labels
  let start := labelStateStore reg base input labels s
  let pk := reg (.prime .value)
  let dk := reg .dim
  let ek := reg .error
  let sk := reg (.prime .scratch)
  let expand := expandEntryLabels pk dk buffer labels sk
  let callback := Code.seq expand (checkEntry reg m)
  have hip : input ≠ pk := (hi _).symm
  have hid : input ≠ dk := (hi _).symm
  have hie : input ≠ ek := (hi _).symm
  have hpd : pk ≠ dk := slot_ne reg (by decide)
  have hpe : pk ≠ ek := slot_ne reg (by decide)
  have hde : dk ≠ ek := slot_ne reg (by decide)
  have hin : start input = s.header.remaining := by
    simp [start, labelStateStore, headerStateStore, entryStore, embedStore_outside reg _ _ input hi]
  have hpk : start pk = [] := by simp [start, labelStateStore, headerStateStore, pk, entryFrame]
  have hdk : start dk = [] := by simp [start, labelStateStore, headerStateStore, dk, entryFrame]
  have hek : start ek = [] := by
    simp [start, labelStateStore, headerStateStore, ek, entryFrame, HeaderState.error, hs]
  have updateInput (tail : Word) :
      Function.update start input tail =
        entryStore reg (Function.update framed input tail) 0 0 s.header.previous
          s.header.total 0 [] [] [] := by
    simp [start, labelStateStore, headerStateStore, entryStore, framed,
      embedStore_update_outside reg _ _ input hi, Function.update_idem, HeaderState.error, hs]
  cases hread : readShapeEntry s.header.remaining with
  | none =>
    obtain ⟨t, ht, hr⟩ := readPairWith_none input pk dk ek callback hip hid hie
      hpd hpe hde start hpk hdk hek (by simpa [hin] using hread)
    rw [hin] at ht
    rw [updateInput []] at hr
    have hresult :
        Function.update (entryStore reg (Function.update framed input []) 0 0 s.header.previous
          s.header.total 0 [] [] []) ek [true] =
        labelStateStore reg base input labels (s.advance m) := by
      simp only [LabelledState.advance, HeaderState.advance, hs, ite_true, hread, labelStateStore,
        headerStateStore, HeaderState.error, Bool.false_eq_true, ite_false, entryStore, framed,
        ek, ← embedStore_update]
      congr 1
      funext i
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    rw [hresult] at hr
    refine ⟨t, ?_, hr⟩
    unfold HeaderState.bounded at hN
    omega
  | some r =>
    obtain ⟨⟨p, d⟩, w⟩ := r
    let parsed := entryStore reg (Function.update framed input w) p d s.header.previous
      s.header.total 0 [] [] []
    let fresh := Function.update base labels (reversedBlock p d ++ s.labels)
    let written := entryStore reg (Function.update fresh input w) p d s.header.previous
      s.header.total 0 [] [] []
    have hform : pairFields start input pk dk p d w = parsed := by
      unfold pairFields
      rw [updateInput w]
      simp only [parsed, entryStore, pk, dk, ← embedStore_update]
      congr 1
      funext i
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    have hbuffer : parsed buffer = [] := by
      simp [parsed, entryStore, embedStore_outside reg _ _ buffer hb, framed, hib.symm,
        hlb.symm, hempty]
    have hlabels : parsed labels = s.labels := by
      simp [parsed, entryStore, embedStore_outside reg _ _ labels hl, framed, hil.symm]
    obtain ⟨q, hq, hwrite⟩ := expandEntryLabels_run pk dk buffer labels sk
      (hb _) (hl _) (slot_ne reg (by decide)) hlb.symm (hb _).symm (hl _).symm
      (hb _) (slot_ne reg (by decide)) parsed p d (by simp [parsed, pk, entryFrame])
      (by simp [parsed, dk, entryFrame]) hbuffer (by simp [parsed, sk, entryFrame])
    rw [hlabels] at hwrite
    have hwritten :
        Function.update parsed labels (reversedBlock p d ++ s.labels) = written := by
      simp only [parsed, written, entryStore, embedStore_update_outside reg _ _ labels hl]
      rw [Function.update_comm hil]
      dsimp [framed, fresh]
      rw [Function.update_idem]
    rw [hwritten] at hwrite
    let target := labelStateStore reg base input labels (s.advance m)
    obtain ⟨t, ht, hcheck⟩ := checkEntry_run reg (Function.update fresh input w) hm p d
      s.header.previous s.header.total
    have htarget : entryStore reg (Function.update fresh input w) 0 0 p (d + s.header.total)
        0 [] [] (if entryOK m s.header.previous p d then [] else [true]) = target := by
      simp [target, labelStateStore, headerStateStore, LabelledState.advance,
        HeaderState.advance, hs, hread, HeaderState.error, fresh]
    rw [htarget] at hcheck
    have hcallback : callback.Runs (pairFields start input pk dk p d w) target (q + t) := by
      rw [hform]
      exact Code.Runs.seq hwrite hcheck
    have hword : start input = unary p ++ unary d ++ w := by
      rw [hin]
      simpa only [encodeShapeEntry, List.append_assoc] using readShapeEntry_exact.mp hread
    have hout := readPairWith_some input pk dk ek callback hip hid hie hpd hpe hde
      start target hpk hdk hek p d w (q + t) hcallback
    rw [← hword, Function.update_eq_self] at hout
    refine ⟨2 * (p + d) + 8 + (q + t), ?_, hout⟩
    unfold HeaderState.bounded at hN
    have hlen := congrArg List.length hword
    simp only [hin, List.length_append, unaryLength] at hlen
    have hprime := primeTimeBound_mono (show p ≤ N by omega)
    have hcost : (6 * p + 5) * d ≤ (6 * N + 5) * N :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private def readLabelEntries (reg : EntryRegister ↪ K) (m : Nat) (input count labels buffer : K) :
    Code K :=
  repeatUnlessError count (reg .error) (readLabelEntry reg m input labels buffer)

private theorem readLabelEntries_run (reg : EntryRegister ↪ K) (base : Store K)
    (input count labels buffer : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hib : input ≠ buffer) (hcl : count ≠ labels) (hcb : count ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (hb : ∀ i, reg i ≠ buffer) (hempty : base buffer = [])
    {m : Nat} (hm : 3 ≤ m) (n N : Nat) (s : LabelledState) (hN : s.header.bounded N) :
    ∃ t ≤ (primeTimeBound N + (6 * N + 5) * N + 126 * N + 57) * n + 1,
      (readLabelEntries reg m input count labels buffer).Runs
        (Function.update (labelStateStore reg base input labels s) count (Tally n))
        (Function.update (labelStateStore reg base input labels (s.after m n)) count []) t := by
  have updateCount (u : LabelledState) (w : Word) :
      Function.update (labelStateStore reg base input labels u) count w =
        labelStateStore reg (Function.update base count w) input labels u := by
    simp only [labelStateStore, headerStateStore, entryStore, embedStore_update_outside reg _ _ count hc]
    rw [Function.update_comm hic, Function.update_comm hcl.symm]
  induction n generalizing s with
  | zero => exact ⟨1, by simp, Code.Runs.stop (by simp)⟩
  | succ n ih =>
    let u := labelStateStore reg base input labels s
    let v := labelStateStore reg base input labels (s.advance m)
    let tally := Tally n
    have herror : (Function.update u count tally (reg .error)).head?.isSome = !s.header.ok := by
      cases hs : s.header.ok <;>
        simp [u, labelStateStore, headerStateStore, Function.update_of_ne (hc _), entryFrame,
          HeaderState.error, hs]
    have hbody : ∃ t ≤ primeTimeBound N + (6 * N + 5) * N + 126 * N + 55,
        (Code.test (reg .error) Option.isSome (.action .skip) (readLabelEntry reg m input labels buffer)).Runs
          (Function.update u count tally) (Function.update v count tally) t := by
      cases hs : s.header.ok
      · have hv : v = u := by simp [u, v, LabelledState.advance, HeaderState.advance, hs]
        rw [hv]
        refine ⟨2, by omega, Code.Runs.yes ?_ (Code.Runs.action .skip _)⟩
        simp [herror, hs]
      · obtain ⟨t, ht, hr⟩ := readLabelEntry_run reg (Function.update base count tally)
          input labels buffer hil hib hlb hi hl hb (by simp [hcb.symm, hempty]) hm s hs N hN
        rw [← updateCount, ← updateCount] at hr
        refine ⟨1 + t, by omega, Code.Runs.no ?_ hr⟩
        simp [herror, hs]
    obtain ⟨a, ha, h₁⟩ := hbody
    obtain ⟨b, hb, h₂⟩ := ih (s.advance m) (advance_bounded m N s.header hN)
    have hp := Code.Runs.action (.pop count) (Function.update u count (Tally (n + 1)))
    simp only [Action.perform, Function.update_self, List.replicate_succ, List.tail_cons,
      Function.update_idem] at hp
    refine ⟨1 + (1 + a) + b, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again (by simp [List.replicate_succ]) (Code.Runs.seq hp h₁) h₂

private noncomputable def labelBudget : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  (6 * X ^ 3 + 32 * X ^ 2 + 152 * X + 73) * X + 1

private def labelHeaderResult (input labels error total : K) (s : Store K) :
    Option (Word × Nat × Word) :=
  if (s error).isEmpty then some (s labels, (s total).length, s input) else none

private theorem readLabelEntries_middle (reg : EntryRegister ↪ K)
    (input count labels buffer : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hib : input ≠ buffer) (hcl : count ≠ labels) (hcb : count ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (hb : ∀ i, reg i ≠ buffer)
    {m : Nat} (hm : 3 ≤ m) (n : Nat) (w : Word) (N : Nat) (hN : n + w.length ≤ N) :
    ∃ t steps, steps ≤ labelBudget.eval N ∧
      (readLabelEntries reg m input count labels buffer).Runs
        (Function.update (only input w) count (Tally n)) t steps ∧
      labelHeaderResult input labels (reg .error) (reg .total) t = labelPayload m n w ∧
      t count = [] ∧ t buffer = [] ∧ t (reg .total) = Tally (t (reg .total)).length ∧
      (∀ k, (∀ i, reg i ≠ k) → k ≠ input → k ≠ labels → t k = []) ∧
      (∀ k, (t k).length ≤ (N + 1) * N + 1) := by
  let base : Store K := fun _ => []
  let start : LabelledState := ⟨⟨0, 0, w, true⟩, []⟩
  let done := start.after m n
  let t := Function.update (labelStateStore reg base input labels done) count []
  have hs : start.bounded N := by simp [start, LabelledState.bounded, HeaderState.bounded]; omega
  have hstart : labelStateStore reg base input labels start = only input w := by
    have hbase : Function.update base labels [] = base := Function.update_eq_self _ _
    funext k
    by_cases he : ∃ i, reg i = k
    · obtain ⟨i, rfl⟩ := he
      simp only [labelStateStore, headerStateStore, entryStore_get, start, HeaderState.error,
        ite_true, only, ite_eq_right (hi i)]
      cases i with
      | prime j => cases j <;> rfl
      | _ => rfl
    · have hne (i : EntryRegister) : reg i ≠ k := fun he' => he ⟨i, he'⟩
      simp [labelStateStore, headerStateStore, entryStore, embedStore_outside reg _ _ k hne, base,
        Function.update_apply, only, start]
  obtain ⟨steps, hsteps, hr⟩ := readLabelEntries_run reg base input count labels buffer
    hic hil hib hcl hcb hlb hi hc hl hb rfl hm n N start hs.1
  rw [hstart] at hr
  have hdone := afterLabelled_bounded m n N start hs
  change done.bounded N at hdone
  have hprev := hdone.1.1
  have hdim := hdone.1.2
  have hlabel := hdone.2
  have hins : t input = done.header.remaining := by
    simp [t, labelStateStore, headerStateStore, entryStore, hic, embedStore_outside reg _ _ input hi]
  have hlabels : t labels = done.labels := by
    simp [t, labelStateStore, headerStateStore, entryStore, hil.symm, hcl.symm,
      embedStore_outside reg _ _ labels hl]
  have herr : t (reg .error) = done.header.error := by
    simp [t, labelStateStore, headerStateStore, Function.update_of_ne (hc _), entryFrame]
  have htotal : t (reg .total) = Tally done.header.total := by
    simp [t, labelStateStore, headerStateStore, Function.update_of_ne (hc _), entryFrame]
  have hresult : labelHeaderResult input labels (reg .error) (reg .total) t = done.result := by
    rw [labelHeaderResult, hins, hlabels, herr, htotal, List.length_replicate, LabelledState.result]
    cases h : done.header.ok <;> simp [HeaderState.error, h]
  have hout (k : K) (hk : ∀ i, reg i ≠ k) (hki : k ≠ input) (hkl : k ≠ labels) : t k = [] := by
    by_cases hkc : k = count
    · simp [t, hkc]
    · simp [t, hkc, labelStateStore, headerStateStore, entryStore,
        embedStore_outside reg _ _ k hk, base, hki, hkl]
  refine ⟨t, steps, ?_, hr, hresult.trans (labelledAfter_result_initial m n w), by simp [t],
    hout buffer hb hib.symm hlb.symm, by simp [htotal], hout, ?_⟩
  · have hmultip := Nat.mul_le_mul_left (primeTimeBound N + (6 * N + 5) * N + 126 * N + 57)
      (show n ≤ N by omega)
    apply hsteps.trans (Nat.add_le_add_right hmultip 1) |>.trans_eq
    rw [primeTimeBound_eq]
    simp only [labelBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    ring
  · have hNle : N ≤ (N + 1) * N := by
      simpa using Nat.mul_le_mul_right N (show 1 ≤ N + 1 by omega)
    intro k
    by_cases hkc : k = count
    · simp [t, hkc]
    · by_cases hk : k = input
      · simp [hk, hins]
        omega
      · by_cases hkl : k = labels
        · have hh : (N + 1) * done.header.total ≤ (N + 1) * N :=
            Nat.mul_le_mul_left _ (by omega)
          simp [hkl, hlabels]
          omega
        · by_cases he : ∃ i, reg i = k
          · obtain ⟨i, rfl⟩ := he
            rw [show t (reg i) = labelStateStore reg base input labels done (reg i) by
              simp [t, Function.update_of_ne (hc i)]]
            simp only [labelStateStore, headerStateStore, entryStore_get]
            cases i with
            | prime j => cases j <;> simp [entryFrame]
            | error => cases h : done.header.ok <;> simp [entryFrame, HeaderState.error, h]
            | _ => simp [entryFrame] <;> omega
          · simp [hout k (fun i hi => he ⟨i, hi⟩) hk hkl]

end HeaderEntry


namespace HeaderEntry

open StackProgram

private def scalarLabels (P : PrimeSpace) : List Nat :=
  (MembershipQuerySpec.coordinates P).map fun c => c.1.val

private theorem expandedShape_shape (P : PrimeSpace) :
    expandedShape (shape P) = scalarLabels P := by
  simp only [expandedShape, shape, scalarLabels, MembershipQuerySpec.coordinates,
    List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
  congr 1
  funext p
  simp

private theorem shapeDimensionSum (P : PrimeSpace) :
    ((shape P).map Prod.snd).sum = (scalarLabels P).length := by
  simp only [scalarLabels, MembershipQuerySpec.coordinates, List.length_map, shape,
    List.length_flatMap, List.map_map, List.length_finRange, Function.comp_def]

private def readTagSixRaw (m : Nat) (w : Word) : Option (Word × Nat × Word) :=
  let r := prefixResult (unary 6) w
  if r.2 then (readUnary r.1).bind fun (n, rest) => labelPayload m n rest else none

private def readTagSixHeader (m : Nat) (w : Word) : Option (Word × Nat × Word) :=
  (readTagSixRaw m w).map fun (ls, n, rest) => (ls.reverse, n, rest)

private theorem readTagSixHeader_exact {m : Nat} (hm : 3 ≤ m) {w labels rest : Word}
    {n : Nat} :
    readTagSixHeader m w = some (labels, n, rest) ↔
      ∃ P : PrimeSpace, validArity P m ∧ w = unary 6 ++ encodeSpace P ++ rest ∧
        labels = (scalarLabels P).flatMap unary ∧ n = (scalarLabels P).length := by
  constructor
  · intro h
    let p := prefixResult (unary 6) w
    change (if p.2 then (readUnary p.1).bind (fun (k, remain) => labelPayload m k remain)
      else none).map (fun (ls, d, tail) => (ls.reverse, d, tail)) = _ at h
    cases hp : p.2
    · simp [hp] at h
    · have hpw : w = unary 6 ++ p.1 := prefixResult_valid.mp hp
      cases hc : readUnary p.1 with
      | none => simp [hp, hc] at h
      | some counted =>
        obtain ⟨k, tail⟩ := counted
        cases hr : readList readShapeEntry k tail with
        | none => simp [hp, hc, labelPayload, hr] at h
        | some parsed =>
          obtain ⟨ds, final⟩ := parsed
          by_cases hv : checkShape m ds = true
          · simp only [hp, hc, labelPayload, hr, bind, Option.bind_some, ite_true, hv, Option.map_some, List.reverse_reverse, Option.some.injEq,
              Prod.mk.injEq] at h
            obtain ⟨P, hshape, hvalid⟩ := (checkShape_eq_true m ds).mp hv
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hd : readCounted readShapeEntry p.1 = some (ds, final) := by
              simpa [readCounted, hc] using hr
            have hw := (readCounted_exact (fun {_ _ _} => readShapeEntry_exact)).mp hd
            refine ⟨P, ⟨hm, hvalid⟩, ?_, ?_, ?_⟩
            · rw [hpw, hw, encodeSpace_shape, hshape, List.append_assoc]
            · rw [← hshape, expandedShape_shape]
            · rw [← hshape, shapeDimensionSum]
          · simp [hp, hc, labelPayload, hr, hv] at h
  · rintro ⟨P, hP, rfl, rfl, rfl⟩
    let ds := shape P
    have hc : readUnary (encodeList encodeShapeEntry ds ++ rest) =
        some (ds.length, ds.flatMap encodeShapeEntry ++ rest) := by
      apply readUnary_exact.mpr
      simp [encodeList, List.append_assoc]
    have hr : readList readShapeEntry ds.length (ds.flatMap encodeShapeEntry ++ rest) =
        some (ds, rest) :=
      (readList_exact (fun {_ _ _} => readShapeEntry_exact) ds _ _).mpr rfl
    have hv : checkShape m ds = true :=
      (checkShape_eq_true m ds).mpr ⟨P, rfl, hP.2⟩
    rw [List.append_assoc, encodeSpace_shape]
    change readTagSixHeader m (unary 6 ++ (encodeList encodeShapeEntry ds ++ rest)) = _
    simp [readTagSixHeader, readTagSixRaw, prefixResult_append, hc, labelPayload, hr, hv,
      ds, expandedShape_shape, shapeDimensionSum]

variable {K : Type} [DecidableEq K]

private def tagSixRaw (reg : EntryRegister ↪ K) (m : Nat) (input count labels buffer : K) :
    Code K :=
  .seq (checkPrefix input (reg .error) (unary 6))
    (readCountedPrefixBody input count (reg .error) (readLabelEntries reg m input count labels buffer))

private theorem tagSixRaw_run (reg : EntryRegister ↪ K) {m : Nat} (hm : 3 ≤ m)
    (input count labels buffer : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hib : input ≠ buffer) (hcl : count ≠ labels) (hcb : count ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (hb : ∀ i, reg i ≠ buffer) (w : Word) :
    ∃ t steps, steps ≤ 2 * w.length + 21 + labelBudget.eval w.length ∧
      (tagSixRaw reg m input count labels buffer).Runs (only input w) t steps ∧
      labelHeaderResult input labels (reg .error) (reg .total) t = readTagSixRaw m w ∧
      t buffer = [] ∧ t (reg .total) = Tally (t (reg .total)).length ∧
      ∀ k, (t k).length ≤ (w.length + 1) * w.length + 1 := by
  let r := (prefixResult (unary 6) w).1
  let flag := (prefixResult (unary 6) w).2
  let e := reg .error
  let a := reg .total
  let middle := readLabelEntries reg m input count labels buffer
  have hia : input ≠ a := (hi _).symm
  have hca : count ≠ a := (hc _).symm
  have hea : e ≠ a := slot_ne reg (by decide)
  have hie : input ≠ e := (hi _).symm
  have hce : count ≠ e := (hc _).symm
  have hbe : buffer ≠ e := (hb _).symm
  have hlen : r.length ≤ w.length := prefixResult_length _ _
  let start := only input w
  have hin : start input = w := by simp [start, only]
  have he : start e = [] := only_other _ _ _ hie.symm
  obtain ⟨p, hp, hprefix⟩ := checkPrefix_run input e hie (unary 6) start
  have hp' : p ≤ 15 := by simpa [unary] using hp
  simp only [hin, he, start, only_update] at hprefix
  change (checkPrefix input e (unary 6)).Runs start
    (Function.update (only input r) e (if flag then [] else [true])) p at hprefix
  let B := (w.length + 1) * w.length + 1
  have hwB : w.length ≤ B := by
    have hmul := Nat.mul_le_mul_right w.length (show 1 ≤ w.length + 1 by omega)
    simp only [one_mul] at hmul
    omega
  have honeB : 1 ≤ B := by simp [B]
  cases hflag : flag with
  | false =>
    let t := Function.update (only input r) e [true]
    rw [hflag] at hprefix
    have herror : (t e).head?.isSome = true := by simp [t]
    have hbody : (readCountedPrefixBody input count e middle).Runs t t 2 :=
      Code.Runs.yes herror (Code.Runs.action .skip t)
    have hs : ∀ k, (t k).length ≤ B :=
      stackLength_update _ _ _ _
        (onlyLength _ _ _ (hlen.trans hwB)) (by simpa only [List.length_singleton] using honeB)
    refine ⟨t, p + 2, by omega, Code.Runs.seq hprefix hbody, ?_, ?_, ?_, hs⟩
    · change labelHeaderResult input labels e a t =
        (if flag then (readUnary r).bind (fun (n, rest) => labelPayload m n rest) else none)
      simp [labelHeaderResult, t, hflag]
    · simp [t, only, hbe, hib.symm]
    · change t a = Tally (t a).length
      simp [t, only, hea.symm, hia.symm]
  | true =>
    rw [hflag] at hprefix
    have hx : only input r e = [] := only_other _ _ _ hie.symm
    have hex : Function.update (only input r) e [] = only input r := by
      calc
        _ = Function.update (only input r) e (only input r e) :=
          congrArg (Function.update (only input r) e) hx.symm
        _ = _ := Function.update_eq_self _ _
    simp only [ite_true, hex] at hprefix
    have herror : ((only input r) e).head?.isSome = false := by simp [hx]
    have hpure : readTagSixRaw m w = (readUnary r).bind (fun (n, rest) => labelPayload m n rest) := by
      change (if flag then (readUnary r).bind (fun (n, rest) => labelPayload m n rest) else none) = _
      simp [hflag]
    cases hread : readUnary r with
    | none =>
      let b := r.length
      let t := Function.update (Function.update (only input []) count (Tally b)) e [true]
      have hw := (readUnary_none_iff r).mp hread
      have hstep := readUnaryInto_none input count e hic hie hce (only input r) b
      have hxcount : only input r count = [] := only_other _ _ _ hic.symm
      simp only [hx, hxcount, List.append_nil, only_update] at hstep
      rw [← hw] at hstep
      have hstep' : (readUnaryInto input count e).Runs (only input r) t (2 * b + 3) := by
        unfold t
        rw [show Tally b = r from hw.symm]
        exact hstep
      have ht : (t e).head?.isSome = true := by simp [t]
      have h := Code.Runs.no (a := .action .skip) herror
        (Code.Runs.seq hstep' (Code.Runs.yes (b := middle) ht (Code.Runs.action .skip t)))
      have hsize : ∀ k, (t k).length ≤ B :=
        stackLength_update _ _ _ _
          (stackLength_update _ _ _ _ (onlyLength _ _ _ (by simp))
            (by simpa only [List.length_replicate] using hlen.trans hwB))
          (by simpa only [List.length_singleton] using honeB)
      refine ⟨t, p + (1 + ((2 * b + 3) + 2)), by dsimp [b]; omega,
        Code.Runs.seq hprefix h, ?_, ?_, ?_, hsize⟩
      · change (if (t e).isEmpty then some (t labels, (t a).length, t input) else none) = _
        simp [t, hread, hpure]
      · simp [t, only, hbe, hcb.symm]
      · change t a = Tally (t a).length
        simp [t, only, hea.symm, hca.symm]
    | some value =>
      obtain ⟨n, rest⟩ := value
      have hw : r = unary n ++ rest := readUnary_exact.mp hread
      have hsize : n + rest.length ≤ w.length := by
        have h := hlen
        simp only [hw, List.length_append, unaryLength] at h
        omega
      let t₀ := Function.update (only input rest) count (Tally n)
      have hstep := readUnaryInto_some input count e hic (only input r) n rest
      have hxcount : only input r count = [] := only_other _ _ _ hic.symm
      simp only [hxcount, List.append_nil, only_update, ← hw] at hstep
      obtain ⟨t, steps, hsteps, hrun, hsem, _, hnil, htotal, _, hbnd⟩ :=
        readLabelEntries_middle reg input count labels buffer hic hil hib hcl hcb hlb hi hc hl hb
          hm n rest w.length hsize
      have ht : (t₀ e).head?.isSome = false := by
        simp [t₀, only, hce.symm, hie.symm]
      have h := Code.Runs.no (a := .action .skip) herror
        (Code.Runs.seq hstep (Code.Runs.no (a := .action .skip) ht hrun))
      refine ⟨t, p + (1 + ((2 * n + 3) + (1 + steps))), by omega,
        Code.Runs.seq hprefix h, ?_, hnil, htotal, hbnd⟩
      change labelHeaderResult input labels e a t = _
      rw [hsem, hpure, hread, Option.bind_some]

end HeaderEntry

namespace HeaderEntry

open StackProgram

variable {K : Type} [DecidableEq K] [Fintype K]

private noncomputable def allKeys : List K := (Finset.univ : Finset K).toList

private noncomputable def consumedHeaderKeys (input output total : K) : List K :=
  allKeys.filter fun r => decide (r ≠ input ∧ r ≠ output ∧ r ≠ total)

private def headerStore {K : Type} [DecidableEq K] (input output total error : K) :
    Option (Word × Nat × Word) → Store K
  | none => only error [true]
  | some (ls, n, tail) =>
    Function.update (Function.update (only input tail) output ls) total (Tally n)

/-- Validate and consume the tag and ambient space before transferring the
coordinate labels into forward order. On rejection the error bit is the
only remaining stack content. -/
private noncomputable def tagSixHeader (reg : EntryRegister ↪ K) (m : Nat)
    (input count labels output : K) : Code K :=
  .seq (tagSixRaw reg m input count labels output)
    (.test (reg .error) Option.isSome
      (.seq (clearKeys allKeys) (.action (.push (reg .error) true)))
      (.seq (moveStack labels output) (clearKeys (consumedHeaderKeys input output (reg .total)))))

private noncomputable def tagSixHeaderBudget (K : Type) [Fintype K] : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  2 * X + 24 + labelBudget + (2 * ((X + 1) * X + 1) + 1) *
    Polynomial.C (Fintype.card K + 1)

private theorem tagSixHeader_run (reg : EntryRegister ↪ K) {m : Nat} (hm : 3 ≤ m)
    (input count labels output : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hio : input ≠ output) (hcl : count ≠ labels) (hco : count ≠ output) (hlo : labels ≠ output)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (ho : ∀ i, reg i ≠ output) (w : Word) :
    ∃ steps ≤ (tagSixHeaderBudget K).eval w.length,
      (tagSixHeader reg m input count labels output).Runs (only input w)
        (headerStore input output (reg .total) (reg .error) (readTagSixHeader m w)) steps := by
  let a := reg .total
  let e := reg .error
  let N := w.length
  let B := (N + 1) * N + 1
  let done := headerStore input output a e (readTagSixHeader m w)
  let stepBound := 2 * N + 21 + labelBudget.eval N
  let fail := Code.seq (clearKeys (allKeys : List K)) (.action (.push e true))
  let cleanup := consumedHeaderKeys input output a
  let good := Code.seq (moveStack labels output) (clearKeys cleanup)
  have hia : input ≠ a := (hi _).symm
  have hoa : output ≠ a := (ho _).symm
  have hal : a ≠ labels := hl .total
  have hsizeAll : (allKeys : List K).length = Fintype.card K := by
    simp [allKeys]
  have hsizeGood : cleanup.length ≤ Fintype.card K := by
    rw [← hsizeAll]
    exact List.length_filter_le _ _
  have hbudget : (tagSixHeaderBudget K).eval w.length =
      stepBound + 2 * B + 1 + (2 * B + 1) * Fintype.card K + 3 := by
    simp only [tagSixHeaderBudget, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
      Nat.mul_succ, stepBound, B, N]
    ring
  obtain ⟨s, steps, hs, hrun, hsem, hout, htotal, hsize⟩ :=
    tagSixRaw_run reg hm input count labels output hic hil hio hcl hco hlo hi hc hl ho w
  change labelHeaderResult input labels e a s = readTagSixRaw m w at hsem
  change s a = Tally (s a).length at htotal
  change steps ≤ stepBound at hs
  change ∀ r, (s r).length ≤ B at hsize
  cases herr : s e with
  | nil =>
    have htest : (s e).head?.isSome = false := by simp [herr]
    have hdone : done = headerStore input output a e
        (some ((s labels).reverse, (s a).length, s input)) := by
      simp [done, readTagSixHeader, ← hsem, labelHeaderResult, herr]
    let t := Function.update (Function.update s labels []) output (s labels).reverse
    have hmove := moveStack_run labels output hlo s
    rw [hout, List.append_nil] at hmove
    have ht : ∀ r, (t r).length ≤ B :=
      stackLength_update _ _ _ _ (stackLength_update _ _ _ _ hsize (by simp))
        (by simpa using hsize labels)
    obtain ⟨q, hq, hclear⟩ := clearKeys_run cleanup t B (fun k _ => ht k)
    have hcanonical : withoutKeys cleanup t = done := by
      rw [hdone]
      funext r
      have hr : r ∈ cleanup ↔ r ≠ input ∧ r ≠ output ∧ r ≠ a := by
        simp [cleanup, consumedHeaderKeys, allKeys]
      by_cases hri : r = input
      · subst r
        simp [withoutKeys, hr, t, headerStore, only, hil, hio, hia]
      · by_cases hro : r = output
        · subst r
          simp [withoutKeys, hr, t, headerStore, hoa]
        · by_cases hra : r = a
          · subst r
            simpa [withoutKeys, hr, t, headerStore, hoa.symm, hal] using htotal
          · simp [withoutKeys, hr, t, headerStore, only, hri, hro, hra]
    rw [hcanonical] at hclear
    have htail : (Code.test e Option.isSome fail good).Runs s done
        (1 + (2 * (s labels).length + 1 + q)) := Code.Runs.no htest (Code.Runs.seq hmove hclear)
    refine ⟨_, ?_, Code.Runs.seq hrun htail⟩
    have hmul := Nat.mul_le_mul_left (2 * B + 1) hsizeGood
    have hlabel := hsize labels
    rw [hbudget]
    omega
  | cons bit rest =>
    have htest : (s e).head?.isSome = true := by simp [herr]
    have hdone : done = only e [true] := by
      simp [done, readTagSixHeader, ← hsem, labelHeaderResult, herr, headerStore]
    obtain ⟨q, hq, hclear⟩ := clearKeys_run (allKeys : List K) s B (fun k _ => hsize k)
    have hclear' : withoutKeys (allKeys : List K) s = fun _ => [] := by
      funext r
      simp [withoutKeys, allKeys]
    rw [hclear'] at hclear
    have hpush : (Code.action (.push e true)).Runs (fun _ => []) done 1 := by
      rw [hdone]
      convert Code.Runs.action (.push e true) (fun _ => []) using 1
      funext r
      by_cases hr : r = e <;> simp [Action.perform, only, hr]
    have htail : (Code.test e Option.isSome fail good).Runs s done (1 + (q + 1)) :=
      Code.Runs.yes htest (Code.Runs.seq hclear hpush)
    refine ⟨_, ?_, Code.Runs.seq hrun htail⟩
    rw [hbudget, hsizeAll] at *
    omega

end HeaderEntry


namespace HeaderEntry

open StackProgram

private theorem headerDimension_le_entries (ds : List (Nat × Nat)) :
    (ds.map Prod.snd).sum ≤ (ds.flatMap encodeShapeEntry).length := by
  induction ds with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      encodeShapeEntry, unaryLength]
    omega

private theorem headerPrime_le_entries (ds : List (Nat × Nat)) (a : Nat × Nat) (ha : a ∈ ds) :
    a.1 + 1 ≤ (ds.flatMap encodeShapeEntry).length := by
  induction ds with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, encodeShapeEntry, unaryLength]
    rcases List.mem_cons.mp ha with h | h
    · subst b
      omega
    · have hb := ih h
      omega

private theorem labelsWordLength_le (ps : List Nat) (N : Nat)
    (h : ∀ p ∈ ps, p + 1 ≤ N) : (ps.flatMap unary).length ≤ (N + 1) * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.flatMap_cons, List.length_append, unaryLength, List.length_cons, Nat.mul_succ]
    omega

private theorem headerWord_bounds (P : PrimeSpace) (rest : Word) :
    let w := unary 6 ++ encodeSpace P ++ rest
    (scalarLabels P).length + rest.length ≤ w.length ∧
    ((scalarLabels P).flatMap unary).length ≤ (w.length + 1) * w.length := by
  let ds := shape P
  let W := (unary 6 ++ encodeSpace P ++ rest).length
  have hlen : (ds.flatMap encodeShapeEntry).length + rest.length ≤ W := by
    dsimp [W, ds]
    rw [encodeSpace_shape]
    simp only [encodeList, List.length_append]
    omega
  have hd := headerDimension_le_entries ds
  have hdim : (scalarLabels P).length + rest.length ≤ W := by
    rw [← shapeDimensionSum P]
    exact (Nat.add_le_add_right hd _).trans hlen
  have hp : ∀ p ∈ scalarLabels P, p + 1 ≤ W := by
    intro p hp
    rw [← expandedShape_shape P] at hp
    obtain ⟨a, ha, hpa⟩ := List.mem_flatMap.mp hp
    have he : p = a.1 := List.eq_of_mem_replicate hpa
    rw [he]
    have hrow := headerPrime_le_entries ds a ha
    omega
  have hword := labelsWordLength_le (scalarLabels P) W hp
  exact ⟨hdim, hword.trans (Nat.mul_le_mul_left _ (by omega))⟩

private theorem readTagSixHeader_bounds {m : Nat} (hm : 3 ≤ m) {w labels rest : Word}
    {n : Nat} (h : readTagSixHeader m w = some (labels, n, rest)) :
    n + rest.length ≤ w.length ∧ labels.length ≤ (w.length + 1) * w.length := by
  obtain ⟨P, _, rfl, rfl, rfl⟩ := readTagSixHeader_exact hm |>.mp h
  exact headerWord_bounds P rest

private def runWithHeader (m : Nat) (body : Word → Nat → Word → Word) (w : Word) : Word :=
  match readTagSixHeader m w with
  | none => []
  | some (labels, n, rest) => body labels n rest

variable {K : Type} [DecidableEq K] [Fintype K]

/-- Compile the complete routine from a validated header and a certified
payload callback. Both bounds are in terms of the original input bits. -/
private theorem runWithHeader_polyTime (reg : EntryRegister ↪ K) {m : Nat} (hm : 3 ≤ m)
    (input count labels out : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hio : input ≠ out) (hcl : count ≠ labels) (hco : count ≠ out) (hlo : labels ≠ out)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (ho : ∀ i, reg i ≠ out) (result : K)
    (payload : Code K) (body : Word → Nat → Word → Word) (budget : Polynomial Nat)
    (callback : ∀ (P : PrimeSpace), validArity P m → ∀ (rest : Word) (N : Nat),
      let ps := scalarLabels P
      ps.length + rest.length ≤ N → (ps.flatMap unary).length ≤ (N + 1) * N →
      ∃ steps ≤ budget.eval N, payload.Runs
        (headerStore input out (reg .total) (reg .error)
          (some (ps.flatMap unary, ps.length, rest)))
        (only result (body (ps.flatMap unary) ps.length rest)) steps) :
    TimeModelSpec.polyTime id id (runWithHeader m body) := by
  let a := reg .total
  let e := reg .error
  let program := Code.seq (tagSixHeader reg m input count labels out)
    (.test e Option.isSome (clearStack e) payload)
  apply Code.polyTime program input result id id _ (tagSixHeaderBudget K + budget + 5)
  intro w
  obtain ⟨steps, hsteps, hrun⟩ :=
    tagSixHeader_run reg hm input count labels out hic hil hio hcl hco hlo hi hc hl ho w
  cases hread : readTagSixHeader m w with
  | none =>
    rw [hread] at hrun
    have herr : ((only e [true]) e).head?.isSome = true := by simp [only]
    have hfin : (clearStack e).Runs (only e [true]) (only result []) 3 := by
      have hh := clearStack_run e (only e [true])
      have hzero : Function.update (only e [true]) e [] = only result [] := by
        rw [only_update]
        funext k
        simp [only]
      simpa [only, hzero] using hh
    have htail := Code.Runs.yes (b := payload) herr hfin
    refine ⟨steps + (1 + 3), ?_, ?_⟩
    · simp only [id_eq, Polynomial.eval_add, Polynomial.eval_ofNat]
      omega
    · simpa [program, runWithHeader, hread, headerStore] using Code.Runs.seq hrun htail
  | some parsed =>
    obtain ⟨ls, n, rest⟩ := parsed
    obtain ⟨P, hP, _, rfl, rfl⟩ := readTagSixHeader_exact hm |>.mp hread
    rw [hread] at hrun
    obtain ⟨hNr, hNls⟩ := readTagSixHeader_bounds hm hread
    obtain ⟨q, hq, hbody⟩ := callback P hP rest w.length hNr hNls
    have hie : e ≠ input := hi .error
    have hoe : e ≠ out := ho .error
    have hea : e ≠ a := slot_ne reg (by decide)
    have htest : ((headerStore input out a e
        (some ((scalarLabels P).flatMap unary, (scalarLabels P).length, rest))) e).head?.isSome
        = false := by
      simp [headerStore, only, hie, hoe, hea]
    have htail := Code.Runs.no (a := clearStack e) htest hbody
    refine ⟨steps + (1 + q), ?_, ?_⟩
    · simp only [id_eq, Polynomial.eval_add, Polynomial.eval_ofNat]
      omega
    · simpa [program, runWithHeader, hread] using Code.Runs.seq hrun htail

end HeaderEntry

namespace LocalTableDictionary

open scoped BigOperators

/-- Ambient scalar primes, repeated once per coordinate in codec order. -/
def scalarLabels (P : PrimeSpace) : List Nat :=
  (MembershipQuerySpec.coordinates P).map fun c => c.1.val

def selectedLabels (labels : List Nat) (bits : Word) : List Nat :=
  ((labels.zip bits).filter Prod.snd).map Prod.fst

def blockBits (labels : List Nat) (bits : Word) (prime : Nat) : Word :=
  ((labels.zip bits).filter fun a => a.1 == prime).map Prod.snd

theorem selectedLabels_encodeSelected {P : PrimeSpace} (s : Finset P.Coordinate) :
    selectedLabels (scalarLabels P) (encodeSelected P s) = scalarLabels (projectionSpace P s) := by
  rw [selectedLabels, scalarLabels, encodeSelected, List.zip_map', List.filter_map, List.map_map]
  rw [scalarLabels]
  change ((MembershipQuerySpec.coordinates P).filter (fun c => decide (c ∈ s))).map
    (fun c => c.1.val) = _
  rw [← ambientCoordinate_sort s, List.map_map]
  rfl

private theorem filterBlock {P : PrimeSpace} (p : P.primes) (cs : List P.primes)
    (hc : cs.Nodup) (hm : p ∈ cs) :
    (cs.flatMap fun q => (List.finRange (P.dimension q)).map fun i =>
      (⟨q, i⟩ : P.Coordinate)).filter (fun c => c.1.val == p.val) =
      (List.finRange (P.dimension p)).map fun i => ⟨p, i⟩ := by
  have he (q : P.primes) :
      ((List.finRange (P.dimension q)).map fun i => (⟨q, i⟩ : P.Coordinate)).filter
        (fun c => c.1.val == p.val) =
        if q = p then (List.finRange (P.dimension q)).map fun i => ⟨q, i⟩ else [] := by
    rw [List.filter_map]
    by_cases h : q = p
    · subst q
      simp [Function.comp_def]
    · have h' : q.val ≠ p.val := fun e => h (Subtype.ext e)
      simp [h, h', Function.comp_def]
  simp only [List.filter_flatMap, he]
  induction cs with
  | nil => simp at hm
  | cons a cs ih =>
    simp only [List.nodup_cons, List.mem_cons] at hc hm
    rw [List.flatMap_cons]
    rcases hm with rfl | hm
    · rw [ite_eq_left rfl]
      have hnil : cs.flatMap (fun q : P.primes =>
          if q = p then (List.finRange (P.dimension q)).map fun i => (⟨q, i⟩ : P.Coordinate)
          else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro q hq
        have hne : q ≠ p := fun he => hc.1 (he ▸ hq)
        simp [hne]
      rw [hnil, List.append_nil]
    · have hne : a ≠ p := fun h => hc.1 (h.symm ▸ hm)
      simp only [hne, ↓reduceIte, List.nil_append]
      exact ih hc.2 hm

theorem blockBits_encodeSelected {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes) :
    blockBits (scalarLabels P) (encodeSelected P s) p.val = blockMask s p := by
  rw [blockBits, scalarLabels, encodeSelected, List.zip_map', List.filter_map, List.map_map]
  have he :
      (MembershipQuerySpec.coordinates P).filter (fun c => c.1.val == p.val) =
        (List.finRange (P.dimension p)).map fun i => ⟨p, i⟩ :=
    filterBlock p _ (Finset.sort_nodup _ _) (by simp)
  change ((MembershipQuerySpec.coordinates P).filter (fun c => c.1.val == p.val)).map
    (fun c => decide (c ∈ s)) = _
  rw [he, List.map_map]
  rfl

private theorem scalarLabels_flatMap (P : PrimeSpace) :
    scalarLabels P = ((Finset.univ : Finset P.primes).sort).flatMap
      fun p => List.replicate (P.dimension p) p.val := by
  simp [scalarLabels, MembershipQuerySpec.coordinates, List.map_flatMap, List.map_map,
    Function.comp_def, List.map_const']

theorem activeShape_labels (P : PrimeSpace) :
    (activeShape P).flatMap (fun a => List.replicate a.2 a.1) = scalarLabels P := by
  rw [scalarLabels_flatMap, activeShape, List.flatMap_map]
  generalize (Finset.univ : Finset P.primes).sort = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : P.dimension p = 0
    · simpa [h] using ih
    · simp [h, ih]

theorem indexLocalSpace_labels {m k : Nat} {P : PrimeSpace} (ha : validArity P m)
    (hs : Fintype.card P.Coordinate ≤ k) :
    scalarLabels (indexLocalSpace ha hs).val = scalarLabels P := by
  rw [← activeShape_labels, ← activeShape_labels P]
  exact congrArg (fun l : List (Nat × Nat) => l.flatMap (fun a => List.replicate a.2 a.1))
    (activeSpace_shape P)

private theorem scalarLabels_count (P : PrimeSpace) (p : P.primes) :
    (scalarLabels P).count p.val = P.dimension p := by
  rw [scalarLabels_flatMap, List.count_flatMap]
  have he (q : P.primes) :
      List.count p.val (List.replicate (P.dimension q) q.val) =
        if q = p then P.dimension q else 0 := by
    rw [List.count_replicate]
    by_cases h : q = p
    · subst q
      simp
    · have h' : q.val ≠ p.val := fun e => h (Subtype.ext e)
      simp [h, h']
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  change (∑ q : P.primes, List.count p.val (List.replicate (P.dimension q) q.val)) = _
  simp_rw [he]
  simp

private theorem scalarLabels_mem {P : PrimeSpace} (hp : ∀ p, P.dimension p ≠ 0) (p : Nat) :
    p ∈ scalarLabels P ↔ p ∈ P.primes := by
  rw [scalarLabels_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨q, _, hm⟩
    rw [List.mem_replicate] at hm
    simp [hm.2, q.property]
  · intro hm
    exact ⟨⟨p, hm⟩, by simp, List.mem_replicate.mpr ⟨hp _, rfl⟩⟩

private theorem scalarLabels_injective_of_positive {P Q : PrimeSpace}
    (hp : ∀ p, P.dimension p ≠ 0) (hq : ∀ p, Q.dimension p ≠ 0)
    (h : scalarLabels P = scalarLabels Q) : P = Q := by
  have hs : P.primes = Q.primes := by
    ext p
    rw [← scalarLabels_mem hp, ← scalarLabels_mem hq, h]
  cases P with
  | mk pp hp' dp =>
    cases Q with
    | mk qp hq' dq =>
      change pp = qp at hs
      subst qp
      congr 1
      funext p
      have hd := scalarLabels_count ⟨pp, hp', dp⟩ p
      rw [h, scalarLabels_count ⟨pp, hq', dq⟩ p] at hd
      exact hd.symm

theorem boundedLocalLabels_injective {m k : Nat} :
    Function.Injective (fun P : BoundedLocalSpace m k => scalarLabels P.val) := by
  intro P Q h
  exact Subtype.ext (scalarLabels_injective_of_positive P.property.2.2 Q.property.2.2 h)

/-- A fixed finite lookup keyed by the selected scalar labels in their sorted order. -/
noncomputable def findLocalSpace (m k : Nat) (labels : List Nat) :
    Option (BoundedLocalSpace m k) :=
  letI : Fintype (BoundedLocalSpace m k) := Fintype.ofFinite _
  (Finset.univ : Finset (BoundedLocalSpace m k)).toList.find? fun P =>
    scalarLabels P.val == labels

theorem findLocalSpace_exact {m k : Nat} {labels : List Nat} {P : BoundedLocalSpace m k} :
    findLocalSpace m k labels = some P ↔ scalarLabels P.val = labels := by
  classical
  let : Fintype (BoundedLocalSpace m k) := Fintype.ofFinite _
  let ps := (Finset.univ : Finset (BoundedLocalSpace m k)).toList
  let test := fun Q : BoundedLocalSpace m k => scalarLabels Q.val == labels
  change ps.find? test = some P ↔ _
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := test) h)
  · intro h
    have hs : (ps.find? test).isSome :=
      List.find?_isSome.mpr ⟨P, by simp [ps], by simp [test, h]⟩
    obtain ⟨Q, he⟩ := Option.isSome_iff_exists.mp hs
    have hq : scalarLabels Q.val = labels := beq_iff_eq.mp (List.find?_some (p := test) he)
    rw [boundedLocalLabels_injective (hq.trans h.symm)] at he
    exact he

/-- Relabel a bounded local point by omitting empty blocks. -/
def localPointEquiv {m k : Nat} {P : PrimeSpace} (ha : validArity P m)
    (hs : Fintype.card P.Coordinate ≤ k) : P.Point ≃ (indexLocalSpace ha hs).val.Point :=
  restrictPointEquiv P (positiveBlock P) (positiveBlock_covers P)

theorem encodeVector_localPointEquiv {m k : Nat} {P : PrimeSpace} (ha : validArity P m)
    (hs : Fintype.card P.Coordinate ≤ k) (x : P.Point) :
    encodeVector (localPointEquiv ha hs x) = encodeVector x :=
  encodeVector_restrictPoint P (positiveBlock P) (positiveBlock_covers P) x

end LocalTableDictionary

namespace LocalTableDictionary

/-- The constant data stored for a local equation in the finite control. -/
inductive LocalEquationCode
  | constant (contradiction : Bool)
  | linear (prime rhs : Nat) (coefficients : List Nat)
  deriving DecidableEq

def LocalEquationCode.word : LocalEquationCode → Word
  | .constant b => [false, b]
  | .linear prime rhs cs => true :: (unary prime ++ unary rhs ++ cs.flatMap unary)

def LocalEquationCode.ofEquation {P : PrimeSpace} : Equation P → LocalEquationCode
  | .identity => .constant false
  | .contradiction => .constant true
  | .linear p f _ rhs =>
    .linear p.val rhs.val ((List.finRange (P.dimension p)).map (fun i => (f (Pi.single i 1)).val))

@[simp] theorem LocalEquationCode.word_ofEquation {P : PrimeSpace} (e : Equation P) :
    (LocalEquationCode.ofEquation e).word = encodeEquation e := by
  cases e <;> simp [LocalEquationCode.ofEquation, LocalEquationCode.word, encodeEquation,
    List.flatMap_map]

theorem LocalEquationCode.word_injective : Function.Injective LocalEquationCode.word := by
  intro a b h
  cases a <;> cases b
  · simpa [word] using h
  · simp [word] at h
  · simp [word] at h
  · rename_i p r cs q t ds
    have h' : p :: r :: cs = q :: t :: ds := by
      apply encodedScalars_injective
      simpa only [word, List.cons.injEq, true_and, List.flatMap_cons, List.append_assoc] using h
    obtain ⟨rfl, hr⟩ := List.cons.inj h'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hr
    rfl

/-- The equation list associated to a presence mask on a fixed local shape. -/
def localCodes {P : PrimeSpace} (present : Finset P.Point) : List LocalEquationCode :=
  (finiteRowEquations present).map LocalEquationCode.ofEquation

@[simp] theorem localCodes_words {P : PrimeSpace} (present : Finset P.Point) :
    (localCodes present).map LocalEquationCode.word =
      (finiteRowEquations present).map encodeEquation := by
  simp [localCodes, List.map_map, Function.comp_def]

theorem localCodes_indexLocalSpace {m k : Nat} {P : PrimeSpace} (ha : validArity P m)
    (hs : Fintype.card P.Coordinate ≤ k) (rows : Finset P.Point) :
    localCodes (rows.map (localPointEquiv ha hs).toEmbedding) = localCodes rows := by
  apply List.map_injective_iff.mpr LocalEquationCode.word_injective
  rw [localCodes_words, localCodes_words]
  exact (encodeFiniteRowEquations_restrict P _ (positiveBlock_covers P) rows).symm

/-- For a matching prime, use one local coefficient at every marked
coordinate and emit zero at every unmarked coordinate. -/
def expandCoefficients : Word → List Nat → Option (List Nat)
  | [], [] => some []
  | [], _ :: _ => none
  | false :: bits, cs => (expandCoefficients bits cs).map (0 :: ·)
  | true :: _, [] => none
  | true :: bits, c :: cs => (expandCoefficients bits cs).map (c :: ·)

private theorem zeroFill_expandCoefficients (bits : Word) (cs : List Nat) :
    zeroFill bits (cs.flatMap unary) = (expandCoefficients bits cs).map (List.flatMap unary) := by
  induction bits generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => cases c <;> rfl
  | cons bit bits ih =>
    cases bit with
    | false =>
      simp [zeroFill, expandCoefficients, ih, List.flatMap_cons, Option.map_map, Function.comp_def]
    | true =>
      cases cs with
      | nil => rfl
      | cons c cs =>
        have hr : readUnary (unary c ++ cs.flatMap unary) = some (c, cs.flatMap unary) :=
          readUnary_exact.mpr rfl
        simp [zeroFill, expandCoefficients, ih, List.flatMap_cons, hr, Option.bind_map,
          Function.comp_def]
        cases expandCoefficients bits cs <;> rfl

/-- Expand a precomputed equation descriptor without inspecting any row. -/
def LocalEquationCode.extend (mask : Nat → Word) : LocalEquationCode → Option Word
  | .constant b => some [false, b]
  | .linear prime rhs cs =>
    (expandCoefficients (mask prime) cs).map fun ds =>
      true :: (unary prime ++ unary rhs ++ ds.flatMap unary)

theorem LocalEquationCode.extend_word (mask : Nat → Word) (code : LocalEquationCode) :
    code.extend mask = extendEncodedEquation mask code.word := by
  cases code with
  | constant b => cases b <;> rfl
  | linear prime rhs cs =>
    have hp : readUnary (unary prime ++ unary rhs ++ cs.flatMap unary) =
        some (prime, unary rhs ++ cs.flatMap unary) :=
      readUnary_exact.mpr (List.append_assoc ..)
    have hr : readUnary (unary rhs ++ cs.flatMap unary) = some (rhs, cs.flatMap unary) :=
      readUnary_exact.mpr rfl
    simp only [extend, word, extendEncodedEquation, hp, hr, bind, Option.bind_some,
      zeroFill_expandCoefficients]
    cases expandCoefficients (mask prime) cs <;> rfl

theorem LocalEquationCode.extend_correct {P : PrimeSpace} (s : Finset P.Coordinate)
    (e : Equation (projectionSpace P s)) :
    (LocalEquationCode.ofEquation e).extend (blockBits (scalarLabels P) (encodeSelected P s)) =
      some (encodeEquation (extendEquation s e)) := by
  rw [LocalEquationCode.extend_word, LocalEquationCode.word_ofEquation]
  exact extendEncodedEquation_correct s _ (blockBits_encodeSelected s) e

end LocalTableDictionary

namespace LocalTableDictionary

theorem scalarLabels_length (P : PrimeSpace) :
    (scalarLabels P).length = Fintype.card P.Coordinate := by
  simp only [scalarLabels, List.length_map, coordinateCount]

theorem selectedLabels_length {P : PrimeSpace} (s : Finset P.Coordinate) :
    (selectedLabels (scalarLabels P) (encodeSelected P s)).length = s.card := by
  rw [selectedLabels_encodeSelected, scalarLabels_length, selectedCoordinateCount]

theorem encodeSelected_length {P : PrimeSpace} (s : Finset P.Coordinate) :
    (encodeSelected P s).length = (scalarLabels P).length := by
  simp [encodeSelected, scalarLabels]

/-- Every complete selection mask picks a set of the ambient coordinates. -/
theorem exists_selection_of_length (P : PrimeSpace) (bs : Word)
    (h : bs.length = (scalarLabels P).length) : ∃ s, encodeSelected P s = bs := by
  classical
  let cs := MembershipQuerySpec.coordinates P
  have hlen : cs.length = bs.length := by simpa [cs, scalarLabels] using h.symm
  let pos : Fin cs.length ≃ P.Coordinate :=
    Equiv.ofBijective cs.get ⟨List.nodup_iff_injective_get.mp (coordinates_nodup P),
      List.get_surjective_iff.mpr (coordinates_complete P)⟩
  let s := (Finset.univ : Finset P.Coordinate).filter fun c =>
    bs.get (Fin.cast hlen (pos.symm c)) = true
  refine ⟨s, ?_⟩
  apply List.ext_get
  · simpa [encodeSelected, cs] using hlen
  · intro n hmask hbs
    have hi : n < cs.length := by simpa [encodeSelected, cs] using hmask
    have he : pos.symm (cs.get ⟨n, hi⟩) = ⟨n, hi⟩ := pos.symm_apply_apply _
    simp only [encodeSelected, List.get_eq_getElem, List.getElem_map]
    change decide (cs.get ⟨n, hi⟩ ∈ s) = bs[n]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true, he]
    rfl

/-- Convert one original scope to the canonical active shape and ambient bit mask.
The local rows are transported by dropping exactly the zero-dimensional blocks. -/
noncomputable def scopedRowsActive {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) :
    Σ L : BoundedLocalSpace m k, Word × List L.val.Point :=
  let ha := (selectLinear ⟨P, hP⟩ T.selected).validArity
  let hb := (selectedCoordinateCount T.selected).trans_le hT
  ⟨indexLocalSpace ha hb, encodeSelected P T.selected, T.rows.map (localPointEquiv ha hb)⟩

theorem scopedRowsActive_labels {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) :
    scalarLabels (scopedRowsActive hP T hT).1.val =
      selectedLabels (scalarLabels P) (scopedRowsActive hP T hT).2.1 := by
  dsimp only [scopedRowsActive]
  rw [indexLocalSpace_labels, selectedLabels_encodeSelected]

theorem scopedRowsActive_rowCodes {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) :
    (scopedRowsActive hP T hT).2.2.map encodeVector = T.rows.map encodeVector := by
  simp [scopedRowsActive, List.map_map, Function.comp_def, encodeVector_localPointEquiv]

/-- A successful numerical scope record with the correct selection length and
local shape represents a typed scope with bounded width, including nullary rows. -/
theorem exists_scopedRowsActive {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (r : Σ L : BoundedLocalSpace m k, Word × List L.val.Point)
    (hlen : r.2.1.length = (scalarLabels P).length)
    (hlabels : scalarLabels r.1.val = selectedLabels (scalarLabels P) r.2.1) :
    ∃ (T : ScopeRows P) (hT : T.selected.card ≤ k), scopedRowsActive hP T hT = r := by
  obtain ⟨L, bs, rows⟩ := r
  obtain ⟨s, rfl⟩ := exists_selection_of_length P bs hlen
  change scalarLabels L.val = selectedLabels (scalarLabels P) (encodeSelected P s) at hlabels
  let ha := (selectLinear ⟨P, hP⟩ s).validArity
  have hb : Fintype.card (projectionSpace P s).Coordinate ≤ k := by
    have h := L.property.2.1
    rw [← scalarLabels_length, hlabels, selectedLabels_encodeSelected, scalarLabels_length] at h
    exact h
  have hL : L = indexLocalSpace ha hb := by
    apply boundedLocalLabels_injective
    change scalarLabels L.val = scalarLabels (indexLocalSpace ha hb).val
    rw [hlabels, selectedLabels_encodeSelected, indexLocalSpace_labels]
  subst L
  let E := localPointEquiv ha hb
  have hT : s.card ≤ k := (selectedCoordinateCount s).ge.trans hb
  refine ⟨⟨s, rows.map E.symm⟩, hT, ?_⟩
  change (⟨indexLocalSpace ha hb, encodeSelected P s, (rows.map E.symm).map E⟩ :
    Σ L : BoundedLocalSpace m k, Word × List L.val.Point) =
      ⟨indexLocalSpace ha hb, encodeSelected P s, rows⟩
  simp [List.map_map, Function.comp_def]

end LocalTableDictionary

namespace LocalTableDictionary

theorem scalarLabels_ne_zero (P : PrimeSpace) (p : Nat) (hp : p ∈ scalarLabels P) : p ≠ 0 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  exact (P.isPrime c.1.val c.1.property).ne_zero

end LocalTableDictionary

namespace StackProgram

open LocalTableDictionary

private theorem selectedCells_eq_selectedLabels (ps : List Nat) (bs : Word) :
    selectedCells (bs.zip ps) = (selectedLabels ps bs).flatMap unary := by
  induction ps generalizing bs with
  | nil => simp [selectedCells, selectedLabels]
  | cons p ps ih =>
    cases bs with
    | nil => simp [selectedCells, selectedLabels]
    | cons b bs =>
      simp only [selectedCells, selectedLabels] at ih ⊢
      cases b <;> simp [List.flatMap_cons, ih bs]

end StackProgram

namespace StackProgram

private noncomputable def pointEntries (P : PrimeSpace) : List (Word × P.Point) :=
  (Finset.univ : Finset P.Point).toList.map fun x => (encodeVector x, x)

private theorem pointEntries_exact {P : PrimeSpace} {key : Word} {x : P.Point} :
    (key, x) ∈ pointEntries P ↔ key = encodeVector x := by
  simp [pointEntries, eq_comm]

private theorem unaryScalars_compatible (xs ys : List Nat) (rest tail : Word)
    (len : xs.length = ys.length) (eq : xs.flatMap unary ++ rest = ys.flatMap unary ++ tail) :
    xs = ys ∧ rest = tail := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    subst ys
    exact ⟨rfl, eq⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [List.flatMap_cons, List.append_assoc] at eq
      have hx : readUnary (unary x ++ (xs.flatMap unary ++ rest)) =
          some (x, xs.flatMap unary ++ rest) := readUnary_exact.mpr rfl
      have hy : readUnary (unary x ++ (xs.flatMap unary ++ rest)) =
          some (y, ys.flatMap unary ++ tail) := readUnary_exact.mpr eq
      have he := Prod.mk.inj (Option.some.inj (hx.symm.trans hy))
      obtain ⟨rfl, ht⟩ := ih ys len he.2
      exact ⟨congrArg (· :: xs) he.1, ht⟩

private theorem pointEntries_compatible (P : PrimeSpace) :
    CompatibleKeys (pointEntries P) := by
  intro key other x y rest tail hx hy eq
  have he (z : P.Point) : encodeVector z =
      ((MembershipQuerySpec.coordinates P).map fun c => (z c.1 c.2).val).flatMap unary := by
    rw [encodeVector_flat, List.flatMap_map]
  rw [pointEntries_exact.mp hx, pointEntries_exact.mp hy, he, he] at eq
  obtain ⟨hs, ht⟩ := unaryScalars_compatible _ _ _ _ (by simp) eq
  exact ⟨LocalTableDictionary.encodeVector_injective P (by rw [he, he, hs]), ht⟩

private theorem rowScalarWordLength {P : PrimeSpace} {m : Nat} (valid : validArity P m)
    (x : P.Point) (c : P.Coordinate) : (unary (x c.1 c.2).val).length ≤ m := by
  have hd : P.dimension c.1 ≠ 0 := by have := c.2.isLt; omega
  have hm := valid.1
  have hp := Nat.le_of_dvd (show 0 < m - 1 by omega) (valid.2 c.1 hd)
  have hv := ZMod.val_lt (x c.1 c.2)
  simp only [unaryLength]
  omega

private theorem sum_le_length_mul (xs : List Nat) (B : Nat) (h : ∀ n ∈ xs, n ≤ B) :
    xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have h₁ := h n List.mem_cons_self
    have h₂ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

private theorem rowWordLength {P : PrimeSpace} {m : Nat} (valid : validArity P m)
    (x : P.Point) : (encodeVector x).length ≤ Fintype.card P.Coordinate * m := by
  rw [encodeVector_flat, List.length_flatMap, ← coordinateCount, ← List.length_map]
  apply (sum_le_length_mul _ m ?_).trans_eq (by rw [List.length_map])
  intro n hn
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn
  exact rowScalarWordLength valid x c

/-- The local row reader is a precomputed trie of bounded depth, including
the empty key when the local shape is nullary. -/
private noncomputable def pointTrie (m k : Nat) (P : PrimeSpace) : PrefixTrie P.Point :=
  PrefixTrie.build (k * m) (pointEntries P)

private theorem pointTrie_exact {m k : Nat} {P : PrimeSpace}
    (valid : validArity P m) (bound : Fintype.card P.Coordinate ≤ k)
    {w rest : Word} {x : P.Point} :
    (pointTrie m k P).scan w = (some x, rest) ↔ w = encodeVector x ++ rest := by
  constructor
  · intro h
    obtain ⟨key, hk, rfl⟩ := PrefixTrie.build_sound _ h
    rw [pointEntries_exact.mp hk]
  · rintro rfl
    apply PrefixTrie.build_complete _ (pointEntries_compatible P) (pointEntries_exact.mpr rfl)
    exact (rowWordLength valid x).trans (Nat.mul_le_mul_right m bound)

end StackProgram

namespace StackProgram

section CountedItems

variable {K : Type} [DecidableEq K]

/-- A damaged item leaves an error flag. The remaining count is consumed
without attempting to parse any more items. -/
private def guardedItem (error : K) (item : Code K) : Code K :=
  .test error Option.isSome (.action .skip) item

private def readCountedCode (input count error : K) (item : Code K) : Code K :=
  .seq (readUnaryInto input count error)
    (.test error Option.isSome (clearStack count)
      (repeatOnes count (guardedItem error item)))

private theorem readCountedCode_some (input count error : K) (item : Code K)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (s : Store K) (n : Nat) (tail : Word) (hc : s count = []) (he : s error = [])
    (stepsBound : Nat) (trace : Nat → Store K)
    (hstart : trace n = Function.update s input tail)
    (hstep : ∀ j < n, ∃ cost ≤ stepsBound,
      (guardedItem error item).Runs
        (Function.update (trace (j + 1)) count (List.replicate j true))
        (Function.update (trace j) count (List.replicate j true)) cost) :
    ∃ cost ≤ 2 * n + 4 + ((stepsBound + 2) * n + 1),
      (readCountedCode input count error item).Runs
        (Function.update s input (unary n ++ tail))
        (Function.update (trace 0) count []) cost := by
  have hr := readUnaryInto_some input count error hic s n tail
  simp only [hc, List.append_nil] at hr
  obtain ⟨c, hcb, hcr⟩ := repeatOnes_run count (guardedItem error item) n stepsBound []
    (by simp) trace (by simpa using hstep)
  simp only [List.append_nil] at hcr
  rw [hstart] at hcr
  have hn :
      ((Function.update (Function.update s input tail) count
        (List.replicate n true)) error).head?.isSome = false := by
    simp [Function.update_of_ne hce.symm, Function.update_of_ne hie.symm, he]
  have hw := Code.Runs.seq hr (Code.Runs.no (a := clearStack count) hn hcr)
  refine ⟨2 * n + 3 + (1 + c), by omega, ?_⟩
  exact hw

private theorem readCountedCode_none (input count error : K) (item : Code K)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (s : Store K) (hc : s count = []) (he : s error = [])
    (hbad : readUnary (s input) = none) :
    (readCountedCode input count error item).Runs s
      (Function.update (Function.update s input []) error [true])
      (4 * (s input).length + 5) := by
  let n := (s input).length
  let u := Function.update (Function.update (Function.update s input []) count
    (List.replicate n true)) error [true]
  have hword : s input = List.replicate n true := (readUnary_none_iff _).mp hbad
  have hu : Function.update s input (List.replicate n true) = s := by
    rw [← hword, Function.update_eq_self]
  have hr := readUnaryInto_none input count error hic hie hce s n
  rw [hu, hc, List.append_nil, he] at hr
  change (readUnaryInto input count error).Runs s u (2 * n + 3) at hr
  have ht : (u error).head?.isSome = true := by simp [u]
  have hclear := clearStack_run count u
  have huc : u count = List.replicate n true := by simp [u, Function.update_of_ne hce]
  have hstate : Function.update u count [] =
      Function.update (Function.update s input []) error [true] := by
    dsimp [u]
    rw [Function.update_comm hce.symm, Function.update_idem]
    have hnil : (Function.update s input []) count = [] := by
      simp [Function.update_of_ne hic.symm, hc]
    rw [show Function.update (Function.update s input []) count [] =
      Function.update s input [] from Function.update_eq_self_iff.mpr hnil.symm]
  rw [hstate, huc, List.length_replicate] at hclear
  have hw := Code.Runs.seq hr
    (Code.Runs.yes (b := repeatOnes count (guardedItem error item)) ht hclear)
  have hcost : 2 * n + 3 + (1 + (2 * n + 1)) = 4 * n + 5 := by omega
  rw [hcost] at hw
  exact hw

private theorem guardedItem_skip (error : K) (item : Code K) (s : Store K)
    (he : s error ≠ []) : (guardedItem error item).Runs s s 2 := by
  change (Code.test error Option.isSome (.action .skip) item).Runs s s (1 + 1)
  apply Code.Runs.yes
  · cases h : s error with
    | nil => exact (he h).elim
    | cons b w => simp
  · exact Code.Runs.action .skip s

private theorem guardedItem_run {error : K} {item : Code K} {s t : Store K} {cost : Nat}
    (he : s error = []) (hr : item.Runs s t cost) :
    (guardedItem error item).Runs s t (1 + cost) :=
  Code.Runs.no (by simp [he]) hr

end CountedItems

section CountedRows

variable {K α : Type} [DecidableEq K]

/-- Presence cells are idempotent. In particular, duplicate rows still use
their count token while leaving the row set unchanged. -/
private def markRow (slot : K) : Code K :=
  .test slot Option.isSome (.action .skip) (.action (.push slot true))

private def markRowState (slot : K) (s : Store K) : Store K :=
  if s slot = [] then Function.update s slot [true] else s

private theorem markRow_run (slot : K) (s : Store K) :
    (markRow slot).Runs s (markRowState slot s) 2 := by
  change (Code.test slot Option.isSome (.action .skip) (.action (.push slot true))).Runs
    s (markRowState slot s) (1 + 1)
  cases h : s slot with
  | nil =>
    apply Code.Runs.no (by simp [h])
    simpa [markRowState, Action.perform, h] using Code.Runs.action (.push slot true) s
  | cons b w =>
    apply Code.Runs.yes (by simp [h])
    simpa [markRowState, Action.perform, h] using Code.Runs.action (.skip : Action K) s

private def readRowCode (input error : K) (slot : α → K) (trie : PrefixTrie α) : Code K :=
  trie.code input (markRow ∘ slot) (.action (.push error true))

private def readRowState (input error : K) (slot : α → K) (trie : PrefixTrie α)
    (s : Store K) : Store K :=
  let (value, tail) := trie.scan (s input)
  let t := Function.update s input tail
  match value with
  | none => Function.update t error (true :: t error)
  | some a => markRowState (slot a) t

private theorem readRowCode_run (input error : K) (slot : α → K) (trie : PrefixTrie α)
    (s : Store K) : ∃ cost ≤ 3 * trie.height + 2,
    (readRowCode input error slot trie).Runs s (readRowState input error slot trie s) cost := by
  let out := fun (o : Option α) (t : Store K) =>
    match o with
    | none => Function.update t error (true :: t error)
    | some a => markRowState (slot a) t
  have h : ∀ (o : Option α) (t : Store K), ∃ cost ≤ 2,
      ((o.map (markRow ∘ slot)).getD (.action (.push error true))).Runs t (out o t) cost := by
    intro o t
    cases o with
    | none => exact ⟨1, by decide, Code.Runs.action (.push error true) t⟩
    | some a => exact ⟨2, le_rfl, markRow_run (slot a) t⟩
  have hr := trie.code_runs s input (markRow ∘ slot) (.action (.push error true)) out 2 h
  cases hscan : trie.scan (s input) with
  | mk v tail =>
    cases v <;> simpa [readRowCode, readRowState, out, hscan] using hr

private def rowStep (input error : K) (slot : α → K) (trie : PrefixTrie α)
    (s : Store K) : Store K :=
  if s error = [] then readRowState input error slot trie s else s

private def readRowsCode (input count error : K) (slot : α → K) (trie : PrefixTrie α) :
    Code K :=
  readCountedCode input count error (readRowCode input error slot trie)

private theorem rowStep_update_count (input count error : K) (slot : α → K)
    (trie : PrefixTrie α) (hic : input ≠ count) (hce : count ≠ error)
    (hslots : ∀ a, slot a ≠ count) (s : Store K) (tally : Word) :
    rowStep input error slot trie (Function.update s count tally) =
      Function.update (rowStep input error slot trie s) count tally := by
  simp only [rowStep, Function.update_of_ne hce.symm]
  split
  · simp only [readRowState, Function.update_of_ne hic]
    cases h : trie.scan (s input) with
    | mk v tail =>
      cases v with
      | none =>
        simp only [Prod.fst, Prod.snd]
        rw [Function.update_comm hic.symm]
        simp only [Function.update_of_ne hce.symm]
        rw [Function.update_comm hce]
      | some a =>
        simp only [Prod.fst, Prod.snd]
        rw [Function.update_comm hic.symm]
        simp only [markRowState, Function.update_of_ne (hslots a)]
        split
        · rw [Function.update_comm (hslots a).symm]
        · rfl
  · rfl

private theorem readRowsCode_some (input count error : K) (slot : α → K) (trie : PrefixTrie α)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (hslots : ∀ a, slot a ≠ count) (s : Store K) (n : Nat) (tail : Word)
    (hc : s count = []) (he : s error = []) :
    ∃ cost ≤ 2 * n + 4 + ((3 * trie.height + 5) * n + 1),
      (readRowsCode input count error slot trie).Runs
        (Function.update s input (unary n ++ tail))
        (Function.update ((rowStep input error slot trie)^[n] (Function.update s input tail))
          count []) cost := by
  let st := Function.update s input tail
  let next := rowStep input error slot trie
  let trace := fun j => next^[n - j] st
  have hstart : trace n = st := by simp [trace]
  have hzero : trace 0 = next^[n] st := by simp [trace]
  have htrace (j : Nat) (hj : j < n) : next (trace (j + 1)) = trace j := by
    have hn : n - j = n - (j + 1) + 1 := by omega
    change next (next^[n - (j + 1)] st) = next^[n - j] st
    rw [hn, Function.iterate_succ_apply']
  have hiter : ∀ j < n, ∃ cost ≤ 3 * trie.height + 3,
      (guardedItem error (readRowCode input error slot trie)).Runs
        (Function.update (trace (j + 1)) count (List.replicate j true))
        (Function.update (trace j) count (List.replicate j true)) cost := by
    intro j hj
    let v := Function.update (trace (j + 1)) count (List.replicate j true)
    have hv : next v = Function.update (trace j) count (List.replicate j true) := by
      dsimp only [v, next]
      rw [rowStep_update_count input count error slot trie hic hce hslots]
      rw [show rowStep input error slot trie (trace (j + 1)) = trace j from htrace j hj]
    by_cases hv' : v error = []
    · obtain ⟨cost, hcost, hrun⟩ := readRowCode_run input error slot trie v
      refine ⟨1 + cost, by omega, ?_⟩
      have hn : next v = readRowState input error slot trie v := by simp [next, rowStep, hv']
      rw [← hv, hn]
      exact guardedItem_run hv' hrun
    · refine ⟨2, by omega, ?_⟩
      have hn : next v = v := by simp [next, rowStep, hv']
      rw [← hv, hn]
      exact guardedItem_skip error (readRowCode input error slot trie) v hv'
  obtain ⟨cost, hcst, hr⟩ := readCountedCode_some input count error
    (readRowCode input error slot trie) hic hie hce s n tail hc he (3 * trie.height + 3)
    trace hstart hiter
  rw [hzero] at hr
  exact ⟨cost, by omega, hr⟩

private theorem readRowsCode_none (input count error : K) (slot : α → K) (trie : PrefixTrie α)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (s : Store K) (hc : s count = []) (he : s error = []) (hbad : readUnary (s input) = none) :
    (readRowsCode input count error slot trie).Runs s
      (Function.update (Function.update s input []) error [true])
      (4 * (s input).length + 5) :=
  readCountedCode_none input count error (readRowCode input error slot trie) hic hie hce s hc he hbad

end CountedRows

section RowSemantics

variable {K α : Type} [DecidableEq K] [DecidableEq α]

/-- Pure counted scan of trie keys. The count advances on every successful
scan, including an empty key. -/
private def scanRows (trie : PrefixTrie α) : Nat → Word → Option (List α × Word)
  | 0, w => some ([], w)
  | n + 1, w => do
    let (a, tail) := trie.scan w
    let a ← a
    let (as, rest) ← scanRows trie n tail
    pure (a :: as, rest)

private theorem scanRows_encode {encode : α → Word} (trie : PrefixTrie α)
    (hkeys : ∀ a tail, trie.scan (encode a ++ tail) = (some a, tail))
    (rows : List α) (tail : Word) :
    scanRows trie rows.length (rows.flatMap encode ++ tail) = some (rows, tail) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp [scanRows, List.append_assoc, hkeys, ih]

private theorem scanRows_decode {encode : α → Word} (trie : PrefixTrie α)
    (hkeys : ∀ {w a tail}, trie.scan w = (some a, tail) → w = encode a ++ tail)
    {n : Nat} {w rest : Word} {rows : List α}
    (hscan : scanRows trie n w = some (rows, rest)) :
    rows.length = n ∧ w = rows.flatMap encode ++ rest := by
  induction n generalizing w rows rest with
  | zero =>
    simp only [scanRows, Option.some.injEq, Prod.mk.injEq] at hscan
    obtain ⟨rfl, rfl⟩ := hscan
    simp
  | succ n ih =>
    cases h : trie.scan w with
    | mk value tail =>
      cases value with
      | none => simp [scanRows, h] at hscan
      | some a =>
        cases htail : scanRows trie n tail with
        | none => simp [scanRows, h, htail] at hscan
        | some result =>
          obtain ⟨as, suffix⟩ := result
          simp only [scanRows, h, Option.bind_some, htail, pure, Option.some.injEq,
            Prod.mk.injEq] at hscan
          obtain ⟨rfl, rfl⟩ := hscan
          obtain ⟨hl, hw⟩ := ih htail
          simpa only [List.length_cons, hl, true_and, List.flatMap_cons, List.append_assoc]
            using hkeys h ▸ congrArg (fun t => encode a ++ t) hw

private def rowMarkers (slot : α → K) (s : Store K) (seen : Finset α) : Prop :=
  ∀ a, s (slot a) = if a ∈ seen then [true] else []

private theorem rowStep_stop {input error : K} {slot : α → K} {trie : PrefixTrie α}
    {s : Store K} (h : s error ≠ []) (n : Nat) :
    (rowStep input error slot trie)^[n] s = s :=
  Function.iterate_fixed (by simp [rowStep, h]) n

private theorem rowStep_success (input error : K) (slot : α ↪ K) (trie : PrefixTrie α)
    (hie : input ≠ error) (hsi : ∀ a, slot a ≠ input) (hse : ∀ a, slot a ≠ error)
    (s : Store K) (seen : Finset α) (hs : rowMarkers slot s seen) (he : s error = [])
    {a : α} {tail : Word} (hscan : trie.scan (s input) = (some a, tail)) :
    let t := rowStep input error slot trie s
    t input = tail ∧ t error = [] ∧ rowMarkers slot t (insert a seen) := by
  have horig : (Function.update s input tail) (slot a) = s (slot a) :=
    Function.update_of_ne (hsi a) _ _
  simp only [rowStep, he, if_true, readRowState, hscan, markRowState, horig]
  by_cases hm : a ∈ seen
  · simp only [hs a, hm, if_true, List.cons_ne_nil, if_false, Function.update_self,
      Function.update_of_ne hie.symm, he, true_and]
    intro b
    rw [Function.update_of_ne (hsi b), hs b]
    simp [Finset.insert_eq_of_mem hm]
  · simp only [hs a, hm, if_false, if_true, Function.update_of_ne (hsi a).symm,
      Function.update_self, Function.update_of_ne (hse a).symm,
      Function.update_of_ne hie.symm, he, true_and]
    intro b
    by_cases hb : b = a
    · subst b
      simp
    · rw [Function.update_of_ne (slot.injective.ne hb), Function.update_of_ne (hsi b), hs b]
      simp [Finset.mem_insert, hb]

private theorem rowStep_failure (input error : K) (slot : α → K) (trie : PrefixTrie α)
    (s : Store K) (he : s error = []) {tail : Word}
    (hscan : trie.scan (s input) = (none, tail)) :
    rowStep input error slot trie s error ≠ [] := by
  simp [rowStep, he, readRowState, hscan]

private theorem rowStep_preserves (input error j : K) (slot : α → K) (trie : PrefixTrie α)
    (hji : j ≠ input) (hje : j ≠ error) (hjs : ∀ a, j ≠ slot a) (s : Store K) :
    rowStep input error slot trie s j = s j := by
  by_cases h : s error = []
  · simp only [rowStep, h, if_true, readRowState]
    obtain ⟨o, tail⟩ := trie.scan (s input)
    cases o with
    | none => simp [Function.update_of_ne hje, Function.update_of_ne hji]
    | some a =>
      simp only [Prod.fst, Prod.snd, markRowState]
      split <;> simp [Function.update_of_ne (hjs a), Function.update_of_ne hji]
  · simp [rowStep, h]

private theorem rowStep_iterate_preserves (input error j : K) (slot : α → K) (trie : PrefixTrie α)
    (hji : j ≠ input) (hje : j ≠ error) (hjs : ∀ a, j ≠ slot a) (s : Store K) (n : Nat) :
    (rowStep input error slot trie)^[n] s j = s j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', rowStep_preserves input error j slot trie hji hje hjs, ih]

private theorem scanRows_iterate (input error : K) (slot : α ↪ K) (trie : PrefixTrie α)
    (hie : input ≠ error) (hsi : ∀ a, slot a ≠ input) (hse : ∀ a, slot a ≠ error)
    (s : Store K) (seen : Finset α) (hs : rowMarkers slot s seen) (he : s error = []) (n : Nat) :
    let t := (rowStep input error slot trie)^[n] s
    match scanRows trie n (s input) with
    | none => t error ≠ []
    | some (rows, tail) => t input = tail ∧ t error = [] ∧
        rowMarkers slot t (seen ∪ rows.toFinset) := by
  induction n generalizing s seen with
  | zero => simpa [scanRows] using ⟨he, hs⟩
  | succ n ih =>
    let step := rowStep input error slot trie
    dsimp only
    change (match scanRows trie (n + 1) (s input) with
      | none => (step^[n + 1] s) error ≠ []
      | some (rows, tail) => (step^[n + 1] s) input = tail ∧ (step^[n + 1] s) error = [] ∧
          rowMarkers slot (step^[n + 1] s) (seen ∪ rows.toFinset))
    rw [Function.iterate_succ_apply]
    cases hscan : trie.scan (s input) with
    | mk o tail =>
      cases o with
      | none =>
        have hd := rowStep_failure input error slot trie s he hscan
        simpa [scanRows, hscan, step, rowStep_stop hd n] using hd
      | some a =>
        obtain ⟨hi, he', hs'⟩ :=
          rowStep_success input error slot trie hie hsi hse s seen hs he hscan
        have hiter := ih (step s) (insert a seen) hs' he'
        change step s input = tail at hi
        rw [hi] at hiter
        cases ht : scanRows trie n tail with
        | none => simpa [scanRows, hscan, ht] using hiter
        | some result =>
          obtain ⟨rows, rest⟩ := result
          simp only [ht] at hiter
          simp only [scanRows, hscan, Option.bind_some, ht, pure]
          obtain ⟨hinput, herr, hmarkers⟩ := hiter
          have hfin : insert a seen ∪ rows.toFinset = seen ∪ (a :: rows).toFinset := by
            ext b
            simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
            tauto
          exact ⟨hinput, herr, hfin ▸ hmarkers⟩

end RowSemantics

section CountedRowsCorrect

variable {K α : Type} [DecidableEq K] [DecidableEq α]

private def scanCountedRows (trie : PrefixTrie α) (w : Word) :
    Option (List α × Word) := do
  let (count, tail) ← readUnary w
  scanRows trie count tail

private theorem scanCountedRows_exact {encode : α → Word} (trie : PrefixTrie α)
    (hkeys : ∀ {w a tail}, trie.scan w = (some a, tail) ↔ w = encode a ++ tail)
    {w tail : Word} {rows : List α} :
    scanCountedRows trie w = some (rows, tail) ↔
      w = unary rows.length ++ rows.flatMap encode ++ tail := by
  constructor
  · intro h
    cases hu : readUnary w with
    | none => simp [scanCountedRows, hu] at h
    | some p =>
      obtain ⟨n, rest⟩ := p
      simp only [scanCountedRows, hu, Option.bind_some] at h
      obtain ⟨hlen, hword⟩ := scanRows_decode trie (fun h' => hkeys.mp h') h
      change rows.length = n at hlen
      change rest = rows.flatMap encode ++ tail at hword
      rw [readUnary_exact.mp hu, hword, hlen, List.append_assoc]
  · rintro rfl
    simp only [scanCountedRows, List.append_assoc, readUnary_exact.mpr rfl, Option.bind_some]
    exact scanRows_encode trie (fun _ _ => hkeys.mpr rfl) rows tail

private theorem readRowsCode_correct (input count error : K) (slot : α ↪ K)
    (trie : PrefixTrie α) (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (hsi : ∀ a, slot a ≠ input) (hse : ∀ a, slot a ≠ error) (hsc : ∀ a, slot a ≠ count)
    (s : Store K) (hc : s count = []) (he : s error = []) (hs : rowMarkers slot s ∅) :
    ∃ t cost, cost ≤ (3 * trie.height + 7) * (s input).length + 5 ∧
      (readRowsCode input count error slot trie).Runs s t cost ∧
      (∀ j, j ≠ input → j ≠ error → (∀ a, j ≠ slot a) → t j = s j) ∧
      match scanCountedRows trie (s input) with
      | none => t error ≠ []
      | some (rows, rest) => t input = rest ∧ t error = [] ∧
          rowMarkers slot t rows.toFinset := by
  cases hu : readUnary (s input) with
  | none =>
    refine ⟨_, _, ?_, readRowsCode_none input count error slot trie hic hie hce s hc he hu, ?_, ?_⟩
    · have h := Nat.mul_le_mul_right (s input).length (show 4 ≤ 3 * trie.height + 7 by omega)
      omega
    · intro j hji hje _
      simp [Function.update_of_ne hji, Function.update_of_ne hje]
    · simp [scanCountedRows, hu]
  | some pair =>
    obtain ⟨countValue, tail⟩ := pair
    let v := Function.update s input tail
    let t := (rowStep input error slot trie)^[countValue] v
    have hcount : t count = s count := by
      rw [show t count = v count from rowStep_iterate_preserves input error count slot trie
        hic.symm hce (fun a => (hsc a).symm) v countValue]
      exact Function.update_of_ne hic.symm _ _
    obtain ⟨cost, hcost, hrun⟩ := readRowsCode_some input count error slot trie hic hie hce
      hsc s countValue tail hc he
    rw [← readUnary_exact.mp hu, Function.update_eq_self] at hrun
    change (readRowsCode input count error slot trie).Runs s (Function.update t count []) cost at hrun
    rw [show Function.update t count [] = t from Function.update_eq_self_iff.mpr ((hcount.trans hc).symm)] at hrun
    refine ⟨t, cost, ?_, hrun, ?_, ?_⟩
    · have hn : countValue ≤ (s input).length := by
        rw [readUnary_exact.mp hu, List.length_append, unaryLength]
        omega
      calc
        cost ≤ 2 * countValue + 4 + ((3 * trie.height + 5) * countValue + 1) := hcost
        _ = (3 * trie.height + 7) * countValue + 5 := by
          rw [show 3 * trie.height + 7 = 2 + (3 * trie.height + 5) by omega]
          simp only [Nat.add_mul]
          omega
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _
    · intro j hji hje hjs
      change ((rowStep input error slot trie)^[countValue] v) j = s j
      rw [rowStep_iterate_preserves input error j slot trie hji hje hjs]
      exact Function.update_of_ne hji _ _
    · have hv : v error = [] := by simp [v, Function.update_of_ne hie.symm, he]
      have hv' : rowMarkers slot v ∅ := by
        intro a
        rw [show v (slot a) = s (slot a) from Function.update_of_ne (hsi a) _ _]
        exact hs a
      have hs := scanRows_iterate input error slot trie hie hsi hse v ∅ hv' hv countValue
      have hvin : v input = tail := by simp [v]
      rw [hvin] at hs
      simpa [scanCountedRows, hu, t] using hs

end CountedRowsCorrect

end StackProgram

namespace StackProgram

section ScopeMask

variable {K : Type} [DecidableEq K]

private inductive ScopeRegister
  | input | labels | dimension | count | mask | reverseMask | maskCopy
  | labelCopy | key | reverseKey | buffer | error
  deriving DecidableEq

private def ScopeRegister.clean (r : ScopeRegister ↪ K) (s : Store K) : Prop :=
  ∀ j, j ≠ .input → j ≠ .labels → j ≠ .dimension → s (r j) = []

/-- Zero terminates the shape key. Actual coordinate labels are primes,
so it cannot be confused with a selected label. -/
private def selectedKey (bs : Word) (ps : List Nat) : Word :=
  selectedCells (bs.zip ps) ++ [false]

private def compileSelectedKey (r : ScopeRegister ↪ K) : Code K :=
  .seq (copyStack (r .mask) (r .maskCopy) (r .buffer))
    (.seq (copyStack (r .labels) (r .labelCopy) (r .buffer))
      (.seq (selectCells (r .labelCopy) (r .maskCopy) (r .reverseKey))
        (.seq (.action (.push (r .key) false))
          (moveStack (r .reverseKey) (r .key)))))

private def prepareScope (r : ScopeRegister ↪ K) : Code K :=
  .seq (copyStack (r .dimension) (r .count) (r .buffer))
    (.seq (copyMask (r .input) (r .count) (r .mask) (r .reverseMask) (r .error))
      (.test (r .error) Option.isSome (.action .skip) (compileSelectedKey r)))

private theorem zip_first (bs : Word) (ps : List Nat) (h : bs.length = ps.length) :
    (bs.zip ps).map Prod.fst = bs := by
  simpa using (List.unzip_zip_left (Nat.le_of_eq h))

private theorem zip_second (bs : Word) (ps : List Nat) (h : bs.length = ps.length) :
    (bs.zip ps).map Prod.snd = ps := by
  simpa using (List.unzip_zip_right (Nat.le_of_eq h.symm))

private theorem selectedCells_length_le (xs : List (Bool × Nat)) :
    (selectedCells xs).length ≤ (xs.flatMap (unary ∘ Prod.snd)).length := by
  induction xs with
  | nil => simp [selectedCells]
  | cons x xs ih =>
    cases x with
    | mk b n =>
      cases b <;> simp [selectedCells] at ih ⊢ <;> omega

private theorem compileSelectedKey_run (r : ScopeRegister ↪ K) (s : Store K)
    (bs : Word) (ps : List Nat) (h : bs.length = ps.length)
    (hm : s (r .mask) = bs) (hl : s (r .labels) = ps.flatMap unary)
    (hbuf : s (r .buffer) = []) (hmc : s (r .maskCopy) = [])
    (hlc : s (r .labelCopy) = []) (hrk : s (r .reverseKey) = []) (hkey : s (r .key) = []) :
    ∃ cost ≤ 12 * bs.length + 10 * (ps.flatMap unary).length + 10,
      (compileSelectedKey r).Runs s (Function.update s (r .key) (selectedKey bs ps)) cost := by
  have ne {a b : ScopeRegister} (h : a ≠ b) : r a ≠ r b := r.injective.ne h
  let s₁ := Function.update s (r .maskCopy) bs
  let s₂ := Function.update s₁ (r .labelCopy) (ps.flatMap unary)
  let xs := bs.zip ps
  have hxs₁ : xs.map Prod.fst = bs := zip_first bs ps h
  have hxs₂ : xs.flatMap (unary ∘ Prod.snd) = ps.flatMap unary := by
    rw [show xs.flatMap (unary ∘ Prod.snd) = (xs.map Prod.snd).flatMap unary by rw [List.flatMap_map]; rfl]
    rw [show xs.map Prod.snd = ps from zip_second bs ps h]
  have hm₁ := copyStack_run (r .mask) (r .maskCopy) (r .buffer)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) s hbuf
  rw [hm, hmc, List.append_nil] at hm₁
  change (copyStack (r .mask) (r .maskCopy) (r .buffer)).Runs s s₁ (6 * bs.length + 2) at hm₁
  have hb₁ : s₁ (r .buffer) = [] := by
    simp [s₁, hbuf, Function.update_of_ne (ne (by decide : .buffer ≠ .maskCopy))]
  have hl₁ : s₁ (r .labels) = ps.flatMap unary := by
    simp [s₁, hl, Function.update_of_ne (ne (by decide : .labels ≠ .maskCopy))]
  have hc₁ : s₁ (r .labelCopy) = [] := by
    simp [s₁, hlc, Function.update_of_ne (ne (by decide : .labelCopy ≠ .maskCopy))]
  have hm₂ := copyStack_run (r .labels) (r .labelCopy) (r .buffer)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) s₁ hb₁
  rw [hl₁, hc₁, List.append_nil] at hm₂
  change (copyStack (r .labels) (r .labelCopy) (r .buffer)).Runs
    s₁ s₂ (6 * (ps.flatMap unary).length + 2) at hm₂
  let s₃ := Function.update s (r .reverseKey) (selectedCells xs).reverse
  let s₄ := Function.update s₃ (r .key) [false]
  obtain ⟨j, hj, hfilter⟩ := selectCells_run (r .labelCopy) (r .maskCopy) (r .reverseKey)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) xs s []
  rw [hxs₁, hxs₂, List.append_nil, hrk, List.append_nil] at hfilter
  have hfilterStart :
      Function.update (Function.update s (r .labelCopy) (ps.flatMap unary)) (r .maskCopy) bs =
        s₂ := by
    unfold s₂ s₁
    rw [Function.update_comm (ne (by decide : .labelCopy ≠ .maskCopy))]
  have hfilterEnd :
      Function.update (Function.update (Function.update s (r .labelCopy) [])
        (r .maskCopy) []) (r .reverseKey) (selectedCells xs).reverse = s₃ := by
    have ha : Function.update s (r .labelCopy) [] = s :=
      Function.update_eq_self_iff.mpr hlc.symm
    have hb : Function.update s (r .maskCopy) [] = s :=
      Function.update_eq_self_iff.mpr hmc.symm
    rw [ha, hb]
  rw [hfilterStart, hfilterEnd] at hfilter
  have hp := Code.Runs.action (.push (r .key) false) s₃
  have hk₃ : s₃ (r .key) = [] := by
    simp [s₃, hkey, Function.update_of_ne (ne (by decide : .key ≠ .reverseKey))]
  simp only [Action.perform, hk₃] at hp
  change (Code.action (.push (r .key) false)).Runs s₃ s₄ 1 at hp
  have hout := moveStack_run (r .reverseKey) (r .key) (ne (by decide)) s₄
  have hk₄ : s₄ (r .key) = [false] := by simp [s₄]
  have hr₄ : s₄ (r .reverseKey) = (selectedCells xs).reverse := by
    simp [s₄, s₃, Function.update_of_ne (ne (by decide : .reverseKey ≠ .key))]
  have hclean : Function.update s₄ (r .reverseKey) [] =
      Function.update s (r .key) [false] := by
    dsimp only [s₄, s₃]
    rw [Function.update_comm (ne (by decide : .key ≠ .reverseKey)), Function.update_idem,
      show Function.update s (r .reverseKey) [] = s from Function.update_eq_self_iff.mpr hrk.symm]
  rw [hclean, hk₄, hr₄, List.reverse_reverse, Function.update_idem] at hout
  have hlen : xs.length = bs.length := by rw [← hxs₁, List.length_map]
  have hbound := selectedCells_length_le xs
  rw [hxs₂] at hbound
  rw [hxs₂, hlen] at hj
  have hcost : 6 * bs.length + 2 + (6 * (ps.flatMap unary).length + 2 +
      (j + (1 + (2 * (selectedCells xs).reverse.length + 1)))) ≤
        12 * bs.length + 10 * (ps.flatMap unary).length + 10 := by
    simp only [List.length_reverse] at *
    omega
  exact ⟨_, hcost, Code.Runs.seq hm₁ (Code.Runs.seq hm₂
    (Code.Runs.seq hfilter (Code.Runs.seq hp hout)))⟩

private def maskReadState (r : ScopeRegister ↪ K) (s : Store K) (d : Nat) : Store K :=
  Function.update (Function.update (Function.update s (r .input) ((s (r .input)).drop d))
    (r .error) (List.replicate (d - (s (r .input)).length) true))
    (r .mask) ((s (r .input)).take d)

private def preparedScope (r : ScopeRegister ↪ K) (s : Store K) (ps : List Nat) : Store K :=
  let t := maskReadState r s ps.length
  if ps.length ≤ (s (r .input)).length then
    Function.update t (r .key) (selectedKey ((s (r .input)).take ps.length) ps)
  else t

private theorem prepareScope_run (r : ScopeRegister ↪ K) (s : Store K) (ps : List Nat)
    (hclean : ScopeRegister.clean r s)
    (hdim : s (r .dimension) = List.replicate ps.length true)
    (hl : s (r .labels) = ps.flatMap unary) :
    ∃ cost ≤ 24 * ps.length + 10 * (ps.flatMap unary).length + 15,
      (prepareScope r).Runs s (preparedScope r s ps) cost := by
  have ne {a b : ScopeRegister} (h : a ≠ b) : r a ≠ r b := r.injective.ne h
  have hnil (j : ScopeRegister) (hi : j ≠ .input) (hl : j ≠ .labels)
      (hd : j ≠ .dimension) : s (r j) = [] := hclean j hi hl hd
  let d := ps.length
  let w := s (r .input)
  let s₁ := Function.update s (r .count) (List.replicate d true)
  let t := maskReadState r s d
  have hs₁ := copyStack_run (r .dimension) (r .count) (r .buffer)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) s (hnil _ (by decide) (by decide) (by decide))
  rw [hdim, List.length_replicate, hnil .count (by decide) (by decide) (by decide),
    List.append_nil] at hs₁
  change (copyStack (r .dimension) (r .count) (r .buffer)).Runs s s₁ (6 * d + 2) at hs₁
  have h₁count : s₁ (r .count) = List.replicate d true := by simp [s₁]
  have h₁nil (j : ScopeRegister) (hi : j ≠ .input) (hl : j ≠ .labels)
      (hd : j ≠ .dimension) (hc : j ≠ .count) : s₁ (r j) = [] := by
    rw [show s₁ (r j) = s (r j) from Function.update_of_ne (ne hc) _ _]
    exact hnil j hi hl hd
  obtain ⟨i, hi, hscan⟩ := copyMask_run (r .input) (r .count) (r .mask) (r .reverseMask)
    (r .error) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    s₁ d h₁count (h₁nil _ (by decide) (by decide) (by decide) (by decide))
    (h₁nil _ (by decide) (by decide) (by decide) (by decide))
    (h₁nil _ (by decide) (by decide) (by decide) (by decide))
  have h₁input : s₁ (r .input) = w := by
    simp [s₁, w, Function.update_of_ne (ne (by decide : .input ≠ .count))]
  rw [h₁input] at hscan
  have hscanEnd : Function.update (Function.update (Function.update (Function.update s₁
      (r .input) (w.drop d)) (r .count) []) (r .error) (List.replicate (d - w.length) true))
        (r .mask) (w.take d) = t := by
    dsimp only [s₁, t, maskReadState, w]
    rw [Function.update_comm (ne (by decide : .count ≠ .input)), Function.update_idem]
    have hc : Function.update (Function.update s (r .input) ((s (r .input)).drop d)) (r .count) [] =
        Function.update s (r .input) ((s (r .input)).drop d) :=
      Function.update_eq_self_iff.mpr (by simp [
        Function.update_of_ne (ne (by decide : .count ≠ .input)),
        hnil .count (by decide) (by decide) (by decide)])
    rw [hc]
  rw [hscanEnd] at hscan
  have htE : t (r .error) = List.replicate (d - w.length) true := by
    simp [t, maskReadState, w, Function.update_of_ne (ne (by decide : .error ≠ .mask))]
  by_cases hlen : d ≤ w.length
  · have he : t (r .error) = [] := by rw [htE, Nat.sub_eq_zero_of_le hlen, List.replicate_zero]
    have hm : t (r .mask) = w.take d := by simp [t, maskReadState, w]
    have htl : t (r .labels) = ps.flatMap unary := by
      simp [t, maskReadState, hl, Function.update_of_ne (ne (by decide : .labels ≠ .input)),
        Function.update_of_ne (ne (by decide : .labels ≠ .error)),
        Function.update_of_ne (ne (by decide : .labels ≠ .mask))]
    have htNil (j : ScopeRegister) (hi : j ≠ .input) (hm : j ≠ .mask) (he : j ≠ .error)
        (hl : j ≠ .labels) (hd : j ≠ .dimension) : t (r j) = [] := by
      simp [t, maskReadState, Function.update_of_ne (ne hi), Function.update_of_ne (ne hm),
        Function.update_of_ne (ne he), hnil j hi hl hd]
    have hml : (w.take d).length = ps.length := by
      simp only [List.length_take, Nat.min_eq_left hlen, d]
    obtain ⟨j, hj, hout⟩ := compileSelectedKey_run r t (w.take d) ps hml hm htl
      (htNil _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (htNil _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (htNil _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (htNil _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (htNil _ (by decide) (by decide) (by decide) (by decide) (by decide))
    have hr := Code.Runs.seq hs₁ (Code.Runs.seq hscan
      (Code.Runs.no (a := .action .skip) (k := r .error) (f := Option.isSome) (by simp [he]) hout))
    have hstate : preparedScope r s ps =
        Function.update t (r .key) (selectedKey (w.take d) ps) := by
      simp [preparedScope, t, d, w, show ps.length ≤ (s (r .input)).length from hlen]
    rw [hml] at hj
    exact ⟨_, by dsimp [d] at hi ⊢; omega, hstate ▸ hr⟩
  · have hnon : (t (r .error)).head?.isSome = true := by
      rw [htE]
      have hposit : 0 < d - w.length := by omega
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hposit)
      simp [ha, List.replicate_succ]
    have hr := Code.Runs.seq hs₁ (Code.Runs.seq hscan
      (Code.Runs.yes (b := compileSelectedKey r) (k := r .error) (f := Option.isSome) hnon
        (Code.Runs.action .skip t)))
    have hstate : preparedScope r s ps = t := by
      simp [preparedScope, t, d, w, show ¬ ps.length ≤ (s (r .input)).length from hlen]
    exact ⟨_, by dsimp [d] at hi ⊢; omega, hstate ▸ hr⟩

private theorem unary_read (n : Nat) (tail : Word) :
    readUnary (unary n ++ tail) = some (n, tail) := readUnary_exact.mpr rfl

private theorem terminatedLabels_exact (ps qs : List Nat)
    (hp : ∀ p ∈ ps, p ≠ 0) (hq : ∀ q ∈ qs, q ≠ 0) (a b : Word)
    (h : ps.flatMap unary ++ [false] ++ a = qs.flatMap unary ++ [false] ++ b) :
    ps = qs ∧ a = b := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => simpa using h
    | cons q qs =>
      have h0 := congrArg readUnary h
      have hq' := hq q (by simp)
      simp only [List.flatMap_nil, List.nil_append, List.singleton_append,
        List.flatMap_cons, List.append_assoc, readUnary, unary_read, Option.some.injEq,
        Prod.mk.injEq] at h0
      exact (hq' h0.1.symm).elim
  | cons p ps ih =>
    cases qs with
    | nil =>
      have h0 := congrArg readUnary h
      have hp' := hp p (by simp)
      simp only [List.flatMap_nil, List.nil_append, List.singleton_append,
        List.flatMap_cons, List.append_assoc, readUnary, unary_read, Option.some.injEq,
        Prod.mk.injEq] at h0
      exact (hp' h0.1).elim
    | cons q qs =>
      have h0 := congrArg readUnary h
      simp only [List.flatMap_cons, List.append_assoc, unary_read, Option.some.injEq,
        Prod.mk.injEq] at h0
      obtain ⟨hlabels, htail⟩ := ih qs
        (fun p hmem => hp p (List.mem_cons_of_mem _ hmem))
        (fun q hmem => hq q (List.mem_cons_of_mem _ hmem)) (by simpa [List.append_assoc] using h0.2)
      exact ⟨by simp [h0.1, hlabels], htail⟩

end ScopeMask

end StackProgram

namespace StackProgram

open LocalTableDictionary

private def localShapeKey (P : PrimeSpace) : Word :=
  (scalarLabels P).flatMap unary ++ [false]

private noncomputable def localShapeEntries (m k : Nat) :
    List (Word × BoundedLocalSpace m k) :=
  letI := Fintype.ofFinite (BoundedLocalSpace m k)
  (Finset.univ : Finset (BoundedLocalSpace m k)).toList.map fun P =>
    (localShapeKey P.val, P)

private theorem localShapeEntries_exact {m k : Nat} {w : Word} {P : BoundedLocalSpace m k} :
    (w, P) ∈ localShapeEntries m k ↔ w = localShapeKey P.val := by
  classical
  simp [localShapeEntries, eq_comm]

private theorem localShapeEntries_compatible (m k : Nat) :
    CompatibleKeys (localShapeEntries m k) := by
  intro key other P Q rest tail hP hQ heq
  rw [localShapeEntries_exact.mp hP, localShapeEntries_exact.mp hQ] at heq
  obtain ⟨hl, ht⟩ := terminatedLabels_exact (scalarLabels P.val) (scalarLabels Q.val)
    (scalarLabels_ne_zero P.val) (scalarLabels_ne_zero Q.val) rest tail heq
  exact ⟨boundedLocalLabels_injective hl, ht⟩

private theorem shapeLabelWordLength {m : Nat} {P : PrimeSpace} (ha : validArity P m) :
    ((scalarLabels P).flatMap unary).length ≤ Fintype.card P.Coordinate * (m + 1) := by
  rw [List.length_flatMap]
  apply (sum_le_length_mul _ _ ?_).trans_eq (by
    rw [List.length_map, scalarLabels, List.length_map, coordinateCount])
  intro n hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  have hc : P.dimension c.1 ≠ 0 := by have := c.2.isLt; omega
  have hm := ha.1
  have hp := Nat.le_of_dvd (show 0 < m - 1 by omega) (ha.2 c.1 hc)
  rw [unaryLength]
  omega

/-- A finite shape dispatch, using the zero terminator to distinguish a
strict prefix from a complete list of selected scalar labels. -/
private noncomputable def localShapeTrie (m k : Nat) : PrefixTrie (BoundedLocalSpace m k) :=
  PrefixTrie.build (k * (m + 1) + 1) (localShapeEntries m k)

private theorem localShapeTrie_height (m k : Nat) :
    (localShapeTrie m k).height ≤ k * (m + 1) + 1 :=
  PrefixTrie.build_height _ _

private theorem localShapeTrie_exact {m k : Nat} {w rest : Word} {P : BoundedLocalSpace m k} :
    (localShapeTrie m k).scan w = (some P, rest) ↔ w = localShapeKey P.val ++ rest := by
  constructor
  · intro h
    obtain ⟨key, hk, rfl⟩ := PrefixTrie.build_sound _ h
    rw [localShapeEntries_exact.mp hk]
  · rintro rfl
    apply PrefixTrie.build_complete _ (localShapeEntries_compatible _ _)
      (localShapeEntries_exact.mpr rfl)
    have ha := shapeLabelWordLength P.property.1
    have h := Nat.mul_le_mul_right (m + 1) P.property.2.1
    simp only [localShapeKey, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega

private theorem localShapeTrie_selected {m k : Nat} (labels : List Nat) (bits : Word)
    (hp : ∀ p ∈ selectedLabels labels bits, p ≠ 0) :
    (localShapeTrie m k).scan (selectedKey bits labels) =
      (findLocalSpace m k (selectedLabels labels bits), []) ∨
    ((localShapeTrie m k).scan (selectedKey bits labels)).1 = none ∧
      findLocalSpace m k (selectedLabels labels bits) = none := by
  cases ht : findLocalSpace m k (selectedLabels labels bits) with
  | some P =>
    left
    apply localShapeTrie_exact.mpr
    rw [List.append_nil, selectedKey, selectedCells_eq_selectedLabels, localShapeKey,
      findLocalSpace_exact.mp ht]
  | none =>
    right
    refine ⟨?_, rfl⟩
    cases hs : (localShapeTrie m k).scan (selectedKey bits labels) with
    | mk o tail =>
      cases o with
      | none => rfl
      | some P =>
        have hkey := localShapeTrie_exact.mp hs
        rw [selectedKey, selectedCells_eq_selectedLabels, localShapeKey] at hkey
        obtain ⟨hl, _⟩ := terminatedLabels_exact _ _ hp
          (scalarLabels_ne_zero P.val) [] tail (by simpa using hkey)
        rw [show findLocalSpace m k (selectedLabels labels bits) = some P from
          findLocalSpace_exact.mpr hl.symm] at ht
        simp at ht

end StackProgram

namespace StackProgram

open LocalTableDictionary

private structure ScopeScan (m k : Nat) where
  shape : BoundedLocalSpace m k
  mask : Word
  rows : List shape.val.Point

private noncomputable def scanScope (m k : Nat) (labels : List Nat) (w : Word) :
    Option (ScopeScan m k × Word) := do
  if labels.length ≤ w.length then
    let bits := w.take labels.length
    let P ← findLocalSpace m k (selectedLabels labels bits)
    let (rows, rest) ← scanCountedRows (pointTrie m k P.val) (w.drop labels.length)
    pure (⟨P, bits, rows⟩, rest)
  else none

section ScopeReader

variable {K : Type} [DecidableEq K]

private theorem PrefixTrie.code_runAt {α : Type} (trie : PrefixTrie α) (s : Store K)
    (input : K) (success : α → Code K) (failure : Code K) {t : Store K} {n : Nat}
    (hr : (((trie.scan (s input)).1.map success).getD failure).Runs
      (Function.update s input (trie.scan (s input)).2) t n) :
    ∃ cost ≤ 3 * trie.height + n, (trie.code input success failure).Runs s t cost := by
  induction trie generalizing s with
  | reject =>
    refine ⟨n, by simp [PrefixTrie.height], ?_⟩
    simpa [PrefixTrie.scan, PrefixTrie.code, Function.update_eq_self] using hr
  | accept a =>
    refine ⟨n, by simp [PrefixTrie.height], ?_⟩
    simpa [PrefixTrie.scan, PrefixTrie.code, Function.update_eq_self] using hr
  | branch f g ihf ihg =>
    cases hs : s input with
    | nil =>
      have he : Function.update s input [] = s := by rw [← hs, Function.update_eq_self]
      refine ⟨1 + n, by simp only [PrefixTrie.height]; omega, ?_⟩
      have hno : failure.Runs s t n := by simpa [hs, PrefixTrie.scan, he] using hr
      exact Code.Runs.no (by simp [hs]) hno
    | cons b tail =>
      let v := Function.update s input tail
      have hv : v input = tail := by simp [v]
      have hp : (Code.action (.pop input)).Runs s v 1 := by
        simpa [Action.perform, hs, v] using Code.Runs.action (.pop input) s
      cases b
      · have hf : (((f.scan (v input)).1.map success).getD failure).Runs
          (Function.update v input (f.scan (v input)).2) t n := by
          simpa [PrefixTrie.scan, hs, v, hv, Function.update_idem] using hr
        obtain ⟨cost, hc, hrun⟩ := ihf v hf
        refine ⟨1 + (1 + (1 + cost)), ?_, ?_⟩
        · have hmax := Nat.le_max_left f.height g.height
          simp only [PrefixTrie.height]
          omega
        · apply Code.Runs.yes (by simp [hs])
          apply Code.Runs.no (by simp [hs])
          exact Code.Runs.seq hp hrun
      · have hg : (((g.scan (v input)).1.map success).getD failure).Runs
          (Function.update v input (g.scan (v input)).2) t n := by
          simpa [PrefixTrie.scan, hs, v, hv, Function.update_idem] using hr
        obtain ⟨cost, hc, hrun⟩ := ihg v hg
        refine ⟨1 + (1 + (1 + cost)), ?_, ?_⟩
        · have hmax := Nat.le_max_right f.height g.height
          simp only [PrefixTrie.height]
          omega
        · apply Code.Runs.yes (by simp [hs])
          apply Code.Runs.yes (by simp [hs])
          exact Code.Runs.seq hp hrun

private noncomputable def readScopeCode (m k : Nat) (r : ScopeRegister ↪ K)
    (rowCount : K) (slot : (P : BoundedLocalSpace m k) → P.val.Point ↪ K)
    (after : BoundedLocalSpace m k → Code K) : Code K :=
  let body := fun P => .seq
    (readRowsCode (r .input) rowCount (r .error) (slot P) (pointTrie m k P.val))
    (guardedItem (r .error) (after P))
  .seq (prepareScope r)
    (.test (r .error) Option.isSome (.action .skip)
      ((localShapeTrie m k).code (r .key) body (.action (.push (r .error) true))))

private def readScopeCost (m k : Nat) (labels : List Nat) (inputLen afterCost : Nat) : Nat :=
  24 * labels.length + 10 * (labels.flatMap unary).length + 15 +
    3 * (k * (m + 1) + 1) + (3 * (k * m) + 7) * inputLen + 10 + afterCost

private theorem readScopeCode_correct
    (m k : Nat) (r : ScopeRegister ↪ K) (rowCount : K)
    (slot : (P : BoundedLocalSpace m k) → P.val.Point ↪ K)
    (after : BoundedLocalSpace m k → Code K)
    (s : Store K) (labels : List Nat) (hpos : ∀ p ∈ labels, p ≠ 0)
    (hclean : ScopeRegister.clean r s)
    (hdim : s (r .dimension) = List.replicate labels.length true)
    (hlabels : s (r .labels) = labels.flatMap unary)
    (hrowCount : s rowCount = [])
    (hrowSlots : ∀ P a, s (slot P a) = [])
    (hcountDisjoint : ∀ j, rowCount ≠ r j)
    (hrowDisjoint : ∀ P a j, slot P a ≠ r j)
    (hrowCountDisjoint : ∀ P a, slot P a ≠ rowCount)
    (afterCost : Nat) (post : ScopeScan m k → Word → Store K → Prop)
    (hafter : ∀ (P : BoundedLocalSpace m k) bits rows rest (t : Store K),
      scanScope m k labels (s (r .input)) = some (⟨P, bits, rows⟩, rest) →
      t (r .input) = rest → t (r .mask) = bits → t (r .error) = [] →
      rowMarkers (slot P) t rows.toFinset →
      (∀ j, j ≠ r .input → j ≠ r .mask → (∀ a, j ≠ slot P a) → t j = s j) →
      ∃ u cost, cost ≤ afterCost ∧ (after P).Runs t u cost ∧ post ⟨P, bits, rows⟩ rest u) :
    ∃ t cost, cost ≤ readScopeCost m k labels (s (r .input)).length afterCost ∧
      (readScopeCode m k r rowCount slot after).Runs s t cost ∧
      match scanScope m k labels (s (r .input)) with
      | none => t (r .error) ≠ [] ∧
          (∀ j, (∀ a, j ≠ r a) → (∀ P a, j ≠ slot P a) → t j = s j)
      | some (parsed, rest) => post parsed rest t := by
  classical
  have ne {a b : ScopeRegister} (h : a ≠ b) : r a ≠ r b := r.injective.ne h
  let w := s (r .input)
  let n := labels.length
  let bits := w.take n
  let shapeTrie := localShapeTrie m k
  let body := fun (P : BoundedLocalSpace m k) => Code.seq
    (readRowsCode (r .input) rowCount (r .error) (slot P) (pointTrie m k P.val))
    (guardedItem (r .error) (after P))
  let fail := Code.action (.push (r .error) true)
  let choose := shapeTrie.code (r .key) body fail
  let prep := preparedScope r s labels
  let mid := maskReadState r s n
  obtain ⟨cost₀, hcost₀, hprep⟩ := prepareScope_run r s labels hclean hdim hlabels
  have hshapeBound : shapeTrie.height ≤ k * (m + 1) + 1 := localShapeTrie_height m k
  have midPreserves (j : K) (hj : ∀ a, j ≠ r a) : mid j = s j := by
    simp [mid, maskReadState, Function.update_of_ne (hj .input),
      Function.update_of_ne (hj .error), Function.update_of_ne (hj .mask)]
  by_cases hlen : n ≤ w.length
  · have hprepEq : prep = Function.update mid (r .key) (selectedKey bits labels) := by
      simp [prep, preparedScope, mid, n, w, bits, show labels.length ≤
        (s (r .input)).length from hlen]
    have he : mid (r .error) = [] := by
      simp [mid, maskReadState, w, n, Function.update_of_ne (ne (by decide : .error ≠ .mask)),
        show labels.length ≤ (s (r .input)).length from hlen]
    have he₀ : prep (r .error) = [] := by
      rw [hprepEq, Function.update_of_ne (ne (by decide : .error ≠ .key)), he]
    have hm : mid (r .mask) = bits := by simp [mid, maskReadState, bits, w]
    have hi : mid (r .input) = w.drop n := by
      simp [mid, maskReadState, w, Function.update_of_ne (ne (by decide : .input ≠ .mask)),
        Function.update_of_ne (ne (by decide : .input ≠ .error))]
    have hk : prep (r .key) = selectedKey bits labels := by simp [hprepEq]
    have hselectPos : ∀ p ∈ selectedLabels labels bits, p ≠ 0 := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact hpos _ (List.of_mem_zip (List.mem_of_mem_filter hx)).1
    have hfind := localShapeTrie_selected (m := m) (k := k) labels bits hselectPos
    have hkey : mid (r .key) = [] := by
      simp [mid, maskReadState, Function.update_of_ne (ne (by decide : .key ≠ .input)),
        Function.update_of_ne (ne (by decide : .key ≠ .error)),
        Function.update_of_ne (ne (by decide : .key ≠ .mask)),
        hclean .key (by decide) (by decide) (by decide)]
    have hclearKey : Function.update prep (r .key) [] = mid := by
      rw [hprepEq, Function.update_idem]
      exact Function.update_eq_self_iff.mpr hkey.symm
    have hno : (prep (r .error)).head?.isSome = false := by simp [he₀]
    have scanStart : scanScope m k labels w = (do
        let P ← findLocalSpace m k (selectedLabels labels bits)
        let (rows, rest) ← scanCountedRows (pointTrie m k P.val) (w.drop n)
        pure (⟨P, bits, rows⟩, rest)) := by
      simp [scanScope, bits, n, hlen]
    cases hfs : findLocalSpace m k (selectedLabels labels bits) with
    | none =>
      have hfalse : (shapeTrie.scan (prep (r .key))).1 = none := by
        rw [hk]
        rcases hfind with hfind | hfind
        · simpa [shapeTrie, hfind, hfs]
        · exact hfind.1
      let v := Function.update prep (r .key) ((shapeTrie.scan (prep (r .key))).2)
      have hrun := Code.Runs.action (.push (r .error) true) v
      have hsat : (((shapeTrie.scan (prep (r .key))).1.map body).getD fail).Runs v
          (Function.update v (r .error) (true :: v (r .error))) 1 := by
        simpa [hfalse, fail, Action.perform] using hrun
      obtain ⟨cost₁, hcost₁, hdispatch⟩ := shapeTrie.code_runAt prep (r .key) body fail hsat
      have hfinal := Code.Runs.seq hprep (Code.Runs.no (a := .action .skip) hno hdispatch)
      refine ⟨_, _, ?_, hfinal, ?_⟩
      · dsimp [readScopeCost]
        omega
      · change match scanScope m k labels w with
        | none => _
        | some (parsed, rest) => post parsed rest _
        rw [scanStart, hfs]
        refine ⟨by simp, ?_⟩
        intro j hj _
        rw [Function.update_of_ne (hj .error)]
        simp [v, hprepEq, Function.update_of_ne (hj .key), midPreserves j hj]
    | some P =>
      have hscanShape : shapeTrie.scan (prep (r .key)) = (some P, []) := by
        rw [hk]
        rcases hfind with hfind | hfind
        · simpa [shapeTrie, hfind, hfs]
        · simp [hfs] at hfind
      have hmidCnt : mid rowCount = [] := by
        simp [mid, maskReadState, Function.update_of_ne (hcountDisjoint .input),
          Function.update_of_ne (hcountDisjoint .error),
          Function.update_of_ne (hcountDisjoint .mask), hrowCount]
      have hmidRows : rowMarkers (slot P) mid ∅ := by
        intro a
        simp [mid, maskReadState, Function.update_of_ne (hrowDisjoint P a .input),
          Function.update_of_ne (hrowDisjoint P a .error),
          Function.update_of_ne (hrowDisjoint P a .mask), hrowSlots]
      let rowTrie := pointTrie m k P.val
      let rowCode := readRowsCode (r .input) rowCount (r .error) (slot P) rowTrie
      obtain ⟨u, cost₁, hcost₁, hread, hframe, hdec⟩ := readRowsCode_correct
        (r .input) rowCount (r .error) (slot P) rowTrie
        (hcountDisjoint .input).symm (ne (by decide)) (hcountDisjoint .error)
        (fun a => hrowDisjoint P a .input) (fun a => hrowDisjoint P a .error)
        (hrowCountDisjoint P) mid hmidCnt he hmidRows
      have hrowHeight : rowTrie.height ≤ k * m := PrefixTrie.build_height _ _
      have hcost₁' : cost₁ ≤ (3 * (k * m) + 7) * (s (r .input)).length + 5 := by
        apply hcost₁.trans
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul (by omega)
        rw [hi]
        simp [w, List.length_drop]
      have maskFrame : u (r .mask) = bits := by
        rw [hframe (r .mask) (ne (by decide)) (ne (by decide))
          (fun a => (hrowDisjoint P a .mask).symm), hm]
      have dispatch (v : Store K) (cost : Nat) (hr : (body P).Runs mid v cost) :
          ∃ c ≤ 3 * shapeTrie.height + cost, choose.Runs prep v c := by
        apply shapeTrie.code_runAt prep (r .key) body fail
        simpa [hscanShape, hclearKey] using hr
      rw [hi] at hdec
      cases hrparse : scanCountedRows rowTrie (w.drop n) with
      | none =>
        have hbad : u (r .error) ≠ [] := by simpa [hrparse] using hdec
        have last := guardedItem_skip (r .error) (after P) u hbad
        obtain ⟨c, hc, hdispatch⟩ := dispatch u _ (Code.Runs.seq hread last)
        have hfinal := Code.Runs.seq hprep (Code.Runs.no (a := .action .skip) hno hdispatch)
        refine ⟨u, _, ?_, hfinal, ?_⟩
        · dsimp [readScopeCost]
          omega
        · have scanEq : scanScope m k labels w = none := by
            rw [scanStart, hfs]
            change (do
              let (rows, rest) ← scanCountedRows rowTrie (w.drop n)
              pure ((⟨P, bits, rows⟩ : ScopeScan m k), rest)) = none
            rw [hrparse]
            rfl
          change match scanScope m k labels w with
          | none => _
          | some (parsed, rest) => post parsed rest u
          rw [scanEq]
          refine ⟨hbad, ?_⟩
          intro j hj hjs
          rw [hframe j (hj .input) (hj .error) (hjs P), midPreserves j hj]
      | some p =>
        obtain ⟨rows, rest⟩ := p
        have scanEq : scanScope m k labels w = some (⟨P, bits, rows⟩, rest) := by
          rw [scanStart, hfs]
          change (do
            let (rows, rest) ← scanCountedRows rowTrie (w.drop n)
            pure ((⟨P, bits, rows⟩ : ScopeScan m k), rest)) = _
          rw [hrparse]
          rfl
        have hdata : u (r .input) = rest ∧ u (r .error) = [] ∧
            rowMarkers (slot P) u rows.toFinset := by simpa [hrparse] using hdec
        have hkeep : ∀ j, j ≠ r .input → j ≠ r .mask → (∀ a, j ≠ slot P a) →
            u j = s j := by
          intro j hji hjm hjs
          by_cases he' : j = r .error
          · subst j
            rw [hdata.2.1, hclean .error (by decide) (by decide) (by decide)]
          · rw [hframe j hji he' hjs]
            simp [mid, maskReadState, Function.update_of_ne hjm, Function.update_of_ne he',
              Function.update_of_ne hji]
        obtain ⟨v, cAfter, hca, hafterRun, hpost⟩ := hafter P bits rows rest u scanEq
          hdata.1 maskFrame hdata.2.1 hdata.2.2 hkeep
        obtain ⟨c, hc, hdispatch⟩ := dispatch v _
          (Code.Runs.seq hread (guardedItem_run hdata.2.1 hafterRun))
        have hfinal := Code.Runs.seq hprep (Code.Runs.no (a := .action .skip) hno hdispatch)
        refine ⟨v, _, ?_, hfinal, ?_⟩
        · dsimp [readScopeCost]
          omega
        · change match scanScope m k labels w with
          | none => _
          | some (parsed, rest) => post parsed rest v
          rw [scanEq]
          exact hpost
  · have hp : prep = mid := by
      simp [prep, preparedScope, mid, w, n, show ¬ labels.length ≤
        (s (r .input)).length from hlen]
    have he : prep (r .error) ≠ [] := by
      rw [hp]
      simp [mid, maskReadState, Function.update_of_ne (ne (by decide : .error ≠ .mask))]
      change n - w.length ≠ 0
      omega
    have ht : (prep (r .error)).head?.isSome = true := by
      cases h : prep (r .error) with
      | nil => exact (he h).elim
      | cons b bs => simp
    have hfinal := Code.Runs.seq hprep
      (Code.Runs.yes (b := choose) ht (Code.Runs.action .skip prep))
    refine ⟨prep, _, ?_, hfinal, ?_⟩
    · dsimp [readScopeCost]
      omega
    · have hn : scanScope m k labels w = none := by simp [scanScope, show ¬ labels.length ≤ w.length from hlen]
      change match scanScope m k labels w with
      | none => _
      | some (parsed, rest) => post parsed rest prep
      rw [hn]
      refine ⟨he, ?_⟩
      intro j hj _
      rw [hp]
      exact midPreserves j hj

end ScopeReader

end StackProgram

namespace StackProgram

open LocalTableDictionary

private def ScopeScan.encode {m k : Nat} (r : ScopeScan m k) : Word :=
  r.mask ++ encodeList (fun x => encodeVector x) r.rows

private theorem scanScope_exact {m k : Nat} {labels : List Nat} {w tail : Word}
    {r : ScopeScan m k} :
    scanScope m k labels w = some (r, tail) ↔
      r.mask.length = labels.length ∧
      scalarLabels r.shape.val = selectedLabels labels r.mask ∧ w = r.encode ++ tail := by
  constructor
  · intro h
    by_cases hlen : labels.length ≤ w.length
    · rw [scanScope, ite_eq_left hlen] at h
      obtain ⟨P, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rows, rest⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨by simp [List.length_take, min_eq_left hlen], findLocalSpace_exact.mp hp, ?_⟩
      have hr' := (scanCountedRows_exact (pointTrie m k P.val)
        (fun {_ _ _} => pointTrie_exact P.property.1 P.property.2.1)).mp hr
      have hsplit := List.take_append_drop labels.length w
      conv_lhs => rw [← hsplit]
      rw [hr']
      simp [ScopeScan.encode, encodeList, List.append_assoc]
    · simp [scanScope, hlen] at h
  · rintro ⟨hlen, hlabels, rfl⟩
    have hle : labels.length ≤ (r.encode ++ tail).length := by
      rw [← hlen]
      simp [ScopeScan.encode]
    have hrew : r.encode ++ tail = r.mask ++ (encodeList (fun x => encodeVector x) r.rows ++ tail) := by
      simp [ScopeScan.encode, List.append_assoc]
    have ht : (r.encode ++ tail).take labels.length = r.mask := by
      rw [hrew, ← hlen]
      simp
    have hd : (r.encode ++ tail).drop labels.length =
        encodeList (fun x => encodeVector x) r.rows ++ tail := by
      rw [hrew, ← hlen]
      simp
    have hs : findLocalSpace m k (selectedLabels labels r.mask) = some r.shape :=
      findLocalSpace_exact.mpr hlabels
    have hr : scanCountedRows (pointTrie m k r.shape.val)
        (encodeList (fun x => encodeVector x) r.rows ++ tail) = some (r.rows, tail) :=
      (scanCountedRows_exact (pointTrie m k r.shape.val)
        (fun {_ _ _} => pointTrie_exact r.shape.property.1 r.shape.property.2.1)).mpr rfl
    cases r
    simp only [scanScope, ite_eq_left hle, ht, hd, hs, hr, Option.bind_some, bind, pure]

private noncomputable def scopeScanOf {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) : ScopeScan m k :=
  let r := scopedRowsActive hP T hT
  ⟨r.1, r.2.1, r.2.2⟩

private theorem scopeScanOf_encode {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) :
    (scopeScanOf hP T hT).encode =
      encodeSelected P T.selected ++ encodeList (fun x => encodeVector x) T.rows := by
  have he := scopedRowsActive_rowCodes hP T hT
  change (scopeScanOf hP T hT).rows.map encodeVector = T.rows.map encodeVector at he
  have hl : (scopeScanOf hP T hT).rows.length = T.rows.length := by
    simpa only [List.length_map] using congrArg List.length he
  simp only [ScopeScan.encode, show (scopeScanOf hP T hT).mask = encodeSelected P T.selected from rfl,
    encodeList, hl, List.flatMap_def, he]

private theorem scanScope_ofTyped_exact {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) {w tail : Word} :
    scanScope m k (scalarLabels P) w = some (scopeScanOf hP T hT, tail) ↔
      w = (encodeSelected P T.selected ++ encodeList (fun x => encodeVector x) T.rows) ++ tail := by
  rw [scanScope_exact, scopeScanOf_encode]
  exact Iff.intro (fun h => h.2.2) (fun h =>
    ⟨encodeSelected_length T.selected, scopedRowsActive_labels hP T hT, h⟩)

private theorem scanScope_sound {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    {w tail : Word} {r : ScopeScan m k}
    (h : scanScope m k (scalarLabels P) w = some (r, tail)) :
    ∃ (T : ScopeRows P) (hT : T.selected.card ≤ k),
      r = scopeScanOf hP T hT ∧
        w = (encodeSelected P T.selected ++ encodeList (fun x => encodeVector x) T.rows) ++ tail := by
  obtain ⟨hlen, hlabels, hw⟩ := scanScope_exact.mp h
  obtain ⟨T, hT, heq⟩ :=
    exists_scopedRowsActive hP ⟨r.shape, r.mask, r.rows⟩ hlen hlabels
  have hr : scopeScanOf hP T hT = r := by
    have he := congrArg (fun r : Σ L : BoundedLocalSpace m k, Word × List L.val.Point =>
      (⟨r.1, r.2.1, r.2.2⟩ : ScopeScan m k)) heq
    exact he
  refine ⟨T, hT, hr.symm, ?_⟩
  rwa [← hr, scopeScanOf_encode] at hw

end StackProgram

namespace StackProgram

private theorem scanScope_some_lengths {m k : Nat} {labels : List Nat} {w rest : Word}
    {parsed : ScopeScan m k} (h : scanScope m k labels w = some (parsed, rest)) :
    parsed.mask.length = labels.length ∧ rest.length < w.length ∧
      parsed.rows.length ≤ w.length := by
  obtain ⟨hlen, _, hw⟩ := scanScope_exact.mp h
  refine ⟨hlen, ?_, ?_⟩
  · simp only [hw, ScopeScan.encode, encodeList, List.length_append, unaryLength]
    omega
  · simp only [hw, ScopeScan.encode, encodeList, List.length_append, unaryLength]
    omega

end StackProgram

namespace StackProgram

variable {K : Type} [DecidableEq K]

/-- Push the symbols in reading order onto a stack storing reversed output. -/
private def pushWord (k : K) : Word → Code K
  | [] => .action .skip
  | b :: bs => .seq (.action (.push k b)) (pushWord k bs)

private theorem pushWord_run (k : K) (w : Word) (s : Store K) :
    (pushWord k w).Runs s
      (Function.update s k (w.reverse ++ s k)) (w.length + 1) := by
  induction w generalizing s with
  | nil => simpa [pushWord, Function.update_eq_self, Action.perform] using
      Code.Runs.action (.skip : Action K) s
  | cons b bs ih =>
    have hr := Code.Runs.seq (Code.Runs.action (.push k b) s)
      (ih (Function.update s k (b :: s k)))
    simpa [pushWord, Action.perform, List.reverse_cons, List.append_assoc,
      Nat.add_left_comm, Nat.add_comm] using hr

/-- Drop one unary field from the head of a stream. -/
private def skipUnary (src : K) : Code K :=
  .seq (.loop src (· == some true) (.action (.pop src))) (.action (.pop src))

private theorem skipUnary_run (src : K) (s : Store K) (q : Nat) (tail : Word) :
    (skipUnary src).Runs (Function.update s src (unary q ++ tail))
      (Function.update s src tail) (2 * q + 2) := by
  have loop (q : Nat) :
      (Code.loop src (· == some true) (.action (.pop src))).Runs
        (Function.update s src (unary q ++ tail))
        (Function.update s src (false :: tail)) (2 * q + 1) := by
    induction q with
    | zero =>
      simpa [unary] using
        (Code.Runs.stop (body := .action (.pop src))
          (s := Function.update s src (false :: tail)) (by simp) :
          (Code.loop src (· == some true) (.action (.pop src))).Runs
            (Function.update s src (false :: tail)) (Function.update s src (false :: tail)) 1)
    | succ q ih =>
      have hword : unary (q + 1) ++ tail = true :: (unary q ++ tail) := by
        simp [unary, List.replicate_succ]
      rw [hword]
      have hp := Code.Runs.action (.pop src) (Function.update s src (true :: (unary q ++ tail)))
      simp only [Action.perform, Function.update_self, List.tail_cons,
        Function.update_idem] at hp
      have hr := Code.Runs.again (by simp) hp ih
      convert hr using 1 <;> omega
  have hp := Code.Runs.action (.pop src) (Function.update s src (false :: tail))
  simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
  have he : 2 * q + 1 + 1 = 2 * q + 2 := by omega
  rw [← he]
  exact Code.Runs.seq (loop q) hp

/-- Consume one unary field, choosing a continuation by equality to a
prime label fixed in the finite control. -/
private def onUnary (src : K) (yes no : Code K) : Nat → Code K
  | 0 => .test src (· == some false) (.seq (.action (.pop src)) yes) (.seq (skipUnary src) no)
  | p + 1 => .test src (· == some true)
      (.seq (.action (.pop src)) (onUnary src yes no p))
      (.seq (.action (.pop src)) no)

private theorem onUnary_run (src : K) (yes no : Code K) (s t : Store K)
    (p q : Nat) (tail : Word) (n : Nat)
    (hr : (if q = p then yes else no).Runs (Function.update s src tail) t n) :
    ∃ steps ≤ 2 * q + 3 + n,
      (onUnary src yes no p).Runs
        (Function.update s src (unary q ++ tail)) t steps := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero =>
      have hp := Code.Runs.action (.pop src) (Function.update s src (false :: tail))
      simp only [Action.perform, Function.update_self, List.tail_cons,
        Function.update_idem] at hp
      simp only [ite_true] at hr
      refine ⟨1 + (1 + n), by omega, ?_⟩
      simpa [onUnary, unary] using Code.Runs.yes (b := .seq (skipUnary src) no)
        (by simp) (Code.Runs.seq hp hr)
    | succ q =>
      simp only [Nat.succ_ne_zero, ite_false] at hr
      have hs := skipUnary_run src s (q + 1) tail
      refine ⟨1 + (2 * (q + 1) + 2 + n), by omega, ?_⟩
      simpa [onUnary] using
        Code.Runs.no (a := .seq (.action (.pop src)) yes)
          (by simp [unary, List.replicate_succ]) (Code.Runs.seq hs hr)
  | succ p ih =>
    cases q with
    | zero =>
      simp only [Nat.succ_ne_zero, eq_comm (a := 0), ite_false] at hr
      have hp := Code.Runs.action (.pop src) (Function.update s src (false :: tail))
      simp only [Action.perform, Function.update_self, List.tail_cons,
        Function.update_idem] at hp
      refine ⟨1 + (1 + n), by omega, ?_⟩
      simpa [onUnary, unary] using
        Code.Runs.no (a := .seq (.action (.pop src)) (onUnary src yes no p))
          (by simp) (Code.Runs.seq hp hr)
    | succ q =>
      simp only [Nat.succ.injEq] at hr
      obtain ⟨steps, hsteps, hrun⟩ := ih q hr
      have hp := Code.Runs.action (.pop src) (Function.update s src (true :: (unary q ++ tail)))
      simp only [Action.perform, Function.update_self, List.tail_cons,
        Function.update_idem] at hp
      refine ⟨1 + (1 + steps), by omega, ?_⟩
      simpa [onUnary, unary, List.replicate_succ] using
        Code.Runs.yes (b := .seq (.action (.pop src)) no)
          (by simp) (Code.Runs.seq hp hrun)

private def emitUnary (src dest : K) : Code K :=
  .seq (.loop src (· == some true) (.action (.move src dest))) (.action (.move src dest))

private theorem emitUnary_run (src dest : K) (hne : src ≠ dest) (s : Store K)
    (q : Nat) (tail : Word) :
    (emitUnary src dest).Runs (Function.update s src (unary q ++ tail))
      (Function.update (Function.update s src tail) dest ((unary q).reverse ++ s dest))
      (2 * q + 2) := by
  have hs := scanOnes_run src dest hne s q (false :: tail) (by simp)
  have hp := Code.Runs.action (.move src dest)
    (Function.update (Function.update s src (false :: tail)) dest
      (List.replicate q true ++ s dest))
  simp only [Action.perform, Function.update_of_ne hne, Function.update_self,
    Function.update_comm hne.symm, Function.update_idem] at hp
  have hr := Code.Runs.seq hs hp
  simpa [emitUnary, scanOnes, unary, List.reverse_append, List.append_assoc] using hr

/-- Reverse the accumulated payload onto the output, then prefix the unary
equation count and the success bit. -/
private def writeResult (rev total out : K) : Code K :=
  .seq (moveStack rev out)
    (.seq (.action (.push out false))
      (.seq (moveStack total out) (.action (.push out true))))

private theorem writeResult_run (rev total out : K)
    (hrt : rev ≠ total) (hro : rev ≠ out) (hto : total ≠ out)
    (s : Store K) (payload : Word) (n : Nat)
    (hrev : s rev = payload.reverse) (htotal : s total = List.replicate n true)
    (hout : s out = []) :
    (writeResult rev total out).Runs s
      (Function.update (Function.update (Function.update s rev []) total []) out
        (true :: (unary n ++ payload))) (2 * payload.length + 2 * n + 4) := by
  let a := Function.update (Function.update s rev []) out payload
  have h₁ := moveStack_run rev out hro s
  rw [hrev, hout] at h₁
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₁
  change (moveStack rev out).Runs s a (2 * payload.length + 1) at h₁
  let b := Function.update (Function.update s rev []) out (false :: payload)
  have h₂ : (Code.action (.push out false)).Runs a b 1 := by
    simpa [Action.perform, a, b] using Code.Runs.action (.push out false) a
  have hbt : b total = List.replicate n true := by
    simp [b, hto, Ne.symm hrt, htotal]
  have hbo : b out = false :: payload := by simp [b]
  have h₃ := moveStack_run total out hto b
  rw [hbt, hbo] at h₃
  simp only [List.length_replicate, List.reverse_replicate] at h₃
  let c := Function.update (Function.update (Function.update s rev []) total []) out
    (unary n ++ payload)
  have hc : Function.update (Function.update b total []) out
        (List.replicate n true ++ false :: payload) = c := by
    simp only [b, c, unary, List.append_assoc, List.singleton_append]
    rw [Function.update_comm hto.symm, Function.update_idem]
  rw [hc] at h₃
  have h₄ := Code.Runs.action (.push out true) c
  simp only [Action.perform, c, Function.update_self, Function.update_idem] at h₄
  have hr := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))
  have he : 2 * payload.length + 1 + (1 + (2 * n + 1 + 1)) =
      2 * payload.length + 2 * n + 4 := by omega
  rw [← he]
  exact hr

end StackProgram

namespace StackProgram

section EquationFill

private inductive FillRegister
  | labels | bits | coefficients | emitted
  deriving DecidableEq

private def fillFrame (labels bits coefficients emitted : Word) : FillRegister → Word
  | .labels => labels
  | .bits => bits
  | .coefficients => coefficients
  | .emitted => emitted

private theorem fillFrame_update (l b c e : Word) (i : FillRegister) (w : Word) :
    Function.update (fillFrame l b c e) i w =
      match i with
      | .labels => fillFrame w b c e
      | .bits => fillFrame l w c e
      | .coefficients => fillFrame l b w e
      | .emitted => fillFrame l b c w := by
  cases i <;> funext j <;> cases j <;> rfl

variable {K : Type} [DecidableEq K] (reg : FillRegister ↪ K) (base : Store K)

private noncomputable abbrev fillStore (labels bits coefficients emitted : Word) : Store K :=
  withFrame reg base (fillFrame labels bits coefficients emitted)

private theorem fillLabel (l b c e : Word) :
    fillStore reg base l b c e (reg .labels) = l :=
  withFrame_get reg reg.injective base (fillFrame l b c e) .labels

private theorem fillBit (l b c e : Word) :
    fillStore reg base l b c e (reg .bits) = b :=
  withFrame_get reg reg.injective base (fillFrame l b c e) .bits

private theorem fillCoef (l b c e : Word) :
    fillStore reg base l b c e (reg .coefficients) = c :=
  withFrame_get reg reg.injective base (fillFrame l b c e) .coefficients

private theorem fillOut (l b c e : Word) :
    fillStore reg base l b c e (reg .emitted) = e :=
  withFrame_get reg reg.injective base (fillFrame l b c e) .emitted

private theorem fillUpdate (l b c e : Word) (i : FillRegister) (w : Word) :
    Function.update (fillStore reg base l b c e) (reg i) w =
      match i with
      | .labels => fillStore reg base w b c e
      | .bits => fillStore reg base l w c e
      | .coefficients => fillStore reg base l b w e
      | .emitted => fillStore reg base l b c w := by
  rw [withFrame_update reg reg.injective, fillFrame_update]
  cases i <;> rfl

/-- Output and remaining coefficients for one labelled mask position. -/
private def fillCell (prime : Nat) (cell : Nat × Bool) (cs : List Nat) : Word × List Nat :=
  if cell.1 = prime then
    if cell.2 then (cs.head?.elim [] unary, cs.tail) else ([false], cs)
  else ([], cs)

private def fillCells (prime : Nat) : List (Nat × Bool) → List Nat → Word × List Nat
  | [], cs => ([], cs)
  | cell :: cells, cs =>
    let first := fillCell prime cell cs
    let rest := fillCells prime cells first.2
    (first.1 ++ rest.1, rest.2)

private def emitMatching : Code K :=
  .test (reg .bits) (· == some true)
    (.test (reg .coefficients) Option.isSome
      (emitUnary (reg .coefficients) (reg .emitted)) (.action .skip))
    (.action (.push (reg .emitted) false))

private def fillStep (prime : Nat) : Code K :=
  .seq (onUnary (reg .labels) (emitMatching reg) (.action .skip) prime)
    (.action (.pop (reg .bits)))

private def fillEquationBlock (prime : Nat) : Code K :=
  .loop (reg .bits) Option.isSome (fillStep reg prime)

private theorem emitMatching_run (l : Word) (b : Bool) (bs : Word)
    (cs : List Nat) (e : Word) :
    let first := fillCell 0 (0, b) cs
    ∃ cost ≤ 2 * ((cs.flatMap unary).length - (first.2.flatMap unary).length) + 3,
      (emitMatching reg).Runs
        (fillStore reg base l (b :: bs) (cs.flatMap unary) e)
        (fillStore reg base l (b :: bs) (first.2.flatMap unary) (first.1.reverse ++ e)) cost := by
  cases b with
  | false =>
    refine ⟨2, by simp [fillCell], ?_⟩
    have hr := Code.Runs.action (.push (reg .emitted) false)
      (fillStore reg base l (false :: bs) (cs.flatMap unary) e)
    simp only [Action.perform, fillOut, fillUpdate] at hr
    simpa [emitMatching, fillCell] using
      (Code.Runs.no (a := .test (reg .coefficients) Option.isSome
        (emitUnary (reg .coefficients) (reg .emitted)) (.action .skip))
        (by simp [fillBit]) hr)
  | true =>
    cases cs with
    | nil =>
      refine ⟨3, ?_, ?_⟩
      · simp [fillCell]
      · let s := fillStore reg base l (true :: bs) [] e
        have hh := Code.Runs.no
          (k := reg .coefficients) (f := Option.isSome)
          (a := emitUnary (reg .coefficients) (reg .emitted))
          (by simp [s, fillCoef]) (Code.Runs.action .skip s)
        have hr := Code.Runs.yes
          (k := reg .bits) (f := fun bit => bit == some true)
          (b := .action (.push (reg .emitted) false))
          (by simp [s, fillBit]) hh
        simpa [s, emitMatching, fillCell, Action.perform] using hr
    | cons c cs =>
      let s := fillStore reg base l (true :: bs) (unary c ++ cs.flatMap unary) e
      have hu := emitUnary_run (reg .coefficients) (reg .emitted)
        (reg.injective.ne (by decide)) s c (cs.flatMap unary)
      simp only [s, fillUpdate, fillOut] at hu
      have hm : (s (reg .coefficients)).head?.isSome = true := by
        simp only [s, fillCoef]
        cases c <;> simp [unary, List.replicate_succ]
      have hr := Code.Runs.yes
        (b := .action (.push (reg .emitted) false))
        (k := reg .bits) (f := fun bit => bit == some true)
        (by simp [s, fillBit]) (Code.Runs.yes (b := .action .skip) hm hu)
      refine ⟨1 + (1 + (2 * c + 2)), ?_, ?_⟩
      · simp [fillCell, unary]
        omega
      · simpa [s, emitMatching, fillCell] using hr

private theorem fillStep_run (prime q : Nat) (b : Bool) (l bs : Word)
    (cs : List Nat) (e : Word) :
    let first := fillCell prime (q, b) cs
    ∃ cost ≤ 2 * q + 7 + 2 * ((cs.flatMap unary).length - (first.2.flatMap unary).length),
      (fillStep reg prime).Runs
        (fillStore reg base (unary q ++ l) (b :: bs) (cs.flatMap unary) e)
        (fillStore reg base l bs (first.2.flatMap unary) (first.1.reverse ++ e)) cost := by
  let first := fillCell prime (q, b) cs
  let s := fillStore reg base l (b :: bs) (cs.flatMap unary) e
  let t := fillStore reg base l (b :: bs) (first.2.flatMap unary) (first.1.reverse ++ e)
  have hcond : ∃ n ≤ 2 * ((cs.flatMap unary).length - (first.2.flatMap unary).length) + 3,
      (if q = prime then emitMatching reg else Code.action .skip).Runs s t n := by
    by_cases h : q = prime
    · simpa [s, t, first, fillCell, h] using emitMatching_run reg base l b bs cs e
    · refine ⟨1, by omega, ?_⟩
      simpa [h, s, t, first, fillCell, Action.perform] using Code.Runs.action (.skip : Action K) s
  obtain ⟨n, hn, hr⟩ := hcond
  have hs₀ : Function.update s (reg .labels) l = s := by
    simp [s, fillUpdate]
  have hs₁ : Function.update s (reg .labels) (unary q ++ l) =
      fillStore reg base (unary q ++ l) (b :: bs) (cs.flatMap unary) e := by
    simp [s, fillUpdate]
  have hr' : (if q = prime then emitMatching reg else Code.action .skip).Runs
      (Function.update s (reg .labels) l) t n := by
    rw [hs₀]
    exact hr
  obtain ⟨j, hj, hrun⟩ :=
    onUnary_run (reg .labels) (emitMatching reg) (.action .skip) s t prime q l n hr' 
  rw [hs₁] at hrun
  have hpop := Code.Runs.action (.pop (reg .bits)) t
  simp only [t, Action.perform, fillBit, List.tail_cons, fillUpdate] at hpop
  refine ⟨j + 1, ?_, Code.Runs.seq hrun hpop⟩
  change j + 1 ≤ 2 * q + 7 + 2 * ((cs.flatMap unary).length - (first.2.flatMap unary).length)
  omega

private theorem fillCell_remaining_length (prime : Nat) (cell : Nat × Bool) (cs : List Nat) :
    ((fillCell prime cell cs).2.flatMap unary).length ≤ (cs.flatMap unary).length := by
  obtain ⟨q, b⟩ := cell
  cases b <;> cases cs <;> simp [fillCell] <;> split <;> simp <;> omega

private theorem fillCells_remaining_length (prime : Nat) (cells : List (Nat × Bool)) (cs : List Nat) :
    ((fillCells prime cells cs).2.flatMap unary).length ≤ (cs.flatMap unary).length := by
  induction cells generalizing cs with
  | nil => rfl
  | cons cell cells ih =>
    exact (ih (fillCell prime cell cs).2).trans (fillCell_remaining_length prime cell cs)

private theorem fillEquationBlock_run (prime : Nat) (cells : List (Nat × Bool)) (cs : List Nat) (e : Word) :
    let l := (cells.map Prod.fst).flatMap unary
    let result := fillCells prime cells cs
    ∃ cost ≤ 2 * l.length + 9 * cells.length +
          2 * ((cs.flatMap unary).length - (result.2.flatMap unary).length) + 1,
      (fillEquationBlock reg prime).Runs
        (fillStore reg base l (cells.map Prod.snd) (cs.flatMap unary) e)
        (fillStore reg base [] [] (result.2.flatMap unary) (result.1.reverse ++ e)) cost := by
  induction cells generalizing cs e with
  | nil =>
    refine ⟨1, by simp [fillCells], ?_⟩
    simpa only [List.map_nil, List.flatMap_nil, fillCells, fillEquationBlock, List.reverse_nil, List.nil_append] using
      (Code.Runs.stop (k := reg .bits) (f := Option.isSome) (body := fillStep reg prime)
        (s := fillStore reg base [] [] (cs.flatMap unary) e) (by simp [fillBit]))
  | cons cell cells ih =>
    obtain ⟨q, b⟩ := cell
    let l := (cells.map Prod.fst).flatMap unary
    let bs := cells.map Prod.snd
    let first := fillCell prime (q, b) cs
    let s := fillStore reg base (unary q ++ l) (b :: bs) (cs.flatMap unary) e
    obtain ⟨j, hj, hstep⟩ := fillStep_run reg base prime q b l bs cs e
    obtain ⟨n, hn, hloop⟩ := ih first.2 (first.1.reverse ++ e)
    have hstart : (s (reg .bits)).head?.isSome = true := by simp [s, fillBit]
    have hr := Code.Runs.again hstart hstep hloop
    refine ⟨1 + j + n, ?_, ?_⟩
    · have hlen₁ := fillCell_remaining_length prime (q, b) cs
      have hlen₂ := fillCells_remaining_length prime cells first.2
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
        fillCells, unary, List.length_replicate, List.length_singleton]
      change _ ≤ 2 * ((q + 1) + l.length) + 9 * (cells.length + 1) +
        2 * ((cs.flatMap unary).length -
          ((fillCells prime cells first.2).2.flatMap unary).length) + 1
      change _ ≤ 2 * l.length + 9 * cells.length +
        2 * ((first.2.flatMap unary).length -
          ((fillCells prime cells first.2).2.flatMap unary).length) + 1 at hn
      change j ≤ 2 * q + 7 + 2 * ((cs.flatMap unary).length - (first.2.flatMap unary).length) at hj
      change (first.2.flatMap unary).length ≤ (cs.flatMap unary).length at hlen₁
      omega
    · simpa only [fillEquationBlock, List.map_cons, List.flatMap_cons, s, l, bs, first,
        fillCells, List.reverse_append, List.append_assoc] using hr


end EquationFill

end StackProgram

namespace StackProgram

open LocalTableDictionary

private theorem fillCells_of_expandCoefficients (p : Nat) (cells : List (Nat × Bool))
    (cs ds : List Nat)
    (h : expandCoefficients ((cells.filter (fun cell => cell.1 == p)).map Prod.snd) cs = some ds) :
    fillCells p cells cs = (ds.flatMap unary, []) := by
  induction cells generalizing cs ds with
  | nil =>
    cases cs with
    | nil =>
      have he : [] = ds := Option.some.inj h
      subst ds
      rfl
    | cons c cs => contradiction
  | cons cell cells ih =>
    obtain ⟨q, b⟩ := cell
    by_cases he : q = p
    · subst q
      cases b with
      | false =>
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, Prod.snd,
          expandCoefficients, Option.map_eq_some_iff] at h
        obtain ⟨es, h, rfl⟩ := h
        simp [fillCells, fillCell, ih cs es h, unary]
      | true =>
        cases cs with
        | nil => simp [expandCoefficients] at h
        | cons c cs =>
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
            Prod.snd, expandCoefficients, Option.map_eq_some_iff] at h
          obtain ⟨es, h, rfl⟩ := h
          simp [fillCells, fillCell, ih cs es h]
    · have hn : (q == p) = false := beq_eq_false_iff_ne.mpr he
      simp only [List.filter_cons, Prod.fst, hn, Bool.false_eq_true, ↓reduceIte] at h
      simpa [fillCells, fillCell, he] using ih cs ds h

/-- Serialize one valid local descriptor using the same per-cell scan as the writer. -/
private def fillEquationWord (cells : List (Nat × Bool)) : LocalEquationCode → Word
  | .constant b => [false, b]
  | .linear prime rhs cs => true :: (unary prime ++ unary rhs ++ (fillCells prime cells cs).1)

private theorem fillEquationWord_of_extend (labels : List Nat) (bits : Word)
    (e : LocalEquationCode) (out : Word)
    (h : e.extend (blockBits labels bits) = some out) :
    fillEquationWord (labels.zip bits) e = out := by
  cases e with
  | constant b => exact Option.some.inj h
  | linear prime rhs cs =>
    simp only [LocalEquationCode.extend, blockBits, Option.map_eq_some_iff] at h
    obtain ⟨ds, hds, rfl⟩ := h
    simp only [fillEquationWord, fillCells_of_expandCoefficients prime _ cs ds hds]

private theorem fillEquationWord_correct {P : PrimeSpace} (s : Finset P.Coordinate)
    (e : Equation (projectionSpace P s)) :
    fillEquationWord ((scalarLabels P).zip (encodeSelected P s)) (LocalEquationCode.ofEquation e) =
      encodeEquation (extendEquation s e) :=
  fillEquationWord_of_extend _ _ _ _ (LocalEquationCode.extend_correct s e)

private theorem fillLocalCodes_correct {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) :
    let hvalid : validArity (projectionSpace P T.selected) m :=
      (selectLinear ⟨P, hP⟩ T.selected).validArity
    let hbound : Fintype.card (projectionSpace P T.selected).Coordinate ≤ k :=
      (selectedCoordinateCount T.selected).trans_le hT
    (localCodes (T.rows.toFinset.map (localPointEquiv hvalid hbound).toEmbedding)).map
        (fillEquationWord ((scalarLabels P).zip (encodeSelected P T.selected))) =
      (finiteRowEquations T.rows.toFinset).map fun e =>
        encodeEquation (extendEquation T.selected e) := by
  dsimp only
  rw [localCodes_indexLocalSpace]
  simp [localCodes, List.map_map, Function.comp_def, fillEquationWord_correct]

end StackProgram

namespace StackProgram

open LocalTableDictionary

private theorem scopeScanOf_equations {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) :
    let r := scopeScanOf hP T hT
    (localCodes r.rows.toFinset).map (fillEquationWord ((scalarLabels P).zip r.mask)) =
      (finiteRowEquations T.rows.toFinset).map fun e =>
        encodeEquation (extendEquation T.selected e) := by
  let ha := (selectLinear ⟨P, hP⟩ T.selected).validArity
  let hb : Fintype.card (projectionSpace P T.selected).Coordinate ≤ k :=
    (selectedCoordinateCount T.selected).trans_le hT
  let E := localPointEquiv ha hb
  change (localCodes (T.rows.map E).toFinset).map
    (fillEquationWord ((scalarLabels P).zip (encodeSelected P T.selected))) = _
  have hs : (T.rows.map E).toFinset = T.rows.toFinset.map E.toEmbedding := by
    ext p
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
  rw [hs]
  exact fillLocalCodes_correct hP T hT

end StackProgram

namespace LocalTableDictionary

/-- Number of descriptors plus total bits of their local codes. -/
private def localCodeListSize (codes : List LocalEquationCode) : Nat :=
  codes.length + (codes.map fun e => e.word.length).sum

/-- A constant bound over all fixed local shapes and presence masks. -/
noncomputable def localCodeSizeBound (m k : Nat) : Nat :=
  letI : Fintype (BoundedLocalSpace m k) := Fintype.ofFinite _
  (Finset.univ : Finset (LocalTableIndex m k)).sup fun r => localCodeListSize (localCodes r.2)

theorem localCodeListSize_le {m k : Nat} (P : BoundedLocalSpace m k) (rows : Finset P.val.Point) :
    localCodeListSize (localCodes rows) ≤ localCodeSizeBound m k := by
  classical
  let : Fintype (BoundedLocalSpace m k) := Fintype.ofFinite _
  exact Finset.le_sup
    (s := (Finset.univ : Finset (LocalTableIndex m k)))
    (f := fun r => localCodeListSize (localCodes r.2))
    (b := ⟨P, rows⟩) (Finset.mem_univ _)

end LocalTableDictionary

namespace StackProgram

open LocalTableDictionary

section EquationWriter

private inductive WriterRegister
  | labels | mask | scanLabels | scanBits | coefficients | temporary | reverse | total
  deriving DecidableEq

private def writerFrame (l b sl sb cs t e n : Word) : WriterRegister → Word
  | .labels => l
  | .mask => b
  | .scanLabels => sl
  | .scanBits => sb
  | .coefficients => cs
  | .temporary => t
  | .reverse => e
  | .total => n

private theorem writerFrame_update (l b sl sb cs t e n : Word) (i : WriterRegister) (w : Word) :
    Function.update (writerFrame l b sl sb cs t e n) i w =
      match i with
      | .labels => writerFrame w b sl sb cs t e n
      | .mask => writerFrame l w sl sb cs t e n
      | .scanLabels => writerFrame l b w sb cs t e n
      | .scanBits => writerFrame l b sl w cs t e n
      | .coefficients => writerFrame l b sl sb w t e n
      | .temporary => writerFrame l b sl sb cs w e n
      | .reverse => writerFrame l b sl sb cs t w n
      | .total => writerFrame l b sl sb cs t e w := by
  cases i <;> funext j <;> cases j <;> rfl

private def fillSlot : FillRegister ↪ WriterRegister where
  toFun
    | .labels => .scanLabels
    | .bits => .scanBits
    | .coefficients => .coefficients
    | .emitted => .reverse
  inj' a b h := by cases a <;> cases b <;> first | rfl | contradiction

variable {K : Type} [DecidableEq K] (reg : WriterRegister ↪ K) (base : Store K)

private abbrev writerFill := fillSlot.trans reg

private noncomputable abbrev writerStore (l b sl sb cs e n : Word) :=
  withFrame reg base (writerFrame l b sl sb cs [] e n)

private noncomputable abbrev writerReady (l b e n : Word) :=
  writerStore reg base l b [] [] [] e n

private theorem writerGet (l b sl sb cs e n : Word) (i : WriterRegister) :
    writerStore reg base l b sl sb cs e n (reg i) = writerFrame l b sl sb cs [] e n i :=
  withFrame_get reg reg.injective base _ i

private theorem writerUpdate (l b sl sb cs e n : Word) (i : WriterRegister) (w : Word) :
    Function.update (writerStore reg base l b sl sb cs e n) (reg i) w =
      withFrame reg base (Function.update (writerFrame l b sl sb cs [] e n) i w) :=
  withFrame_update reg reg.injective base _ i w

private theorem fillWriterStore (l b sl sb cs e n l' b' cs' e' : Word) :
    fillStore (writerFill reg) (writerStore reg base l b sl sb cs e n) l' b' cs' e' =
      writerStore reg base l b l' b' cs' e' n := by
  funext k
  by_cases h : ∃ i, reg i = k
  · obtain ⟨i, rfl⟩ := h
    have outside (i : WriterRegister) (hi : ∀ j, fillSlot j ≠ i) :
        ¬ ∃ j, writerFill reg j = reg i := by
      rintro ⟨j, hj⟩
      exact hi j (reg.injective hj)
    cases i with
    | labels =>
      rw [show fillStore (writerFill reg) (writerStore reg base l b sl sb cs e n) l' b' cs' e'
        (reg .labels) = writerStore reg base l b sl sb cs e n (reg .labels) from by
          exact dite_eq_right (outside .labels (by intro j; cases j <;> decide))]
      simp [writerGet, writerFrame]
    | mask =>
      rw [show fillStore (writerFill reg) (writerStore reg base l b sl sb cs e n) l' b' cs' e'
        (reg .mask) = writerStore reg base l b sl sb cs e n (reg .mask) from by
          exact dite_eq_right (outside .mask (by intro j; cases j <;> decide))]
      simp [writerGet, writerFrame]
    | scanLabels =>
      change fillStore (writerFill reg) _ _ _ _ _ ((writerFill reg) .labels) = _
      rw [fillLabel, writerGet]
      rfl
    | scanBits =>
      change fillStore (writerFill reg) _ _ _ _ _ ((writerFill reg) .bits) = _
      rw [fillBit, writerGet]
      rfl
    | coefficients =>
      change fillStore (writerFill reg) _ _ _ _ _ ((writerFill reg) .coefficients) = _
      rw [fillCoef, writerGet]
      rfl
    | temporary =>
      rw [show fillStore (writerFill reg) (writerStore reg base l b sl sb cs e n) l' b' cs' e'
        (reg .temporary) = writerStore reg base l b sl sb cs e n (reg .temporary) from by
          exact dite_eq_right (outside .temporary (by intro j; cases j <;> decide))]
      simp [writerGet, writerFrame]
    | reverse =>
      change fillStore (writerFill reg) _ _ _ _ _ ((writerFill reg) .emitted) = _
      rw [fillOut, writerGet]
      rfl
    | total =>
      rw [show fillStore (writerFill reg) (writerStore reg base l b sl sb cs e n) l' b' cs' e'
        (reg .total) = writerStore reg base l b sl sb cs e n (reg .total) from by
          exact dite_eq_right (outside .total (by intro j; cases j <;> decide))]
      simp [writerGet, writerFrame]
  · have ht : ¬ ∃ i, writerFill reg i = k := fun ⟨i, hi⟩ => h ⟨fillSlot i, hi⟩
    rw [show fillStore (writerFill reg) (writerStore reg base l b sl sb cs e n) l' b' cs' e' k =
      writerStore reg base l b sl sb cs e n k from by exact dite_eq_right ht]
    simp [withFrame, h]

private def equationWord (ps : List Nat) (bits : Word) : LocalEquationCode → Word
  | .constant b => [false, b]
  | .linear p rhs cs =>
    true :: (unary p ++ unary rhs ++ (fillCells p (ps.zip bits) cs).1)

private def writeLinear (p rhs : Nat) (cs : List Nat) : Code K :=
  .seq (copyStack (reg .labels) (reg .scanLabels) (reg .temporary))
    (.seq (copyStack (reg .mask) (reg .scanBits) (reg .temporary))
      (.seq (pushWord (reg .coefficients) (cs.flatMap unary).reverse)
        (.seq (pushWord (reg .reverse) (true :: (unary p ++ unary rhs)))
          (.seq (fillEquationBlock (writerFill reg) p) (clearStack (reg .coefficients))))))

private def writeEquation (d : LocalEquationCode) : Code K :=
  .seq
    (match d with
    | .constant b => pushWord (reg .reverse) [false, b]
    | .linear p rhs cs => writeLinear reg p rhs cs)
    (.action (.push (reg .total) true))

private theorem writeEquation_run (ps : List Nat) (bits out cnt : Word)
    (hbits : ps.length = bits.length) (d : LocalEquationCode) :
    ∃ cost ≤ 30 * (ps.flatMap unary).length + 10 * d.word.length + 30,
      (writeEquation reg d).Runs (writerReady reg base (ps.flatMap unary) bits out cnt)
        (writerReady reg base (ps.flatMap unary) bits ((equationWord ps bits d).reverse ++ out)
          (true :: cnt)) cost := by
  let ls := ps.flatMap unary
  have ht (e : Word) :
      (Code.action (.push (reg .total) true)).Runs (writerReady reg base ls bits e cnt)
        (writerReady reg base ls bits e (true :: cnt)) 1 := by
    simpa only [Action.perform, writerGet, writerFrame, writerUpdate, writerFrame_update] using
      Code.Runs.action (.push (reg .total) true) (writerReady reg base ls bits e cnt)
  cases d with
  | constant b =>
    have hp := pushWord_run (reg .reverse) [false, b] (writerReady reg base ls bits out cnt)
    simp only [writerGet, writerFrame, writerUpdate, writerFrame_update] at hp
    exact ⟨4, by omega, Code.Runs.seq hp (ht _)⟩
  | linear p rhs cs =>
    let cf := cs.flatMap unary
    let startBits : Word := true :: (unary p ++ unary rhs)
    let cells := ps.zip bits
    let r := fillCells p cells cs
    let e := startBits.reverse ++ out
    let s₀ := writerReady reg base ls bits out cnt
    let s₁ := writerStore reg base ls bits ls [] [] out cnt
    let s₂ := writerStore reg base ls bits ls bits [] out cnt
    let s₃ := writerStore reg base ls bits ls bits cf out cnt
    let s₄ := writerStore reg base ls bits ls bits cf e cnt
    let s₅ := writerStore reg base ls bits [] [] (r.2.flatMap unary) (r.1.reverse ++ e) cnt
    let s₆ := writerReady reg base ls bits (r.1.reverse ++ e) cnt
    have hh₁ : (copyStack (reg .labels) (reg .scanLabels) (reg .temporary)).Runs s₀ s₁
        (6 * ls.length + 2) := by
      have h := copyStack_run (reg .labels) (reg .scanLabels) (reg .temporary)
        (reg.injective.ne (by decide)) (reg.injective.ne (by decide)) (reg.injective.ne (by decide))
        s₀ (by simp [s₀, writerGet, writerFrame])
      simpa [s₀, s₁, writerGet, writerFrame, writerUpdate, writerFrame_update] using h
    have hh₂ : (copyStack (reg .mask) (reg .scanBits) (reg .temporary)).Runs s₁ s₂
        (6 * bits.length + 2) := by
      have h := copyStack_run (reg .mask) (reg .scanBits) (reg .temporary)
        (reg.injective.ne (by decide)) (reg.injective.ne (by decide)) (reg.injective.ne (by decide))
        s₁ (by simp [s₁, writerGet, writerFrame])
      simpa [s₁, s₂, writerGet, writerFrame, writerUpdate, writerFrame_update] using h
    have hh₃ : (pushWord (reg .coefficients) cf.reverse).Runs s₂ s₃ (cf.length + 1) := by
      have h := pushWord_run (reg .coefficients) cf.reverse s₂
      simpa [s₂, s₃, writerGet, writerFrame, writerUpdate, writerFrame_update] using h
    have hh₄ : (pushWord (reg .reverse) startBits).Runs s₃ s₄ (startBits.length + 1) := by
      have h := pushWord_run (reg .reverse) startBits s₃
      simpa [s₃, s₄, e, writerGet, writerFrame, writerUpdate, writerFrame_update] using h
    have hc₁ : cells.map Prod.fst = ps := List.map_fst_zip hbits.le
    have hc₂ : cells.map Prod.snd = bits := List.map_snd_zip hbits.ge
    obtain ⟨j, hj, hh₅⟩ := fillEquationBlock_run (writerFill reg) s₄ p cells cs e
    change _ ≤ 2 * ((cells.map Prod.fst).flatMap unary).length + 9 * cells.length +
      2 * (cf.length - (r.2.flatMap unary).length) + 1 at hj
    rw [hc₁] at hj
    simp only [hc₁, hc₂, s₄, fillWriterStore] at hh₅
    change (fillEquationBlock (writerFill reg) p).Runs s₄ s₅ j at hh₅
    have hh₆ : (clearStack (reg .coefficients)).Runs s₅ s₆ (2 * (r.2.flatMap unary).length + 1) := by
      have h := clearStack_run (reg .coefficients) s₅
      simpa [s₅, s₆, writerGet, writerFrame, writerUpdate, writerFrame_update] using h
    have hh := Code.Runs.seq
      (Code.Runs.seq hh₁ (Code.Runs.seq hh₂ (Code.Runs.seq hh₃
        (Code.Runs.seq hh₄ (Code.Runs.seq hh₅ hh₆))))) (ht (r.1.reverse ++ e))
    refine ⟨(6 * ls.length + 2 +
        (6 * bits.length + 2 + (cf.length + 1 +
          (startBits.length + 1 + (j + (2 * (r.2.flatMap unary).length + 1)))))) + 1, ?_, ?_⟩
    · have hlabel : ∀ xs : List Nat, xs.length ≤ (xs.flatMap unary).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons q xs ih =>
          simp only [List.flatMap_cons, List.length_append, unary, List.length_replicate,
            List.length_singleton, List.length_cons] at *
          omega
      have hg : bits.length ≤ ls.length := hbits.symm.le.trans (hlabel ps)
      have hlen : cells.length = bits.length := by simp [cells, hbits]
      have hcode : (LocalEquationCode.linear p rhs cs).word.length = startBits.length + cf.length := by
        simp [LocalEquationCode.word, startBits, cf]
        omega
      have hrest := fillCells_remaining_length p cells cs
      change (r.2.flatMap unary).length ≤ cf.length at hrest
      change _ ≤ 2 * ls.length + 9 * cells.length + 2 * (cf.length - (r.2.flatMap unary).length) + 1 at hj
      change _ ≤ 30 * ls.length + 10 * (LocalEquationCode.linear p rhs cs).word.length + 30
      rw [hcode]
      omega
    · have he : equationWord ps bits (.linear p rhs cs) = startBits ++ r.1 := by
        simp [equationWord, startBits, r, cells, List.append_assoc]
      rw [he, List.reverse_append, List.append_assoc]
      exact hh

private def writeEquations : List LocalEquationCode → Code K
  | [] => .action .skip
  | d :: ds => .seq (writeEquation reg d) (writeEquations ds)

private def equationCosts (labelSize : Nat) (ds : List LocalEquationCode) : Nat :=
  (ds.map fun d => 30 * labelSize + 10 * d.word.length + 30).sum

private theorem equationCosts_eq (labelSize : Nat) (ds : List LocalEquationCode) :
    equationCosts labelSize ds =
      (30 * labelSize + 30) * ds.length + 10 * (ds.map fun d => d.word.length).sum := by
  induction ds with
  | nil => simp [equationCosts]
  | cons d ds ih =>
    simp only [equationCosts, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_succ, Nat.mul_add] at *
    omega

private theorem writeEquations_run (ps : List Nat) (bits out count : Word)
    (hbits : ps.length = bits.length) (ds : List LocalEquationCode) :
    ∃ cost ≤ equationCosts (ps.flatMap unary).length ds + 1,
      (writeEquations reg ds).Runs (writerReady reg base (ps.flatMap unary) bits out count)
        (writerReady reg base (ps.flatMap unary) bits
          ((ds.flatMap (equationWord ps bits)).reverse ++ out)
          (List.replicate ds.length true ++ count)) cost := by
  induction ds generalizing out count with
  | nil =>
    refine ⟨1, by simp [equationCosts], ?_⟩
    simpa [writeEquations, Action.perform] using
      Code.Runs.action (.skip : Action K) (writerReady reg base (ps.flatMap unary) bits out count)
  | cons d ds ih =>
    obtain ⟨j, hj, hrun⟩ := writeEquation_run reg base ps bits out count hbits d
    obtain ⟨n, hn, hs⟩ := ih ((equationWord ps bits d).reverse ++ out) (true :: count)
    refine ⟨j + n, ?_, ?_⟩
    · simp only [equationCosts, List.map_cons, List.sum_cons] at hn ⊢
      omega
    · have hc : List.replicate ds.length true ++ true :: count =
          List.replicate (ds.length + 1) true ++ count := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      simpa [writeEquations, List.reverse_append, List.append_assoc, hc] using Code.Runs.seq hrun hs

end EquationWriter
end StackProgram

namespace StackProgram

section PresenceDispatch

variable {α K : Type} [DecidableEq α] [DecidableEq K]

/-- A finite decision tree on the row-presence registers for a local shape. -/
private def selectPresent (slot : α → K) (action : Finset α → Code K) :
    List α → Finset α → Code K
  | [], acc => action acc
  | a :: as, acc => .test (slot a) Option.isSome
      (selectPresent slot action as (insert a acc)) (selectPresent slot action as acc)

private theorem selectPresent_run (slot : α → K) (action : Finset α → Code K)
    (keys : List α) (acc present : Finset α) (s t : Store K) (n : Nat)
    (hmark : ∀ a, s (slot a) = if a ∈ present then [true] else [])
    (hrun : (action (acc ∪ (keys.filter (· ∈ present)).toFinset)).Runs s t n) :
    (selectPresent slot action keys acc).Runs s t (keys.length + n) := by
  induction keys generalizing acc with
  | nil => simpa [selectPresent] using hrun
  | cons a as ih =>
    by_cases hm : a ∈ present
    · have he : acc ∪ ((a :: as).filter (· ∈ present)).toFinset =
          insert a acc ∪ (as.filter (· ∈ present)).toFinset := by
        ext b
        simp [hm, or_left_comm]
      rw [he] at hrun
      simpa [selectPresent, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Code.Runs.yes (b := selectPresent slot action as acc)
          (by simp [hmark a, hm]) (ih (insert a acc) hrun)
    · have he : acc ∪ ((a :: as).filter (· ∈ present)).toFinset =
          acc ∪ (as.filter (· ∈ present)).toFinset := by simp [hm]
      rw [he] at hrun
      simpa [selectPresent, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        Code.Runs.no (a := selectPresent slot action as (insert a acc))
          (by simp [hmark a, hm]) (ih acc hrun)

private noncomputable def selectRowSet [Fintype α] (slot : α → K) (action : Finset α → Code K) : Code K :=
  selectPresent slot action (Finset.univ : Finset α).toList ∅

private theorem selectRowSet_run [Fintype α] (slot : α → K) (action : Finset α → Code K)
    (present : Finset α) (s t : Store K) (n : Nat)
    (hmark : ∀ a, s (slot a) = if a ∈ present then [true] else [])
    (hrun : (action present).Runs s t n) :
    (selectRowSet slot action).Runs s t (Fintype.card α + n) := by
  have he : ∅ ∪ (((Finset.univ : Finset α).toList).filter (· ∈ present)).toFinset = present := by
    ext a
    simp
  have h := selectPresent_run slot action (Finset.univ : Finset α).toList ∅ present s t n hmark
  rw [he] at h
  simpa [selectRowSet] using h hrun

end PresenceDispatch

end StackProgram


namespace StackProgram

variable {K : Type} [DecidableEq K]

private def finishedRequest (input error rev total : K) (s : Store K) : Word :=
  if (s error).head?.isSome then [] else
    if (s input).head?.isSome then [] else
      true :: (unary (s total).length ++ (s rev).reverse)

/-- Reject malformed requests and those with a trailing suffix. Serialize
the accumulated equations on success and leave only the result stack. -/
private def finishRequest (input error rev total out : K) (keys : List K) : Code K :=
  .seq (.test error Option.isSome (.action .skip)
    (.test input Option.isSome (.action .skip) (writeResult rev total out))) (clearKeys keys)

private theorem finishRequest_run (input error rev total out : K) (keys : List K)
    (hrt : rev ≠ total) (hro : rev ≠ out) (hto : total ≠ out)
    (hkeys : ∀ k : K, k ∈ keys ↔ k ≠ out)
    (s : Store K) (hcount : s error = [] → s input = [] →
      s total = List.replicate (s total).length true)
    (hnil : s out = []) (N : Nat) (hsize : ∀ k, (s k).length ≤ N) :
    ∃ steps ≤ 4 * N + 6 + ((2 * N + 1) * keys.length + 1),
      (finishRequest input error rev total out keys).Runs s
        (only out (finishedRequest input error rev total s)) steps := by
  let body := Code.test error Option.isSome (.action .skip)
    (.test input Option.isSome (.action .skip) (writeResult rev total out))
  have hbody : ∃ t steps, steps ≤ 4 * N + 6 ∧ body.Runs s t steps ∧
      (∀ k ≠ out, (t k).length ≤ N) ∧
      t out = finishedRequest input error rev total s := by
    cases he : (s error).head?.isSome with
    | true =>
      refine ⟨s, 2, by omega, ?_, fun k _ => hsize k, by simp [finishedRequest, he, hnil]⟩
      exact Code.Runs.yes he (Code.Runs.action .skip s)
    | false =>
      cases hi : (s input).head?.isSome with
      | true =>
        refine ⟨s, 3, by omega, ?_, fun k _ => hsize k, by simp [finishedRequest, he, hi, hnil]⟩
        exact Code.Runs.no he (Code.Runs.yes hi (Code.Runs.action .skip s))
      | false =>
        let payload := (s rev).reverse
        let n := (s total).length
        let t := Function.update (Function.update (Function.update s rev []) total []) out
          (true :: (unary n ++ payload))
        have het : s error = [] := by simpa using he
        have hit : s input = [] := by simpa using hi
        have hr : s rev = payload.reverse := by simp [payload]
        have hwrite := writeResult_run rev total out hrt hro hto s payload n
          hr (hcount het hit) hnil
        have hr := Code.Runs.no (a := .action .skip) he
          (Code.Runs.no (a := .action .skip) hi hwrite)
        refine ⟨t, 1 + (1 + (2 * payload.length + 2 * n + 4)), ?_, hr, ?_, ?_⟩
        · have hp : payload.length ≤ N := by simpa [payload] using hsize rev
          have ht := hsize total
          dsimp [n]
          omega
        · intro k hk
          by_cases hkt : k = total
          · subst k
            simp [t, hto]
          · by_cases hkr : k = rev
            · subst k
              simp [t, hro, hrt]
            · simpa [t, hk, hkt, hkr] using hsize k
        · simp [t, finishedRequest, he, hi, payload, n]
  obtain ⟨t, run, hrun, hr, hsize', hout⟩ := hbody
  obtain ⟨q, hq, hc⟩ := clearKeys_run keys t N (fun k hk => hsize' k ((hkeys k).mp hk))
  have hclean : withoutKeys keys t = only out (finishedRequest input error rev total s) := by
    funext j
    by_cases hj : j = out
    · subst j
      simp [withoutKeys, only, hkeys, hout]
    · simp [withoutKeys, only, hkeys, hj]
  rw [hclean] at hc
  exact ⟨run + q, by omega, Code.Runs.seq hr hc⟩

end StackProgram


namespace StackProgram

variable {K : Type} [DecidableEq K]

/-- A single stack action adds at most one bit to any stack. -/
private theorem Action.perform_length_le (a : Action K) (s : Store K) (k : K) :
    (a.perform s k).length ≤ (s k).length + 1 := by
  cases a with
  | skip => simp [Action.perform]
  | push j bit =>
    by_cases h : k = j <;> simp [Action.perform, h]
  | pop j =>
    by_cases h : k = j
    · subst k
      simp only [Action.perform, Function.update_self]
      cases s j <;> simp <;> omega
    · simp [Action.perform, h]
  | move j i =>
    cases hs : s j with
    | nil => simp [Action.perform, hs]
    | cons bit tail =>
      by_cases hk : k = i
      · subst k
        by_cases hij : i = j
        · subst i
          simp [Action.perform, hs]
        · simp [Action.perform, hs, hij]
      · by_cases hj : k = j
        · subst k
          simp [Action.perform, hs, hk]
          omega
        · simp [Action.perform, hs, hk, hj]

/-- Each stack remains bounded by its initial length plus the running time. -/
private theorem Code.Runs.length_le {c : Code K} {s t : Store K}
    {steps : Nat} (hr : c.Runs s t steps) (k : K) :
    (t k).length ≤ (s k).length + steps := by
  induction hr with
  | action a s => exact a.perform_length_le s k
  | seq _ _ ih₁ ih₂ => omega
  | yes _ _ ih => omega
  | no _ _ ih => omega
  | stop _ => omega
  | again _ _ _ ih₁ ih₂ => omega

end StackProgram

namespace StackProgram

variable {K : Type} [DecidableEq K]

private def scopeObservation (input error rev total : K) (s : Store K) :
    Option (Word × Nat × Word) :=
  if (s error).head?.isSome then none
  else some ((s rev).reverse, (s total).length, s input)

/-- The observable effect of parsing one scope is a counted list of encoded
equations, followed by the unread suffix. -/
private def appendScopeResult (parse : Reader (List Word)) :
    Option (Word × Nat × Word) → Option (Word × Nat × Word)
  | none => none
  | some (payload, count, w) =>
    (parse w).map fun (eqs, rest) => (payload ++ eqs.flatten, count + eqs.length, rest)

private def countedScopeResult (parse : Reader (List Word)) (w : Word) : Word :=
  match readCounted parse w with
  | some (eqs, []) => true :: encodeList id eqs.flatten
  | _ => []

private theorem finishedRequest_eq_observation (input error rev total : K) (s : Store K) :
    finishedRequest input error rev total s =
      match scopeObservation input error rev total s with
      | some (payload, n, []) => true :: (unary n ++ payload)
      | _ => [] := by
  cases h : (s error).head?.isSome <;> cases hi : s input <;>
    simp [finishedRequest, scopeObservation, h, hi]

end StackProgram


namespace StackProgram

variable {K : Type} [DecidableEq K]

private def observeScopes (parse : Reader (List Word)) (n : Nat)
    (obs : Option (Word × Nat × Word)) : Option (Word × Nat × Word) :=
  obs.bind fun (payload, count, w) =>
    (readList parse n w).map fun (eqs, rest) =>
      (payload ++ eqs.flatten.flatten, count + eqs.flatten.length, rest)

private theorem observeScopes_zero (parse : Reader (List Word)) (s : Option (Word × Nat × Word)) :
    observeScopes parse 0 s = s := by
  cases s with
  | none => rfl
  | some x =>
    obtain ⟨payload, n, w⟩ := x
    simp [observeScopes, readList]

private theorem observeScopes_succ (parse : Reader (List Word)) (n : Nat)
    (s : Option (Word × Nat × Word)) :
    observeScopes parse (n + 1) s = observeScopes parse n (appendScopeResult parse s) := by
  cases s with
  | none => rfl
  | some x =>
    obtain ⟨payload, count, w⟩ := x
    cases hp : parse w with
    | none => simp [observeScopes, appendScopeResult, readList, hp, bind]
    | some x =>
      obtain ⟨eqs, rest⟩ := x
      cases hr : readList parse n rest with
      | none => simp [observeScopes, appendScopeResult, readList, hp, hr, bind]
      | some x =>
        obtain ⟨others, suffix⟩ := x
        simp [observeScopes, appendScopeResult, readList, hp, hr, bind,
          List.append_assoc, Nat.add_assoc]

private theorem scopeObservation_update (input count error rev total : K)
    (hic : input ≠ count) (hec : error ≠ count) (hrc : rev ≠ count) (htc : total ≠ count)
    (s : Store K) (w : Word) :
    scopeObservation input error rev total (Function.update s count w) =
      scopeObservation input error rev total s := by
  simp only [scopeObservation, Function.update_of_ne hic, Function.update_of_ne hec,
    Function.update_of_ne hrc, Function.update_of_ne htc]

/-- Compile the counted loop using a relational callback certificate. It
may leave different private stack states with the same observation. -/
private theorem repeatScopes_rel_run (input count error rev total : K)
    (hic : input ≠ count) (hce : count ≠ error) (hrc : rev ≠ count) (htc : total ≠ count)
    (item : Code K) (parse : Reader (List Word)) (inv : Store K → Prop) (B : Nat)
    (hupdate : ∀ s, inv s → ∀ (w : Word), inv (Function.update s count w))
    (hitem : ∀ s, inv s → (s error).head?.isSome = false →
      ∃ t steps, steps ≤ B ∧ item.Runs s t steps ∧ t count = s count ∧ inv t ∧
        scopeObservation input error rev total t =
          appendScopeResult parse (scopeObservation input error rev total s))
    (s : Store K) (n : Nat) (hs : inv s) (hcount : s count = List.replicate n true) :
    ∃ t steps, steps ≤ (B + 4) * n + 1 ∧
      (repeatOnes count (guardedItem error item)).Runs s t steps ∧ inv t ∧
      scopeObservation input error rev total t =
        observeScopes parse n (scopeObservation input error rev total s) := by
  induction n generalizing s with
  | zero =>
    have hstop : ((s count).head? == some true) = false := by simp [hcount]
    exact ⟨s, 1, by simp, Code.Runs.stop hstop, hs,
      (observeScopes_zero parse _).symm⟩
  | succ n ih =>
    let first := Function.update s count (List.replicate n true)
    have hp : (Code.action (.pop count)).Runs s first 1 := by
      simpa [first, Action.perform, hcount, List.replicate_succ] using Code.Runs.action (.pop count) s
    have hfirst : inv first := hupdate s hs _
    have hcountFirst : first count = List.replicate n true := by simp [first]
    have heq : scopeObservation input error rev total first = scopeObservation input error rev total s :=
      scopeObservation_update input count error rev total hic hce.symm hrc htc s _
    have hguards :
        ∃ u steps, steps ≤ B + 2 ∧ (guardedItem error item).Runs first u steps ∧
          inv u ∧ u count = List.replicate n true ∧
          scopeObservation input error rev total u =
            appendScopeResult parse (scopeObservation input error rev total s) := by
      cases he : (first error).head?.isSome
      · obtain ⟨u, steps, ht, hrun, hc, hu, ho⟩ := hitem first hfirst he
        have hz : (first error) = [] := by simpa using he
        refine ⟨u, 1 + steps, by omega, guardedItem_run hz hrun, hu, hc.trans hcountFirst, ?_⟩
        simpa [heq] using ho
      · have hn : first error ≠ [] := by intro h; simp [h] at he
        refine ⟨first, 2, by omega, guardedItem_skip error item first hn,
          hfirst, hcountFirst, ?_⟩
        rw [← heq]
        simp [scopeObservation, he, appendScopeResult]
    obtain ⟨u, q, hq, hg, hu, hcu, hob⟩ := hguards
    obtain ⟨t, p, hp', hr, ht, hfinish⟩ := ih u hu hcu
    refine ⟨t, 1 + (1 + q) + p, ?_, ?_, ht, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again (by simp [hcount, List.replicate_succ]) (Code.Runs.seq hp hg) hr
    · rw [observeScopes_succ, ← hob]
      exact hfinish

private def countedObservation (parse : Reader (List Word)) (w : Word) :
    Option (Word × Nat × Word) :=
  (readCounted parse w).map fun (eqs, rest) => (eqs.flatten.flatten, eqs.flatten.length, rest)

private theorem readCountedScopes_rel_run (input count error rev total : K)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (hrc : rev ≠ count) (htc : total ≠ count) (hri : rev ≠ input) (hti : total ≠ input)
    (item : Code K) (parse : Reader (List Word)) (inv : Store K → Prop) (B N : Nat)
    (s : Store K) (hc : s count = []) (he : s error = []) (hr : s rev = [])
    (ht : s total = []) (hN : (s input).length ≤ N)
    (hinit : ∀ n rest, readUnary (s input) = some (n, rest) →
      inv (Function.update s input rest))
    (hupdate : ∀ t, inv t → ∀ (w : Word), inv (Function.update t count w))
    (hitem : ∀ s, inv s → (s error).head?.isSome = false →
      ∃ t steps, steps ≤ B ∧ item.Runs s t steps ∧ t count = s count ∧ inv t ∧
        scopeObservation input error rev total t =
          appendScopeResult parse (scopeObservation input error rev total s)) :
    ∃ t steps, steps ≤ 4 * N + 6 + (B + 4) * N ∧
      (readCountedCode input count error item).Runs s t steps ∧
      (t error ≠ [] ∨ inv t) ∧
      scopeObservation input error rev total t = countedObservation parse (s input) := by
  cases hread : readUnary (s input) with
  | none =>
    let t := Function.update (Function.update s input []) error [true]
    have hrun := readCountedCode_none input count error item hic hie hce s hc he hread
    have hbad : t error ≠ [] := by simp [t]
    refine ⟨t, _, by omega, hrun, Or.inl hbad, ?_⟩
    simp [countedObservation, readCounted, hread, scopeObservation, t]
  | some r =>
    obtain ⟨n, tail⟩ := r
    let base := Function.update s input tail
    let first := Function.update base count (List.replicate n true)
    have hw : s input = unary n ++ tail := readUnary_exact.mp hread
    have hn : n ≤ N := by
      simp only [hw, List.length_append, unaryLength] at hN
      omega
    have hrun := readUnaryInto_some input count error hic s n tail
    rw [← hw, Function.update_eq_self, hc, List.append_nil] at hrun
    change (readUnaryInto input count error).Runs s first (2 * n + 3) at hrun
    have herror : (first error).head?.isSome = false := by
      simp [first, base, hie.symm, hce.symm, he]
    have hfirst : inv first := hupdate _ (hinit n tail hread) _
    have hcount : first count = List.replicate n true := by simp [first]
    obtain ⟨t, q, hq, hloop, hinv, hobs⟩ :=
      repeatScopes_rel_run input count error rev total hic hce hrc htc item parse inv B
        hupdate hitem first n hfirst hcount
    have hrun' := Code.Runs.seq hrun (Code.Runs.no (a := clearStack count) herror hloop)
    refine ⟨t, 2 * n + 3 + (1 + q), ?_, hrun', Or.inr hinv, ?_⟩
    · have hmul := Nat.mul_le_mul_left (B + 4) hn
      omega
    · rw [hobs, scopeObservation_update input count error rev total hic hce.symm hrc htc]
      simp only [base, scopeObservation, Function.update_of_ne hie.symm,
        Function.update_of_ne hri, Function.update_of_ne hti, Function.update_self, he, hr, ht,
        List.head?_nil, Option.isSome_none, Bool.false_eq_true, ite_false, List.reverse_nil,
        List.length_nil, observeScopes, Option.bind_some, List.nil_append, Nat.zero_add]
      simp [countedObservation, readCounted, hread]

private def finishScopes (input error rev total out : K) (keys : List K) : Code K :=
  .seq (clearStack out) (finishRequest input error rev total out keys)

private theorem finishScopes_run (input error rev total out : K) (keys : List K)
    (hio : input ≠ out) (heo : error ≠ out)
    (hrt : rev ≠ total) (hro : rev ≠ out) (hto : total ≠ out)
    (hkeys : ∀ k : K, k ∈ keys ↔ k ≠ out)
    (s : Store K) (ht : s error = [] → s input = [] →
      s total = List.replicate (s total).length true)
    (N : Nat) (hsize : ∀ k, (s k).length ≤ N) :
    ∃ steps ≤ 6 * N + 7 + ((2 * N + 1) * keys.length + 1),
      (finishScopes input error rev total out keys).Runs s
        (only out (finishedRequest input error rev total s)) steps := by
  let t := Function.update s out []
  have hclean : (clearStack out).Runs s t (2 * (s out).length + 1) := clearStack_run out s
  have hsmall : ∀ k, (t k).length ≤ N := stackLength_update _ _ _ _ hsize (by simp)
  have ht' : t error = [] → t input = [] → t total = List.replicate (t total).length true := by
    simpa only [t, Function.update_of_ne heo, Function.update_of_ne hio,
      Function.update_of_ne hto] using ht
  obtain ⟨steps, hsteps, hrun⟩ := finishRequest_run input error rev total out keys hrt hro hto
    hkeys t ht' (by simp [t]) N hsmall
  have hresult : finishedRequest input error rev total t = finishedRequest input error rev total s := by
    simp only [finishedRequest, t, Function.update_of_ne heo, Function.update_of_ne hio,
      Function.update_of_ne hro, Function.update_of_ne hto]
  rw [hresult] at hrun
  refine ⟨2 * (s out).length + 1 + steps, ?_, Code.Runs.seq hclean hrun⟩
  have hh := hsize out
  omega

private theorem finishedRequest_counted (input error rev total : K)
    (parse : Reader (List Word)) (s : Store K) (w : Word)
    (hobs : scopeObservation input error rev total s = countedObservation parse w) :
    finishedRequest input error rev total s = countedScopeResult parse w := by
  rw [finishedRequest_eq_observation, hobs]
  cases hr : readCounted parse w with
  | none => simp [countedObservation, countedScopeResult, hr]
  | some x =>
    obtain ⟨eqs, rest⟩ := x
    cases rest <;> simp [countedObservation, countedScopeResult, encodeList, hr]

/-- Compile and finish the scoped body from a relational per-scope
certificate. The writer's size bound comes from concrete stack steps. -/
private theorem readCountedRequest_finish_rel_run
    (input count error rev total out : K) (keys : List K)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (hri : rev ≠ input) (hti : total ≠ input) (hio : input ≠ out) (heo : error ≠ out)
    (hrc : rev ≠ count) (htc : total ≠ count)
    (hrt : rev ≠ total) (hro : rev ≠ out) (hto : total ≠ out)
    (hkeys : ∀ k : K, k ∈ keys ↔ k ≠ out)
    (item : Code K) (parse : Reader (List Word))
    (s : Store K) (hc : s count = []) (he : s error = []) (hr : s rev = []) (ht : s total = [])
    (inv : Store K → Prop) (B N M : Nat) (hN : (s input).length ≤ N)
    (hM : ∀ k, (s k).length ≤ M)
    (hinit : ∀ n rest, readUnary (s input) = some (n, rest) →
      inv (Function.update s input rest))
    (hupdate : ∀ t, inv t → ∀ (w : Word), inv (Function.update t count w))
    (hitem : ∀ s, inv s → (s error).head?.isSome = false →
      ∃ t steps, steps ≤ B ∧ item.Runs s t steps ∧ t count = s count ∧ inv t ∧
        scopeObservation input error rev total t =
          appendScopeResult parse (scopeObservation input error rev total s))
    (hstable : ∀ t, inv t → t error = [] → t input = [] →
      t total = List.replicate (t total).length true) :
    let parserCost := 4 * N + 6 + (B + 4) * N
    let stackBound := M + parserCost
    ∃ steps ≤ parserCost + (6 * stackBound + 7 + ((2 * stackBound + 1) * keys.length + 1)),
      (Code.seq (readCountedCode input count error item)
        (finishScopes input error rev total out keys)).Runs s
        (only out (countedScopeResult parse (s input))) steps := by
  dsimp only
  let parserCost := 4 * N + 6 + (B + 4) * N
  let stackBound := M + parserCost
  obtain ⟨t, cost, hcost, hrun, hinv, hobs⟩ :=
    readCountedScopes_rel_run input count error rev total hic hie hce hrc htc hri hti
      item parse inv B N s hc he hr ht hN hinit hupdate hitem
  change cost ≤ parserCost at hcost
  have hsize : ∀ k, (t k).length ≤ stackBound := by
    intro k
    exact (hrun.length_le k).trans (Nat.add_le_add (hM k) hcost)
  have hprop (he' : t error = []) (hi' : t input = []) :
      t total = List.replicate (t total).length true :=
    hstable t (hinv.resolve_left (fun h => h he')) he' hi'
  obtain ⟨q, hq, hfinish⟩ := finishScopes_run input error rev total out keys hio heo hrt hro hto
    hkeys t hprop stackBound hsize
  rw [finishedRequest_counted input error rev total parse t (s input) hobs] at hfinish
  exact ⟨cost + q, Nat.add_le_add hcost hq, Code.Runs.seq hrun hfinish⟩

end StackProgram

namespace StackProgram

open LocalTableDictionary

private noncomputable def scopeWordParser (m k : Nat) (labels : List Nat) :
    Reader (List Word) := fun w => do
  let (r, tail) ← scanScope m k labels w
  pure ((localCodes r.rows.toFinset).map (fillEquationWord (labels.zip r.mask)), tail)

private def scopeEquationWords {P : PrimeSpace} (T : ScopeRows P) : List Word :=
  (finiteRowEquations T.rows.toFinset).map fun e =>
    encodeEquation (extendEquation T.selected e)

private def encodeScopeRows {P : PrimeSpace} (T : ScopeRows P) : Word :=
  encodeSelected P T.selected ++ encodeList (fun x => encodeVector x) T.rows

private theorem scopeWordParser_encode {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (T : ScopeRows P) (hT : T.selected.card ≤ k) (tail : Word) :
    scopeWordParser m k (scalarLabels P) (encodeScopeRows T ++ tail) =
      some (scopeEquationWords T, tail) := by
  have h := (scanScope_ofTyped_exact hP T hT).mpr (rfl : encodeScopeRows T ++ tail = _)
  rw [scopeWordParser, h]
  simp [scopeEquationWords, scopeScanOf_equations hP T hT]

private theorem scopeWordParser_decode {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    {w tail : Word} {eqs : List Word}
    (h : scopeWordParser m k (scalarLabels P) w = some (eqs, tail)) :
    ∃ T : ScopeRows P, T.selected.card ≤ k ∧ w = encodeScopeRows T ++ tail ∧
      eqs = scopeEquationWords T := by
  unfold scopeWordParser at h
  obtain ⟨⟨r, suffix⟩, hr, hh⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hh.symm)
  obtain ⟨T, hT, rfl, hw⟩ := scanScope_sound hP hr
  exact ⟨T, hT, hw, scopeScanOf_equations hP T hT⟩

private theorem readList_scopeWordParser_encode {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (ts : List (ScopeRows P)) (h : ∀ T ∈ ts, T.selected.card ≤ k) (tail : Word) :
    readList (scopeWordParser m k (scalarLabels P)) ts.length (ts.flatMap encodeScopeRows ++ tail) =
      some (ts.map scopeEquationWords, tail) := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    have hT := h T List.mem_cons_self
    have hts := ih (fun T ht => h T (List.mem_cons_of_mem _ ht))
    change readList _ (ts.length + 1)
      ((encodeScopeRows T ++ ts.flatMap encodeScopeRows) ++ tail) =
      some (scopeEquationWords T :: ts.map scopeEquationWords, tail)
    simp only [List.append_assoc, readList, scopeWordParser_encode hP T hT, hts,
      bind, Option.bind_some, pure]

private theorem readList_scopeWordParser_decode {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    {n : Nat} {w tail : Word} {eqs : List (List Word)}
    (h : readList (scopeWordParser m k (scalarLabels P)) n w = some (eqs, tail)) :
    ∃ ts : List (ScopeRows P), ts.length = n ∧ (∀ T ∈ ts, T.selected.card ≤ k) ∧
      w = ts.flatMap encodeScopeRows ++ tail ∧ eqs = ts.map scopeEquationWords := by
  induction n generalizing w eqs with
  | zero =>
    change some ([], w) = some (eqs, tail) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], rfl, by simp, rfl, rfl⟩
  | succ n ih =>
    unfold readList at h
    obtain ⟨⟨first, rest⟩, hfirst, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨more, suffix⟩, hmore, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h.symm)
    obtain ⟨T, hT, hw, he⟩ := scopeWordParser_decode hP hfirst
    obtain ⟨ts, hlen, hts, hr, hs⟩ := ih hmore
    refine ⟨T :: ts, by simp [hlen], ?_, ?_, by simp [he, hs]⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hT
      · exact hts t ht
    · simp [hw, hr, List.append_assoc]

private theorem readCounted_scopeWordParser_encode {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    (ts : List (ScopeRows P)) (h : ∀ T ∈ ts, T.selected.card ≤ k) (tail : Word) :
    readCounted (scopeWordParser m k (scalarLabels P)) (encodeList encodeScopeRows ts ++ tail) =
      some (ts.map scopeEquationWords, tail) := by
  have hc : readUnary (encodeList encodeScopeRows ts ++ tail) =
      some (ts.length, ts.flatMap encodeScopeRows ++ tail) :=
    readUnary_exact.mpr (by simp [encodeList, List.append_assoc])
  simp [readCounted, hc, readList_scopeWordParser_encode hP ts h tail]

private theorem readCounted_scopeWordParser_decode {m k : Nat} {P : PrimeSpace} (hP : validArity P m)
    {w tail : Word} {eqs : List (List Word)}
    (h : readCounted (scopeWordParser m k (scalarLabels P)) w = some (eqs, tail)) :
    ∃ ts : List (ScopeRows P), (∀ T ∈ ts, T.selected.card ≤ k) ∧
      w = encodeList encodeScopeRows ts ++ tail ∧ eqs = ts.map scopeEquationWords := by
  unfold readCounted at h
  obtain ⟨⟨n, rest⟩, hu, hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ts, hn, hts, hw, he⟩ := readList_scopeWordParser_decode hP hr
  exact ⟨ts, hts, by simp [readUnary_exact.mp hu, hw, hn, encodeList, List.append_assoc], he⟩

private theorem countedScopeResult_encode {m k : Nat} {P : PrimeSpace}
    (hP : validArity P m) (ts : List (ScopeRows P)) (h : ∀ T ∈ ts, T.selected.card ≤ k) :
    countedScopeResult (scopeWordParser m k (scalarLabels P)) (encodeList encodeScopeRows ts) =
      encodeResult ts := by
  have he := readCounted_scopeWordParser_encode hP ts h []
  rw [List.append_nil] at he
  have hm : (ts.map scopeEquationWords).flatten = (initialEquations ts).map encodeEquation := by
    clear h he
    induction ts with
    | nil => rfl
    | cons T ts ih =>
      change scopeEquationWords T ++ (ts.map scopeEquationWords).flatten =
        (((finiteRowEquations T.rows.toFinset).map (extendEquation T.selected)) ++
          initialEquations ts).map encodeEquation
      rw [List.map_append, ← ih, List.map_map]
      rfl
  rw [countedScopeResult, he]
  change true :: encodeList id (ts.map scopeEquationWords).flatten = _
  rw [hm, encodeResult]
  simp only [encodeList, List.length_map, List.flatMap_map, Function.comp_def, id_eq]

private theorem countedScopeResult_malformed {m k : Nat} {P : PrimeSpace}
    (hP : validArity P m) {w : Word}
    (h : ¬ ∃ ts : List (ScopeRows P), (∀ T ∈ ts, T.selected.card ≤ k) ∧
      w = encodeList encodeScopeRows ts) :
    countedScopeResult (scopeWordParser m k (scalarLabels P)) w = [] := by
  unfold countedScopeResult
  split
  · rename_i eqs he
    obtain ⟨ts, hb, hw, _⟩ := readCounted_scopeWordParser_decode hP he
    exact (h ⟨ts, hb, by simpa using hw⟩).elim
  · rfl

end StackProgram

namespace StackProgram

open LocalTableDictionary

/-- Interpret a validated header's coordinate-label word and run the counted
scope result. This is the reference function for the machine callback. -/
private noncomputable def bodyResult (m k : Nat) (labels : Word) (n : Nat) (w : Word) : Word :=
  match readList readUnary n labels with
  | some (ps, []) => countedScopeResult (scopeWordParser m k ps) w
  | _ => []

private theorem bodyResult_forLabels (m k : Nat) (ps : List Nat) (w : Word) :
    bodyResult m k (ps.flatMap unary) ps.length w =
      countedScopeResult (scopeWordParser m k ps) w := by
  have h : readList readUnary ps.length (ps.flatMap unary) = some (ps, []) := by
    apply (readList_exact (fun {_ _ _} => readUnary_exact) ps (ps.flatMap unary) []).mpr
    simp
  rw [bodyResult, h]

private theorem runWithHeader_bodyResult_encode {m k : Nat} (hm : 3 ≤ m)
    (P : PrimeSpace) (ts : List (ScopeRows P)) (hv : valid m k P ts) :
    HeaderEntry.runWithHeader m (bodyResult m k) (encodeRequest P ts) = encodeResult ts := by
  have h : HeaderEntry.readTagSixHeader m (encodeRequest P ts) =
      some ((scalarLabels P).flatMap unary, (scalarLabels P).length, encodeList encodeScopeRows ts) :=
    (HeaderEntry.readTagSixHeader_exact hm).mpr ⟨P, hv.1, rfl, rfl, rfl⟩
  rw [HeaderEntry.runWithHeader, h]
  change bodyResult m k ((scalarLabels P).flatMap unary) (scalarLabels P).length
    (encodeList encodeScopeRows ts) = _
  rw [bodyResult_forLabels]
  exact countedScopeResult_encode hv.1 ts hv.2

private theorem runWithHeader_bodyResult_malformed {m k : Nat} (hm : 3 ≤ m) (w : Word)
    (h : ¬ ∃ (P : PrimeSpace) (tables : List (ScopeRows P)), valid m k P tables ∧
      encodeRequest P tables = w) :
    HeaderEntry.runWithHeader m (bodyResult m k) w = [] := by
  unfold HeaderEntry.runWithHeader
  cases hh : HeaderEntry.readTagSixHeader m w with
  | none => rfl
  | some decoded =>
    obtain ⟨labels, n, rest⟩ := decoded
    obtain ⟨P, hP, hw, rfl, rfl⟩ := (HeaderEntry.readTagSixHeader_exact hm).mp hh
    change bodyResult m k ((scalarLabels P).flatMap unary) (scalarLabels P).length rest = []
    rw [bodyResult_forLabels]
    apply countedScopeResult_malformed hP
    rintro ⟨ts, hts, hrest⟩
    apply h
    refine ⟨P, ts, ⟨hP, hts⟩, ?_⟩
    rw [hw, hrest]
    rfl

end StackProgram

namespace RequestMachine

open StackProgram HeaderEntry LocalTableDictionary

/-- The fixed registers are shared by the header and the body. Each possible
local row has a separate presence register for its own shape. -/
private abbrev Key (m k : Nat) :=
  (EntryRegister ⊕ Fin 21) ⊕ (Σ P : BoundedLocalSpace m k, P.val.Point)

private noncomputable instance keyFintype (m k : Nat) : Fintype (Key m k) :=
  letI : Fintype (BoundedLocalSpace m k) := Fintype.ofFinite _
  inferInstanceAs (Fintype ((EntryRegister ⊕ Fin 21) ⊕ (Σ P : BoundedLocalSpace m k, P.val.Point)))

private noncomputable instance keyDecidableEq (m k : Nat) : DecidableEq (Key m k) :=
  Classical.decEq _

variable {m k : Nat}

private def fixed (i : Fin 21) : Key m k := .inl (.inr i)

private abbrev input : Key m k := fixed 0
private abbrev headerCount : Key m k := fixed 1
private abbrev labels : Key m k := fixed 2
private abbrev headerLabels : Key m k := fixed 3
private abbrev scopeCount : Key m k := fixed 4
private abbrev rowCount : Key m k := fixed 5
private abbrev output : Key m k := fixed 6
private abbrev reversed : Key m k := fixed 7
private abbrev equationCount : Key m k := fixed 8
private abbrev mask : Key m k := fixed 9

private def headerRegister : EntryRegister ↪ Key m k where
  toFun a := .inl (.inl a)
  inj' _ _ h := Sum.inl.inj (Sum.inl.inj h)

@[simp] private theorem headerRegister_apply (a : EntryRegister) :
    (headerRegister a : Key m k) = .inl (.inl a) := rfl

private abbrev error : Key m k := headerRegister .error
private abbrev dimension : Key m k := headerRegister .total

private def scopeRegister : ScopeRegister ↪ Key m k where
  toFun
    | .input => input
    | .labels => labels
    | .dimension => dimension
    | .count => fixed 10
    | .mask => mask
    | .reverseMask => fixed 11
    | .maskCopy => fixed 12
    | .labelCopy => fixed 13
    | .key => fixed 14
    | .reverseKey => fixed 15
    | .buffer => fixed 16
    | .error => error
  inj' a b h := by
    cases a <;> cases b <;> first | rfl | simp [fixed, error, dimension, headerRegister_apply] at h

private def writerRegister : WriterRegister ↪ Key m k where
  toFun
    | .labels => labels
    | .mask => mask
    | .scanLabels => fixed 17
    | .scanBits => fixed 18
    | .coefficients => fixed 19
    | .temporary => fixed 20
    | .reverse => reversed
    | .total => equationCount
  inj' a b h := by
    cases a <;> cases b <;> first | rfl | simp [fixed] at h

@[simp] private theorem writerRegister_reverse :
    (writerRegister .reverse : Key m k) = reversed := rfl

@[simp] private theorem writerRegister_total :
    (writerRegister .total : Key m k) = equationCount := rfl

private def rowSlot (P : BoundedLocalSpace m k) : P.val.Point ↪ Key m k where
  toFun a := .inr ⟨P, a⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

private theorem rowSlot_ne_fixed (P : BoundedLocalSpace m k) (a : P.val.Point) (i : Fin 21) :
    rowSlot P a ≠ fixed i := by simp [rowSlot, fixed]

private theorem rowSlot_ne_scope (P : BoundedLocalSpace m k) (a : P.val.Point) (j : ScopeRegister) :
    rowSlot P a ≠ scopeRegister j := by
  cases j <;> simp [rowSlot, scopeRegister, fixed, error, dimension, headerRegister_apply]

private theorem rowSlot_ne_of_ne {P Q : BoundedLocalSpace m k} (h : P ≠ Q)
    (a : P.val.Point) (b : Q.val.Point) : rowSlot P a ≠ rowSlot Q b := by
  intro h'
  exact h (congrArg Sigma.fst (Sum.inr.inj h'))

private theorem rowCount_ne_scope (j : ScopeRegister) :
    (rowCount : Key m k) ≠ scopeRegister j := by
  cases j <;> simp [scopeRegister, fixed, error, dimension, headerRegister_apply]

private theorem scopeCount_ne_scope (j : ScopeRegister) :
    (scopeCount : Key m k) ≠ scopeRegister j := by
  cases j <;> simp [scopeRegister, fixed, error, dimension, headerRegister_apply]

private theorem output_ne_scope (j : ScopeRegister) :
    (output : Key m k) ≠ scopeRegister j := by
  cases j <;> simp [scopeRegister, fixed, error, dimension, headerRegister_apply]

private abbrev writerAux (s : Store (Key m k)) :=
  s (fixed 17) = [] ∧ s (fixed 18) = [] ∧ s (fixed 19) = [] ∧ s (fixed 20) = []

/-- The output register stays unused until finalization. A successful
intermediate state has clean work registers and a unary equation tally. -/
private def scopeInvariant (ps : List Nat) (N : Nat) (s : Store (Key m k)) : Prop :=
  s output = [] ∧ ((s error).head?.isSome = false →
    (s input).length ≤ N ∧
    s labels = ps.flatMap unary ∧ s dimension = List.replicate ps.length true ∧
    ScopeRegister.clean scopeRegister s ∧ s rowCount = [] ∧
    (∀ P a, s (rowSlot P a) = []) ∧ writerAux s ∧
    s equationCount = List.replicate (s equationCount).length true)

private theorem scopeInvariant_count (ps : List Nat) (N : Nat) (s : Store (Key m k)) (v : Word)
    (hs : scopeInvariant ps N s) :
    scopeInvariant ps N (Function.update s scopeCount v) := by
  obtain ⟨hout, hs⟩ := hs
  have hclean (hc : ScopeRegister.clean scopeRegister s) :
      ScopeRegister.clean scopeRegister (Function.update s scopeCount v) := by
    intro j hi hl hd
    simpa only [Function.update_of_ne (scopeCount_ne_scope (m := m) (k := k) j).symm] using hc j hi hl hd
  have he : (error : Key m k) ≠ scopeCount := by simp [headerRegister_apply, error, dimension, fixed]
  refine ⟨by simpa [Function.update_of_ne (show (output : Key m k) ≠ scopeCount by simp [fixed])] using hout, ?_⟩
  intro h
  rw [Function.update_of_ne he] at h
  obtain ⟨hinput, hl, hd, hc, hn, hr, ha, ht⟩ := hs h
  have set_input : (input : Key m k) ≠ scopeCount := by simp [fixed]
  have set_labels : (labels : Key m k) ≠ scopeCount := by simp [fixed]
  have set_dimension : (dimension : Key m k) ≠ scopeCount := by simp [fixed, error, dimension, headerRegister_apply]
  have set_rowCount : (rowCount : Key m k) ≠ scopeCount := by simp [fixed]
  have set_total : (equationCount : Key m k) ≠ scopeCount := by simp [fixed]
  refine ⟨?_, ?_, ?_, hclean hc, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.update_of_ne set_input] using hinput
  · simpa only [Function.update_of_ne set_labels] using hl
  · simpa only [Function.update_of_ne set_dimension] using hd
  · simpa only [Function.update_of_ne set_rowCount] using hn
  · intro P a
    simpa only [Function.update_of_ne (rowSlot_ne_fixed P a 4)] using hr P a
  · simpa [writerAux, fixed] using ha
  · simpa only [Function.update_of_ne set_total] using ht

end RequestMachine

namespace RequestMachine

open StackProgram LocalTableDictionary

variable {m k : Nat}

private noncomputable def scopeKeys (P : BoundedLocalSpace m k) : List (Key m k) :=
  mask :: (Finset.univ : Finset P.val.Point).toList.map (rowSlot P)

private theorem mem_scopeKeys {P : BoundedLocalSpace m k} {j : Key m k} :
    j ∈ scopeKeys P ↔ j = mask ∨ ∃ a, rowSlot P a = j := by
  simp [scopeKeys]

private theorem neq_scopeKeys {P : BoundedLocalSpace m k} {j : Key m k}
    (hm : j ≠ mask) (hr : ∀ a, j ≠ rowSlot P a) : j ∉ scopeKeys P := by
  rw [mem_scopeKeys]
  rintro (he | ⟨a, he⟩)
  · exact hm he
  · exact hr a he.symm

private noncomputable def afterScope (P : BoundedLocalSpace m k) : Code (Key m k) :=
  .seq (selectRowSet (rowSlot P) (fun rs => writeEquations writerRegister (localCodes rs)))
    (clearKeys (scopeKeys P))

private noncomputable def afterScopeBudget (m k N : Nat) : Nat :=
  let A := Fintype.card (Key m k)
  let C := localCodeSizeBound m k
  (30 * ((N + 1) * N) + 40) * C + A + (2 * N + 3) * (A + 1) + 4

private noncomputable def afterScopeState (ps : List Nat) (P : BoundedLocalSpace m k)
    (rs : Finset P.val.Point) (s : Store (Key m k)) : Store (Key m k) :=
  let ds := localCodes rs
  let w := ds.flatMap (equationWord ps (s mask))
  withoutKeys (scopeKeys P)
    (Function.update (Function.update s reversed (w.reverse ++ s reversed))
      equationCount (List.replicate ds.length true ++ s equationCount))

private theorem afterScopeState_else (ps : List Nat) {P : BoundedLocalSpace m k}
    (rs : Finset P.val.Point) (s : Store (Key m k)) (j : Key m k)
    (hm : j ≠ mask) (hr : ∀ a, j ≠ rowSlot P a)
    (hrev : j ≠ reversed) (ht : j ≠ equationCount) :
    afterScopeState ps P rs s j = s j := by
  simp [afterScopeState, withoutKeys, neq_scopeKeys hm hr, Function.update_of_ne hrev,
    Function.update_of_ne ht]

private theorem afterScopeState_mask (ps : List Nat) (P : BoundedLocalSpace m k)
    (rs : Finset P.val.Point) (s : Store (Key m k)) :
    afterScopeState ps P rs s mask = [] := by
  simp [afterScopeState, withoutKeys, mem_scopeKeys]

private theorem afterScopeState_row (ps : List Nat) (P : BoundedLocalSpace m k)
    (rs : Finset P.val.Point) (s : Store (Key m k)) (a : P.val.Point) :
    afterScopeState ps P rs s (rowSlot P a) = [] := by
  simp [afterScopeState, withoutKeys, mem_scopeKeys]

private theorem afterScopeState_rev (ps : List Nat) (P : BoundedLocalSpace m k)
    (rs : Finset P.val.Point) (s : Store (Key m k)) :
    afterScopeState ps P rs s reversed =
      ((localCodes rs).flatMap (equationWord ps (s mask))).reverse ++ s reversed := by
  have hn := neq_scopeKeys (P := P)
    (show (reversed : Key m k) ≠ mask by simp [fixed]) (fun a => (rowSlot_ne_fixed P a 7).symm)
  have hne : (reversed : Key m k) ≠ equationCount := by simp [fixed]
  simp only [afterScopeState, withoutKeys, ite_eq_right hn, Function.update_of_ne hne,
    Function.update_self]

private theorem afterScopeState_tally (ps : List Nat) (P : BoundedLocalSpace m k)
    (rs : Finset P.val.Point) (s : Store (Key m k)) :
    afterScopeState ps P rs s equationCount =
      List.replicate (localCodes rs).length true ++ s equationCount := by
  have hn := neq_scopeKeys (P := P)
    (show (equationCount : Key m k) ≠ mask by simp [fixed]) (fun a => (rowSlot_ne_fixed P a 8).symm)
  simp [afterScopeState, withoutKeys, hn]

private theorem afterScope_run (ps : List Nat) (N : Nat) (P : BoundedLocalSpace m k)
    (rs : Finset P.val.Point) (s : Store (Key m k))
    (hlabels : s labels = ps.flatMap unary) (hmask : ps.length = (s mask).length)
    (hN : ps.length ≤ N) (hL : (ps.flatMap unary).length ≤ (N + 1) * N)
    (haux : writerAux s) (hrows : rowMarkers (rowSlot P) s rs) :
    ∃ steps ≤ afterScopeBudget m k N,
      (afterScope P).Runs s (afterScopeState ps P rs s) steps := by
  classical
  let ds := localCodes rs
  let w := ds.flatMap (equationWord ps (s mask))
  let t := Function.update (Function.update s reversed (w.reverse ++ s reversed))
    equationCount (List.replicate ds.length true ++ s equationCount)
  have hready : writerReady writerRegister s (ps.flatMap unary) (s mask) (s reversed)
      (s equationCount) = s := by
    apply withFrame_initial _ writerRegister.injective
    intro i
    obtain ⟨h₁,h₂,h₃,h₄⟩ := haux
    cases i <;> first | rfl | assumption
  obtain ⟨cost, hcost, hwrite⟩ := writeEquations_run writerRegister s ps (s mask) (s reversed)
    (s equationCount) hmask ds
  have ht : writerReady writerRegister s (ps.flatMap unary) (s mask)
      (w.reverse ++ s reversed) (List.replicate ds.length true ++ s equationCount) = t := by
    have hrev : Function.update
        (writerReady writerRegister s (ps.flatMap unary) (s mask) (s reversed) (s equationCount))
        reversed (w.reverse ++ s reversed) =
        writerReady writerRegister s (ps.flatMap unary) (s mask)
          (w.reverse ++ s reversed) (s equationCount) := by
      change Function.update _ (writerRegister .reverse) _ = _
      rw [writerUpdate, writerFrame_update] <;> rfl
    have htotal : Function.update
        (writerReady writerRegister s (ps.flatMap unary) (s mask)
          (w.reverse ++ s reversed) (s equationCount))
        equationCount (List.replicate ds.length true ++ s equationCount) =
        writerReady writerRegister s (ps.flatMap unary) (s mask)
          (w.reverse ++ s reversed) (List.replicate ds.length true ++ s equationCount) := by
      change Function.update _ (writerRegister .total) _ = _
      rw [writerUpdate, writerFrame_update] <;> rfl
    rw [← htotal, ← hrev, hready]
  rw [hready, ht] at hwrite
  have hdispatch := selectRowSet_run (rowSlot P) (fun S => writeEquations writerRegister (localCodes S))
    rs s t cost hrows hwrite
  have hsize : ∀ j ∈ scopeKeys P, (t j).length ≤ N + 1 := by
    intro j hj
    rcases mem_scopeKeys.mp hj with rfl | ⟨a,rfl⟩
    · change (Function.update (Function.update s reversed _) equationCount _ mask).length ≤ N + 1
      rw [Function.update_of_ne (show (mask : Key m k) ≠ equationCount by simp [fixed]),
        Function.update_of_ne (show (mask : Key m k) ≠ reversed by simp [fixed]), ← hmask]
      omega
    · change (Function.update (Function.update s reversed _) equationCount _ (rowSlot P a)).length ≤ N + 1
      rw [Function.update_of_ne (rowSlot_ne_fixed P a 8), Function.update_of_ne (rowSlot_ne_fixed P a 7), hrows a]
      split <;> simp
  obtain ⟨q,hq,hclear⟩ := clearKeys_run (scopeKeys P) t (N + 1) hsize
  have hc := localCodeListSize_le P rs
  change ds.length + (ds.map fun d => d.word.length).sum ≤ localCodeSizeBound m k at hc
  have hcost' : cost ≤ (30 * ((N + 1) * N) + 40) * localCodeSizeBound m k + 1 := by
    rw [equationCosts_eq] at hcost
    let a := ds.length
    let b := (ds.map fun d => d.word.length).sum
    let B := 30 * ((N + 1) * N) + 40
    have h₁ := Nat.mul_le_mul_right a (show 30 * (ps.flatMap unary).length + 30 ≤ B by dsimp [B]; omega)
    have h₂ := Nat.mul_le_mul_right b (show 10 ≤ B by dsimp [B]; omega)
    calc
      cost ≤ (30 * (ps.flatMap unary).length + 30) * a + 10 * b + 1 := hcost
      _ ≤ B * a + B * b + 1 := Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 1
      _ = B * (a + b) + 1 := by rw [Nat.mul_add]
      _ ≤ B * localCodeSizeBound m k + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left B hc) 1
  have hcard := Fintype.card_le_of_injective (rowSlot P) (rowSlot P).injective
  have hlen : (scopeKeys P).length = Fintype.card P.val.Point + 1 := by
    simp [scopeKeys, Nat.add_comm]
  have hq' : q ≤ (2 * N + 3) * (Fintype.card (Key m k) + 1) + 1 := by
    rw [hlen, show 2 * (N + 1) + 1 = 2 * N + 3 by omega] at hq
    exact hq.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  exact ⟨Fintype.card P.val.Point + cost + q, by
    dsimp [afterScopeBudget]
    omega, Code.Runs.seq hdispatch hclear⟩

end RequestMachine

namespace RequestMachine

open StackProgram LocalTableDictionary

variable {m k : Nat}

private noncomputable def scopeItem (m k : Nat) : Code (Key m k) :=
  readScopeCode m k scopeRegister rowCount rowSlot afterScope

private noncomputable def scopeItemBudget (m k N : Nat) : Nat :=
  24 * N + 10 * ((N + 1) * N) + 15 + 3 * (k * (m + 1) + 1) +
    (3 * (k * m) + 7) * N + 10 + afterScopeBudget m k N

private theorem scope_ne_reversed (j : ScopeRegister) :
    (scopeRegister j : Key m k) ≠ reversed := by
  cases j <;> simp [scopeRegister, fixed, error, dimension, headerRegister_apply]

private theorem scope_ne_equationCount (j : ScopeRegister) :
    (scopeRegister j : Key m k) ≠ equationCount := by
  cases j <;> simp [scopeRegister, fixed, error, dimension, headerRegister_apply]

private theorem scopeItem_run
    (ps : List Nat) (N : Nat) (hpos : ∀ p ∈ ps, p ≠ 0) (hdim : ps.length ≤ N)
    (hlabels : (ps.flatMap unary).length ≤ (N + 1) * N)
    (s : Store (Key m k)) (hs : scopeInvariant ps N s)
    (he : (s error).head?.isSome = false) :
    ∃ t steps, steps ≤ scopeItemBudget m k N ∧ (scopeItem m k).Runs s t steps ∧
      t scopeCount = s scopeCount ∧ scopeInvariant ps N t ∧
      scopeObservation input error reversed equationCount t =
        appendScopeResult (scopeWordParser m k ps) (scopeObservation input error reversed equationCount s) := by
  classical
  obtain ⟨hout, hs⟩ := hs
  obtain ⟨hinLen, hl, hd, hc, hcount, hslots, haux, htally⟩ := hs he
  have hne {a b : ScopeRegister} (h : a ≠ b) :
      (scopeRegister a : Key m k) ≠ scopeRegister b := scopeRegister.injective.ne h
  let post := fun (t : Store (Key m k)) =>
    t scopeCount = s scopeCount ∧ scopeInvariant ps N t ∧
      scopeObservation input error reversed equationCount t =
        appendScopeResult (scopeWordParser m k ps) (scopeObservation input error reversed equationCount s)
  have hwrite
      (P : BoundedLocalSpace m k) (bs : Word) (rs : List P.val.Point) (rest : Word)
      (t : Store (Key m k))
      (hscan : scanScope m k ps (s input) = some (⟨P, bs, rs⟩, rest))
      (hi : t input = rest) (hm : t mask = bs) (her : t error = [])
      (hr : rowMarkers (rowSlot P) t rs.toFinset)
      (keep : ∀ j, j ≠ (input : Key m k) → j ≠ mask → (∀ a, j ≠ rowSlot P a) → t j = s j) :
      ∃ u c, c ≤ afterScopeBudget m k N ∧ (afterScope P).Runs t u c ∧ post u := by
    have hkeepFixed (j : Fin 21) (hji : j ≠ 0) (hjm : j ≠ 9) :
        t (fixed j) = s (fixed j) := keep _ (by simp [fixed, hji]) (by simp [fixed, hjm])
          (fun a => (rowSlot_ne_fixed P a j).symm)
    have haux' : writerAux t := by
      rcases haux with ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨(hkeepFixed 17 (by decide) (by decide)).trans h₁,
        (hkeepFixed 18 (by decide) (by decide)).trans h₂,
        (hkeepFixed 19 (by decide) (by decide)).trans h₃,
        (hkeepFixed 20 (by decide) (by decide)).trans h₄⟩
    obtain ⟨hmaskL, hrestL, _⟩ := scanScope_some_lengths hscan
    have hdim' : ps.length = (t mask).length := by rw [hm, hmaskL]
    have hl' : t labels = ps.flatMap unary :=
      (hkeepFixed 2 (by decide) (by decide)).trans hl
    obtain ⟨cost, hcost, hrun⟩ := afterScope_run ps N P rs.toFinset t hl' hdim' hdim
      hlabels haux' hr
    let u := afterScopeState ps P rs.toFinset t
    have huFrame (j : Key m k) (hm' : j ≠ mask) (hr' : ∀ a, j ≠ rowSlot P a)
        (hv' : j ≠ reversed) (ht' : j ≠ equationCount) : u j = t j :=
      afterScopeState_else ps rs.toFinset t j hm' hr' hv' ht'
    have huFixed (j : Fin 21) (hji : j ≠ 0) (hjm : j ≠ 9) (hjv : j ≠ 7) (hjt : j ≠ 8) :
        u (fixed j) = s (fixed j) :=
      (huFrame _ (by simp [fixed, hjm]) (fun a => (rowSlot_ne_fixed P a j).symm)
        (by simp [fixed, hjv]) (by simp [fixed, hjt])).trans (hkeepFixed j hji hjm)
    have huinput : u input = rest := by
      rw [huFrame input (by simp [fixed]) (fun a => (rowSlot_ne_fixed P a 0).symm)
        (by simp [fixed]) (by simp [fixed]), hi]
    have huerror : u error = [] := by
      rw [huFrame error (hne (by decide : .error ≠ .mask))
        (fun a => (rowSlot_ne_scope P a .error).symm) (scope_ne_reversed .error)
        (scope_ne_equationCount .error), her]
    have hurev : u reversed =
        ((localCodes rs.toFinset).flatMap (equationWord ps bs)).reverse ++ s reversed := by
      rw [show u reversed = _ from afterScopeState_rev ps P rs.toFinset t, hm,
        hkeepFixed 7 (by decide) (by decide)]
    have hutally : u equationCount =
        List.replicate (localCodes rs.toFinset).length true ++ s equationCount := by
      rw [show u equationCount = _ from afterScopeState_tally ps P rs.toFinset t,
        hkeepFixed 8 (by decide) (by decide)]
    refine ⟨u, cost, hcost, hrun, huFixed 4 (by decide) (by decide) (by decide) (by decide),
      ?_, ?_⟩
    · refine ⟨(huFixed 6 (by decide) (by decide) (by decide) (by decide)).trans hout,
        fun _ => ?_⟩
      refine ⟨by rw [huinput]; omega,
        (huFixed 2 (by decide) (by decide) (by decide) (by decide)).trans hl,
        ?_, ?_, (huFixed 5 (by decide) (by decide) (by decide) (by decide)).trans hcount,
        ?_, ?_, ?_⟩
      · change u (scopeRegister .dimension) = _
        have hm' := hne (by decide : .dimension ≠ .mask)
        have hr' := fun a => (rowSlot_ne_scope P a .dimension).symm
        rw [huFrame _ hm' hr' (scope_ne_reversed .dimension) (scope_ne_equationCount .dimension),
          keep _ (hne (by decide : .dimension ≠ .input)) hm' hr']
        exact hd
      · intro j hj hi hd
        by_cases hjm : j = .mask
        · subst j
          exact afterScopeState_mask ps P rs.toFinset t
        · have hm' := hne hjm
          have hr' := fun a => (rowSlot_ne_scope P a j).symm
          rw [huFrame _ hm' hr' (scope_ne_reversed j) (scope_ne_equationCount j),
            keep _ (hne hj) hm' hr']
          exact hc j hj hi hd
      · intro Q a
        by_cases h : Q = P
        · subst Q
          exact afterScopeState_row ps P rs.toFinset t a
        · have hm' := rowSlot_ne_fixed Q a 9
          have hr' := fun b => rowSlot_ne_of_ne h a b
          rw [huFrame _ hm' hr' (rowSlot_ne_fixed Q a 7) (rowSlot_ne_fixed Q a 8),
            keep _ (rowSlot_ne_fixed Q a 0) hm' hr']
          exact hslots Q a
      · rcases haux with ⟨h₁, h₂, h₃, h₄⟩
        exact ⟨(huFixed 17 (by decide) (by decide) (by decide) (by decide)).trans h₁,
          (huFixed 18 (by decide) (by decide) (by decide) (by decide)).trans h₂,
          (huFixed 19 (by decide) (by decide) (by decide) (by decide)).trans h₃,
          (huFixed 20 (by decide) (by decide) (by decide) (by decide)).trans h₄⟩
      · rw [hutally, List.length_append, List.length_replicate, List.replicate_add]
        exact congrArg (List.replicate (localCodes rs.toFinset).length true ++ ·) htally
    · have equation_eq : equationWord ps bs = fillEquationWord (ps.zip bs) := by
        funext d
        cases d <;> rfl
      have heren : (u error).head?.isSome = false := by rw [huerror]; rfl
      simp only [scopeObservation, he, heren, Bool.false_eq_true, ite_false, hurev, hutally,
        List.length_append, List.length_replicate, List.reverse_append, List.reverse_reverse,
        huinput, appendScopeResult, scopeWordParser, hscan, bind, Option.bind_some, pure,
        List.flatMap_def, equation_eq]
      simp [Nat.add_comm]
  obtain ⟨t, cost, hcost, hrun, hresult⟩ := readScopeCode_correct m k scopeRegister rowCount
    rowSlot afterScope s ps hpos hc hd hl hcount hslots rowCount_ne_scope rowSlot_ne_scope
    (fun P a => rowSlot_ne_fixed P a 5) (afterScopeBudget m k N) (fun _ _ t => post t) hwrite
  have hb : cost ≤ scopeItemBudget m k N := by
    apply hcost.trans
    change readScopeCost m k ps (s input).length (afterScopeBudget m k N) ≤ _
    dsimp [readScopeCost, scopeItemBudget]
    have hi := Nat.mul_le_mul_left (3 * (k * m) + 7) hinLen
    omega
  refine ⟨t, cost, hb, hrun, ?_⟩
  change (match scanScope m k ps (s input) with
    | none => t error ≠ [] ∧
        (∀ j, (∀ a, j ≠ scopeRegister a) → (∀ P a, j ≠ rowSlot P a) → t j = s j)
    | some (_, _) => post t) at hresult
  cases hh : scanScope m k ps (s input) with
  | none =>
    rw [hh] at hresult
    change _ ∧ _ at hresult
    obtain ⟨hbad, keep⟩ := hresult
    have ht : (t error).head?.isSome = true := by
      cases h : t error with
      | nil => exact (hbad h).elim
      | cons b tail => simp
    have hk := keep scopeCount scopeCount_ne_scope (fun P a => (rowSlot_ne_fixed P a 4).symm)
    have ho := keep output output_ne_scope (fun P a => (rowSlot_ne_fixed P a 6).symm)
    refine ⟨hk, ⟨ho.trans hout, fun h => ?_⟩, ?_⟩
    · rw [ht] at h
      contradiction
    · simp only [scopeObservation, ht, he, eq_self, ite_true, Bool.false_eq_true, ite_false,
        appendScopeResult, scopeWordParser, hh, bind, Option.bind_none, Option.map_none]
  | some q =>
    obtain ⟨parsed, rest⟩ := q
    rw [hh] at hresult
    exact hresult

end RequestMachine

namespace RequestMachine

open StackProgram HeaderEntry

private noncomputable def cleanupKeys (m k : Nat) : List (Key m k) :=
  ((Finset.univ : Finset (Key m k)).erase output).toList

private theorem cleanupKeys_mem {m k : Nat} (j : Key m k) :
    j ∈ cleanupKeys m k ↔ j ≠ output := by simp [cleanupKeys]

private noncomputable def payloadCode (m k : Nat) : Code (Key m k) :=
  .seq (readCountedCode input scopeCount error (scopeItem m k))
    (finishScopes input error reversed equationCount output (cleanupKeys m k))

private noncomputable def scopeItemTime (m k : Nat) : Polynomial Nat :=
  let x : Polynomial Nat := Polynomial.X
  let l := (x + 1) * x
  let A := Polynomial.C (Fintype.card (Key m k))
  let C := Polynomial.C (LocalTableDictionary.localCodeSizeBound m k)
  let writer := (30 * l + 40) * C + A + (2 * x + 3) * (A + 1) + 4
  24 * x + 10 * l + 15 + Polynomial.C (3 * (k * (m + 1) + 1)) +
    Polynomial.C (3 * (k * m) + 7) * x + 10 + writer

private theorem scopeItemTime_eval (m k N : Nat) :
    (scopeItemTime m k).eval N = scopeItemBudget m k N := by
  simp only [scopeItemTime, scopeItemBudget, afterScopeBudget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one]

private noncomputable def payloadTime (m k : Nat) : Polynomial Nat :=
  let x : Polynomial Nat := Polynomial.X
  let parser := 4 * x + 6 + (scopeItemTime m k + 4) * x
  let storage := (x + 1) * x + x + parser
  parser + (6 * storage + 7 + ((2 * storage + 1) *
    Polynomial.C (cleanupKeys m k).length + 1))

private theorem payloadTime_eval (m k N : Nat) :
    let parser := 4 * N + 6 + (scopeItemBudget m k N + 4) * N
    let storage := (N + 1) * N + N + parser
    (payloadTime m k).eval N =
      parser + (6 * storage + 7 + ((2 * storage + 1) * (cleanupKeys m k).length + 1)) := by
  simp [payloadTime, Polynomial.eval_add, Polynomial.eval_mul, scopeItemTime_eval, Nat.add_assoc]

variable {m k : Nat}

private noncomputable def payloadStore (ps : List Nat) (w : Word) : Store (Key m k) :=
  headerStore input labels dimension error (some (ps.flatMap unary, ps.length, w))

private theorem payloadStore_input (ps : List Nat) (w : Word) :
    payloadStore (m := m) (k := k) ps w input = w := by
  simp [payloadStore, headerStore, only, fixed, headerRegister_apply, dimension]

private theorem payloadStore_labels (ps : List Nat) (w : Word) :
    payloadStore (m := m) (k := k) ps w labels = ps.flatMap unary := by
  simp [payloadStore, headerStore, fixed, headerRegister_apply, dimension]

private theorem payloadStore_dimension (ps : List Nat) (w : Word) :
    payloadStore (m := m) (k := k) ps w dimension = List.replicate ps.length true := by
  simp [payloadStore, headerStore, Tally]

private theorem payloadStore_clear (ps : List Nat) (w : Word) (j : Key m k)
    (hi : j ≠ input) (hl : j ≠ labels) (hd : j ≠ dimension) :
    payloadStore ps w j = [] := by
  change (Function.update (Function.update (only input w) labels (ps.flatMap unary))
    dimension (Tally ps.length)) j = []
  rw [Function.update_of_ne hd, Function.update_of_ne hl]
  simp [only, hi]

private theorem payloadStore_size (ps : List Nat) (w : Word) (N : Nat)
    (h : ps.length + w.length ≤ N) (hL : (ps.flatMap unary).length ≤ (N + 1) * N) (j : Key m k) :
    (payloadStore ps w j).length ≤ (N + 1) * N + N := by
  by_cases hi : j = input
  · subst j
    rw [payloadStore_input]
    omega
  by_cases hl : j = labels
  · subst j
    rw [payloadStore_labels]
    omega
  by_cases hd : j = dimension
  · subst j
    rw [payloadStore_dimension, List.length_replicate]
    omega
  rw [payloadStore_clear ps w j hi hl hd]
  simp

private theorem payloadStore_update (ps : List Nat) (w tail : Word) :
    Function.update (payloadStore (m := m) (k := k) ps w) input tail =
      payloadStore ps tail := by
  have hd : (input : Key m k) ≠ dimension := by simp [fixed, dimension, headerRegister_apply]
  have hl : (input : Key m k) ≠ labels := by simp [fixed]
  unfold payloadStore headerStore
  rw [Function.update_comm hd.symm, Function.update_comm hl.symm, only_update]

private theorem payloadStore_clean (ps : List Nat) (w : Word) (N : Nat) (hN : w.length ≤ N) :
    scopeInvariant ps N (payloadStore (m := m) (k := k) ps w) := by
  have hc (j : Key m k) := payloadStore_clear ps w j
  refine ⟨hc output (by simp [fixed]) (by simp [fixed]) (by simp [fixed, dimension, headerRegister_apply]), ?_⟩
  intro _
  refine ⟨(payloadStore_input ps w).symm ▸ hN, payloadStore_labels ps w,
    payloadStore_dimension ps w, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hi hl hd
    apply hc
    all_goals
      cases j <;> simp_all [scopeRegister, input, labels, dimension, error, headerRegister_apply, fixed]
  · apply hc <;> simp [fixed, dimension, headerRegister_apply]
  · intro P a
    apply hc <;> simp [rowSlot, fixed, dimension, headerRegister_apply]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply hc <;> simp [fixed, dimension, headerRegister_apply])
  · rw [hc equationCount (by simp [fixed]) (by simp [fixed]) (by simp [fixed, dimension, headerRegister_apply])]
    rfl

private theorem payload_run (P : PrimeSpace) (_hP : validArity P m) (w : Word) (N : Nat)
    (hN : (scalarLabels P).length + w.length ≤ N)
    (hL : ((scalarLabels P).flatMap unary).length ≤ (N + 1) * N) :
    ∃ steps ≤ (payloadTime m k).eval N,
      (payloadCode m k).Runs (payloadStore (scalarLabels P) w)
        (only output (bodyResult m k ((scalarLabels P).flatMap unary) (scalarLabels P).length w)) steps := by
  let ps := scalarLabels P
  let s : Store (Key m k) := payloadStore ps w
  have hi : s input = w := payloadStore_input ps w
  have hc (j : Key m k) := payloadStore_clear ps w j
  have hf₁ : s scopeCount = [] := by apply hc <;> simp [fixed, dimension, headerRegister_apply]
  have hf₂ : s error = [] := by apply hc <;> simp [fixed, dimension, error, headerRegister_apply]
  have hf₃ : s reversed = [] := by apply hc <;> simp [fixed, dimension, headerRegister_apply]
  have hf₄ : s equationCount = [] := by apply hc <;> simp [fixed, dimension, headerRegister_apply]
  have hinit (n : Nat) (tail : Word) (hr : readUnary (s input) = some (n, tail)) :
      scopeInvariant ps N (Function.update s input tail) := by
    have hw := readUnary_exact.mp hr
    have htail : tail.length ≤ N := by
      rw [hi] at hw
      have hsub := congrArg List.length hw
      simp only [List.length_append] at hsub
      change ps.length + w.length ≤ N at hN
      omega
    rw [show s = payloadStore ps w from rfl, payloadStore_update]
    exact payloadStore_clean ps tail N htail
  have hin : (s input).length ≤ N := by rw [hi]; omega
  have hdim : ps.length ≤ N := by dsimp [ps]; omega
  have hpos : ∀ p ∈ ps, p ≠ 0 := LocalTableDictionary.scalarLabels_ne_zero P
  have hstable (t : Store (Key m k)) (ht : scopeInvariant ps N t)
      (he : t error = []) (_ : t input = []) :
      t equationCount = List.replicate (t equationCount).length true :=
    (ht.2 (by rw [he]; rfl)).2.2.2.2.2.2.2
  have hr := readCountedRequest_finish_rel_run
    (input : Key m k) scopeCount error reversed equationCount output (cleanupKeys m k)
    (by simp [fixed]) (by simp [fixed, error, headerRegister_apply]) (by simp [fixed, error, headerRegister_apply])
    (by simp [fixed]) (by simp [fixed]) (by simp [fixed]) (by simp [fixed, error, headerRegister_apply])
    (by simp [fixed]) (by simp [fixed]) (by simp [fixed]) (by simp [fixed]) (by simp [fixed])
    cleanupKeys_mem (scopeItem m k) (scopeWordParser m k ps) s hf₁ hf₂ hf₃ hf₄
    (scopeInvariant ps N) (scopeItemBudget m k N) N ((N + 1) * N + N) hin
    (payloadStore_size ps w N hN hL) hinit
    (fun t ht v => scopeInvariant_count ps N t v ht)
    (scopeItem_run ps N hpos hdim hL) hstable
  rw [payloadTime_eval]
  rw [hi] at hr
  simpa [payloadCode, s, ps, bodyResult_forLabels] using hr

private theorem polyTime (m k : Nat) (hm : 3 ≤ m) :
    TimeModelSpec.polyTime id id (runWithHeader m (bodyResult m k)) := by
  apply runWithHeader_polyTime (K := Key m k) headerRegister hm input headerCount headerLabels labels
    (by simp [fixed]) (by simp [fixed]) (by simp [fixed])
    (by simp [fixed]) (by simp [fixed]) (by simp [fixed])
    (by intro j; simp [fixed, headerRegister_apply]) (by intro j; simp [fixed, headerRegister_apply])
    (by intro j; simp [fixed, headerRegister_apply]) (by intro j; simp [fixed, headerRegister_apply])
    output (payloadCode m k) (bodyResult m k) (payloadTime m k)
  intro P hP w N
  dsimp only
  intro hN hL
  exact payload_run P hP w N hN hL

end RequestMachine

/-- The complete tag 6 word routine, certified on valid and malformed input. -/
theorem wordSubroutine : WordSubroutine := by
  intro m k hm
  refine ⟨HeaderEntry.runWithHeader m (StackProgram.bodyResult m k),
    RequestMachine.polyTime m k hm, ?_, ?_⟩
  · exact StackProgram.runWithHeader_bodyResult_encode hm
  · exact StackProgram.runWithHeader_bodyResult_malformed hm

end TopicsUA.CSP.Runtime.ScopedInitialWords
