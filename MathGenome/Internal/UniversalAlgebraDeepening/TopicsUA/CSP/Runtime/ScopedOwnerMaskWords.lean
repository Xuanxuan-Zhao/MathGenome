import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ScopedOwnerMaskWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.ScopedOwnerMaskWords
open ScopedOwnerMaskWordsSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec UniversalAlgebra
open TimeModelSpec (unary readUnary readIndex readTuple readList)

set_option maxHeartbeats 1800000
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

private theorem machine_init [Fintype K] (c : Code K) (input output : K) (w : Word) :
    Turing.initList (c.machine input output) w = atLabel (some c.entry) (only input w) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1

private theorem machine_halt [Fintype K] (c : Code K) (input output : K) (w : Word) :
    Turing.haltList (c.machine input output) w =
      (⟨none, none, only output w⟩ : Config K (Option c.Label)) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1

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

private def readUnaryCode (input tally status : K) : Code K :=
  .seq (scanOnes input tally)
    (.test input Option.isSome
      (.seq (.action (.pop input)) (.action (.push status true)))
      (.action (.push status false)))

private theorem readUnaryCode_some (input tally status : K) (hit : input ≠ tally)
    (his : input ≠ status) (hts : tally ≠ status)
    (s : Store K) (n : Nat) (tail : Word) :
    (readUnaryCode input tally status).Runs (Function.update s input (unary n ++ tail))
      (Function.update (Function.update (Function.update s input tail) tally
        (List.replicate n true ++ s tally)) status (true :: s status))
      (2 * n + 4) := by
  let u := Function.update (Function.update s input (false :: tail)) tally
    (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n (false :: tail) (by simp)
  have he : Function.update u input ((u input).tail) =
      Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally) := by
    dsimp [u]
    rw [Function.update_of_ne hit, Function.update_self, List.tail_cons,
      Function.update_comm hit.symm, Function.update_idem, Function.update_comm hit]
  have hp : (Action.pop input).perform u =
      Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally) := he
  have hpop := Code.Runs.action (Action.pop input) u
  rw [hp] at hpop
  have hpush := Code.Runs.action (Action.push status true)
    (Function.update (Function.update s input tail) tally (List.replicate n true ++ s tally))
  simp only [Action.perform, Function.update_of_ne hts.symm, Function.update_of_ne his.symm] at hpush
  have ht : (u input).head?.isSome = true := by simp [u, Function.update_of_ne hit]
  have hr := Code.Runs.seq hs (Code.Runs.yes (b := .action (.push status false))
    ht (Code.Runs.seq hpop hpush))
  simpa [readUnaryCode, unary, List.append_assoc, Nat.add_assoc, u] using hr

private theorem readUnaryCode_none (input tally status : K) (hit : input ≠ tally)
    (his : input ≠ status) (hts : tally ≠ status)
    (s : Store K) (n : Nat) :
    (readUnaryCode input tally status).Runs (Function.update s input (List.replicate n true))
      (Function.update (Function.update (Function.update s input []) tally
        (List.replicate n true ++ s tally)) status (false :: s status))
      (2 * n + 3) := by
  let u := Function.update (Function.update s input []) tally (List.replicate n true ++ s tally)
  have hs := scanOnes_run input tally hit s n [] (by simp)
  have ht : (u input).head?.isSome = false := by simp [u, Function.update_of_ne hit]
  have hpush := Code.Runs.action (Action.push status false) u
  simp only [Action.perform, u, Function.update_of_ne hts.symm, Function.update_of_ne his.symm] at hpush
  have hr := Code.Runs.seq hs (Code.Runs.no
    (a := .seq (.action (.pop input)) (.action (.push status true))) ht hpush)
  simpa [readUnaryCode, Nat.add_assoc, u] using hr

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

private def iterateRecords (step : Store K → Store K) : Nat → Store K → Store K
  | 0, s => s
  | n + 1, s => iterateRecords step n (step s)

/-- A uniform callback estimate yields a bounded run on arbitrary words
satisfying the caller's initial invariant. The callback receives a read-only
view of the remaining count. -/
private theorem repeatUnlessError_run (count error : K) (hce : count ≠ error) (body : Code K)
    (step : Store K → Store K) (invariant : Store K → Prop) (B : Nat)
    (hnext : ∀ s, invariant s → invariant (step s))
    (hskip : ∀ s, invariant s → (s error).head?.isSome = true → step s = s)
    (hbody : ∀ s, invariant s → (s error).head?.isSome = false → ∀ tally : Word,
      ∃ steps ≤ B, body.Runs (Function.update s count tally)
        (Function.update (step s) count tally) steps)
    (n : Nat) (s : Store K) (hs : invariant s) :
    ∃ steps ≤ (B + 4) * n + 1,
      (repeatUnlessError count error body).Runs
        (Function.update s count (List.replicate n true))
        (Function.update (iterateRecords step n s) count []) steps := by
  induction n generalizing s with
  | zero =>
    exact ⟨1, by simp, Code.Runs.stop (by simp)⟩
  | succ n ih =>
    let tally := List.replicate n true
    let test := Code.test error Option.isSome (.action .skip) body
    have ht : ∃ steps ≤ B + 2,
        test.Runs (Function.update s count tally) (Function.update (step s) count tally) steps := by
      cases h : (s error).head?.isSome with
      | false =>
        obtain ⟨steps, hbound, hrun⟩ := hbody s hs h tally
        refine ⟨1 + steps, by omega, Code.Runs.no ?_ hrun⟩
        simpa [Function.update_of_ne hce.symm] using h
      | true =>
        refine ⟨2, by omega, ?_⟩
        rw [hskip s hs h]
        exact Code.Runs.yes (by simpa [Function.update_of_ne hce.symm] using h)
          (Code.Runs.action .skip _)
    obtain ⟨m, hm, hrun⟩ := ht
    obtain ⟨r, hr, hrest⟩ := ih (step s) (hnext s hs)
    have hp := Code.Runs.action (.pop count)
      (Function.update s count (List.replicate (n + 1) true))
    simp only [Action.perform, Function.update_self, List.replicate_succ, List.tail_cons,
      Function.update_idem] at hp
    refine ⟨1 + (1 + m) + r, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again (by simp [List.replicate_succ]) (Code.Runs.seq hp hrun) hrest

/-- The state change of a pair parser followed by a validation callback. -/
private def pairRecordStep (input prime dim error : K) (transform : Store K → Store K)
    (s : Store K) : Store K :=
  if (s error).head?.isSome then s else
    match readShapeEntry (s input) with
    | none => Function.update (Function.update s input []) error [true]
    | some ((p, d), tail) => transform (pairFields s input prime dim p d tail)

private theorem pairRecordStep_run (input prime dim error : K) (after : Code K)
    (hip : input ≠ prime) (hid : input ≠ dim) (hie : input ≠ error)
    (hpd : prime ≠ dim) (hpe : prime ≠ error) (hde : dim ≠ error)
    (transform : Store K → Store K) (B : Nat) (s : Store K)
    (hp : s prime = []) (hd : s dim = []) (he : (s error).head?.isSome = false)
    (hrun : ∀ p d tail, readShapeEntry (s input) = some ((p, d), tail) →
      let t := pairFields s input prime dim p d tail
      ∃ steps ≤ B, after.Runs t (transform t) steps) :
    ∃ steps ≤ 4 * (s input).length + 11 + B,
      (readPairWith input prime dim error after).Runs s
        (pairRecordStep input prime dim error transform s) steps := by
  have he' : s error = [] := by
    cases hw : s error with
    | nil => rfl
    | cons b tail => simp [hw] at he
  cases hread : readShapeEntry (s input) with
  | none =>
    obtain ⟨steps, hbound, hr⟩ := readPairWith_none input prime dim error after
      hip hid hie hpd hpe hde s hp hd he' hread
    exact ⟨steps, by omega, by simpa [pairRecordStep, he, hread] using hr⟩
  | some result =>
    obtain ⟨⟨p, d⟩, tail⟩ := result
    have hw : s input = unary p ++ unary d ++ tail := by
      simpa [encodeShapeEntry, List.append_assoc] using readShapeEntry_exact.mp hread
    have hlen : (s input).length = (p + 1) + (d + 1) + tail.length := by
      simpa [unary, List.length_append, List.length_replicate, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using congrArg List.length hw
    obtain ⟨steps, hbound, hr⟩ := hrun p d tail hread
    have h := readPairWith_some input prime dim error after hip hid hie hpd hpe hde
      s (transform (pairFields s input prime dim p d tail)) hp hd he' p d tail steps hr
    rw [← hw, Function.update_eq_self] at h
    exact ⟨2 * (p + d) + 8 + steps, by omega, by simpa [pairRecordStep, he, hread] using h⟩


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
private def transferZeros (source dest : K) : Code K :=
  .loop source Option.isSome (.seq (.action (.pop source)) (.action (.push dest false)))

private theorem transferZeros_run (source dest : K) (hne : source ≠ dest) (s : Store K) :
    (transferZeros source dest).Runs s
      (Function.update (Function.update s source []) dest
        (List.replicate (s source).length false ++ s dest))
      (3 * (s source).length + 1) := by
  have run (w : Word) (s : Store K) :
      (transferZeros source dest).Runs (Function.update s source w)
        (Function.update (Function.update s source []) dest
          (List.replicate w.length false ++ s dest))
        (3 * w.length + 1) := by
    induction w generalizing s with
    | nil =>
      have hrest : Function.update (Function.update s source []) dest (s dest) =
          Function.update s source [] := by
        rw [← Function.update_of_ne hne.symm _ s, Function.update_eq_self]
      simpa [transferZeros, hrest] using
        Code.Runs.stop (body := .seq (.action (.pop source)) (.action (.push dest false)))
          (f := Option.isSome) (s := Function.update s source ([] : Word)) (k := source) (by simp)
    | cons b w ih =>
      let t := Function.update s dest (false :: s dest)
      have hp := Code.Runs.action (.pop source) (Function.update s source (b :: w))
      simp only [Action.perform, Function.update_self, List.tail_cons, Function.update_idem] at hp
      have hp' := Code.Runs.action (.push dest false) (Function.update s source w)
      simp only [Action.perform, Function.update_of_ne hne.symm] at hp'
      rw [Function.update_comm hne] at hp'
      have hrest :
          Function.update (Function.update t source []) dest (List.replicate w.length false ++ t dest) =
          Function.update (Function.update s source []) dest
            (List.replicate (b :: w).length false ++ s dest) := by
        rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
        dsimp [t]
        rw [Function.update_self, Function.update_comm hne.symm _ [] s, Function.update_idem]
      have h := Code.Runs.again (k := source) (f := Option.isSome) (by simp)
        (Code.Runs.seq hp hp') (ih t)
      rw [hrest] at h
      convert h using 1 <;> first | rfl | (simp [List.length_cons] <;> omega) | omega
  simpa using run (s source) s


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

/-- Emit the prime label once per coordinate in a prime block. The aggregate
stream is accumulated in reverse order, so later blocks can be prepended
with no scan of the labels already written. -/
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
private def trialPrime (p : Nat) : Bool :=
  (decide (2 ≤ p)) && (List.range p).all (fun q => decide (2 ≤ q → p % q ≠ 0))

private theorem trialPrime_eq (p : Nat) : trialPrime p = decide p.Prime := by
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

variable {K : Type} [DecidableEq K]

private inductive ScalarRegister
  | input | labels | emitted | errors | val | prime | temporary
  deriving DecidableEq

private abbrev ScalarFrame := ScalarRegister → Word

private def scalarFrame (w labels emitted errors val prime temporary : Word) : ScalarFrame
  | .input => w
  | .labels => labels
  | .emitted => emitted
  | .errors => errors
  | .val => val
  | .prime => prime
  | .temporary => temporary

private theorem scalarFrame_update (w l o e v p f : Word) (r : ScalarRegister) (x : Word) :
    Function.update (scalarFrame w l o e v p f) r x =
      match r with
      | .input => scalarFrame x l o e v p f
      | .labels => scalarFrame w x o e v p f
      | .emitted => scalarFrame w l x e v p f
      | .errors => scalarFrame w l o x v p f
      | .val => scalarFrame w l o e x p f
      | .prime => scalarFrame w l o e v x f
      | .temporary => scalarFrame w l o e v p x := by
  cases r <;> funext j <;> cases j <;> rfl

variable (reg : ScalarRegister → K) (hinj : Function.Injective reg) (s : Store K)

include hinj

private theorem scalarRead_some (v : ScalarFrame) (a b : ScalarRegister)
    (hab : a ≠ b) (n : Nat) (w : Word) (ha : v a = unary n ++ w) :
    (readUnaryInto (reg a) (reg b) (reg .temporary)).Runs (withFrame reg s v)
      (withFrame reg s (Function.update (Function.update v a w) b (tally n ++ v b)))
      (2 * n + 3) := by
  have h := readUnaryInto_some (reg a) (reg b) (reg .temporary) (hinj.ne hab)
    (withFrame reg s v) n w
  simpa only [withFrame_update reg hinj, withFrame_get reg hinj, ← ha, Function.update_eq_self]
    using h

private theorem scalarRead_none (v : ScalarFrame) (a b : ScalarRegister)
    (hab : a ≠ b) (haf : a ≠ .temporary) (hbf : b ≠ .temporary)
    (n : Nat) (ha : v a = tally n) :
    (readUnaryInto (reg a) (reg b) (reg .temporary)).Runs (withFrame reg s v)
      (withFrame reg s (Function.update (Function.update (Function.update v a []) b
        (tally n ++ v b)) .temporary (true :: v .temporary))) (2 * n + 3) := by
  have h := readUnaryInto_none (reg a) (reg b) (reg .temporary) (hinj.ne hab)
    (hinj.ne haf) (hinj.ne hbf) (withFrame reg s v) n
  simpa only [withFrame_update reg hinj, withFrame_get reg hinj, ← ha, Function.update_eq_self]
    using h

private theorem scalarCopy_run (w l o e : Word) (n p : Nat) :
    (copyStack (reg .val) (reg .emitted) (reg .temporary)).Runs
      (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
      (withFrame reg s (scalarFrame w l (tally n ++ o) e (tally n) (tally p) []))
      (6 * n + 2) := by
  let v := scalarFrame w l o e (tally n) (tally p) []
  have h := copyStack_run (reg .val) (reg .emitted) (reg .temporary)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (withFrame reg s v) (by simp [withFrame_get reg hinj, v, scalarFrame])
  simpa only [withFrame_get reg hinj, withFrame_update reg hinj, v, scalarFrame_update,
    scalarFrame, List.length_replicate] using h

private theorem scalarCancel_run (w l o e : Word) (n p : Nat) :
    ∃ t ≤ 5 * min n p + 6,
      (cancelOnes (reg .val) (reg .prime) (reg .temporary)).Runs
        (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
        (withFrame reg s (scalarFrame w l o e (tally (n - p)) (tally (p - n)) [])) t := by
  let v := scalarFrame w l o e [] [] []
  obtain ⟨t, ht, h⟩ := cancelOnes_run (reg .val) (reg .prime) (reg .temporary)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (withFrame reg s v) (by simp [withFrame_get reg hinj, v, scalarFrame]) n p
  exact ⟨t, ht, by
    simpa only [tallyPair, v, withFrame_update reg hinj, scalarFrame_update] using h⟩

private def clearScalarTallies : Code K :=
  .seq (clearStack (reg .val)) (clearStack (reg .prime))

private theorem clearScalarTallies_run (w l o e : Word) (n p : Nat) :
    (clearScalarTallies reg).Runs
      (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
      (withFrame reg s (scalarFrame w l o e [] [] [])) ((2 * n + 1) + (2 * p + 1)) := by
  have h₁ := frameClear_run reg hinj s (scalarFrame w l o e (tally n) (tally p) []) .val
  have h₂ := frameClear_run reg hinj s (scalarFrame w l o e [] (tally p) []) .prime
  simp only [scalarFrame_update, scalarFrame, List.length_replicate] at h₁ h₂
  exact Code.Runs.seq h₁ h₂

private def checkScalarBound : Code K :=
  .test (reg .prime) Option.isSome (.action .skip) (.action (.push (reg .errors) true))

private theorem checkScalarBound_run (w l o e : Word) (n p : Nat) :
    (checkScalarBound reg).Runs
      (withFrame reg s (scalarFrame w l o e (tally (n - p)) (tally (p - n)) []))
      (withFrame reg s (scalarFrame w l o (if n < p then e else true :: e)
        (tally (n - p)) (tally (p - n)) [])) 2 := by
  let v := scalarFrame w l o e (tally (n - p)) (tally (p - n)) []
  have h : ((withFrame reg s v) (reg .prime)).head?.isSome = decide (p - n ≠ 0) := by
    simp only [withFrame_get reg hinj, v, scalarFrame, tally_head]
  by_cases hp : n < p
  · have hn : p - n ≠ 0 := by omega
    simpa [checkScalarBound, hp, v, Action.perform] using
      Code.Runs.yes (k := reg .prime) (f := Option.isSome)
        (b := .action (.push (reg .errors) true)) (by simpa [hn] using h)
        (Code.Runs.action .skip (withFrame reg s v))
  · have hn : p - n = 0 := by omega
    have hpush := framePush_run reg hinj s v .errors true
    simp only [v, scalarFrame_update, scalarFrame] at hpush
    have ht : ((withFrame reg s v) (reg .prime)).head?.isSome = false := by
      rw [h, hn]
      decide
    have htest := Code.Runs.no (k := reg .prime) (f := Option.isSome)
      (a := .action .skip) ht hpush
    simpa only [checkScalarBound, v, ite_eq_right hp] using htest

private def emitAndCheck : Code K :=
  .seq (copyStack (reg .val) (reg .emitted) (reg .temporary))
    (.seq (.action (.push (reg .emitted) false))
      (.seq (cancelOnes (reg .val) (reg .prime) (reg .temporary))
        (.seq (checkScalarBound reg) (clearScalarTallies reg))))

private theorem emitAndCheck_run (w l o e : Word) (n p : Nat) :
    ∃ steps ≤ 13 * n + 2 * p + 13,
      (emitAndCheck reg).Runs (withFrame reg s (scalarFrame w l o e (tally n) (tally p) []))
        (withFrame reg s (scalarFrame w l ((unary n).reverse ++ o)
          (if n < p then e else true :: e) [] [] [])) steps := by
  let o' := (unary n).reverse ++ o
  have ho' : false :: (tally n ++ o) = o' := by
    simp [o', unary, List.reverse_append, List.reverse_replicate]
  have hcopy := scalarCopy_run reg hinj s w l o e n p
  have hpush := framePush_run reg hinj s
    (scalarFrame w l (tally n ++ o) e (tally n) (tally p) []) .emitted false
  simp only [scalarFrame_update, scalarFrame, ho'] at hpush
  obtain ⟨t, ht, hcancel⟩ := scalarCancel_run reg hinj s w l o' e n p
  have hcheck := checkScalarBound_run reg hinj s w l o' e n p
  have hclear := clearScalarTallies_run reg hinj s w l o'
    (if n < p then e else true :: e) (n - p) (p - n)
  refine ⟨6 * n + 2 + (1 + (t + (2 + ((2 * (n - p) + 1) + (2 * (p - n) + 1))))), ?_,
    Code.Runs.seq hcopy
      (Code.Runs.seq hpush (Code.Runs.seq hcancel (Code.Runs.seq hcheck hclear)))⟩
  have hmin := Nat.min_le_left n p
  omega

private def rejectUnterminatedScalar : Code K :=
  .seq (.action (.pop (reg .temporary)))
    (.seq (.action (.push (reg .errors) true)) (clearScalarTallies reg))

private theorem rejectUnterminatedScalar_run (l o e : Word) (n p : Nat) :
    (rejectUnterminatedScalar reg).Runs
      (withFrame reg s (scalarFrame [] l o e (tally n) (tally p) [true]))
      (withFrame reg s (scalarFrame [] l o (true :: e) [] [] []))
      (1 + (1 + ((2 * n + 1) + (2 * p + 1)))) := by
  have hp := framePop_run reg hinj s (scalarFrame [] l o e (tally n) (tally p) [true]) .temporary
  have he := framePush_run reg hinj s (scalarFrame [] l o e (tally n) (tally p) []) .errors true
  simp only [scalarFrame, scalarFrame_update, List.tail_cons] at hp he
  exact Code.Runs.seq hp (Code.Runs.seq he (clearScalarTallies_run reg hinj s [] l o (true :: e) n p))

private def validateScalar : Code K :=
  .seq (readUnaryInto (reg .labels) (reg .prime) (reg .temporary))
    (.seq (readUnaryInto (reg .input) (reg .val) (reg .temporary))
      (.test (reg .temporary) Option.isSome (rejectUnterminatedScalar reg) (emitAndCheck reg)))

private theorem validateScalar_some (w l o e : Word) (n p : Nat) :
    ∃ steps ≤ 15 * n + 4 * p + 20,
      (validateScalar reg).Runs
        (withFrame reg s (scalarFrame (unary n ++ w) (unary p ++ l) o e [] [] []))
        (withFrame reg s (scalarFrame w l ((unary n).reverse ++ o)
          (if n < p then e else true :: e) [] [] [])) steps := by
  have hprime := scalarRead_some reg hinj s
    (scalarFrame (unary n ++ w) (unary p ++ l) o e [] [] []) .labels .prime (by decide) p l rfl
  have hval := scalarRead_some reg hinj s
    (scalarFrame (unary n ++ w) l o e [] (tally p) []) .input .val (by decide) n w rfl
  simp only [scalarFrame, scalarFrame_update, List.append_nil] at hprime hval
  obtain ⟨t, ht, h⟩ := emitAndCheck_run reg hinj s w l o e n p
  have htest := Code.Runs.no (k := reg .temporary) (f := Option.isSome)
    (a := rejectUnterminatedScalar reg) (by simp [withFrame_get reg hinj, scalarFrame]) h
  exact ⟨2 * p + 3 + (2 * n + 3 + (1 + t)), by omega,
    Code.Runs.seq hprime (Code.Runs.seq hval htest)⟩

private theorem validateScalar_none (l o e : Word) (n p : Nat) :
    ∃ steps ≤ 15 * n + 4 * p + 20,
      (validateScalar reg).Runs
        (withFrame reg s (scalarFrame (tally n) (unary p ++ l) o e [] [] []))
        (withFrame reg s (scalarFrame [] l o (true :: e) [] [] [])) steps := by
  have hprime := scalarRead_some reg hinj s
    (scalarFrame (tally n) (unary p ++ l) o e [] [] []) .labels .prime (by decide) p l rfl
  have hval := scalarRead_none reg hinj s (scalarFrame (tally n) l o e [] (tally p) [])
    .input .val (by decide) (by decide) (by decide) n rfl
  simp only [scalarFrame, scalarFrame_update, List.append_nil] at hprime hval
  have htest := Code.Runs.yes (k := reg .temporary) (f := Option.isSome)
    (b := emitAndCheck reg) (by simp [withFrame_get reg hinj, scalarFrame])
    (rejectUnterminatedScalar_run reg hinj s l o e n p)
  exact ⟨2 * p + 3 + (2 * n + 3 + (1 + (1 + (1 + ((2 * n + 1) + (2 * p + 1)))))),
    by omega, Code.Runs.seq hprime (Code.Runs.seq hval htest)⟩


/-- The reference scan records the remaining input, parsed scalar cells in
input order and number of malformed or out-of-range cells. -/
private def scanScalars : List Nat → Word → Word × Word × Nat
  | [], w => (w, [], 0)
  | p :: ps, w =>
    match readUnary w with
    | none =>
      let (rest, parsed, errors) := scanScalars ps []
      (rest, parsed, errors + 1)
    | some (n, tail) =>
      let (rest, parsed, errors) := scanScalars ps tail
      (rest, unary n ++ parsed, errors + (if n < p then 0 else 1))

private def validateScalars : Code K :=
  .loop (reg .labels) Option.isSome (validateScalar reg)

private theorem validateScalars_run (ps : List Nat) (w emitted errors : Word) :
    ∃ steps ≤ 15 * w.length + 21 * (ps.flatMap unary).length + 1,
      (validateScalars reg).Runs
        (withFrame reg s (scalarFrame w (ps.flatMap unary) emitted errors [] [] []))
        (withFrame reg s (scalarFrame (scanScalars ps w).1 []
          ((scanScalars ps w).2.1.reverse ++ emitted)
          (tally (scanScalars ps w).2.2 ++ errors) [] [] [])) steps := by
  induction ps generalizing w emitted errors with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    simpa [validateScalars, scanScalars] using
      Code.Runs.stop (k := reg .labels) (f := Option.isSome) (body := validateScalar reg)
        (s := withFrame reg s (scalarFrame w [] emitted errors [] [] []))
        (by simp [withFrame_get reg hinj, scalarFrame])
  | cons p ps ih =>
    let labels := ps.flatMap unary
    have hg (w o e : Word) :
        ((withFrame reg s (scalarFrame w (unary p ++ labels) o e [] [] []))
            (reg .labels)).head?.isSome = true := by
      cases p <;> simp [withFrame_get reg hinj, scalarFrame, unary, List.replicate_succ]
    cases hread : readUnary w with
    | none =>
      have hw : w = tally w.length := (readUnary_none_iff _).mp hread
      obtain ⟨a, ha, h₁⟩ := validateScalar_none reg hinj s labels emitted errors w.length p
      have hw' : scalarFrame (tally w.length) (unary p ++ labels) emitted errors [] [] [] =
          scalarFrame w (unary p ++ labels) emitted errors [] [] [] :=
        congrArg (fun x => scalarFrame x (unary p ++ labels) emitted errors [] [] []) hw.symm
      rw [hw'] at h₁
      obtain ⟨b, hb, h₂⟩ := ih [] emitted (true :: errors)
      have h := Code.Runs.again (k := reg .labels) (f := Option.isSome)
        (hg w emitted errors) h₁ h₂
      refine ⟨1 + a + b, ?_, ?_⟩
      · simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hb
        simp only [List.flatMap_cons, List.length_append, unary, List.length_replicate, List.length_singleton]
        dsimp [labels] at *
        omega
      · simpa [validateScalars, scanScalars, hread, labels, List.replicate_succ', List.append_assoc]
          using h
    | some a =>
      obtain ⟨n, tail⟩ := a
      have hw : w = unary n ++ tail := readUnary_exact.mp hread
      obtain ⟨a, ha, h₁⟩ := validateScalar_some reg hinj s tail labels emitted errors n p
      rw [← hw] at h₁
      obtain ⟨b, hb, h₂⟩ :=
        ih tail ((unary n).reverse ++ emitted) (if n < p then errors else true :: errors)
      have h := Code.Runs.again (k := reg .labels) (f := Option.isSome)
        (hg w emitted errors) h₁ h₂
      refine ⟨1 + a + b, ?_, ?_⟩
      · rw [hw]
        simp only [List.flatMap_cons, List.length_append, unary, List.length_replicate, List.length_singleton]
        omega
      · by_cases hn : n < p <;>
          simpa [validateScalars, scanScalars, hread, labels, hn, List.replicate_succ',
            List.reverse_append, List.append_assoc] using h

omit [DecidableEq K] hinj in
private theorem scanScalars_exact (ps : List Nat) (w : Word) :
    (scanScalars ps w).2.2 = 0 ↔
      ∃ vals, List.Forall₂ (fun p n => n < p) ps vals ∧
        w = vals.flatMap unary ++ (scanScalars ps w).1 ∧
        (scanScalars ps w).2.1 = vals.flatMap unary := by
  induction ps generalizing w with
  | nil =>
    constructor
    · intro _
      exact ⟨[], .nil, by simp [scanScalars], rfl⟩
    · intro _
      rfl
  | cons p ps ih =>
    cases hread : readUnary w with
    | none =>
      constructor
      · simp [scanScalars, hread]
      · rintro ⟨vals, hv, hw, _⟩
        cases hv with
        | cons hlt hrest =>
          simp only [List.flatMap_cons, List.append_assoc] at hw
          have contradiction := hread.symm.trans (readUnary_exact.mpr hw)
          cases contradiction
    | some val =>
      obtain ⟨n, tail⟩ := val
      have hw : w = unary n ++ tail := readUnary_exact.mp hread
      constructor
      · intro h
        have he : (scanScalars ps tail).2.2 = 0 ∧ n < p := by
          simpa [scanScalars, hread, Nat.add_eq_zero_iff] using h
        obtain ⟨vals, hvals, htail, hout⟩ := (ih tail).mp he.1
        refine ⟨n :: vals, .cons he.2 hvals, ?_, ?_⟩
        · calc
            w = unary n ++ tail := hw
            _ = unary n ++ (vals.flatMap unary ++ (scanScalars ps tail).1) :=
              congrArg (unary n ++ ·) htail
            _ = _ := by simp only [scanScalars, hread, List.flatMap_cons, List.append_assoc]
        · simp [scanScalars, hread, hout]
      · rintro ⟨vals, hv, he, hout⟩
        obtain ⟨n', ns, hlt, hrel, rfl⟩ := List.forall₂_cons_left_iff.mp hv
        have hx : readUnary w = some (n', ns.flatMap unary ++ (scanScalars ps tail).1) := by
          apply readUnary_exact.mpr
          simpa [scanScalars, hread, List.append_assoc] using he
        have heq := Option.some.inj (hread.symm.trans hx)
        rcases Prod.mk.inj heq with ⟨hn, htail⟩
        subst n'
        have ho : (scanScalars ps tail).2.1 = ns.flatMap unary := by
          simpa [scanScalars, hread] using hout
        have hzero := (ih tail).mpr ⟨ns, hrel, htail, ho⟩
        simp [scanScalars, hread, hlt, hzero]


omit [DecidableEq K] hinj in
private theorem scanScalars_good {ps vals : List Nat}
    (h : List.Forall₂ (fun p n => n < p) ps vals) (tail : Word) :
    scanScalars ps (vals.flatMap unary ++ tail) = (tail, vals.flatMap unary, 0) := by
  induction h with
  | nil => rfl
  | @cons p n ps vals hlt hrest ih =>
    have he : readUnary (List.flatMap unary (n :: vals) ++ tail) =
        some (n, vals.flatMap unary ++ tail) := readUnary_exact.mpr
        (by simp [List.append_assoc])
    simp only [List.flatMap_cons, List.append_assoc] at he ⊢
    simp [scanScalars, he, hlt, ih]

private theorem validateScalars_store_run (ps : List Nat)
    (hlabels : s (reg .labels) = ps.flatMap unary)
    (hval : s (reg .val) = []) (hprime : s (reg .prime) = []) (htmp : s (reg .temporary) = []) :
    let w := s (reg .input)
    let data := scanScalars ps w
    ∃ steps ≤ 15 * w.length + 21 * (ps.flatMap unary).length + 1,
      (validateScalars reg).Runs s
        (Function.update
          (Function.update (Function.update (Function.update s (reg .input) data.1)
            (reg .labels) []) (reg .emitted) (data.2.1.reverse ++ s (reg .emitted)))
          (reg .errors) (tally data.2.2 ++ s (reg .errors))) steps := by
  let w := s (reg .input)
  let o := s (reg .emitted)
  let e := s (reg .errors)
  let data := scanScalars ps w
  let v := scalarFrame w (ps.flatMap unary) o e [] [] []
  have hi : withFrame reg s v = s := by
    apply withFrame_initial reg hinj
    intro j
    cases j
    · rfl
    · exact hlabels
    · rfl
    · rfl
    · exact hval
    · exact hprime
    · exact htmp
  obtain ⟨t, ht, h⟩ := validateScalars_run reg hinj s ps w o e
  change (validateScalars reg).Runs (withFrame reg s v)
    (withFrame reg s (scalarFrame data.1 [] (data.2.1.reverse ++ o) (tally data.2.2 ++ e) [] [] []))
    t at h
  rw [hi] at h
  have ho :
      Function.update
        (Function.update (Function.update (Function.update (withFrame reg s v)
          (reg .input) data.1) (reg .labels) []) (reg .emitted) (data.2.1.reverse ++ o))
        (reg .errors) (tally data.2.2 ++ e) =
      withFrame reg s (scalarFrame data.1 [] (data.2.1.reverse ++ o) (tally data.2.2 ++ e) [] [] []) := by
    simp only [withFrame_update reg hinj, v, scalarFrame_update]
  rw [hi] at ho
  exact ⟨t, ht, ho.symm ▸ h⟩

end StackProgram

private theorem unaryLength (n : Nat) : (unary n).length = n + 1 := by simp [unary]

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
variable {K : Type} [DecidableEq K]

private def labelledHeader (semantic : Nat → Word → Option (Word × Nat × Word)) (w : Word) : Option (Word × Nat × Word) :=
  let (tail, ok) := prefixResult (unary 8) w
  if ok then (readUnary tail).bind fun (n, rest) => semantic n rest else none

private def headerPreambleBody (input count error : K) (middle : Code K) : Code K :=
  .test error Option.isSome (.action .skip)
    (.seq (readUnaryInto input count error)
      (.test error Option.isSome (.action .skip) middle))

private def headerPreamble (input count error : K) (middle : Code K) : Code K :=
  .seq (checkPrefix input error (unary 8)) (headerPreambleBody input count error middle)

private theorem headerPreamble_run (input count labels error total : K) (middle : Code K)
    (hic : input ≠ count) (hie : input ≠ error) (hce : count ≠ error)
    (frame : Store K → Prop) (budget : Polynomial Nat) (semantic : Nat → Word → Option (Word × Nat × Word))
    (hmid : ∀ n (w : Word) N, n + w.length ≤ N →
      ∃ t steps, steps ≤ budget.eval N ∧
        middle.Runs (Function.update (only input w) count (List.replicate n true)) t steps ∧
        labelHeaderResult input labels error total t = semantic n w ∧
        (∀ k, (t k).length ≤ (N + 1) * N + 1) ∧ ((t error).isEmpty → frame t))
    (w : Word) : ∃ t steps, steps ≤ 2 * w.length + 27 + budget.eval w.length ∧
      (headerPreamble input count error middle).Runs (only input w) t steps ∧
      labelHeaderResult input labels error total t = labelledHeader semantic w ∧
      (∀ k, (t k).length ≤ (w.length + 1) * w.length + 1) ∧ ((t error).isEmpty → frame t) := by
  let r := (prefixResult (unary 8) w).1
  let flag := (prefixResult (unary 8) w).2
  have hlen : r.length ≤ w.length := prefixResult_length _ _
  let start := only input w
  have hi : start input = w := by simp [start, only]
  have he : start error = [] := only_other _ _ _ hie.symm
  obtain ⟨p, hp, hprefix⟩ := checkPrefix_run input error hie (unary 8) start
  have hp' : p ≤ 19 := by simpa [unary] using hp
  simp only [hi, he, start, only_update] at hprefix
  change (checkPrefix input error (unary 8)).Runs start
    (Function.update (only input r) error (if flag then [] else [true])) p at hprefix
  let N := w.length
  cases hflag : flag with
  | false =>
    let t := Function.update (only input r) error [true]
    rw [hflag] at hprefix
    have herror : (t error).head?.isSome = true := by simp [t]
    have hbody : (headerPreambleBody input count error middle).Runs t t 2 :=
      Code.Runs.yes herror (Code.Runs.action .skip t)
    have hNle : N ≤ (N + 1) * N := by
      simpa using Nat.mul_le_mul_right N (show 1 ≤ N + 1 by omega)
    have hs : ∀ k, (t k).length ≤ (N + 1) * N + 1 :=
      stackLength_update _ _ _ _ (onlyLength _ _ _ (by omega)) (by simp [N])
    refine ⟨t, p + 2, by omega, Code.Runs.seq hprefix hbody, ?_, hs, by simp [t]⟩
    · change labelHeaderResult input labels error total t =
        (if flag then (readUnary r).bind (fun (n, rest) => semantic n rest) else none)
      simp [labelHeaderResult, t, hflag]
  | true =>
    rw [hflag] at hprefix
    have hx : only input r error = [] := only_other _ _ _ hie.symm
    have hex : Function.update (only input r) error [] = only input r := by
      calc
        _ = Function.update (only input r) error (only input r error) :=
          congrArg (Function.update (only input r) error) hx.symm
        _ = _ := Function.update_eq_self _ _
    simp only [ite_true, hex] at hprefix
    have herror : ((only input r) error).head?.isSome = false := by simp [hx]
    have hpure : labelledHeader semantic w = (readUnary r).bind (fun (n, rest) => semantic n rest) := by
      change (if flag then (readUnary r).bind (fun (n, rest) => semantic n rest) else none) = _
      simp [hflag]
    cases hread : readUnary r with
    | none =>
      let b := r.length
      let t := Function.update (Function.update (only input []) count (List.replicate b true))
        error [true]
      have hw := (readUnary_none_iff r).mp hread
      have hstep := readUnaryInto_none input count error hic hie hce (only input r) b
      have hxcount : only input r count = [] := only_other _ _ _ hic.symm
      simp only [hx, hxcount, List.append_nil, only_update] at hstep
      rw [← hw] at hstep
      have hstep' : (readUnaryInto input count error).Runs (only input r) t (2 * b + 3) := by
        unfold t
        rw [← hw]
        exact hstep
      have ht : (t error).head?.isSome = true := by simp [t]
      have h := Code.Runs.no (a := .action .skip) herror
        (Code.Runs.seq hstep' (Code.Runs.yes (b := middle) ht (Code.Runs.action .skip t)))
      have hNle : N ≤ (N + 1) * N := by
        simpa using Nat.mul_le_mul_right N (show 1 ≤ N + 1 by omega)
      have hsize : ∀ k, (t k).length ≤ (N + 1) * N + 1 :=
        stackLength_update _ _ _ _ (stackLength_update _ _ _ _
          (onlyLength _ _ _ (by dsimp [N] at *; omega)) (by simp only [List.length_replicate]; dsimp [b, N] at *; omega)) (by simp)
      refine ⟨t, p + (1 + ((2 * b + 3) + 2)), by dsimp [b]; omega,
        Code.Runs.seq hprefix h, ?_, hsize, by simp [t]⟩
      · simp [labelHeaderResult, t, hread, hpure]
    | some value =>
      obtain ⟨n, rest⟩ := value
      have hw : r = unary n ++ rest := readUnary_exact.mp hread
      have hsize : n + rest.length ≤ N := by
        have h := hlen
        simp only [hw, unary, List.length_append, List.length_replicate, List.length_singleton] at h
        exact (by dsimp [N]; omega)
      let t₀ := Function.update (only input rest) count (List.replicate n true)
      have hstep := readUnaryInto_some input count error hic (only input r) n rest
      have hxcount : only input r count = [] := only_other _ _ _ hic.symm
      simp only [hxcount, List.append_nil, only_update, ← hw] at hstep
      obtain ⟨t, steps, hsteps, hrun, hsem, hbnd, hframe⟩ := hmid n rest N hsize
      have ht : (t₀ error).head?.isSome = false := by simp [t₀, only, hce.symm, hie.symm]
      have h := Code.Runs.no (a := .action .skip) herror
        (Code.Runs.seq hstep (Code.Runs.no (a := .action .skip) ht hrun))
      refine ⟨t, p + (1 + ((2 * n + 3) + (1 + steps))), by dsimp [N] at *; omega,
        Code.Runs.seq hprefix h, ?_, hbnd, hframe⟩
      simp [hpure, hread, hsem]


end HeaderEntry
namespace HeaderEntry

open StackProgram

private def ownerHeader (m : Nat) (w : Word) : Option (Word × Nat × Word) :=
  labelledHeader (labelPayload m) w

private theorem expandedShape_shape (P : PrimeSpace) :
    expandedShape (shape P) = (MembershipQuerySpec.coordinates P).map (fun c => c.1.val) := by
  simp only [expandedShape, shape, MembershipQuerySpec.coordinates, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def]
  simp only [List.map_const', List.length_finRange]

private theorem expandedShape_length (ds : Shape) :
    (expandedShape ds).length = (ds.map Prod.snd).sum := by
  simp only [expandedShape, List.length_flatMap, List.length_replicate]

private theorem ownerHeader_exact {m : Nat} (hm : 3 ≤ m) {w labs tail : Word} {d : Nat} :
    ownerHeader m w = some (labs, d, tail) ↔
      ∃ P : PrimeSpace, validArity P m ∧ w = unary 8 ++ encodeSpace P ++ tail ∧
        let ps := (MembershipQuerySpec.coordinates P).map (fun c => c.1.val)
        labs = (ps.flatMap unary).reverse ∧ d = ps.length := by
  constructor
  · intro h
    unfold ownerHeader labelledHeader at h
    by_cases ht : (prefixResult (unary 8) w).2 = true
    · simp only [ht, ite_true] at h
      obtain ⟨⟨n, rest⟩, hn, hp⟩ := Option.bind_eq_some_iff.mp h
      unfold labelPayload at hp
      obtain ⟨⟨ds, fin⟩, hds, hc⟩ := Option.bind_eq_some_iff.mp hp
      by_cases hv : checkShape m ds = true
      · simp only [hv, ite_true, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨P, rfl, hvalid⟩ := (checkShape_eq_true m ds).mp hv
        refine ⟨P, ⟨hm, hvalid⟩, ?_, ?_⟩
        · have hs := (readCounted_exact (fun {_ _ _} => readShapeEntry_exact)).mp <|
              show readCounted readShapeEntry (prefixResult (unary 8) w).1 =
                  some (shape P, fin) by simp [readCounted, hn, hds]
          rw [← encodeSpace_shape] at hs
          rw [prefixResult_valid.mp ht, hs, List.append_assoc]
        · simp [← expandedShape_shape, expandedShape_length]
      · simp [hv] at hc
    · simp [ht] at h
  · rintro ⟨P, hv, rfl, hlabels, hd⟩
    have hspace := (readCounted_exact (fun {_ _ _} => readShapeEntry_exact)).mpr <|
      show encodeSpace P ++ tail = encodeList encodeShapeEntry (shape P) ++ tail by
        rw [encodeSpace_shape]
    have hok : checkShape m (shape P) = true :=
      (checkShape_eq_true m (shape P)).mpr ⟨P, rfl, hv.2⟩
    have hr : readUnary (encodeSpace P ++ tail) =
        some ((shape P).length, (shape P).flatMap encodeShapeEntry ++ tail) := by
      rw [encodeSpace_shape]
      exact readUnary_exact.mpr (by simp [encodeList, List.append_assoc])
    have hs : readList readShapeEntry (shape P).length ((shape P).flatMap encodeShapeEntry ++ tail) =
        some (shape P, tail) := by
      simpa only [readCounted, hr, bind, Option.bind_some] using hspace
    rw [List.append_assoc]
    simp [ownerHeader, labelledHeader, prefixResult_append, hr, labelPayload, hs,
      hok, hlabels, hd, expandedShape_shape, ← expandedShape_length]

private def ownerHeaderCode {K : Type} (reg : EntryRegister ↪ K)
    (m : Nat) (input count labels buffer : K) : Code K :=
  headerPreamble input count (reg .error) (readLabelEntries reg m input count labels buffer)

private theorem ownerHeader_run {K : Type} [DecidableEq K] (reg : EntryRegister ↪ K)
    (input count labels buffer : K) (hic : input ≠ count) (hil : input ≠ labels)
    (hib : input ≠ buffer) (hcl : count ≠ labels) (hcb : count ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count) (hl : ∀ i, reg i ≠ labels)
    (hb : ∀ i, reg i ≠ buffer)
    {m : Nat} (hm : 3 ≤ m) (w : Word) :
    ∃ t steps, steps ≤ 2 * w.length + 27 + labelBudget.eval w.length ∧
      (ownerHeaderCode reg m input count labels buffer).Runs (only input w) t steps ∧
      labelHeaderResult input labels (reg .error) (reg .total) t = ownerHeader m w ∧
      (∀ k, (t k).length ≤ (w.length + 1) * w.length + 1) ∧
      ((t (reg .error)).isEmpty →
        t count = [] ∧ t buffer = [] ∧ t (reg .total) = Tally (t (reg .total)).length ∧
        ∀ k, (∀ i, reg i ≠ k) → k ≠ input → k ≠ labels → t k = []) := by
  apply headerPreamble_run input count labels (reg .error) (reg .total) _ hic
    (hi .error).symm (hc .error).symm
  intro n rest N hN
  obtain ⟨t, steps, hsteps, hrun, hres, hcount, hbuffer, htotal, hother, hsize⟩ :=
    readLabelEntries_middle reg input count labels buffer hic hil hib hcl hcb hlb
      hi hc hl hb hm n rest N hN
  exact ⟨t, steps, hsteps, hrun, hres, hsize, fun _ => ⟨hcount, hbuffer, htotal, hother⟩⟩

end HeaderEntry
namespace HeaderEntry

open StackProgram

/-- A malformed header rejects before the payload routine is entered. -/
private def ownerDispatch (m : Nat) (onBody : Word → Nat → Word → Word) (w : Word) : Word :=
  match ownerHeader m w with
  | none => []
  | some (labels, dimension, body) => onBody labels dimension body

private def ownerRequestCode {K : Type} (reg : EntryRegister ↪ K)
    (m : Nat) (input count labels buffer : K) (keys : List K) (body : Code K) : Code K :=
  .seq (ownerHeaderCode reg m input count labels buffer)
    (.test (reg .error) Option.isSome (clearKeys keys) body)

private noncomputable def ownerRequestBudget (keys : Nat) (bodyBudget : Polynomial Nat) :
    Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  2 * X + 30 + labelBudget + bodyBudget +
    (2 * ((X + 1) * X + 1) + 1) * Polynomial.C keys

private theorem ownerRequest_polyTime {K : Type} [DecidableEq K] [Fintype K]
    (reg : EntryRegister ↪ K) (input count labels buffer output : K)
    (hic : input ≠ count) (hil : input ≠ labels) (hib : input ≠ buffer)
    (hcl : count ≠ labels) (hcb : count ≠ buffer) (hlb : labels ≠ buffer)
    (hi : ∀ i, reg i ≠ input) (hc : ∀ i, reg i ≠ count)
    (hl : ∀ i, reg i ≠ labels) (hb : ∀ i, reg i ≠ buffer)
    {m : Nat} (hm : 3 ≤ m) (body : Code K) (bodyBudget : Polynomial Nat)
    (onBody : Word → Nat → Word → Word)
    (bodyRuns : ∀ (s : Store K) (N : Nat),
      s (reg .error) = [] →
      s count = [] → s buffer = [] → s (reg .total) = Tally (s (reg .total)).length →
      (∀ k, (∀ i, reg i ≠ k) → k ≠ input → k ≠ labels → s k = []) →
      (∀ k, (s k).length ≤ (N + 1) * N + 1) →
      (∃ ps : List Nat, s labels = (ps.flatMap unary).reverse ∧
        ps.length = (s (reg .total)).length) →
      ∃ steps, steps ≤ bodyBudget.eval N ∧
        body.Runs s (only output (onBody (s labels) (s (reg .total)).length (s input))) steps) :
    TimeModelSpec.polyTime id id (ownerDispatch m onBody) := by
  let keys : List K := Finset.univ.toList
  have hkeys (k : K) : k ∈ keys := by simp [keys]
  apply Code.polyTime (ownerRequestCode reg m input count labels buffer keys body)
    input output id id _ (ownerRequestBudget keys.length bodyBudget)
  intro w
  obtain ⟨s, p, hp, hparse, hsem, hsize, hframe⟩ :=
    ownerHeader_run reg input count labels buffer hic hil hib hcl hcb hlb hi hc hl hb hm w
  cases herr : s (reg .error) with
  | nil =>
    have hnone : (s (reg .error)).head?.isSome = false := by simp [herr]
    have hgood : (s (reg .error)).isEmpty := by simp [herr]
    obtain ⟨hcount, hbuffer, htotal, hother⟩ := hframe hgood
    have hr : ownerHeader m w = some (s labels, (s (reg .total)).length, s input) := by
      simpa [labelHeaderResult, herr] using hsem.symm
    obtain ⟨P, _, _, hlabels, hlength⟩ := (ownerHeader_exact hm).mp hr
    obtain ⟨q, hq, hbody⟩ := bodyRuns s w.length herr hcount hbuffer htotal hother hsize
      ⟨(MembershipQuerySpec.coordinates P).map (fun c => c.1.val), hlabels, hlength.symm⟩
    have hresult : ownerDispatch m onBody w =
        onBody (s labels) (s (reg .total)).length (s input) := by
      simp [ownerDispatch, hr]
    rw [← hresult] at hbody
    refine ⟨p + (1 + q), ?_, Code.Runs.seq hparse (Code.Runs.no hnone hbody)⟩
    simp only [id_eq, ownerRequestBudget, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  | cons b rest =>
    have hsome : (s (reg .error)).head?.isSome = true := by simp [herr]
    obtain ⟨q, hq, hclean⟩ := clearKeys_run keys s ((w.length + 1) * w.length + 1)
      (fun k _ => hsize k)
    have hr : ownerHeader m w = none := by
      simpa [labelHeaderResult, herr] using hsem.symm
    have ht : withoutKeys keys s = only output (ownerDispatch m onBody w) := by
      funext k
      simp [withoutKeys, only, hkeys, ownerDispatch, hr]
    rw [ht] at hclean
    refine ⟨p + (1 + q), ?_, Code.Runs.seq hparse (Code.Runs.yes hsome hclean)⟩
    simp only [id_eq, ownerRequestBudget, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega

end HeaderEntry

/-- Read a fixed number of unary owner ordinals, each strictly below the
number of owners. -/
private def readOwnerOrdinals (n : Nat) : Nat → Word → Option (List Nat × Word)
  | 0, w => some ([], w)
  | d + 1, w => do
    let (owner, tail) ← readUnary w
    if owner < n then
      let (owners, rest) ← readOwnerOrdinals n d tail
      some (owner :: owners, rest)
    else none

private def readOwnerSetup (d : Nat) (w : Word) : Option (Nat × List Nat × Word) := do
  let (n, tail) ← readUnary w
  let (owners, rest) ← readOwnerOrdinals n d tail
  some (n, owners, rest)

private theorem readOwnerOrdinals_exact {n d : Nat} {w rest : Word} {os : List Nat} :
    readOwnerOrdinals n d w = some (os, rest) ↔
      os.length = d ∧ (∀ j ∈ os, j < n) ∧ w = os.flatMap unary ++ rest := by
  induction d generalizing w os with
  | zero =>
    cases os <;> simp [readOwnerOrdinals]
  | succ d ih =>
    constructor
    · intro h
      cases hu : readUnary w with
      | none => simp [readOwnerOrdinals, hu] at h
      | some x =>
        obtain ⟨a, tail⟩ := x
        by_cases ha : a < n
        · cases ht : readOwnerOrdinals n d tail with
          | none => simp [readOwnerOrdinals, hu, ha, ht] at h
          | some y =>
            obtain ⟨as, fin⟩ := y
            have he : a :: as = os ∧ fin = rest := by
              simpa [readOwnerOrdinals, hu, ha, ht] using h
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨hlen, hbound, hw⟩ := ih.mp ht
            refine ⟨by simp [hlen], ?_, ?_⟩
            · intro j hj
              rw [List.mem_cons] at hj
              rcases hj with rfl | hj
              · exact ha
              · exact hbound j hj
            · simp [readUnary_exact.mp hu, hw, List.append_assoc]
        · simp [readOwnerOrdinals, hu, ha] at h
    · rintro ⟨hd, hb, rfl⟩
      cases os with
      | nil => simp at hd
      | cons a as =>
        have ha := hb a (by simp)
        have ht : readOwnerOrdinals n d (as.flatMap unary ++ rest) = some (as, rest) :=
          ih.mpr ⟨Nat.succ.inj hd, fun j hj => hb j (List.mem_cons_of_mem _ hj), rfl⟩
        have hu : readUnary (unary a ++ (as.flatMap unary ++ rest)) =
            some (a, as.flatMap unary ++ rest) := readUnary_exact.mpr rfl
        simp [readOwnerOrdinals, List.append_assoc, hu, ha, ht]

private theorem readOwnerSetup_exact {d n : Nat} {w rest : Word} {os : List Nat} :
    readOwnerSetup d w = some (n, os, rest) ↔
      os.length = d ∧ (∀ j ∈ os, j < n) ∧ w = unary n ++ os.flatMap unary ++ rest := by
  constructor
  · intro h
    cases hu : readUnary w with
    | none => simp [readOwnerSetup, hu] at h
    | some x =>
      obtain ⟨n', tail⟩ := x
      cases ht : readOwnerOrdinals n' d tail with
      | none => simp [readOwnerSetup, hu, ht] at h
      | some y =>
        obtain ⟨os', rest'⟩ := y
        have he : n' = n ∧ os' = os ∧ rest' = rest := by
          simpa [readOwnerSetup, hu, ht] using h
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨hlen, hbound, hw⟩ := readOwnerOrdinals_exact.mp ht
        exact ⟨hlen, hbound, by rw [readUnary_exact.mp hu, hw, List.append_assoc]⟩
  · rintro ⟨hd, hb, rfl⟩
    have ht : readOwnerOrdinals n d (os.flatMap unary ++ rest) = some (os, rest) :=
      readOwnerOrdinals_exact.mpr ⟨hd, hb, rfl⟩
    have hu : readUnary (unary n ++ (os.flatMap unary ++ rest)) =
        some (n, os.flatMap unary ++ rest) := readUnary_exact.mpr rfl
    simp [readOwnerSetup, List.append_assoc, hu, ht]

namespace OwnerSetup

open StackProgram

private inductive Register
  | input | count | number | reverse | labels | owners | errors | value | prime | temporary
  deriving DecidableEq

private def scalarSlots : ScalarRegister → Register
  | .input => .input
  | .labels => .labels
  | .emitted => .reverse
  | .errors => .errors
  | .val => .value
  | .prime => .prime
  | .temporary => .temporary

private theorem scalarSlots_injective : Function.Injective scalarSlots := by
  intro x y h
  cases x <;> cases y <;> simp [scalarSlots] at h ⊢

private def frame (input count number reverse labels owners errors : Word) : Register → Word
  | .input => input
  | .count => count
  | .number => number
  | .reverse => reverse
  | .labels => labels
  | .owners => owners
  | .errors => errors
  | .value | .prime | .temporary => []

private theorem frame_update (w d n r l o e : Word) (k : Register) (z : Word) :
    Function.update (frame w d n r l o e) k z =
      match k with
      | .input => frame z d n r l o e
      | .count => frame w z n r l o e
      | .number => frame w d z r l o e
      | .reverse => frame w d n z l o e
      | .labels => frame w d n r z o e
      | .owners => frame w d n r l z e
      | .errors => frame w d n r l o z
      | .value | .prime | .temporary => Function.update (frame w d n r l o e) k z := by
  cases k <;> (try rfl) <;> funext j <;> cases j <;> rfl

variable {K : Type} [DecidableEq K] (reg : Register ↪ K) (base : Store K)

private def checkOrdinals : Code K :=
  .seq (appendCoordinateLabels (reg .number) (reg .count) (reg .reverse) (reg .temporary))
    (.seq (moveStack (reg .reverse) (reg .labels))
      (.seq (validateScalars (reg ∘ scalarSlots)) (moveStack (reg .reverse) (reg .owners))))

private def read : Code K :=
  .seq (readUnaryInto (reg .input) (reg .number) (reg .errors))
    (.test (reg .errors) Option.isSome (.action .skip) (checkOrdinals reg))

private theorem labels_length (d n : Nat) :
    ((List.replicate d n).flatMap unary).length = (n + 1) * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp [List.replicate_succ, unary, ih, Nat.mul_succ, Nat.add_comm, Nat.add_assoc]

private theorem scan_lengths (ps : List Nat) (w : Word) :
    (scanScalars ps w).1.length + (scanScalars ps w).2.1.length ≤ w.length ∧
      (scanScalars ps w).2.2 ≤ ps.length := by
  induction ps generalizing w with
  | nil => simp [scanScalars]
  | cons p ps ih =>
    cases h : readUnary w with
    | none =>
      have hd := ih []
      simp only [List.length_nil] at hd
      simp only [scanScalars, h, List.length_cons]
      change ((scanScalars ps []).1.length + (scanScalars ps []).2.1.length ≤ w.length) ∧
        ((scanScalars ps []).2.2 + 1 ≤ ps.length + 1)
      omega
    | some val =>
      obtain ⟨n, tail⟩ := val
      have hw : w = unary n ++ tail := readUnary_exact.mp h
      have hd := ih tail
      simp only [scanScalars, h, List.length_append, List.length_cons]
      rw [hw, List.length_append]
      have hbool : (if n < p then 0 else 1) ≤ 1 := by split <;> decide
      change ((scanScalars ps tail).1.length + ((unary n).length +
        (scanScalars ps tail).2.1.length) ≤ (unary n).length + tail.length) ∧
        ((scanScalars ps tail).2.2 + (if n < p then 0 else 1) ≤ ps.length + 1)
      omega

private theorem checkOrdinals_run (d n : Nat) (w : Word) :
    let a := scanScalars (List.replicate d n) w
    ∃ t ≤ (29 * n + 28) * d + 17 * w.length + 4,
      (checkOrdinals reg).Runs
        (withFrame reg base (frame w (tally d) (tally n) [] [] [] []))
        (withFrame reg base (frame a.1 [] (tally n) [] [] a.2.1 (tally a.2.2))) t := by
  let ps := List.replicate d n
  let a := scanScalars ps w
  let ls := ps.flatMap unary
  let initial := withFrame reg base (frame w (tally d) (tally n) [] [] [] [])
  let expanded := withFrame reg base (frame w [] (tally n) ls.reverse [] [] [])
  let labelled := withFrame reg base (frame w [] (tally n) [] ls [] [])
  let parsed := withFrame reg base (frame a.1 [] (tally n) a.2.1.reverse [] [] (tally a.2.2))
  let finish := withFrame reg base (frame a.1 [] (tally n) [] [] a.2.1 (tally a.2.2))
  have inj := reg.injective
  have key_ne {i j : Register} (h : i ≠ j) : reg i ≠ reg j := inj.ne h
  obtain ⟨e, he, hre⟩ := appendCoordinateLabels_run (reg .number) (reg .count)
    (reg .reverse) (reg .temporary) (key_ne (by decide)) (key_ne (by decide))
    (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide))
    initial n d (by simp [initial, withFrame_get reg inj, frame])
    (by simp [initial, withFrame_get reg inj, frame])
  have hinit : Function.update initial (reg .count) (tally d) = initial := by
    apply Function.update_eq_self_iff.mpr
    simp [initial, withFrame_get reg inj, frame]
  rw [hinit] at hre
  have hfirst :
      (appendCoordinateLabels (reg .number) (reg .count) (reg .reverse)
        (reg .temporary)).Runs initial expanded e := by
    simpa only [initial, expanded, ps, ls, withFrame_get reg inj,
      withFrame_update reg inj, frame, frame_update, List.append_nil] using hre
  have hsecond : (moveStack (reg .reverse) (reg .labels)).Runs expanded labelled
      (2 * ls.length + 1) := by
    have h := moveStack_run (reg .reverse) (reg .labels) (key_ne (by decide)) expanded
    simpa only [expanded, labelled, withFrame_get reg inj, withFrame_update reg inj,
      frame, frame_update, List.reverse_reverse, List.length_reverse, List.append_nil] using h
  have injS : Function.Injective (reg ∘ scalarSlots) := inj.comp scalarSlots_injective
  obtain ⟨v, hv, hrv⟩ := validateScalars_store_run (reg ∘ scalarSlots) injS labelled ps
    (by simp [labelled, ls, scalarSlots, withFrame_get reg inj, frame])
    (by simp [labelled, scalarSlots, withFrame_get reg inj, frame])
    (by simp [labelled, scalarSlots, withFrame_get reg inj, frame])
    (by simp [labelled, scalarSlots, withFrame_get reg inj, frame])
  have hthird : (validateScalars (reg ∘ scalarSlots)).Runs labelled parsed v := by
    simpa only [labelled, parsed, a, scalarSlots, Function.comp_apply, withFrame_get reg inj,
      withFrame_update reg inj, frame, frame_update, List.append_nil] using hrv
  have hv' : v ≤ 15 * w.length + 21 * ls.length + 1 := by
    simpa only [labelled, scalarSlots, Function.comp_apply, withFrame_get reg inj, frame, ls] using hv
  have hfourth : (moveStack (reg .reverse) (reg .owners)).Runs parsed finish
      (2 * a.2.1.length + 1) := by
    have h := moveStack_run (reg .reverse) (reg .owners) (key_ne (by decide)) parsed
    simpa only [parsed, finish, withFrame_get reg inj, withFrame_update reg inj,
      frame, frame_update, List.reverse_reverse, List.length_reverse, List.append_nil] using h
  have ha : a.2.1.length ≤ w.length := Nat.le_trans (Nat.le_add_left _ _) (scan_lengths ps w).1
  have hl : ls.length = (n + 1) * d := labels_length d n
  refine ⟨e + ((2 * ls.length + 1) + (v + (2 * a.2.1.length + 1))), ?_,
    Code.Runs.seq hfirst (Code.Runs.seq hsecond (Code.Runs.seq hthird hfourth))⟩
  rw [hl] at hv' ⊢
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at he hv' ⊢
  have h29 : 21 * (n * d) + 6 * (n * d) + 2 * (n * d) = 29 * (n * d) := by omega
  rw [Nat.mul_assoc] at he ⊢
  omega

private theorem forall₂_replicate_iff {d n : Nat} {os : List Nat} :
    List.Forall₂ (fun p a => a < p) (List.replicate d n) os ↔
    os.length = d ∧ ∀ j ∈ os, j < n := by
  induction d generalizing os with
  | zero => cases os <;> simp
  | succ d ih => cases os <;> simp [List.replicate_succ, ih, or_imp, forall_and,
      and_left_comm, and_comm]

private theorem checkOrdinals_exact (d n : Nat) (w : Word) :
    let a := scanScalars (List.replicate d n) w
    (a.2.2 = 0 ↔ ∃ os, readOwnerOrdinals n d w = some (os, a.1) ∧ a.2.1 = os.flatMap unary) := by
  simp [scanScalars_exact, forall₂_replicate_iff, readOwnerOrdinals_exact, and_assoc]

private def data (d : Nat) (w : Word) : Nat × Word × Word × Nat :=
  match readUnary w with
  | none => (w.length, [], [], 1)
  | some (n, tail) =>
    let a := scanScalars (List.replicate d n) tail
    (n, a.1, a.2.1, a.2.2)

private theorem data_sizes (d : Nat) (w : Word) :
    let a := data d w
    a.1 ≤ w.length ∧ a.2.1.length ≤ w.length ∧ a.2.2.1.length ≤ w.length ∧
      a.2.2.2 ≤ d + 1 := by
  cases h : readUnary w with
  | none => simp [data, h]
  | some x =>
    obtain ⟨n, tail⟩ := x
    have hs := scan_lengths (List.replicate d n) tail
    rw [List.length_replicate] at hs
    have hw := congrArg List.length (readUnary_exact.mp h)
    simp only [List.length_append, unary, List.length_replicate, List.length_singleton] at hw
    simp only [data, h]
    omega

private theorem data_exact (d : Nat) (w : Word) :
    let a := data d w
    (a.2.2.2 = 0 ↔ ∃ os, readOwnerSetup d w = some (a.1, os, a.2.1) ∧
      a.2.2.1 = os.flatMap unary) := by
  cases h : readUnary w with
  | none => simp [data, readOwnerSetup, h]
  | some x =>
    obtain ⟨n, tail⟩ := x
    simpa [data, readOwnerSetup, h, Option.bind_eq_some_iff] using checkOrdinals_exact d n tail

private theorem data_some {d n : Nat} {w rest : Word} {os : List Nat}
    (h : readOwnerSetup d w = some (n, os, rest)) :
    data d w = (n, rest, os.flatMap unary, 0) := by
  obtain ⟨hd, hb, rfl⟩ := readOwnerSetup_exact.mp h
  have hu : readUnary (unary n ++ os.flatMap unary ++ rest) =
      some (n, os.flatMap unary ++ rest) :=
    readUnary_exact.mpr (List.append_assoc _ _ _)
  have hv := scanScalars_good (forall₂_replicate_iff.mpr ⟨hd, hb⟩) rest
  simp only [data, hu, hv]

private theorem read_run (d : Nat) (w : Word) :
    let a := data d w
    let remains := if (readUnary w).isSome then [] else tally d
    ∃ t ≤ (29 * w.length + 28) * d + 19 * w.length + 8,
      (read reg).Runs (withFrame reg base (frame w (tally d) [] [] [] [] []))
        (withFrame reg base
          (frame a.2.1 remains (tally a.1) [] [] a.2.2.1 (tally a.2.2.2))) t := by
  have inj := reg.injective
  have key_ne {i j : Register} (h : i ≠ j) : reg i ≠ reg j := inj.ne h
  cases h : readUnary w with
  | none =>
    let initial := withFrame reg base (frame w (tally d) [] [] [] [] [])
    let finish := withFrame reg base (frame [] (tally d) (tally w.length) [] [] [] [true])
    have hword := (readUnary_none_iff w).mp h
    have hfirst : (readUnaryInto (reg .input) (reg .number) (reg .errors)).Runs initial
        finish (2 * w.length + 3) := by
      have hr := readUnaryInto_none (reg .input) (reg .number) (reg .errors)
        (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide)) initial w.length
      simpa only [initial, finish, withFrame_get reg inj, withFrame_update reg inj, frame,
        frame_update, List.append_nil, ← hword, Function.update_eq_self] using hr
    exact ⟨2 * w.length + 5, by omega, by
      simpa [read, data, h, initial, finish, Nat.add_assoc, Action.perform] using Code.Runs.seq hfirst
        (Code.Runs.yes (k := reg .errors) (f := Option.isSome) (b := checkOrdinals reg)
          (by simp [finish, withFrame_get reg inj, frame]) (Code.Runs.action .skip finish))⟩
  | some x =>
    obtain ⟨n, tail⟩ := x
    let initial := withFrame reg base (frame w (tally d) [] [] [] [] [])
    let after := withFrame reg base (frame tail (tally d) (tally n) [] [] [] [])
    have hw : w = unary n ++ tail := readUnary_exact.mp h
    have hsize := congrArg List.length hw
    simp only [List.length_append, unary, List.length_replicate, List.length_singleton] at hsize
    have hfirst : (readUnaryInto (reg .input) (reg .number) (reg .errors)).Runs initial
        after (2 * n + 3) := by
      have hr := readUnaryInto_some (reg .input) (reg .number) (reg .errors)
        (key_ne (by decide)) initial n tail
      simpa only [initial, after, withFrame_get reg inj, withFrame_update reg inj, frame,
        frame_update, List.append_nil, ← hw, Function.update_eq_self] using hr
    obtain ⟨t, ht, hr⟩ := checkOrdinals_run reg base d n tail
    have hm : (29 * n + 28) * d ≤ (29 * w.length + 28) * d := by
      apply Nat.mul_le_mul_right
      omega
    exact ⟨2 * n + 3 + (1 + t), by omega, by
      simpa [read, data, h, initial, after] using Code.Runs.seq hfirst
        (Code.Runs.no (k := reg .errors) (f := Option.isSome) (a := .action .skip)
          (by simp [after, withFrame_get reg inj, frame]) hr)⟩

end OwnerSetup

open ScopedOwnerMaskWordsSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open TimeModelSpec (unary readUnary readList)

private def readScalars : List Nat → Word → Option (List Nat × Word)
  | [], w => some ([], w)
  | p :: ps, w => do
    let (n, rest) ← readUnary w
    if n < p then
      let (ns, tail) ← readScalars ps rest
      return (n :: ns, tail)
    else none

private def readMaskValues (ps : List Nat) (n : Nat) :
    Word → Option (List (List (List Nat)) × Word) :=
  readList (readCounted (readScalars ps)) n

private def inflateSelected : List Bool → List Nat → Option (List (Option Nat))
  | [], [] => some []
  | [], _ :: _ => none
  | false :: mask, xs => (inflateSelected mask xs).map (none :: ·)
  | true :: _, [] => none
  | true :: mask, x :: xs => (inflateSelected mask xs).map (some x :: ·)

private def selectedLabels (ps : List Nat) (bits : List Bool) : List Nat :=
  (ps.zip bits).filterMap fun (p, b) => if b then some p else none

private def readMaskTarget (ps : List Nat) (w : Word) : Option (List Bool × List Nat) := do
  if ps.length ≤ w.length then
    let bits := w.take ps.length
    let (values, tail) ← readScalars (selectedLabels ps bits) (w.drop ps.length)
    if tail.isEmpty then some (bits, values) else none
  else none

private def readMaskTail (ps : List Nat) (w : Word) : Option (List (Option Nat)) := do
  let (bits, values) ← readMaskTarget ps w
  inflateSelected bits values

private def testMaskScalars (owner : Nat) :
    List Nat → List Nat → List (Option Nat) → Bool
  | [], [], [] => true
  | o :: os, x :: xs, y :: ys =>
    (match y with
      | none => true
      | some a => (o != owner) || (x == a)) && testMaskScalars owner os xs ys
  | _, _, _ => false

private def maskAnswers (owners : List Nat) (target : List (Option Nat))
    (values : List (List (List Nat))) : Word :=
  true :: values.zipIdx.flatMap (fun (rows, i) =>
    encodeList (fun b => [b]) (rows.map (fun row => testMaskScalars i owners row target)))

private def maskBody (ps : List Nat) (w : Word) : Word :=
  (do
    let (n, owners, rest) ← readOwnerSetup ps.length w
    let (values, tail) ← readMaskValues ps n rest
    let target ← readMaskTail ps tail
    return maskAnswers owners target values).getD []

private def scalarLabels (P : PrimeSpace) : List Nat :=
  (MembershipQuerySpec.coordinates P).map fun c => c.1.val

private theorem readScalars_exact {ps vs : List Nat} {w rest : Word} :
    readScalars ps w = some (vs, rest) ↔
      List.Forall₂ (fun p n => n < p) ps vs ∧ w = vs.flatMap unary ++ rest := by
  induction ps generalizing vs w with
  | nil =>
    cases vs <;> simp [readScalars]
  | cons p ps ih =>
    constructor
    · intro h
      cases hu : readUnary w with
      | none => simp [readScalars, hu] at h
      | some x =>
        obtain ⟨a, tail⟩ := x
        by_cases ha : a < p
        · cases ht : readScalars ps tail with
          | none => simp [readScalars, hu, ha, ht] at h
          | some y =>
            obtain ⟨as, fin⟩ := y
            have he : a :: as = vs ∧ fin = rest := by
              simpa [readScalars, hu, ha, ht] using h
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨hbound, hw⟩ := ih.mp ht
            exact ⟨.cons ha hbound, by simp [readUnary_exact.mp hu, hw, List.append_assoc]⟩
        · simp [readScalars, hu, ha] at h
    · rintro ⟨hb, rfl⟩
      obtain ⟨a, as, ha, hbound, rfl⟩ := List.forall₂_cons_left_iff.mp hb
      have ht : readScalars ps (as.flatMap unary ++ rest) = some (as, rest) :=
        ih.mpr ⟨hbound, rfl⟩
      have hu : readUnary (unary a ++ (as.flatMap unary ++ rest)) =
          some (a, as.flatMap unary ++ rest) := readUnary_exact.mpr rfl
      simp [readScalars, List.append_assoc, hu, ha, ht]

private theorem readRepeated_exact {α : Type} {read : Word → Option (α × Word)}
    {encode : α → Word} {V : α → Prop}
    (exactRead : ∀ {a w tail}, read w = some (a, tail) ↔ V a ∧ w = encode a ++ tail)
    {n : Nat} {xs : List α} {w tail : Word} :
    readList read n w = some (xs, tail) ↔
      xs.length = n ∧ (∀ a ∈ xs, V a) ∧ w = xs.flatMap encode ++ tail := by
  induction n generalizing xs w with
  | zero =>
    cases xs <;> simp [readList]
  | succ n ih =>
    constructor
    · intro h
      cases hu : read w with
      | none => simp [readList, hu] at h
      | some x =>
        obtain ⟨a, mid⟩ := x
        cases hr : readList read n mid with
        | none => simp [readList, hu, hr] at h
        | some y =>
          obtain ⟨as, rest⟩ := y
          have he : a :: as = xs ∧ rest = tail := by
            simpa [readList, hu, hr] using h
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨ha, hw⟩ := exactRead.mp hu
          obtain ⟨hlen, has, hm⟩ := ih.mp hr
          exact ⟨by simp [hlen], by simpa [ha] using has,
            by simp [hw, hm, List.append_assoc]⟩
    · rintro ⟨hlen, hv, rfl⟩
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        have hu : read (encode a ++ (as.flatMap encode ++ tail)) =
            some (a, as.flatMap encode ++ tail) :=
          exactRead.mpr ⟨hv a (by simp), rfl⟩
        have hr : readList read n (as.flatMap encode ++ tail) = some (as, tail) :=
          ih.mpr ⟨Nat.succ.inj hlen, fun b hb => hv b (List.mem_cons_of_mem a hb), rfl⟩
        simp [readList, List.append_assoc, hu, hr]

private theorem readMaskCounted_exact (ps : List Nat) {xs : List (List Nat)} {w tail : Word} :
    readCounted (readScalars ps) w = some (xs, tail) ↔
      (∀ row ∈ xs, List.Forall₂ (fun p n => n < p) ps row) ∧
        w = encodeList (List.flatMap unary) xs ++ tail := by
  constructor
  · intro h
    cases hu : readUnary w with
    | none => simp [readCounted, hu] at h
    | some x =>
      obtain ⟨n, rest⟩ := x
      have hr : readList (readScalars ps) n rest = some (xs, tail) := by
        simpa [readCounted, hu] using h
      obtain ⟨hlen, rows, hrest⟩ := (readRepeated_exact (fun {_ _ _} => readScalars_exact)).mp hr
      exact ⟨rows, by simp [readUnary_exact.mp hu, hrest, hlen, encodeList, List.append_assoc]⟩
  · rintro ⟨rows, rfl⟩
    have hu : readUnary (encodeList (List.flatMap unary) xs ++ tail) =
        some (xs.length, xs.flatMap (List.flatMap unary) ++ tail) := by
      apply readUnary_exact.mpr
      simp [encodeList, List.append_assoc]
    have hr : readList (readScalars ps) xs.length (xs.flatMap (List.flatMap unary) ++ tail) =
        some (xs, tail) :=
      (readRepeated_exact (fun {_ _ _} => readScalars_exact)).mpr ⟨rfl, rows, rfl⟩
    simp [readCounted, hu, hr]

private theorem readMaskValues_exact (ps : List Nat) {n : Nat}
    {xs : List (List (List Nat))} {w tail : Word} :
    readMaskValues ps n w = some (xs, tail) ↔
      xs.length = n ∧ (∀ rows ∈ xs, ∀ row ∈ rows, List.Forall₂ (fun p n => n < p) ps row) ∧
        w = xs.flatMap (encodeList (List.flatMap unary)) ++ tail :=
  readRepeated_exact (fun {_ _ _} => readMaskCounted_exact ps)

private theorem readMaskTarget_exact (ps : List Nat) {w bits : Word} {values : List Nat} :
    readMaskTarget ps w = some (bits, values) ↔
      bits.length = ps.length ∧
      List.Forall₂ (fun p n => n < p) (selectedLabels ps bits) values ∧
      w = bits ++ values.flatMap unary := by
  constructor
  · intro h
    by_cases hlen : ps.length ≤ w.length
    · simp only [readMaskTarget, ite_eq_left hlen, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨row, tail⟩, hread, hres⟩ := h
      have ht : tail = [] := by
        cases tail <;> simp_all
      subst tail
      simp at hres
      obtain ⟨rfl, rfl⟩ := hres
      obtain ⟨hv, hw⟩ := readScalars_exact.mp hread
      refine ⟨by simp [Nat.min_eq_left hlen], hv, ?_⟩
      simp only [List.append_nil] at hw
      rw [← hw, List.take_append_drop]
    · simp [readMaskTarget, hlen] at h
  · rintro ⟨hlen, hv, rfl⟩
    have hw : ps.length ≤ (bits ++ values.flatMap unary).length := by
      simp [← hlen]
    have ht : (bits ++ values.flatMap unary).take ps.length = bits := by simp [← hlen]
    have hd : (bits ++ values.flatMap unary).drop ps.length = values.flatMap unary := by
      simp [← hlen]
    have hr : readScalars (selectedLabels ps bits) (values.flatMap unary) = some (values, []) :=
      readScalars_exact.mpr ⟨hv, by simp⟩
    simp only [readMaskTarget, ite_eq_left hw, ht, hd, hr, bind, Option.bind_some,
      List.isEmpty_nil, ite_true]

private theorem coordinates_complete (P : PrimeSpace) (c : P.Coordinate) :
    c ∈ MembershipQuerySpec.coordinates P := by
  obtain ⟨p, i⟩ := c
  exact List.mem_flatMap.mpr ⟨p, by simp, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩

private theorem coordinates_nodup (P : PrimeSpace) :
    (MembershipQuerySpec.coordinates P).Nodup :=
  List.Nodup.sigma (Finset.sort_nodup _ _) (fun p => List.nodup_finRange (P.dimension p))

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
def matchesOwner {P : PrimeSpace} {n : Nat} (owner : P.Coordinate → Fin n)
    (v : Fin n) (s : Finset P.Coordinate) (x : (projectionSpace P s).Point) (y : P.Point) :
    Bool :=
  (MembershipQuerySpec.coordinates (projectionSpace P s)).all fun c =>
    (owner (ambientCoordinate s c) != v) ||
      ((y c.1 (ambientCoordinate s c).2).val == (x c.1 c.2).val)

private theorem masks_eq_scan {P : PrimeSpace} {n : Nat} (owner : P.Coordinate → Fin n)
    (values : Fin n → List P.Point) (v : Fin n) (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) :
    masks owner values s x v = (values v).map (matchesOwner owner v s x) := by
  unfold masks
  apply List.map_congr_left
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, matchesOwner, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq]
  constructor
  · intro h c _
    by_cases hc : owner (ambientCoordinate s c) = v
    · exact Or.inr (congrArg ZMod.val (h c.1 c.2 hc))
    · exact Or.inl hc
  · intro h p i hi
    let c : (projectionSpace P s).Coordinate := ⟨p, i⟩
    have hh := h c (coordinates_complete _ c)
    exact ZMod.val_injective _ (hh.resolve_left fun hn => hn hi)

private theorem inflateSelected_filter {α : Type} (cs : List α) (keep : α → Bool) (get : α → Nat) :
    inflateSelected (cs.map keep) ((cs.filter keep).map get) =
      some (cs.map fun c => if keep c then some (get c) else none) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : keep c <;> simp [inflateSelected, h, ih]
private theorem testMaskScalars_map {α : Type} (cs : List α)
    (owner : Nat) (ownerOf value : α → Nat) (target : α → Option Nat) :
    testMaskScalars owner (cs.map ownerOf) (cs.map value) (cs.map target) =
      cs.all (fun c => match target c with
        | none => true
        | some a => (ownerOf c != owner) || (value c == a)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [testMaskScalars, ih]

private def scalarAt {P : PrimeSpace} (x : P.Point) (c : P.Coordinate) : Nat :=
  (x c.1 c.2).val

private def selectedScalarAt {P : PrimeSpace} (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) (c : P.Coordinate) : Nat :=
  if h : c.2 ∈ blockCoordinates P s c.1 then
    (x c.1 ((selectIndex P s c.1).symm ⟨c.2, h⟩)).val
  else 0

private theorem ambientCoordinate_mem {P : PrimeSpace} (s : Finset P.Coordinate)
    (c : (projectionSpace P s).Coordinate) : ambientCoordinate s c ∈ s := by
  have h := (selectIndex P s c.1 c.2).property
  exact (Finset.mem_filter.mp h).2

private theorem selectedScalarAt_ambient {P : PrimeSpace} (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) (c : (projectionSpace P s).Coordinate) :
    selectedScalarAt s x (ambientCoordinate s c) = scalarAt x c := by
  unfold selectedScalarAt
  let e := selectIndex P s c.1
  change (if h : (e c.2).val ∈ blockCoordinates P s c.1 then
    (x c.1 (e.symm ⟨(e c.2).val, h⟩)).val else 0) = _
  rw [dite_eq_left (e c.2).property]
  change (x c.1 (e.symm (e c.2))).val = (x c.1 c.2).val
  rw [e.symm_apply_apply]


private def rawPoint {P : PrimeSpace} (x : P.Point) : List Nat :=
  (MembershipQuerySpec.coordinates P).map (scalarAt x)

private theorem encodePoint_eq {P : PrimeSpace} (x : P.Point) :
    encodeVector x = (rawPoint x).flatMap unary := by
  rw [encodeVector_flat, rawPoint, List.flatMap_map]
  rfl

private theorem rawPoint_bounded {P : PrimeSpace} (x : P.Point) :
    List.Forall₂ (fun p n => n < p) (scalarLabels P) (rawPoint x) := by
  unfold scalarLabels rawPoint
  generalize MembershipQuerySpec.coordinates P = cs
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (ZMod.val_lt (x c.1 c.2)) ih

private theorem selectedLabels_map {α : Type} (cs : List α) (label : α → Nat) (keep : α → Bool) :
    selectedLabels (cs.map label) (cs.map keep) = (cs.filter keep).map label := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : keep c <;> simpa [selectedLabels, h] using
      congrArg (if keep c then (label c :: ·) else id) ih

private theorem selectedLabels_typed {P : PrimeSpace} (s : Finset P.Coordinate) :
    selectedLabels (scalarLabels P) (encodeSelected P s) = scalarLabels (projectionSpace P s) := by
  rw [scalarLabels, encodeSelected, selectedLabels_map, ← ambientCoordinate_sort,
    List.map_map, scalarLabels]
  rfl

private def expandedTarget {P : PrimeSpace} (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) : List (Option Nat) :=
  (MembershipQuerySpec.coordinates P).map fun c =>
    if (decide (c ∈ s) : Bool) then some (selectedScalarAt s x c) else none

private theorem inflateSelected_typed {P : PrimeSpace} (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) :
    inflateSelected (encodeSelected P s) (rawPoint x) = some (expandedTarget s x) := by
  let cs := MembershipQuerySpec.coordinates P
  let keep : P.Coordinate → Bool := fun c => decide (c ∈ s)
  let get := selectedScalarAt s x
  have hx : (cs.filter keep).map get = rawPoint x := by
    rw [show cs.filter keep = (MembershipQuerySpec.coordinates (projectionSpace P s)).map
      (ambientCoordinate s) by exact (ambientCoordinate_sort s).symm, List.map_map]
    exact List.map_congr_left fun c _ => selectedScalarAt_ambient s x c
  have h := inflateSelected_filter cs keep get
  rw [hx] at h
  simpa [keep, expandedTarget, encodeSelected, cs, get] using h

private theorem readMaskTail_valid {P : PrimeSpace} (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) :
    readMaskTail (scalarLabels P) (encodeSelected P s ++ encodeVector x) =
      some (expandedTarget s x) := by
  have h : readMaskTarget (scalarLabels P) (encodeSelected P s ++ encodeVector x) =
      some (encodeSelected P s, rawPoint x) :=
    (readMaskTarget_exact (scalarLabels P)).mpr
      ⟨by simp [encodeSelected, scalarLabels], by
        rw [selectedLabels_typed]
        exact rawPoint_bounded x, by rw [encodePoint_eq]⟩
  simpa [readMaskTail, h] using inflateSelected_typed s x

private theorem testMaskScalars_agreement {P : PrimeSpace} {n : Nat}
    (owner : P.Coordinate → Fin n) (v : Fin n) (s : Finset P.Coordinate)
    (x : (projectionSpace P s).Point) (y : P.Point) :
    testMaskScalars v.val ((MembershipQuerySpec.coordinates P).map fun c => (owner c).val)
      (rawPoint y) (expandedTarget s x) = matchesOwner owner v s x y := by
  let cs := MembershipQuerySpec.coordinates P
  let locals := MembershipQuerySpec.coordinates (projectionSpace P s)
  let keep : P.Coordinate → Bool := fun c => decide (c ∈ s)
  let get := selectedScalarAt s x
  change testMaskScalars v.val (cs.map fun c => (owner c).val) (cs.map (scalarAt y))
    (cs.map fun c => if keep c then some (get c) else none) = _
  rw [testMaskScalars_map]
  have hkeep : ∀ (c : (projectionSpace P s).Coordinate), keep (ambientCoordinate s c) = true :=
    fun c => decide_eq_true (ambientCoordinate_mem s c)
  have hstep (c : (projectionSpace P s).Coordinate) :
      (match (if keep (ambientCoordinate s c) then some (get (ambientCoordinate s c)) else none) with
        | none => true
        | some a => ((owner (ambientCoordinate s c)).val != v.val) ||
            (scalarAt y (ambientCoordinate s c) == a)) =
        ((owner (ambientCoordinate s c) != v) ||
          (scalarAt y (ambientCoordinate s c) == scalarAt x c)) := by
    have he : get (ambientCoordinate s c) = scalarAt x c := selectedScalarAt_ambient s x c
    have ho : ((owner (ambientCoordinate s c)).val != v.val) =
        (owner (ambientCoordinate s c) != v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne]
      exact not_congr ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    simp [hkeep c, he, ho]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, matchesOwner]
  constructor
  · intro h c _
    have hc := h (ambientCoordinate s c) (coordinates_complete _ _)
    rwa [hstep c] at hc
  · intro h c hc
    by_cases he : keep c = true
    · have hmem : c ∈ locals.map (ambientCoordinate s) := by
        rw [ambientCoordinate_sort]
        exact List.mem_filter.mpr ⟨hc, he⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
      rw [hstep j]
      exact h j hj
    · have hfalse : keep c = false := Bool.eq_false_iff.mpr he
      simp [hfalse]

private def atOrdinal {α β : Type} [DecidableEq α] (cs : List α) (vs : List β)
    (seed : β) (c : α) : β :=
  vs[cs.idxOf c]?.getD seed

private theorem map_atOrdinal {α β : Type} [DecidableEq α] {cs : List α} (hn : cs.Nodup)
    (vs : List β) (seed : β) (hl : cs.length = vs.length) :
    cs.map (atOrdinal cs vs seed) = vs := by
  apply List.ext_getElem (by simpa using hl)
  intro i hi hj
  have hc : i < cs.length := by simpa using hi
  rw [List.getElem_map]
  simp only [atOrdinal, hn.idxOf_getElem i hc, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem decodePoint {P : PrimeSpace} (vs : List Nat)
    (h : List.Forall₂ (fun p n => n < p) (scalarLabels P) vs) :
    ∃ x : P.Point, rawPoint x = vs := by
  let cs := MembershipQuerySpec.coordinates P
  have hl : cs.length = vs.length := by simpa [cs, scalarLabels] using h.length_eq
  let a := atOrdinal cs vs 0
  have hb (c : P.Coordinate) : a c < c.1.val := by
    let i := cs.idxOf c
    have hc : i < cs.length := List.idxOf_lt_length_of_mem (coordinates_complete P c)
    have hv : i < vs.length := by rw [← hl]; exact hc
    have hp : i < (scalarLabels P).length := by simpa [scalarLabels, cs] using hc
    have he : (scalarLabels P)[i] = c.1.val := by
      change (cs.map (fun c => c.1.val))[i]'(by simpa using hc) = c.1.val
      rw [List.getElem_map, List.getElem_idxOf]
    have hr := h.get hp hv
    change vs[i] < (scalarLabels P)[i] at hr
    rw [he] at hr
    simpa [a, atOrdinal, List.getElem?_eq_getElem hv, i] using hr
  let x : P.Point := fun p i => (a ⟨p, i⟩ : ZMod p.val)
  refine ⟨x, ?_⟩
  have hx (c : P.Coordinate) : scalarAt x c = a c := ZMod.val_natCast_of_lt (hb c)
  rw [rawPoint, show scalarAt x = a from funext hx]
  exact map_atOrdinal (coordinates_nodup P) vs 0 hl

private theorem decodeSelection {P : PrimeSpace} (bs : List Bool)
    (hl : (scalarLabels P).length = bs.length) :
    ∃ selected : Finset P.Coordinate, encodeSelected P selected = bs := by
  let cs := MembershipQuerySpec.coordinates P
  let b := atOrdinal cs bs false
  let selected := Finset.univ.filter fun c : P.Coordinate => b c
  have hlen : cs.length = bs.length := by simpa [scalarLabels, cs] using hl
  have hb (c : P.Coordinate) : decide (c ∈ selected) = b c := by
    cases he : b c <;> simp [selected, he]
  refine ⟨selected, ?_⟩
  simp only [encodeSelected, hb]
  exact map_atOrdinal (coordinates_nodup P) bs false hlen

private def rawOwners {P : PrimeSpace} {n : Nat} (owner : P.Coordinate → Fin n) : List Nat :=
  (MembershipQuerySpec.coordinates P).map fun c => (owner c).val

private def rawValues {P : PrimeSpace} {n : Nat} (values : Fin n → List P.Point) :
    List (List (List Nat)) :=
  (List.finRange n).map fun v => (values v).map rawPoint

private theorem decodeOwners {P : PrimeSpace} {n : Nat} (os : List Nat)
    (hlen : os.length = (scalarLabels P).length) (hb : ∀ j ∈ os, j < n) :
    ∃ owner : P.Coordinate → Fin n, rawOwners owner = os := by
  let cs := MembershipQuerySpec.coordinates P
  have hcs : cs.length = os.length := by
    simpa [cs, scalarLabels] using hlen.symm
  have hi (c : P.Coordinate) : cs.idxOf c < os.length := by
    rw [← hcs]
    exact List.idxOf_lt_length_of_mem (coordinates_complete P c)
  let owner : P.Coordinate → Fin n := fun c =>
    ⟨os[cs.idxOf c]'(hi c), hb _ (List.getElem_mem _)⟩
  have hv (c : P.Coordinate) : (owner c).val = atOrdinal cs os 0 c := by
    simp [owner, atOrdinal, List.getElem?_eq_getElem (hi c)]
  refine ⟨owner, ?_⟩
  simp only [rawOwners, hv]
  exact map_atOrdinal (coordinates_nodup P) os 0 hcs

private theorem decodeRows {P : PrimeSpace} (rows : List (List Nat))
    (h : ∀ row ∈ rows, List.Forall₂ (fun p n => n < p) (scalarLabels P) row) :
    ∃ values : List P.Point, values.map rawPoint = rows := by
  induction rows with
  | nil => exact ⟨[], rfl⟩
  | cons row rows ih =>
    obtain ⟨x, hx⟩ := decodePoint row (h row (by simp))
    obtain ⟨xs, hxs⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨x :: xs, by simp [hx, hxs]⟩

private theorem decodeValues {P : PrimeSpace} {n : Nat}
    (xs : List (List (List Nat))) (hlen : xs.length = n)
    (hs : ∀ rows ∈ xs, ∀ row ∈ rows, List.Forall₂ (fun p n => n < p) (scalarLabels P) row) :
    ∃ values : Fin n → List P.Point, rawValues values = xs := by
  have hi (i : Fin n) : i.val < xs.length := hlen.symm ▸ i.isLt
  have H (i : Fin n) : ∃ vs : List P.Point, vs.map rawPoint = xs[i.val]'(hi i) :=
    decodeRows _ (hs _ (List.getElem_mem (hi i)))
  choose values hvalues using H
  refine ⟨values, ?_⟩
  apply List.ext_getElem (by simp [rawValues, hlen])
  intro i hi hj
  simp only [rawValues, List.getElem_map, List.getElem_finRange]
  exact hvalues ⟨i, hlen ▸ hj⟩

private theorem encodeBody_raw (r : Request) :
    r.encodeBody = unary r.ownerCount ++ (rawOwners r.owner).flatMap unary ++
      (rawValues r.values).flatMap (encodeList (List.flatMap unary)) ++
      (encodeSelected r.space r.selected ++ (rawPoint r.target).flatMap unary) := by
  simp only [Request.encodeBody, rawOwners, rawValues, encodeList, List.flatMap_map,
    List.length_map, List.append_assoc, ← encodePoint_eq]

private theorem zipIdx_finRange (n : Nat) :
    (List.finRange n).zipIdx = (List.finRange n).map fun i => (i, i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zipIdx]

private theorem maskAnswers_typed (r : Request) :
    maskAnswers (rawOwners r.owner) (expandedTarget r.selected r.target) (rawValues r.values) =
      r.result := by
  simp only [maskAnswers, Request.result, rawValues, List.zipIdx_map, zipIdx_finRange,
    List.map_map, List.flatMap_map, Function.comp_def, List.cons.injEq, true_and]
  apply List.flatMap_congr
  intro v _
  simp only [Prod.map, id_eq, masks_eq_scan, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact testMaskScalars_agreement r.owner v r.selected r.target a

private theorem maskBody_valid (r : Request) :
    maskBody (scalarLabels r.space) r.encodeBody = r.result := by
  let tail := encodeSelected r.space r.selected ++ (rawPoint r.target).flatMap unary
  let rest := (rawValues r.values).flatMap (encodeList (List.flatMap unary)) ++ tail
  have ho : readOwnerSetup (scalarLabels r.space).length r.encodeBody =
      some (r.ownerCount, rawOwners r.owner, rest) :=
    readOwnerSetup_exact.mpr ⟨by simp [scalarLabels, rawOwners], by
      intro j hj
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hj
      exact (r.owner c).isLt, by rw [encodeBody_raw, List.append_assoc]⟩
  have hv : readMaskValues (scalarLabels r.space) r.ownerCount rest =
      some (rawValues r.values, tail) :=
    (readMaskValues_exact (scalarLabels r.space)).mpr ⟨by simp [rawValues], by
      intro rows hrs row hr
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrs
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact rawPoint_bounded x, rfl⟩
  have ht : readMaskTail (scalarLabels r.space) tail = some (expandedTarget r.selected r.target) := by
    simpa only [tail, ← encodePoint_eq] using readMaskTail_valid r.selected r.target
  simpa [maskBody, ho, hv, ht] using maskAnswers_typed r

private theorem maskBody_malformed {P : PrimeSpace} {w : Word}
    (h : ¬ ∃ r : Request, r.space = P ∧ r.encodeBody = w) :
    maskBody (scalarLabels P) w = [] := by
  cases ho : readOwnerSetup (scalarLabels P).length w with
  | none => simp [maskBody, ho]
  | some raw =>
    obtain ⟨n, os, rest⟩ := raw
    cases hv : readMaskValues (scalarLabels P) n rest with
    | none => simp [maskBody, ho, hv]
    | some raw =>
      obtain ⟨xs, tail⟩ := raw
      cases ht : readMaskTarget (scalarLabels P) tail with
      | none => simp [maskBody, ho, hv, readMaskTail, ht]
      | some raw =>
        obtain ⟨bs, ts⟩ := raw
        obtain ⟨hol, hob, how⟩ := readOwnerSetup_exact.mp ho
        obtain ⟨hvl, hvb, hvw⟩ := (readMaskValues_exact (scalarLabels P)).mp hv
        obtain ⟨htl, htb, htw⟩ := (readMaskTarget_exact (scalarLabels P)).mp ht
        obtain ⟨owner, howner⟩ := decodeOwners os hol hob
        obtain ⟨values, hvalues⟩ := decodeValues xs hvl hvb
        obtain ⟨s, hs⟩ := decodeSelection bs htl.symm
        rw [← hs, selectedLabels_typed] at htb
        obtain ⟨x, hx⟩ := decodePoint ts htb
        exfalso
        apply h
        refine ⟨⟨P, n, owner, values, s, x⟩, rfl, ?_⟩
        simp only [encodeBody_raw, howner, hvalues, hs, hx, how, hvw, htw, List.append_assoc]

private theorem ownerDispatch_correct {m : Nat} (hm : 3 ≤ m)
    (onBody : Word → Nat → Word → Word)
    (bodyCorrect : ∀ (P : PrimeSpace) (w : Word), validArity P m →
      onBody ((scalarLabels P).flatMap unary).reverse (scalarLabels P).length w =
        maskBody (scalarLabels P) w) :
    (∀ r : Request, r.valid m → HeaderEntry.ownerDispatch m onBody r.encode = r.result) ∧
      (∀ w, (¬ ∃ r : Request, r.valid m ∧ r.encode = w) →
        HeaderEntry.ownerDispatch m onBody w = []) := by
  constructor
  · intro r hr
    have hh : HeaderEntry.ownerHeader m r.encode =
        some (((scalarLabels r.space).flatMap unary).reverse, (scalarLabels r.space).length,
          r.encodeBody) :=
      (HeaderEntry.ownerHeader_exact hm).mpr ⟨r.space, hr, rfl, rfl, rfl⟩
    simpa only [HeaderEntry.ownerDispatch, hh, bodyCorrect r.space r.encodeBody hr] using
      maskBody_valid r
  · intro w hw
    cases hh : HeaderEntry.ownerHeader m w with
    | none => simp [HeaderEntry.ownerDispatch, hh]
    | some a =>
      obtain ⟨labels, d, tail⟩ := a
      obtain ⟨P, hv, he, hl, hd⟩ := (HeaderEntry.ownerHeader_exact hm).mp hh
      rw [HeaderEntry.ownerDispatch, hh, hl, hd]
      change onBody ((scalarLabels P).flatMap unary).reverse (scalarLabels P).length tail = []
      rw [bodyCorrect P tail hv]
      apply maskBody_malformed
      rintro ⟨r, hr, henc⟩
      apply hw
      refine ⟨r, ?_, ?_⟩
      · simpa only [Request.valid, hr] using hv
      · simp only [Request.encode, hr, henc, he]

private theorem wordSubroutine_of_dispatch
    (machine : ∀ (m : Nat), 3 ≤ m → ∃ onBody : Word → Nat → Word → Word,
      TimeModelSpec.polyTime id id (HeaderEntry.ownerDispatch m onBody) ∧
      ∀ (P : PrimeSpace) (w : Word), validArity P m →
        onBody ((scalarLabels P).flatMap unary).reverse (scalarLabels P).length w =
          maskBody (scalarLabels P) w) :
    WordSubroutine := by
  intro m hm
  obtain ⟨onBody, htime, hbody⟩ := machine m hm
  exact ⟨HeaderEntry.ownerDispatch m onBody, htime, ownerDispatch_correct hm onBody hbody⟩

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
      Prod.snd, unary, List.length_replicate, List.length_singleton]
    omega

end StackProgram

namespace OwnerTarget

open StackProgram

private inductive Register
  | input | count | profile | mask | maskCopy | reverse | labels | target
  | errors | value | prime | temporary
  deriving DecidableEq

private def scalarSlots : ScalarRegister → Register
  | .input => .input
  | .labels => .labels
  | .emitted => .reverse
  | .errors => .errors
  | .val => .value
  | .prime => .prime
  | .temporary => .temporary

private theorem scalarSlots_injective : Function.Injective scalarSlots := by
  intro x y h
  cases x <;> cases y <;> simp [scalarSlots] at h ⊢

private def frame (input count profile mask maskCopy reverse labels target errors : Word) :
    Register → Word
  | .input => input
  | .count => count
  | .profile => profile
  | .mask => mask
  | .maskCopy => maskCopy
  | .reverse => reverse
  | .labels => labels
  | .target => target
  | .errors => errors
  | .value | .prime | .temporary => []

private theorem frame_update (w c p m mc r l a e : Word) (k : Register) (z : Word) :
    Function.update (frame w c p m mc r l a e) k z =
      match k with
      | .input => frame z c p m mc r l a e
      | .count => frame w z p m mc r l a e
      | .profile => frame w c z m mc r l a e
      | .mask => frame w c p z mc r l a e
      | .maskCopy => frame w c p m z r l a e
      | .reverse => frame w c p m mc z l a e
      | .labels => frame w c p m mc r z a e
      | .target => frame w c p m mc r l z e
      | .errors => frame w c p m mc r l a z
      | .value | .prime | .temporary => Function.update (frame w c p m mc r l a e) k z := by
  cases k <;> (try rfl) <;> funext j <;> cases j <;> rfl

variable {K : Type} [DecidableEq K] (reg : Register ↪ K) (base : Store K)

private def readCells : Code K :=
  .seq (copyStack (reg .profile) (reg .labels) (reg .temporary))
    (.seq (copyStack (reg .mask) (reg .maskCopy) (reg .temporary))
      (.seq (selectCells (reg .labels) (reg .maskCopy) (reg .reverse))
        (.seq (moveStack (reg .reverse) (reg .labels))
          (.seq (validateScalars (reg ∘ scalarSlots))
            (moveStack (reg .reverse) (reg .target))))))

private def read : Code K :=
  .seq (copyMask (reg .input) (reg .count) (reg .mask) (reg .reverse) (reg .errors))
    (.test (reg .errors) Option.isSome (.action .skip) (readCells reg))

private theorem selectLabels_eq (ps : List Nat) (bs : List Bool) :
    (selectedLabels ps bs).flatMap unary = selectedCells (bs.zip ps) := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp [selectedLabels, selectedCells]
  | cons p ps ih =>
    cases bs with
    | nil => simp [selectedLabels, selectedCells]
    | cons b bs =>
      simp only [selectedLabels, selectedCells] at ih
      cases b <;> simp [selectedLabels, selectedCells, ih]

private theorem selected_length_le (ps : List Nat) (bs : List Bool) :
    ((selectedLabels ps bs).flatMap unary).length ≤ (ps.flatMap unary).length := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp [selectedLabels]
  | cons p ps ih =>
    cases bs with
    | nil => simp [selectedLabels]
    | cons b bs =>
      cases b with
      | false => exact (ih bs).trans (by simp)
      | true => simpa [selectedLabels, List.filterMap_cons] using Nat.add_le_add_left (ih bs) (p + 1)

private theorem flat_zip (ps : List Nat) (bs : List Bool) (h : bs.length = ps.length) :
    (bs.zip ps).flatMap (unary ∘ Prod.snd) = ps.flatMap unary := by
  induction ps generalizing bs with
  | nil =>
    have hb : bs = [] := List.eq_nil_of_length_eq_zero h
    subst bs
    rfl
  | cons p ps ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h' : bs.length = ps.length := Nat.succ.inj h
      simp [ih bs h']

private theorem map_zip (ps : List Nat) (bs : List Bool) (h : bs.length = ps.length) :
    (bs.zip ps).map Prod.fst = bs := by
  induction ps generalizing bs with
  | nil =>
    have hb : bs = [] := List.eq_nil_of_length_eq_zero h
    subst bs
    rfl
  | cons p ps ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h' : bs.length = ps.length := Nat.succ.inj h
      simp [ih bs h']

private theorem readCells_run (ps : List Nat) (bs w : Word) (hbs : bs.length = ps.length) :
    let ls := ps.flatMap unary
    let a := scanScalars (selectedLabels ps bs) w
    ∃ t ≤ 31 * ls.length + 10 * ps.length + 17 * w.length + 8,
      (readCells reg).Runs
        (withFrame reg base (frame w [] ls bs [] [] [] [] []))
        (withFrame reg base (frame a.1 [] ls bs [] [] [] a.2.1 (tally a.2.2))) t := by
  let ls := ps.flatMap unary
  let chosen := selectedLabels ps bs
  let cs := chosen.flatMap unary
  let a := scanScalars chosen w
  let f := withFrame reg base
  let s0 := f (frame w [] ls bs [] [] [] [] [])
  let s1 := f (frame w [] ls bs [] [] ls [] [])
  let s2 := f (frame w [] ls bs bs [] ls [] [])
  let s3 := f (frame w [] ls bs [] cs.reverse [] [] [])
  let s4 := f (frame w [] ls bs [] [] cs [] [])
  let s5 := f (frame a.1 [] ls bs [] a.2.1.reverse [] [] (tally a.2.2))
  let s6 := f (frame a.1 [] ls bs [] [] [] a.2.1 (tally a.2.2))
  have inj := reg.injective
  have key_ne {i j : Register} (h : i ≠ j) : reg i ≠ reg j := inj.ne h
  have ht0 : s0 (reg .temporary) = [] := by simp [s0, f, withFrame_get reg inj, frame]
  have ht1 : s1 (reg .temporary) = [] := by simp [s1, f, withFrame_get reg inj, frame]
  have hfirst : (copyStack (reg .profile) (reg .labels) (reg .temporary)).Runs s0 s1
      (6 * ls.length + 2) := by
    have h := copyStack_run (reg .profile) (reg .labels) (reg .temporary)
      (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide)) s0 ht0
    simpa only [s0, s1, f, withFrame_get reg inj, withFrame_update reg inj, frame,
      frame_update, List.append_nil] using h
  have hsecond : (copyStack (reg .mask) (reg .maskCopy) (reg .temporary)).Runs s1 s2
      (6 * ps.length + 2) := by
    have h := copyStack_run (reg .mask) (reg .maskCopy) (reg .temporary)
      (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide)) s1 ht1
    simpa only [s1, s2, f, withFrame_get reg inj, withFrame_update reg inj, frame,
      frame_update, List.append_nil, hbs] using h
  obtain ⟨i, hi, hri⟩ := selectCells_run (reg .labels) (reg .maskCopy) (reg .reverse)
    (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide)) (bs.zip ps) s2 []
  have hthird : (selectCells (reg .labels) (reg .maskCopy) (reg .reverse)).Runs s2 s3 i := by
    simpa only [s2, s3, f, flat_zip ps bs hbs, map_zip ps bs hbs, ls, cs, chosen,
      ← selectLabels_eq ps bs, withFrame_get reg inj, withFrame_update reg inj,
      frame, frame_update, List.append_nil] using hri
  have hi' : i ≤ 2 * ls.length + 4 * ps.length + 1 := by
    simpa [flat_zip ps bs hbs, List.length_zip, hbs, ls] using hi
  have hfourth : (moveStack (reg .reverse) (reg .labels)).Runs s3 s4 (2 * cs.length + 1) := by
    have h := moveStack_run (reg .reverse) (reg .labels) (key_ne (by decide)) s3
    simpa only [s3, s4, f, withFrame_get reg inj, withFrame_update reg inj, frame, frame_update,
      List.reverse_reverse, List.length_reverse, List.append_nil] using h
  have injS : Function.Injective (reg ∘ scalarSlots) := inj.comp scalarSlots_injective
  obtain ⟨j, hj, hrj⟩ := validateScalars_store_run (reg ∘ scalarSlots) injS s4 chosen
    (by simp [s4, f, cs, scalarSlots, withFrame_get reg inj, frame])
    (by simp [s4, f, scalarSlots, withFrame_get reg inj, frame])
    (by simp [s4, f, scalarSlots, withFrame_get reg inj, frame])
    (by simp [s4, f, scalarSlots, withFrame_get reg inj, frame])
  have hfifth : (validateScalars (reg ∘ scalarSlots)).Runs s4 s5 j := by
    simpa only [s4, s5, f, a, scalarSlots, Function.comp_apply, withFrame_get reg inj,
      withFrame_update reg inj, frame, frame_update, List.append_nil] using hrj
  have hj' : j ≤ 15 * w.length + 21 * cs.length + 1 := by
    simpa only [s4, f, scalarSlots, Function.comp_apply, withFrame_get reg inj, frame, cs]
      using hj
  have hsixth : (moveStack (reg .reverse) (reg .target)).Runs s5 s6
      (2 * a.2.1.length + 1) := by
    have h := moveStack_run (reg .reverse) (reg .target) (key_ne (by decide)) s5
    simpa only [s5, s6, f, withFrame_get reg inj, withFrame_update reg inj, frame, frame_update,
      List.reverse_reverse, List.length_reverse, List.append_nil] using h
  have hcs : cs.length ≤ ls.length := selected_length_le ps bs
  have ha : a.2.1.length ≤ w.length := Nat.le_trans (Nat.le_add_left _ _) (OwnerSetup.scan_lengths chosen w).1
  refine ⟨(6 * ls.length + 2) + ((6 * ps.length + 2) +
      (i + ((2 * cs.length + 1) + (j + (2 * a.2.1.length + 1))))), ?_, ?_⟩
  · change _ ≤ 31 * ls.length + 10 * ps.length + 17 * w.length + 8
    omega
  · exact Code.Runs.seq hfirst (Code.Runs.seq hsecond
      (Code.Runs.seq hthird (Code.Runs.seq hfourth (Code.Runs.seq hfifth hsixth))))

private def data (ps : List Nat) (w : Word) : Word × Word × Word × Nat :=
  let bs := w.take ps.length
  if ps.length ≤ w.length then
    let a := scanScalars (selectedLabels ps bs) (w.drop ps.length)
    (a.1, bs, a.2.1, a.2.2)
  else ([], bs, [], ps.length - w.length)

private theorem data_exact (ps : List Nat) (w : Word) :
    let a := data ps w
    (a.2.2.2 = 0 ∧ a.1 = [] ↔ ∃ vs, readMaskTarget ps w = some (a.2.1, vs) ∧
      a.2.2.1 = vs.flatMap unary) := by
  let bs := w.take ps.length
  let tail := w.drop ps.length
  by_cases h : ps.length ≤ w.length
  · let ss := selectedLabels ps bs
    let a := scanScalars ss tail
    have hb : bs.length = ps.length := by simp [bs, h]
    have hd : data ps w = (a.1, bs, a.2.1, a.2.2) := by
      simp only [data, h, ite_true, a, ss, bs, tail]
    change (data ps w).2.2.2 = 0 ∧ (data ps w).1 = [] ↔ _
    rw [hd]
    change (a.2.2 = 0 ∧ a.1 = [] ↔ ∃ vs, readMaskTarget ps w = some (bs, vs) ∧
      a.2.1 = vs.flatMap unary)
    constructor
    · intro ha
      obtain ⟨vs, hv, hw, hos⟩ := (scanScalars_exact ss tail).mp ha.1
      have ht : tail = vs.flatMap unary := by rw [hw, ha.2, List.append_nil]
      refine ⟨vs, (readMaskTarget_exact ps).mpr ⟨hb, hv, ?_⟩, hos⟩
      calc
        w = bs ++ tail := (List.take_append_drop ps.length w).symm
        _ = _ := congrArg (bs ++ ·) ht
    · rintro ⟨vs, hr, _⟩
      obtain ⟨_, hv, hw⟩ := (readMaskTarget_exact ps).mp hr
      have ht : tail = vs.flatMap unary :=
        (congrArg (List.drop ps.length) hw).trans (List.drop_left' hb)
      have hs := scanScalars_good hv []
      rw [List.append_nil] at hs
      have ha : a = ([], vs.flatMap unary, 0) := by exact (congrArg (scanScalars ss) ht).trans hs
      simp only [ha, and_self]
  · have hn : ps.length - w.length ≠ 0 := by omega
    simp [data, readMaskTarget, h, hn]

private theorem data_some {ps : List Nat} {w bs : Word} {vs : List Nat}
    (hr : readMaskTarget ps w = some (bs, vs)) :
    data ps w = ([], bs, vs.flatMap unary, 0) := by
  obtain ⟨hb, hv, rfl⟩ := (readMaskTarget_exact ps).mp hr
  have hu : ps.length ≤ (bs ++ vs.flatMap unary).length := by simp [← hb]
  have ht : (bs ++ vs.flatMap unary).take ps.length = bs := by simp [← hb]
  have hd : (bs ++ vs.flatMap unary).drop ps.length = vs.flatMap unary := List.drop_left' hb
  have hs := scanScalars_good hv []
  simp only [List.append_nil] at hs
  simp only [data, hu, ite_true, ht, hd, hs]

private theorem data_sizes (ps : List Nat) (w : Word) :
    let a := data ps w
    a.1.length ≤ w.length ∧ a.2.1.length ≤ ps.length ∧ a.2.2.1.length ≤ w.length ∧
      a.2.2.2 ≤ ps.length := by
  unfold data
  split
  · rename_i h
    have ha := OwnerSetup.scan_lengths (selectedLabels ps (w.take ps.length)) (w.drop ps.length)
    have hb : (selectedLabels ps (w.take ps.length)).length ≤ ps.length := by
      unfold selectedLabels
      exact (List.length_filterMap_le _ _).trans (by simp [List.length_zip])
    simp only [List.length_take, List.length_drop] at ha ⊢
    omega
  · simp

private theorem read_run (ps : List Nat) (w : Word) :
    let ls := ps.flatMap unary
    let a := data ps w
    ∃ t ≤ 31 * ls.length + 16 * ps.length + 17 * w.length + 11,
      (read reg).Runs
        (withFrame reg base (frame w (tally ps.length) ls [] [] [] [] [] []))
        (withFrame reg base (frame a.1 [] ls a.2.1 [] [] [] a.2.2.1 (tally a.2.2.2))) t := by
  let ls := ps.flatMap unary
  let bs := w.take ps.length
  let tail := w.drop ps.length
  let missing := tally (ps.length - w.length)
  let s0 := withFrame reg base (frame w (tally ps.length) ls [] [] [] [] [] [])
  let s1 := withFrame reg base (frame tail [] ls bs [] [] [] [] missing)
  have inj := reg.injective
  have key_ne {i j : Register} (h : i ≠ j) : reg i ≠ reg j := inj.ne h
  obtain ⟨i, hi, hri⟩ := copyMask_run (reg .input) (reg .count) (reg .mask) (reg .reverse) (reg .errors)
    (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide))
    (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide)) (key_ne (by decide))
    (key_ne (by decide)) (key_ne (by decide)) s0 ps.length
    (by simp [s0, withFrame_get reg inj, frame]) (by simp [s0, withFrame_get reg inj, frame])
    (by simp [s0, withFrame_get reg inj, frame]) (by simp [s0, withFrame_get reg inj, frame])
  have hr : (copyMask (reg .input) (reg .count) (reg .mask) (reg .reverse) (reg .errors)).Runs s0 s1 i := by
    simpa only [s0, s1, bs, tail, missing, tally, withFrame_get reg inj, withFrame_update reg inj,
      frame, frame_update] using hri
  by_cases h : ps.length ≤ w.length
  · have hm : missing = [] := by simp [missing, Nat.sub_eq_zero_of_le h]
    have hb : bs.length = ps.length := by simp [bs, h]
    obtain ⟨j, hj, hjr⟩ := readCells_run reg base ps bs tail hb
    have htail : tail.length ≤ w.length := by simp [tail]
    have he : (s1 (reg .errors)).head?.isSome = false := by
      simp [s1, withFrame_get reg inj, frame, hm]
    have hcell : (readCells reg).Runs s1
        (withFrame reg base (frame (scanScalars (selectedLabels ps bs) tail).1 [] ls bs [] [] []
          (scanScalars (selectedLabels ps bs) tail).2.1 (tally (scanScalars (selectedLabels ps bs) tail).2.2))) j :=
      by simpa only [s1, ls, hm] using hjr
    exact ⟨i + (1 + j), by dsimp only [ls] at *; omega, by
      simpa only [read, data, h, ite_true, s0, ls, bs, tail] using Code.Runs.seq hr
        (Code.Runs.no (k := reg .errors) (f := Option.isSome) (a := .action .skip) he hcell)⟩
  · have ht : tail = [] := List.drop_eq_nil_of_le (by omega)
    have hm : ps.length - w.length ≠ 0 := by omega
    have he : (s1 (reg .errors)).head?.isSome = true := by
      simp [s1, withFrame_get reg inj, frame, missing, tally_head, hm]
    exact ⟨i + 2, by omega, by
      simpa only [read, data, h, ite_false, s0, ls, s1, tail, ht, bs, missing, Action.perform] using Code.Runs.seq hr
        (Code.Runs.yes (k := reg .errors) (f := Option.isSome) (b := readCells reg) he
          (Code.Runs.action .skip s1))⟩

end OwnerTarget


namespace MaskRows

open StackProgram

private inductive RowSlot
  | input | error | profile | labels | emitted | value | prime | temporary | buffer
  deriving DecidableEq

private def scalarMap : ScalarRegister ↪ RowSlot where
  toFun
    | .input => .input
    | .labels => .labels
    | .emitted => .emitted
    | .errors => .error
    | .val => .value
    | .prime => .prime
    | .temporary => .temporary
  inj' := by
    intro i j h
    cases i <;> cases j <;> first | rfl | contradiction

variable {K : Type} [DecidableEq K] (reg : RowSlot ↪ K)

private def scalarSlots : ScalarRegister ↪ K := scalarMap.trans reg

private def rowFrame (w e ps ls o : Word) : Store RowSlot
  | .input => w
  | .error => e
  | .profile => ps
  | .labels => ls
  | .emitted => o
  | _ => []

private noncomputable def atRow (s : Store K) (w e ps ls o : Word) : Store K :=
  withFrame reg s (rowFrame w e ps ls o)

private theorem frameProfile (s : Store K) (w e ps ls o : Word) (i : RowSlot) :
    atRow reg s w e ps ls o (reg i) = rowFrame w e ps ls o i :=
  withFrame_get reg reg.injective _ _ i

private theorem setInput (s : Store K) (w e ps ls o x : Word) :
    Function.update (atRow reg s w e ps ls o) (reg .input) x =
      atRow reg s x e ps ls o := by
  rw [atRow, withFrame_update reg reg.injective]
  congr 1
  funext i
  cases i <;> rfl

private theorem setError (s : Store K) (w e ps ls o x : Word) :
    Function.update (atRow reg s w e ps ls o) (reg .error) x =
      atRow reg s w x ps ls o := by
  rw [atRow, withFrame_update reg reg.injective]
  congr 1
  funext i
  cases i <;> rfl

private theorem setLabels (s : Store K) (w e ps ls o x : Word) :
    Function.update (atRow reg s w e ps ls o) (reg .labels) x =
      atRow reg s w e ps x o := by
  rw [atRow, withFrame_update reg reg.injective]
  congr 1
  funext i
  cases i <;> rfl

private theorem setEmitted (s : Store K) (w e ps ls o x : Word) :
    Function.update (atRow reg s w e ps ls o) (reg .emitted) x =
      atRow reg s w e ps ls x := by
  rw [atRow, withFrame_update reg reg.injective]
  congr 1
  funext i
  cases i <;> rfl

private def rejectRow : Code K :=
  .seq (clearStack (reg .input))
    (.seq (clearStack (reg .error)) (.action (.push (reg .error) true)))

private theorem rejectRow_run (s : Store K) (w e ps : Word) :
    (rejectRow reg).Runs (atRow reg s w e ps [] []) (atRow reg s [] [true] ps [] [])
      ((2 * w.length + 1) + ((2 * e.length + 1) + 1)) := by
  have h₁ := clearStack_run (reg .input) (atRow reg s w e ps [] [])
  have h₂ := clearStack_run (reg .error) (atRow reg s [] e ps [] [])
  have h₃ := Code.Runs.action (.push (reg .error) true) (atRow reg s [] [] ps [] [])
  simp only [frameProfile, rowFrame, setInput, setError, Action.perform] at h₁ h₂ h₃
  exact Code.Runs.seq h₁ (Code.Runs.seq h₂ h₃)

private def validateRow : Code K :=
  .seq (copyStack (reg .profile) (reg .labels) (reg .buffer))
    (.seq (validateScalars (scalarSlots reg))
      (.seq (clearStack (reg .emitted))
        (.test (reg .error) Option.isSome (rejectRow reg) (.action .skip))))

omit [DecidableEq K] in
private theorem scanAmounts (ps : List Nat) (w : Word) :
    (scanScalars ps w).1.length + (scanScalars ps w).2.1.length ≤ w.length ∧
      (scanScalars ps w).2.2 ≤ ps.length := by
  induction ps generalizing w with
  | nil => simp [scanScalars]
  | cons p ps ih =>
    cases h : readUnary w with
    | none =>
      have hd := ih []
      simp only [List.length_nil] at hd
      simp only [scanScalars, h, List.length_cons]
      change ((scanScalars ps []).1.length + (scanScalars ps []).2.1.length ≤ w.length) ∧
        ((scanScalars ps []).2.2 + 1 ≤ ps.length + 1)
      omega
    | some val =>
      obtain ⟨n, tail⟩ := val
      have hw : w = unary n ++ tail := readUnary_exact.mp h
      have hd := ih tail
      simp only [scanScalars, h, List.length_append, List.length_cons]
      rw [hw, List.length_append]
      have hbool : (if n < p then 0 else 1) ≤ 1 := by split <;> decide
      change ((scanScalars ps tail).1.length + ((unary n).length +
        (scanScalars ps tail).2.1.length) ≤ (unary n).length + tail.length) ∧
        ((scanScalars ps tail).2.2 + (if n < p then 0 else 1) ≤ ps.length + 1)
      omega


omit [DecidableEq K] in
private theorem countProfile (ps : List Nat) : ps.length ≤ (ps.flatMap unary).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hp := unaryLength p
    omega

private def residueCursor (ps : List Nat) (w : Word) : Option Word :=
  let out := scanScalars ps w
  if out.2.2 = 0 then some out.1 else none

omit [DecidableEq K] in
private theorem residueCursor_eq (ps : List Nat) (w : Word) :
    residueCursor ps w = (readScalars ps w).map Prod.snd := by
  induction ps generalizing w with
  | nil => simp [residueCursor, scanScalars, readScalars]
  | cons p ps ih =>
    cases h : readUnary w with
    | none => simp [residueCursor, scanScalars, readScalars, h]
    | some a =>
      rcases a with ⟨v, w'⟩
      by_cases hv : v < p
      · cases hr : readScalars ps w' with
        | none => simpa [residueCursor, scanScalars, readScalars, h, hv, hr] using ih w'
        | some a =>
          obtain ⟨vs, rest⟩ := a
          simpa [residueCursor, scanScalars, readScalars, h, hv, hr] using ih w'
      · simp [residueCursor, scanScalars, readScalars, h, hv]

private def cursorInput : Option Word → Word := (·.getD [])
private def cursorError : Option Word → Word := fun o => if o.isSome then [] else [true]

private theorem validateRow_run (s : Store K) (ps : List Nat) (w : Word) :
    ∃ steps ≤ 21 * w.length + 30 * (ps.flatMap unary).length + 12,
      (validateRow reg).Runs (atRow reg s w [] (ps.flatMap unary) [] [])
        (atRow reg s (cursorInput (residueCursor ps w)) (cursorError (residueCursor ps w))
          (ps.flatMap unary) [] []) steps := by
  let labels := ps.flatMap unary
  let data := scanScalars ps w
  have hc := copyStack_run (reg .profile) (reg .labels) (reg .buffer)
    (reg.injective.ne (by decide)) (reg.injective.ne (by decide))
    (reg.injective.ne (by decide)) (atRow reg s w [] labels [] [])
    (by simp [frameProfile, rowFrame])
  simp only [frameProfile, rowFrame, List.append_nil, setLabels] at hc
  let st := atRow reg s w [] labels labels []
  have hsi : st (scalarSlots reg .input) = w :=
    frameProfile reg s w [] labels labels [] .input
  have hso : st (scalarSlots reg .emitted) = [] :=
    frameProfile reg s w [] labels labels [] .emitted
  have hse : st (scalarSlots reg .errors) = [] :=
    frameProfile reg s w [] labels labels [] .error
  obtain ⟨t, ht, hv⟩ := validateScalars_store_run (scalarSlots reg)
    (scalarSlots reg).injective st ps
    (frameProfile reg s w [] labels labels [] .labels)
    (frameProfile reg s w [] labels labels [] .value)
    (frameProfile reg s w [] labels labels [] .prime)
    (frameProfile reg s w [] labels labels [] .temporary)
  rw [hsi] at ht
  simp only [hsi, hso, hse, List.append_nil] at hv
  change (validateScalars (scalarSlots reg)).Runs st
    (Function.update (Function.update (Function.update (Function.update st
      (reg .input) data.1) (reg .labels) []) (reg .emitted) data.2.1.reverse)
      (reg .error) (tally data.2.2)) t at hv
  simp only [st, setInput, setLabels, setEmitted, setError] at hv
  have he := clearStack_run (reg .emitted)
    (atRow reg s data.1 (tally data.2.2) labels [] data.2.1.reverse)
  simp only [frameProfile, rowFrame, setEmitted, List.length_reverse] at he
  obtain ⟨ha, hb⟩ := scanAmounts ps w
  have hpl := countProfile ps
  change data.1.length + data.2.1.length ≤ w.length at ha
  change data.2.2 ≤ ps.length at hb
  change t ≤ 15 * w.length + 21 * labels.length + 1 at ht
  change ps.length ≤ labels.length at hpl
  by_cases hz : data.2.2 = 0
  · have hn :
        ((atRow reg s data.1 (tally data.2.2) labels [] []) (reg .error)).head?.isSome = false := by
      simp [frameProfile, rowFrame, tally, hz]
    have hr := Code.Runs.no (k := reg .error) (f := Option.isSome) (a := rejectRow reg) hn
      (Code.Runs.action .skip (atRow reg s data.1 (tally data.2.2) labels [] []))
    refine ⟨6 * labels.length + 2 + (t + ((2 * data.2.1.length + 1) + (1 + 1))), ?_, ?_⟩
    · change _ ≤ 21 * w.length + 30 * labels.length + 12
      omega
    · have h := Code.Runs.seq hc (Code.Runs.seq hv (Code.Runs.seq he hr))
      simpa [validateRow, residueCursor, cursorInput, cursorError, ← show scanScalars ps w = data from rfl,
        show (scanScalars ps w).2.2 = 0 from hz, show tally data.2.2 = [] by simp [tally, hz],
        Action.perform, labels, data] using h
  · have hn :
        ((atRow reg s data.1 (tally data.2.2) labels [] []) (reg .error)).head?.isSome = true := by
      simp [frameProfile, rowFrame, tally_head, hz]
    have hr := Code.Runs.yes (k := reg .error) (f := Option.isSome) (b := .action .skip) hn
      (rejectRow_run reg s data.1 (tally data.2.2) labels)
    have h := Code.Runs.seq hc (Code.Runs.seq hv (Code.Runs.seq he hr))
    simp only [tally, List.length_replicate] at h
    refine ⟨6 * labels.length + 2 + (t + ((2 * data.2.1.length + 1) +
      (1 + ((2 * data.1.length + 1) + ((2 * data.2.2 + 1) + 1))))), ?_, ?_⟩
    · change _ ≤ 21 * w.length + 30 * labels.length + 12
      omega
    · simpa [validateRow, residueCursor, cursorInput, cursorError, data, labels,
        show (scanScalars ps w).2.2 ≠ 0 from hz] using h

end MaskRows


namespace CursorLoop

open StackProgram

private def readMany (parse : Word → Option Word) : Nat → Word → Option Word
  | 0, w => some w
  | n + 1, w => (parse w).bind (readMany parse n)

private def readCount (parse : Word → Option Word) (w : Word) : Option Word :=
  (readUnary w).bind fun (n, tail) => readMany parse n tail

private theorem readMany_eq {α : Type} (read : Word → Option (α × Word))
    (n : Nat) (w : Word) :
    readMany (fun x => (read x).map Prod.snd) n w = (readList read n w).map Prod.snd := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases h : read w with
    | none => simp [readMany, readList, h]
    | some x =>
      rcases x with ⟨a, tail⟩
      cases h' : readList read n tail with
      | none => simpa [readMany, readList, h, h'] using ih tail
      | some x =>
        rcases x with ⟨as, rest⟩
        simpa [readMany, readList, h, h'] using ih tail

private theorem readCount_eq {α : Type} (read : Word → Option (α × Word)) (w : Word) :
    readCount (fun x => (read x).map Prod.snd) w = (readCounted read w).map Prod.snd := by
  cases h : readUnary w with
  | none => simp [readCount, readCounted, h]
  | some x =>
    rcases x with ⟨n, tail⟩
    simpa [readCount, readCounted, h] using readMany_eq read n tail

private theorem readMany_shrinks (parse : Word → Option Word)
    (hshr : ∀ w tail, parse w = some tail → tail.length ≤ w.length)
    (n : Nat) {w tail : Word} (h : readMany parse n w = some tail) :
    tail.length ≤ w.length := by
  induction n generalizing w with
  | zero =>
    have hw : w = tail := Option.some.inj h
    exact hw ▸ le_rfl
  | succ n ih =>
    obtain ⟨r, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    exact (ih ht).trans (hshr w r hr)

private theorem readCount_shrinks (parse : Word → Option Word)
    (hshr : ∀ w tail, parse w = some tail → tail.length ≤ w.length)
    {w tail : Word} (h : readCount parse w = some tail) :
    tail.length ≤ w.length := by
  obtain ⟨⟨n, mid⟩, hu, hh⟩ := Option.bind_eq_some_iff.mp h
  have hm : mid.length ≤ w.length := by
    simp [readUnary_exact.mp hu]
  exact (readMany_shrinks parse hshr n hh).trans hm

variable {K : Type} [DecidableEq K]

/-- The loop retains the counter register between calls. On error, the
remaining counter is drained without performing any more reads. -/
private theorem repeatCursor_run (count error : K) (hce : count ≠ error)
    (body : Code K) (parse : Word → Option Word) (frame : Word → Word → Store K)
    (herr : ∀ w e, frame w e error = e)
    (N B : Nat)
    (hbody : ∀ w, w.length ≤ N → ∀ q : Word,
      ∃ steps ≤ B, body.Runs (Function.update (frame w []) count q)
        (Function.update (frame (MaskRows.cursorInput (parse w))
          (MaskRows.cursorError (parse w))) count q) steps)
    (hshr : ∀ w tail, parse w = some tail → tail.length ≤ w.length)
    (n : Nat) (w : Word) (hw : w.length ≤ N) :
    ∃ steps ≤ (B + 4) * n + 1,
      (repeatUnlessError count error body).Runs
        (Function.update (frame w []) count (tally n))
        (Function.update (frame (MaskRows.cursorInput (readMany parse n w))
          (MaskRows.cursorError (readMany parse n w))) count []) steps := by
  have drain (n : Nat) : ∃ steps ≤ (B + 4) * n + 1,
      (repeatUnlessError count error body).Runs
        (Function.update (frame [] [true]) count (tally n))
        (Function.update (frame [] [true]) count []) steps := by
    obtain ⟨t, ht, hr⟩ := repeatOnes_run count
      (.test error Option.isSome (.action .skip) body) n (B + 2) [] (by simp)
      (fun _ => frame [] [true]) (by
        intro j _
        let state := Function.update (frame [] [true]) count (List.replicate j true ++ ([] : Word))
        have hgood : (state error).head?.isSome = true := by
          dsimp [state]
          rw [Function.update_of_ne hce.symm, herr]
          rfl
        exact ⟨1 + 1, by omega, Code.Runs.yes (k := error) (f := Option.isSome)
          (b := body) hgood (Code.Runs.action .skip state)⟩)
    exact ⟨t, ht, by simpa [repeatUnlessError, tally] using hr⟩
  induction n generalizing w with
  | zero => exact ⟨1, by simp, Code.Runs.stop (by simp [tally])⟩
  | succ n ih =>
    obtain ⟨headSteps, hb, hr⟩ := hbody w hw (tally n)
    have hpop := Code.Runs.action (.pop count) (Function.update (frame w []) count (tally (n + 1)))
    simp only [Action.perform, Function.update_self, List.replicate_succ, tally,
      List.tail_cons, Function.update_idem] at hpop
    have htest := Code.Runs.no (k := error) (f := Option.isSome) (a := .action .skip)
      (by simp [Function.update_of_ne hce.symm, herr]) hr
    have hcnt : (((Function.update (frame w []) count (tally (n + 1))) count).head? ==
        some true) = true := by simp [tally, List.replicate_succ]
    cases hp : parse w with
    | none =>
      simp only [hp, MaskRows.cursorInput, MaskRows.cursorError] at htest
      obtain ⟨tailSteps, ht, htail⟩ := drain n
      refine ⟨1 + (1 + (1 + headSteps)) + tailSteps, ?_, ?_⟩
      · rw [Nat.mul_succ]
        omega
      · have htotal := Code.Runs.again hcnt (Code.Runs.seq hpop htest) htail
        simpa [repeatUnlessError, repeatOnes, readMany, hp, tally, List.replicate_succ, MaskRows.cursorInput,
          MaskRows.cursorError] using htotal
    | some tail =>
      simp only [hp, MaskRows.cursorInput, MaskRows.cursorError, Option.getD_some,
        Option.isSome_some, if_true] at htest
      obtain ⟨tailSteps, ht, htail⟩ := ih tail ((hshr w tail hp).trans hw)
      refine ⟨1 + (1 + (1 + headSteps)) + tailSteps, ?_, ?_⟩
      · rw [Nat.mul_succ]
        omega
      · have htotal := Code.Runs.again hcnt (Code.Runs.seq hpop htest) htail
        simpa [repeatUnlessError, repeatOnes, readMany, hp, tally, List.replicate_succ] using htotal

private def countThen (input count error : K) (body : Code K) : Code K :=
  .seq (readUnaryInto input count error)
    (.test error Option.isSome (clearStack count) (repeatUnlessError count error body))

private theorem countThen_run (input count error : K) (hic : input ≠ count)
    (hie : input ≠ error) (hce : count ≠ error)
    (body : Code K) (parse : Word → Option Word) (frame : Word → Word → Store K)
    (hzero : ∀ w e, frame w e count = [])
    (herr : ∀ w e, frame w e error = e)
    (hset : ∀ w e w', Function.update (frame w e) input w' = frame w' e)
    (heSet : ∀ w e e', Function.update (frame w e) error e' = frame w e')
    (N B : Nat)
    (hbody : ∀ w, w.length ≤ N → ∀ q : Word,
      ∃ steps ≤ B, body.Runs (Function.update (frame w []) count q)
        (Function.update (frame (MaskRows.cursorInput (parse w))
          (MaskRows.cursorError (parse w))) count q) steps)
    (hshr : ∀ w tail, parse w = some tail → tail.length ≤ w.length)
    (w : Word) (hw : w.length ≤ N) :
    ∃ steps ≤ (B + 8) * N + 6,
      (countThen input count error body).Runs (frame w [])
        (frame (MaskRows.cursorInput (readCount parse w))
          (MaskRows.cursorError (readCount parse w))) steps := by
  cases hu : readUnary w with
  | none =>
    have he := (readUnary_none_iff w).mp hu
    have h₁ := readUnaryInto_none input count error hic hie hce (frame w []) w.length
    have hi : Function.update (frame w []) input (tally w.length) = frame w [] := by
      rw [hset]
      exact congrArg (fun a => frame a []) he.symm
    rw [hi, hset, hzero, herr, List.append_nil] at h₁
    rw [Function.update_comm hce, heSet] at h₁
    have h₂ := clearStack_run count (Function.update (frame [] [true]) count (tally w.length))
    have he' : Function.update (frame [] [true]) count [] = frame [] [true] := by
      exact Function.update_eq_self_iff.mpr (hzero _ _).symm
    simp only [Function.update_self, tally, List.length_replicate, Function.update_idem] at h₂
    rw [he'] at h₂
    have h₃ := Code.Runs.yes (k := error) (f := Option.isSome)
      (b := repeatUnlessError count error body)
      (by simp [Function.update_of_ne hce.symm, herr]) h₂
    refine ⟨(2 * w.length + 3) + (1 + (2 * w.length + 1)), ?_, ?_⟩
    · rw [Nat.add_mul]
      omega
    · simpa [countThen, readCount, hu, MaskRows.cursorInput, MaskRows.cursorError] using
        Code.Runs.seq h₁ h₃
  | some a =>
    rcases a with ⟨n, tail⟩
    have he := readUnary_exact.mp hu
    have hlen : w.length = n + 1 + tail.length := by
      simp [he, unaryLength]
    have h₁ := readUnaryInto_some input count error hic (frame w []) n tail
    have hi : Function.update (frame w []) input (unary n ++ tail) = frame w [] := by
      rw [hset, ← he]
    rw [hi, hset, hzero, List.append_nil] at h₁
    obtain ⟨t, ht, h₂⟩ := repeatCursor_run count error hce body parse frame herr N B
      hbody hshr n tail (by omega)
    have he' : Function.update (frame (MaskRows.cursorInput (readMany parse n tail))
        (MaskRows.cursorError (readMany parse n tail))) count [] =
        frame (MaskRows.cursorInput (readMany parse n tail))
          (MaskRows.cursorError (readMany parse n tail)) := by
      exact Function.update_eq_self_iff.mpr (hzero _ _).symm
    rw [he'] at h₂
    have h₃ := Code.Runs.no (k := error) (f := Option.isSome) (a := clearStack count)
      (by simp [Function.update_of_ne hce.symm, herr]) h₂
    refine ⟨2 * n + 3 + (1 + t), ?_, ?_⟩
    · have hmul := Nat.mul_le_mul_left (B + 4) (show n ≤ N by omega)
      rw [show B + 8 = (B + 4) + 4 by omega, Nat.add_mul]
      omega
    · simpa [countThen, readCount, hu] using Code.Runs.seq h₁ h₃

end CursorLoop


namespace MaskRows

open StackProgram CursorLoop

variable {K : Type} [DecidableEq K] (reg : RowSlot ↪ K)

private theorem outsideFrame (s : Store K) (v : Store RowSlot) {k : K}
    (hk : ∀ i, reg i ≠ k) :
    withFrame reg s v k = s k := by
  simp [withFrame, show ¬ ∃ i, reg i = k from fun ⟨i, hi⟩ => hk i hi]

private theorem updateOutside (s : Store K) (v : Store RowSlot) {k : K}
    (hk : ∀ i, reg i ≠ k) (w : Word) :
    withFrame reg (Function.update s k w) v = Function.update (withFrame reg s v) k w := by
  funext j
  by_cases h : j = k
  · subst j
    rw [outsideFrame reg _ _ hk, Function.update_self, Function.update_self]
  · by_cases hj : ∃ i, reg i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [Function.update_of_ne h, withFrame_get reg reg.injective]
    · simp [withFrame, hj, Function.update_of_ne h]

private theorem residueCursor_shrinks (ps : List Nat) (w tail : Word)
    (h : residueCursor ps w = some tail) : tail.length ≤ w.length := by
  have hl := (scanAmounts ps w).1
  simp only [residueCursor] at h
  split at h
  · have he := Option.some.inj h
    rw [← he]
    exact Nat.le_trans (Nat.le_add_right _ _) hl
  · contradiction

private def validateValues (owners rows : K) : Code K :=
  repeatUnlessError owners (reg .error)
    (countThen (reg .input) rows (reg .error) (validateRow reg))

private theorem validateValues_run (owners rows : K) (ho : ∀ i, reg i ≠ owners)
    (hr : ∀ i, reg i ≠ rows) (hor : owners ≠ rows)
    (s : Store K) (he : s rows = []) (ps : List Nat) (n N : Nat) (w : Word)
    (hw : w.length ≤ N) (hp : (ps.flatMap unary).length ≤ N) :
    let result := (readMaskValues ps n w).map Prod.snd
    ∃ steps ≤ ((51 * N + 20) * N + 10) * n + 1,
      (validateValues reg owners rows).Runs
        (Function.update (atRow reg s w [] (ps.flatMap unary) [] []) owners (tally n))
        (Function.update (atRow reg s (cursorInput result) (cursorError result)
          (ps.flatMap unary) [] []) owners []) steps := by
  let profile := ps.flatMap unary
  let parse := residueCursor ps
  let batch := countThen (reg .input) rows (reg .error) (validateRow reg)
  let frame (w e : Word) := atRow reg s w e profile [] []
  let B := 51 * N + 12
  have hframe (w e : Word) : frame w e (reg .error) = e :=
    frameProfile reg s w e profile [] [] .error
  have hbody (w : Word) (hw : w.length ≤ N) (q : Word) :
      ∃ steps ≤ (B + 8) * N + 6, batch.Runs
        (Function.update (frame w []) owners q)
        (Function.update (frame (cursorInput (readCount parse w))
          (cursorError (readCount parse w))) owners q) steps := by
    let base := Function.update s owners q
    let f (w e : Word) := atRow reg base w e profile [] []
    have hbase (w e : Word) : f w e = Function.update (frame w e) owners q :=
      updateOutside reg s _ ho q
    have hrows (w e : Word) : f w e rows = [] := by
      rw [hbase, Function.update_of_ne hor.symm]
      change withFrame reg s _ rows = []
      rw [outsideFrame reg _ _ hr, he]
    have hinner (v : Word) (hv : v.length ≤ N) (r : Word) :
        ∃ steps ≤ B, (validateRow reg).Runs
          (Function.update (f v []) rows r)
          (Function.update (f (cursorInput (parse v)) (cursorError (parse v))) rows r) steps := by
      obtain ⟨t, ht, hrun⟩ := validateRow_run reg (Function.update base rows r) ps v
      change t ≤ 21 * v.length + 30 * profile.length + 12 at ht
      have hl (x e : Word) : atRow reg (Function.update base rows r) x e profile [] [] =
          Function.update (f x e) rows r :=
        updateOutside reg base _ hr r
      rw [hl, hl] at hrun
      exact ⟨t, by dsimp [B]; change profile.length ≤ N at hp; omega, hrun⟩
    obtain ⟨t, ht, hrun⟩ := countThen_run (reg .input) rows (reg .error)
      (hr .input) (reg.injective.ne (by decide)) (hr .error).symm
      (validateRow reg) parse f hrows
      (fun w e => frameProfile reg base w e profile [] [] .error)
      (fun w e w' => setInput reg base w e profile [] [] w')
      (fun w e e' => setError reg base w e profile [] [] e')
      N B hinner (residueCursor_shrinks ps) w hw
    rw [hbase, hbase] at hrun
    exact ⟨t, ht, hrun⟩
  obtain ⟨t, ht, hrun⟩ :=
    repeatCursor_run owners (reg .error) (ho .error).symm batch (readCount parse) frame
      hframe N ((B + 8) * N + 6) hbody
      (fun _ _ => readCount_shrinks parse (residueCursor_shrinks ps)) n w hw
  have hparse : readMany (readCount parse) n w = (readMaskValues ps n w).map Prod.snd := by
    have hread : readCount parse = fun x => (readCounted (readScalars ps) x).map Prod.snd := by
      funext x
      have hp : parse = fun x => (readScalars ps x).map Prod.snd :=
        funext (residueCursor_eq ps)
      simpa only [hp] using readCount_eq (readScalars ps) x
    simpa only [hread, readMaskValues] using readMany_eq (readCounted (readScalars ps)) n w
  rw [hparse] at hrun
  refine ⟨t, ?_, hrun⟩
  convert ht using 2 <;> simp [B, Nat.add_assoc]
  all_goals omega

end MaskRows


namespace BodyCore

open StackProgram

private inductive Register
  | input | output | headerCount | headerLabels | headerBuffer
  | profile | replayInput | ownerCount | ownerList | validationCount | rowCount
  | targetCount | mask | target | ownerOrdinal | emit | error
  | header (i : HeaderEntry.EntryRegister)
  | scratch (i : Fin 32)
  deriving DecidableEq

private instance : Fintype Register :=
  ⟨(Finset.univ.image Register.header ∪ Finset.univ.image Register.scratch) ∪
    {.input, .output, .headerCount, .headerLabels, .headerBuffer,
     .profile, .replayInput, .ownerCount, .ownerList, .validationCount, .rowCount,
     .targetCount, .mask, .target, .ownerOrdinal, .emit, .error}, by
     intro k
     cases k <;> simp⟩

private def headerSlots : HeaderEntry.EntryRegister ↪ Register where
  toFun := .header
  inj' := by intro _ _ h; injection h

private def setupSlots : OwnerSetup.Register ↪ Register where
  toFun
    | .input => .input
    | .count => .header .total
    | .number => .ownerCount
    | .reverse => .scratch 0
    | .labels => .scratch 1
    | .owners => .ownerList
    | .errors => .error
    | .value => .scratch 2
    | .prime => .scratch 3
    | .temporary => .scratch 4
  inj' := by intro i j h; cases i <;> cases j <;> first | rfl | contradiction | exact False.elim (by simpa using h)

private def rowSlots : MaskRows.RowSlot ↪ Register where
  toFun
    | .input => .input
    | .error => .error
    | .profile => .profile
    | .labels => .scratch 1
    | .emitted => .scratch 0
    | .value => .scratch 2
    | .prime => .scratch 3
    | .temporary => .scratch 4
    | .buffer => .scratch 5
  inj' := by intro i j h; cases i <;> cases j <;> first | rfl | contradiction | exact False.elim (by simpa using h)

private def targetSlots : OwnerTarget.Register ↪ Register where
  toFun
    | .input => .input
    | .count => .targetCount
    | .profile => .profile
    | .mask => .mask
    | .maskCopy => .scratch 6
    | .reverse => .scratch 0
    | .labels => .scratch 1
    | .target => .target
    | .errors => .error
    | .value => .scratch 2
    | .prime => .scratch 3
    | .temporary => .scratch 4
  inj' := by intro i j h; cases i <;> cases j <;> first | rfl | contradiction | exact False.elim (by simpa using h)

private abbrev PayloadStore := Store Register

private def Bounded (s : PayloadStore) (B : Nat) : Prop :=
  ∀ k, (s k).length ≤ B

/-- The header scratch registers can contain saved validation state. All other
working registers begin blank apart from the payload and the reversed profile. -/
private def HeaderFrame (s : PayloadStore) : Prop :=
  (∀ k, (∀ i, Register.header i ≠ k) → k ≠ .input → k ≠ .headerLabels → s k = []) ∧
    s (.header .total) = tally (s (.header .total)).length

private theorem HeaderFrame.blank {s : PayloadStore} (h : HeaderFrame s) (k : Register)
    (h₁ : ∀ i, Register.header i ≠ k) (h₂ : k ≠ .input) (h₃ : k ≠ .headerLabels) :
    s k = [] := h.1 k h₁ h₂ h₃

private theorem put_bounded (s : PayloadStore) (k : Register) (w : Word) (B : Nat)
    (hs : Bounded s B) (hw : w.length ≤ B) :
    Bounded (Function.update s k w) B := by
  intro j
  by_cases h : j = k
  · simpa [h] using hw
  · simpa [Function.update_of_ne h] using hs j

private theorem frame_bounded {R : Type} (reg : R ↪ Register) (s : PayloadStore)
    (f : R → Word) (B : Nat) (hs : Bounded s B) (hf : ∀ i, (f i).length ≤ B) :
    Bounded (withFrame reg s f) B := by
  intro k
  by_cases h : ∃ i, reg i = k
  · obtain ⟨i, rfl⟩ := h
    simpa [withFrame_get reg reg.injective] using hf i
  · simpa [withFrame, h] using hs k

private theorem frame_other {R : Type} (reg : R ↪ Register) (s : PayloadStore) (f : R → Word)
    (k : Register) (h : ∀ i, reg i ≠ k) :
    withFrame reg s f k = s k := by
  simp [withFrame, show ¬ ∃ i, reg i = k from fun ⟨i, hi⟩ => h i hi]

end BodyCore


namespace BodyCore

open StackProgram

private def rejectKeys : List Register :=
  [.input, .output, .headerCount, .headerLabels, .headerBuffer, .profile,
   .replayInput, .ownerCount, .ownerList, .validationCount, .rowCount,
   .targetCount, .mask, .target, .ownerOrdinal, .emit, .error] ++
  ([.prime .value, .prime .trials, .prime .divisor, .prime .beads,
    .prime .countdown, .prime .scratch, .prime .answer, .dim, .previous,
    .total, .error, .work, .allowed] : List HeaderEntry.EntryRegister).map Register.header ++
  (List.finRange 32).map Register.scratch

private theorem rejectKeys_mem (k : Register) : k ∈ rejectKeys := by
  cases k with
  | header k =>
    cases k with
    | prime p => cases p <;> simp [rejectKeys]
    | _ => simp [rejectKeys]
  | scratch j =>
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))
  | _ => simp [rejectKeys]
private def rejection : Code Register := clearKeys rejectKeys

private def rejectBound (B : Nat) : Nat := (2 * B + 1) * rejectKeys.length + 1

private theorem reject_run (s : PayloadStore) (B : Nat) (hB : Bounded s B) :
    ∃ steps ≤ rejectBound B, rejection.Runs s (only .output []) steps := by
  obtain ⟨t, ht, hr⟩ := clearKeys_run rejectKeys s B (fun k _ => hB k)
  have he : withoutKeys rejectKeys s = only .output [] := by
    funext k
    simp [withoutKeys, only, rejectKeys_mem]
  exact ⟨t, ht, he ▸ hr⟩

private def targetAnswer (ps owners : List Nat) (values : List (List (List Nat))) (w : Word) :
    Word :=
  ((readMaskTail ps w).map fun aligned => maskAnswers owners aligned values).getD []

private theorem selectedCount (ps : List Nat) (bs : List Bool) (hlen : bs.length = ps.length) :
    (selectedLabels ps bs).length = bs.count true := by
  induction ps generalizing bs with
  | nil => simp at hlen; simp [hlen, selectedLabels]
  | cons p ps ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have he : bs.length = ps.length := Nat.succ.inj hlen
      have hi : ((ps.zip bs).filterMap
          (fun x => if x.2 then some x.1 else none)).length = bs.count true := ih bs he
      cases b <;> simp [selectedLabels, hi]

private theorem alignedTarget (bs : List Bool) (vs : List Nat) (h : vs.length = bs.count true) :
    ∃ aligned, inflateSelected bs vs = some aligned := by
  induction bs generalizing vs with
  | nil =>
    have he : vs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst vs
    exact ⟨[], rfl⟩
  | cons b bs ih =>
    cases b
    · obtain ⟨aligned, ha⟩ := ih vs (by simpa using h)
      exact ⟨none :: aligned, by simp [inflateSelected, ha]⟩
    · cases vs with
      | nil => simp at h
      | cons v vs =>
        obtain ⟨aligned, ha⟩ := ih vs (by simpa using h)
        exact ⟨some v :: aligned, by simp [inflateSelected, ha]⟩

private def completeTarget (replay : Code Register) : Code Register :=
  .seq (OwnerTarget.read targetSlots)
    (.test .error Option.isSome rejection (.test .input Option.isSome rejection replay))

private theorem completeTarget_run (s : PayloadStore) (B : Nat) (hs : Bounded s B)
    (ps owners : List Nat) (values : List (List (List Nat))) (w : Word)
    (hin : ∀ k : OwnerTarget.Register, s (targetSlots k) =
      OwnerTarget.frame w (tally ps.length) (ps.flatMap unary) [] [] [] [] [] [] k)
    (replay : Code Register) (C : Nat)
    (hReplay : ∀ bs vs aligned, readMaskTarget ps w = some (bs, vs) →
      inflateSelected bs vs = some aligned →
      let t := withFrame targetSlots s
        (OwnerTarget.frame [] [] (ps.flatMap unary) bs [] [] [] (vs.flatMap unary) [])
      Bounded t B →
      ∃ steps ≤ C, replay.Runs t (only .output (maskAnswers owners aligned values)) steps) :
    ∃ steps ≤ 64 * B + 13 + rejectBound B + C,
      (completeTarget replay).Runs s (only .output (targetAnswer ps owners values w)) steps := by
  let psword := ps.flatMap unary
  let a := OwnerTarget.data ps w
  let t := withFrame targetSlots s
    (OwnerTarget.frame a.1 [] psword a.2.1 [] [] [] a.2.2.1 (tally a.2.2.2))
  have hi := withFrame_initial targetSlots targetSlots.injective s
    (OwnerTarget.frame w (tally ps.length) psword [] [] [] [] [] []) hin
  obtain ⟨p, hp, htarget⟩ := OwnerTarget.read_run targetSlots s ps w
  rw [hi] at htarget
  have hw : w.length ≤ B := by
    have h := hs .input
    rwa [show s .input = w from hin .input] at h
  have hpw : psword.length ≤ B := by
    have h := hs .profile
    rwa [show s .profile = psword from hin .profile] at h
  have hd := (MaskRows.countProfile ps).trans hpw
  have hp' : p ≤ 64 * B + 11 := by
    change p ≤ 31 * psword.length + 16 * ps.length + 17 * w.length + 11 at hp
    omega
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := show a.1.length ≤ w.length ∧
      a.2.1.length ≤ ps.length ∧ a.2.2.1.length ≤ w.length ∧
        a.2.2.2 ≤ ps.length from OwnerTarget.data_sizes ps w
  have ht : Bounded t B := by
    apply frame_bounded _ _ _ _ hs
    intro k
    cases k <;> simp only [OwnerTarget.frame, List.length_nil, List.length_replicate]
    all_goals omega
  have he : t .error = tally a.2.2.2 :=
    withFrame_get targetSlots targetSlots.injective _ _ .errors
  have hr : t .input = a.1 := withFrame_get targetSlots targetSlots.injective _ _ .input
  cases hread : readMaskTarget ps w with
  | none =>
    have hn : targetAnswer ps owners values w = [] := by
      simp [targetAnswer, readMaskTail, hread]
    have hbad : ¬ (a.2.2.2 = 0 ∧ a.1 = []) := by
      intro hg
      obtain ⟨vs, hv, _⟩ := (OwnerTarget.data_exact ps w).mp hg
      rw [hread] at hv
      contradiction
    obtain ⟨q, hq, hreject⟩ := reject_run t B ht
    rw [hn]
    by_cases hz : a.2.2.2 = 0
    · have hb : a.1 ≠ [] := fun hh => hbad ⟨hz, hh⟩
      have hi' : (t .input).head?.isSome = true := by
        rw [hr]
        cases h : a.1 with
        | nil => exact (hb h).elim
        | cons => rfl
      have he' : (t .error).head?.isSome = false := by simp [he, tally, hz]
      refine ⟨p + (1 + (1 + q)), by omega, ?_⟩
      exact Code.Runs.seq htarget (Code.Runs.no he' (Code.Runs.yes hi' hreject))
    · have he' : (t .error).head?.isSome = true := by
        rw [he, tally_head]
        simp [hz]
      exact ⟨p + (1 + q), by omega, Code.Runs.seq htarget (Code.Runs.yes he' hreject)⟩
  | some y =>
    obtain ⟨bs, vs⟩ := y
    obtain ⟨hlen, hres, _⟩ := (readMaskTarget_exact ps).mp hread
    obtain ⟨aligned, haligned⟩ := alignedTarget bs vs
      (hres.length_eq.symm.trans (selectedCount ps bs hlen))
    have ha : a = ([], bs, vs.flatMap unary, 0) := OwnerTarget.data_some hread
    have help : t = withFrame targetSlots s
        (OwnerTarget.frame [] [] psword bs [] [] [] (vs.flatMap unary) []) := by
      simp [t, ha, tally]
    obtain ⟨q, hq, hrun⟩ := hReplay bs vs aligned hread haligned (help ▸ ht)
    rw [← help] at hrun
    have he' : (t .error).head?.isSome = false := by simp [he, ha, tally]
    have hi' : (t .input).head?.isSome = false := by simp [hr, ha]
    have ho : targetAnswer ps owners values w = maskAnswers owners aligned values := by
      simp [targetAnswer, readMaskTail, hread, haligned]
    rw [ho]
    exact ⟨p + (1 + (1 + q)), by omega,
      Code.Runs.seq htarget (Code.Runs.no he' (Code.Runs.no hi' hrun))⟩

end BodyCore


namespace BodyCore

open StackProgram

private structure RowsReady (s : PayloadStore) (ps : List Nat) (n : Nat)
    (owners : List Nat) (w : Word) : Prop where
  input : s .input = w
  replayInput : s .replayInput = w
  ownerCount : s .ownerCount = tally n
  ownerList : s .ownerList = owners.flatMap unary
  validationCount : s .validationCount = tally n
  targetCount : s .targetCount = tally ps.length
  profile : s .profile = ps.flatMap unary
  error : s .error = []
  rowCount : s .rowCount = []
  output : s .output = []
  emit : s .emit = []
  ordinal : s .ownerOrdinal = []
  mask : s .mask = []
  target : s .target = []
  scratch : ∀ i : Fin 32, s (.scratch i) = []

private structure ReplayReady (s : PayloadStore) (n : Nat) (owners : List Nat)
    (w bits : Word) (target : List Nat) : Prop where
  input : s .replayInput = w
  ownerCount : s .ownerCount = tally n
  ownerList : s .ownerList = owners.flatMap unary
  rowCount : s .rowCount = []
  output : s .output = []
  emit : s .emit = []
  ordinal : s .ownerOrdinal = []
  mask : s .mask = bits
  target : s .target = target.flatMap unary
  scratch : ∀ i : Fin 32, s (.scratch i) = []

private def ReplayContract (code : Code Register) (budget : Nat → Nat) : Prop :=
  ∀ (s : PayloadStore) (B : Nat) (hs : Bounded s B)
    (owners : List Nat) (w bits : Word) (target : List Nat) (aligned : List (Option Nat))
    (values : List (List (List Nat))),
    owners.length = bits.length →
    (∀ rows ∈ values, ∀ row ∈ rows, row.length = bits.length) →
    inflateSelected bits target = some aligned →
    ReplayReady s values.length owners
      (values.flatMap (encodeList (List.flatMap unary)) ++ w) bits target →
    ∃ steps ≤ budget B, code.Runs s (only .output (maskAnswers owners aligned values)) steps

end BodyCore


namespace BodyCore

open StackProgram

private def valuesAnswer (ps owners : List Nat) (n : Nat) (w : Word) : Word :=
  ((readMaskValues ps n w).map fun (values, tail) => targetAnswer ps owners values tail).getD []

private def completeValues (replay : Code Register) : Code Register :=
  .seq (MaskRows.validateValues rowSlots .validationCount .rowCount)
    (.test .error Option.isSome rejection (completeTarget replay))

private def valuesBound (B : Nat) : Nat := ((51 * B + 20) * B + 10) * B + 1

private def validatedBound (B C : Nat) : Nat :=
  valuesBound B + 64 * B + 15 + rejectBound B + C

private theorem completeValues_run (s : PayloadStore) (B : Nat) (hs : Bounded s B)
    (ps owners : List Nat) (n : Nat) (w : Word)
    (hlen : owners.length = ps.length) (h : RowsReady s ps n owners w)
    (code : Code Register) (budget : Nat → Nat) (replay : ReplayContract code budget) :
    ∃ steps ≤ validatedBound B (budget B),
      (completeValues code).Runs s (only .output (valuesAnswer ps owners n w)) steps := by
  let r := (readMaskValues ps n w).map Prod.snd
  let t := Function.update (Function.update (Function.update s Register.input
    (MaskRows.cursorInput r)) Register.error (MaskRows.cursorError r)) Register.validationCount []
  have hw : w.length ≤ B := h.input ▸ hs .input
  have hprof : (ps.flatMap unary).length ≤ B := h.profile ▸ hs .profile
  have hn : n ≤ B := by
    have hx := hs .validationCount
    simpa only [h.validationCount, tally, List.length_replicate] using hx
  have hi : MaskRows.atRow rowSlots s w [] (ps.flatMap unary) [] [] = s := by
    apply withFrame_initial rowSlots rowSlots.injective
    intro k
    cases k
    · exact h.input
    · exact h.error
    · exact h.profile
    all_goals exact h.scratch _
  have hv : Function.update s Register.validationCount (tally n) = s :=
    Function.update_eq_self_iff.mpr h.validationCount.symm
  have hrow (i : MaskRows.RowSlot) : rowSlots i ≠ Register.rowCount := by cases i <;> decide
  have hov (i : MaskRows.RowSlot) : rowSlots i ≠ Register.validationCount := by cases i <;> decide
  obtain ⟨p, hp, hpRun⟩ := MaskRows.validateValues_run rowSlots .validationCount .rowCount
    hov hrow (by decide) s h.rowCount ps n B w hw hprof
  change (MaskRows.validateValues rowSlots .validationCount .rowCount).Runs
    (Function.update (MaskRows.atRow rowSlots s w [] (ps.flatMap unary) [] [])
      Register.validationCount (tally n))
    (Function.update (MaskRows.atRow rowSlots s (MaskRows.cursorInput r)
      (MaskRows.cursorError r) (ps.flatMap unary) [] []) Register.validationCount []) p at hpRun
  have hh : Function.update (Function.update s Register.input (MaskRows.cursorInput r))
      Register.error (MaskRows.cursorError r) =
      MaskRows.atRow rowSlots s (MaskRows.cursorInput r) (MaskRows.cursorError r)
        (ps.flatMap unary) [] [] := by
    rw [← MaskRows.setError, ← MaskRows.setInput, hi]
    rfl
  rw [hi, hv, ← hh] at hpRun
  change (MaskRows.validateValues rowSlots .validationCount .rowCount).Runs s t p at hpRun
  have hp' : p ≤ valuesBound B := by
    unfold valuesBound
    exact hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)
  have tPassive {k : Register} (h₁ : k ≠ .validationCount) (h₂ : k ≠ .error)
      (h₃ : k ≠ .input) : t k = s k := by
    simp [t, Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃]
  have tInput : t .input = MaskRows.cursorInput r := by simp [t]
  have tError : t .error = MaskRows.cursorError r := by simp [t]
  have tBound : Bounded t B := by
    have hLen : (MaskRows.cursorInput r).length ≤ B := by
      cases hr : r with
      | none => simp [MaskRows.cursorInput, hr]
      | some tail =>
        have hh : CursorLoop.readMany
            (fun z => (readCounted (readScalars ps) z).map Prod.snd) n w = some tail := by
          simpa only [r, readMaskValues, CursorLoop.readMany_eq] using hr
        have hstep (z y : Word) (hz : (readCounted (readScalars ps) z).map Prod.snd = some y) :
            y.length ≤ z.length := by
          apply CursorLoop.readCount_shrinks (MaskRows.residueCursor ps)
            (MaskRows.residueCursor_shrinks ps)
          have he : MaskRows.residueCursor ps = fun u => (readScalars ps u).map Prod.snd :=
            funext (MaskRows.residueCursor_eq ps)
          simpa only [he, CursorLoop.readCount_eq] using hz
        exact (CursorLoop.readMany_shrinks _ hstep n hh).trans hw
    have herr : (MaskRows.cursorError r).length ≤ B := by
      cases hr : r with
      | some => simp [MaskRows.cursorError, hr]
      | none =>
        by_contra hnB
        have hb : B = 0 := by simp [MaskRows.cursorError, hr] at hnB; omega
        have hzero : n = 0 := by omega
        subst n
        simp [r, readMaskValues, readList] at hr
    exact put_bounded _ _ _ _
      (put_bounded _ _ _ _ (put_bounded _ _ _ _ hs hLen) herr) (by simp)
  have cleanupBound (q : Nat) (hq : q ≤ rejectBound B) : p + (1 + q) ≤
      validatedBound B (budget B) := by
    unfold validatedBound
    omega
  cases hread : readMaskValues ps n w with
  | none =>
    have he : (t .error).head?.isSome = true := by
      simp [tError, r, hread, MaskRows.cursorError]
    obtain ⟨q, hq, hreject⟩ := reject_run t B tBound
    refine ⟨p + (1 + q), cleanupBound q hq, ?_⟩
    simpa only [completeValues, valuesAnswer, hread, Option.map_none, Option.getD_none]
      using Code.Runs.seq hpRun (Code.Runs.yes (k := Register.error) (f := Option.isSome)
        (b := completeTarget code) he hreject)
  | some a =>
    obtain ⟨values, tail⟩ := a
    obtain ⟨hnum, hrows, henc⟩ := (readMaskValues_exact ps).mp hread
    have htFrame (k : OwnerTarget.Register) : t (targetSlots k) =
        OwnerTarget.frame tail (tally ps.length) (ps.flatMap unary) [] [] [] [] [] [] k := by
      cases k
      · change t .input = tail
        simpa [r, hread, MaskRows.cursorInput] using tInput
      · exact (tPassive (by decide) (by decide) (by decide)).trans h.targetCount
      · exact (tPassive (by decide) (by decide) (by decide)).trans h.profile
      · exact (tPassive (by decide) (by decide) (by decide)).trans h.mask
      · exact (tPassive (by decide) (by decide) (by decide)).trans (h.scratch _)
      · exact (tPassive (by decide) (by decide) (by decide)).trans (h.scratch _)
      · exact (tPassive (by decide) (by decide) (by decide)).trans (h.scratch _)
      · exact (tPassive (by decide) (by decide) (by decide)).trans h.target
      · change t .error = []
        simpa [r, hread, MaskRows.cursorError] using tError
      · exact (tPassive (by decide) (by decide) (by decide)).trans (h.scratch _)
      · exact (tPassive (by decide) (by decide) (by decide)).trans (h.scratch _)
      · exact (tPassive (by decide) (by decide) (by decide)).trans (h.scratch _)
    have hCallback (bs : Word) (vs : List Nat) (aligned : List (Option Nat))
        (hT : readMaskTarget ps tail = some (bs, vs))
        (ha : inflateSelected bs vs = some aligned) :
        let f := withFrame targetSlots t
          (OwnerTarget.frame [] [] (ps.flatMap unary) bs [] [] [] (vs.flatMap unary) [])
        Bounded f B →
        ∃ steps ≤ budget B, code.Runs f (only .output (maskAnswers owners aligned values)) steps := by
      let ff := OwnerTarget.frame [] [] (ps.flatMap unary) bs [] [] [] (vs.flatMap unary) []
      let f := withFrame targetSlots t ff
      change Bounded f B → _
      intro hf
      obtain ⟨hbs, _, _⟩ := (readMaskTarget_exact ps).mp hT
      have fSame {k : Register} (hk : ∀ i, targetSlots i ≠ k)
          (h₁ : k ≠ .validationCount) (h₂ : k ≠ .error) (h₃ : k ≠ .input) :
          f k = s k :=
        (frame_other targetSlots t ff k hk).trans (tPassive h₁ h₂ h₃)
      have hReady : ReplayReady f values.length owners
          (values.flatMap (encodeList (List.flatMap unary)) ++ tail) bs vs := by
        constructor
        · exact (fSame (by intro j; cases j <;> decide) (by decide) (by decide) (by decide))
            |>.trans (h.replayInput.trans henc)
        · exact (fSame (by intro j; cases j <;> decide) (by decide) (by decide) (by decide))
            |>.trans (h.ownerCount.trans (congrArg tally hnum.symm))
        · exact (fSame (by intro j; cases j <;> decide) (by decide) (by decide) (by decide))
            |>.trans h.ownerList
        · exact (fSame (by intro j; cases j <;> decide) (by decide) (by decide) (by decide))
            |>.trans h.rowCount
        · exact (fSame (by intro j; cases j <;> decide) (by decide) (by decide) (by decide))
            |>.trans h.output
        · exact (fSame (by intro j; cases j <;> decide) (by decide) (by decide) (by decide))
            |>.trans h.emit
        · exact (fSame (by intro j; cases j <;> decide) (by decide) (by decide) (by decide))
            |>.trans h.ordinal
        · exact withFrame_get targetSlots targetSlots.injective t ff .mask
        · exact withFrame_get targetSlots targetSlots.injective t ff .target
        · intro i
          by_cases hm : ∃ j, targetSlots j = Register.scratch i
          · obtain ⟨j, hj⟩ := hm
            rw [← hj]
            exact (withFrame_get targetSlots targetSlots.injective t ff j).trans (by
              cases j <;> first | rfl | cases hj)
          · exact (fSame (fun j he => hm ⟨j, he⟩) (by intro he; cases he)
              (by intro he; cases he) (by intro he; cases he)).trans (h.scratch i)
      exact replay f B hf owners tail bs vs aligned values (hlen.trans hbs.symm)
        (fun rows h₁ row h₂ => (hrows rows h₁ row h₂).length_eq.symm.trans hbs.symm) ha hReady
    obtain ⟨q, hq, htarget⟩ := completeTarget_run t B tBound ps owners values tail
      htFrame code (budget B) hCallback
    have he : (t .error).head?.isSome = false := by
      simp [tError, r, hread, MaskRows.cursorError]
    refine ⟨p + (1 + q), ?_, ?_⟩
    · unfold validatedBound
      omega
    · simpa only [completeValues, valuesAnswer, hread, Option.map_some, Option.getD_some]
        using Code.Runs.seq hpRun (Code.Runs.no (k := Register.error) (f := Option.isSome)
          (a := rejection) he htarget)

end BodyCore

namespace BodyCore

open StackProgram

private abbrev prepareScratch : Register := .scratch 7

private def prepare : Code Register :=
  .seq (moveStack Register.headerLabels .profile)
    (.seq (copyStack (setupSlots .count) .targetCount prepareScratch)
      (.seq (OwnerSetup.read setupSlots)
        (.test (setupSlots .errors) Option.isSome (.action .skip)
          (.seq (copyStack (setupSlots .input) .replayInput prepareScratch)
            (copyStack (setupSlots .number) .validationCount prepareScratch)))))

private def setupBase (s : Store Register) (ps : List Nat) : Store Register :=
  Function.update (Function.update (Function.update s Register.headerLabels []) .profile (ps.flatMap unary))
    .targetCount (tally ps.length)

private noncomputable def setupResult (s : Store Register) (ps : List Nat) (w : Word) :
    Store Register :=
  let a := OwnerSetup.data ps.length w
  let remains := if (readUnary w).isSome then [] else tally ps.length
  withFrame setupSlots (setupBase s ps)
    (OwnerSetup.frame a.2.1 remains (tally a.1) [] [] a.2.2.1 (tally a.2.2.2))

private noncomputable def prepared (s : Store Register) (ps : List Nat) (w : Word) :
    Store Register :=
  let a := OwnerSetup.data ps.length w
  let u := setupResult s ps w
  if a.2.2.2 = 0 then Function.update (Function.update u .replayInput a.2.1)
    .validationCount (tally a.1)
  else u

private theorem setupBase_size (s : Store Register) (ps : List Nat) (N : Nat)
    (hs : ∀ k, (s k).length ≤ N) (hp : (ps.flatMap unary).length ≤ N)
    (hd : ps.length ≤ N) : ∀ k, (setupBase s ps k).length ≤ N := by
  apply put_bounded
  · apply put_bounded
    · exact put_bounded _ _ _ _ hs (by simp)
    · exact hp
  · simpa [tally] using hd

private theorem setupResult_size (s : Store Register) (ps : List Nat) (w : Word) (N : Nat)
    (hs : ∀ k, (s k).length ≤ N) (hp : (ps.flatMap unary).length ≤ N)
    (hd : ps.length ≤ N) (hw : w.length ≤ N) :
    ∀ k, (setupResult s ps w k).length ≤ N + 1 := by
  apply frame_bounded _ _ _
  · intro k
    exact (setupBase_size s ps N hs hp hd k).trans (Nat.le_succ _)
  · intro i
    obtain ⟨hn, hrest, hos, he⟩ := OwnerSetup.data_sizes ps.length w
    cases i <;> simp only [OwnerSetup.frame, List.length_nil, tally, List.length_replicate]
    · omega
    · split <;> simp [tally] <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem prepared_size (s : Store Register) (ps : List Nat) (w : Word) (N : Nat)
    (hs : ∀ k, (s k).length ≤ N) (hp : (ps.flatMap unary).length ≤ N)
    (hd : ps.length ≤ N) (hw : w.length ≤ N) :
    ∀ k, (prepared s ps w k).length ≤ N + 1 := by
  unfold prepared
  split
  · apply put_bounded
    · apply put_bounded _ _ _ _ (setupResult_size s ps w N hs hp hd hw)
      obtain ⟨_, hrest, _, _⟩ := OwnerSetup.data_sizes ps.length w
      omega
    · obtain ⟨hn, _, _, _⟩ := OwnerSetup.data_sizes ps.length w
      simp only [tally, List.length_replicate]
      omega
  · exact setupResult_size s ps w N hs hp hd hw

private theorem prepare_run (s : Store Register) (ps : List Nat) (w : Word) (N : Nat)
    (hs : ∀ k, (s k).length ≤ N)
    (hrev : s Register.headerLabels = (ps.flatMap unary).reverse)
    (hinput : s (setupSlots .input) = w) (hcount : s (setupSlots .count) = tally ps.length)
    (hframe : HeaderFrame s) :
    ∃ steps ≤ (29 * N + 28) * N + 45 * N + 20,
      prepare.Runs s (prepared s ps w) steps := by
  have hx (k : Register) (hn : ∀ i, Register.header i ≠ k)
      (hi : k ≠ .input) (hl : k ≠ .headerLabels) : s k = [] := hframe.blank k hn hi hl
  have he : s (setupSlots .errors) = [] := hx _ (by intro i hi; cases hi) (by decide) (by decide)
  let d := ps.length
  let ls := ps.flatMap unary
  let a := OwnerSetup.data d w
  let mid := Function.update (Function.update s Register.headerLabels []) Register.profile ls
  let start := setupBase s ps
  let next := setupResult s ps w
  have hdl : d ≤ N := by simpa only [hcount, tally, List.length_replicate] using hs (setupSlots .count)
  have hll : ls.length ≤ N := by simpa only [hrev, List.length_reverse] using hs Register.headerLabels
  have hwl : w.length ≤ N := hinput ▸ hs (setupSlots .input)
  have hprofile : s .profile = [] := hx .profile (by intro i hi; cases hi) (by decide) (by decide)
  have htarget : mid .targetCount = [] := by
    simp only [mid, Function.update_of_ne (by decide : Register.targetCount ≠ .profile),
      Function.update_of_ne (by decide : Register.targetCount ≠ Register.headerLabels)]
    exact hx .targetCount (by intro i hi; cases hi) (by decide) (by decide)
  have hscratch : mid prepareScratch = [] := by
    simp only [mid, Function.update_of_ne (by decide : prepareScratch ≠ Register.profile),
      Function.update_of_ne (by decide : prepareScratch ≠ Register.headerLabels)]
    exact hx prepareScratch (by intro i hi; cases hi) (by decide) (by decide)
  have htotal : mid (setupSlots .count) = tally d := by
    simp only [mid, Function.update_of_ne (by decide : setupSlots .count ≠ Register.profile),
      Function.update_of_ne (by decide : setupSlots .count ≠ Register.headerLabels)]
    exact hcount
  have hm : (moveStack Register.headerLabels .profile).Runs s mid (2 * ls.length + 1) := by
    have hr := moveStack_run Register.headerLabels Register.profile (by decide) s
    simpa only [mid, ls, hrev, hprofile, List.reverse_reverse, List.length_reverse, List.append_nil] using hr
  have hc : (copyStack (setupSlots .count) .targetCount prepareScratch).Runs mid start (6 * d + 2) := by
    have hr := copyStack_run (setupSlots .count) Register.targetCount prepareScratch
      (by decide) (by decide) (by decide) mid hscratch
    simpa only [start, mid, setupBase, htotal, htarget, List.append_nil, tally, List.length_replicate] using hr
  have hstart : withFrame setupSlots start (OwnerSetup.frame w (tally d) [] [] [] [] []) = start := by
    apply withFrame_initial setupSlots setupSlots.injective
    intro i
    have hprofile' : setupSlots i ≠ Register.profile := by cases i <;> decide
    have hcount' : setupSlots i ≠ Register.targetCount := by cases i <;> decide
    have hlabel' : setupSlots i ≠ Register.headerLabels := by cases i <;> decide
    simp only [start, setupBase, Function.update_of_ne hprofile', Function.update_of_ne hcount',
      Function.update_of_ne hlabel']
    cases i
    · exact hinput
    · exact hcount
    · exact hx _ (by intro i hi; cases hi) (by decide) (by decide)
    · exact hx _ (by intro i hi; cases hi) (by decide) (by decide)
    · exact hx _ (by intro i hi; cases hi) (by decide) (by decide)
    · exact hx _ (by intro i hi; cases hi) (by decide) (by decide)
    · exact he
    · exact hx _ (by intro i hi; cases hi) (by decide) (by decide)
    · exact hx _ (by intro i hi; cases hi) (by decide) (by decide)
    · exact hx _ (by intro i hi; cases hi) (by decide) (by decide)
  obtain ⟨u, hu, hr⟩ := OwnerSetup.read_run setupSlots start d w
  change (OwnerSetup.read setupSlots).Runs
    (withFrame setupSlots start (OwnerSetup.frame w (tally d) [] [] [] [] [])) next u at hr
  rw [hstart] at hr
  have hbudget : (29 * w.length + 28) * d ≤ (29 * N + 28) * N :=
    Nat.mul_le_mul (by omega) hdl
  have hflag : next (setupSlots .errors) = tally a.2.2.2 := by
    simp only [next, setupResult, a, d, withFrame_get setupSlots setupSlots.injective, OwnerSetup.frame]
  by_cases h : a.2.2.2 = 0
  · have hskip : (next (setupSlots .errors)).head?.isSome = false := by simp [hflag, h, tally]
    let copied := Function.update next Register.replayInput a.2.1
    have houtside {k : Register} (hk : ∀ i, setupSlots i ≠ k)
        (hn : ∀ i, Register.header i ≠ k)
        (hrt : k ≠ Register.targetCount) (hrp : k ≠ Register.profile)
        (hrl : k ≠ Register.headerLabels) (hri : k ≠ .input) : next k = [] := by
      unfold next setupResult
      rw [frame_other setupSlots _ _ _ hk]
      simp only [setupBase, Function.update_of_ne hrt, Function.update_of_ne hrp,
        Function.update_of_ne hrl]
      exact hx k hn hri hrl
    have htmp : next prepareScratch = [] := houtside (by intro i; cases i <;> decide)
      (by intro i hi; cases hi) (by decide) (by decide) (by decide) (by decide)
    have hreplay : next Register.replayInput = [] := houtside (by intro i; cases i <;> decide)
      (by intro i hi; cases hi) (by decide) (by decide) (by decide) (by decide)
    have hvalid : next Register.validationCount = [] := houtside (by intro i; cases i <;> decide)
      (by intro i hi; cases hi) (by decide) (by decide) (by decide) (by decide)
    have hin : next (setupSlots .input) = a.2.1 := by
      simp only [next, setupResult, a, d, withFrame_get setupSlots setupSlots.injective, OwnerSetup.frame]
    have hn : next (setupSlots .number) = tally a.1 := by
      simp only [next, setupResult, a, d, withFrame_get setupSlots setupSlots.injective, OwnerSetup.frame]
    have hcopy1 : (copyStack (setupSlots .input) Register.replayInput prepareScratch).Runs
        next copied (6 * a.2.1.length + 2) := by
      have hc1 := copyStack_run (setupSlots .input) Register.replayInput prepareScratch
        (by decide) (by decide) (by decide) next htmp
      simpa only [copied, hin, hreplay, List.append_nil] using hc1
    have htmp' : copied prepareScratch = [] := by
      simp only [copied, Function.update_of_ne (by decide : prepareScratch ≠ Register.replayInput), htmp]
    have hcopy2 : (copyStack (setupSlots .number) Register.validationCount prepareScratch).Runs
        copied (prepared s ps w) (6 * a.1 + 2) := by
      have hc2 := copyStack_run (setupSlots .number) Register.validationCount prepareScratch
        (by decide) (by decide) (by decide) copied htmp'
      have hs : copied (setupSlots .number) = tally a.1 := by
        simp only [copied, Function.update_of_ne (by decide : setupSlots .number ≠ Register.replayInput), hn]
      have hv : copied Register.validationCount = [] := by
        simp only [copied, Function.update_of_ne (by decide : Register.validationCount ≠ Register.replayInput), hvalid]
      simpa only [hs, hv, prepared, next, a, d, copied, h, ite_true, List.append_nil,
        tally, List.length_replicate] using hc2
    obtain ⟨ha, hrest, _, _⟩ := OwnerSetup.data_sizes d w
    change a.1 ≤ w.length at ha
    change a.2.1.length ≤ w.length at hrest
    refine ⟨(2 * ls.length + 1) + ((6 * d + 2) + (u + (1 +
        ((6 * a.2.1.length + 2) + (6 * a.1 + 2))))), by omega, ?_⟩
    exact Code.Runs.seq hm (Code.Runs.seq hc (Code.Runs.seq hr
      (Code.Runs.no hskip (Code.Runs.seq hcopy1 hcopy2))))
  · have hstop : (next (setupSlots .errors)).head?.isSome = true := by simp [hflag, tally_head, h]
    have halt : (Code.action (.skip : Action Register)).Runs next (prepared s ps w) 1 := by
      simpa only [prepared, next, a, d, h, ite_false, Action.perform] using
        Code.Runs.action .skip next
    refine ⟨(2 * ls.length + 1) + ((6 * d + 2) + (u + (1 + 1))), by omega, ?_⟩
    exact Code.Runs.seq hm (Code.Runs.seq hc (Code.Runs.seq hr (Code.Runs.yes hstop halt)))

private theorem prepared_error (s : Store Register) (ps : List Nat) (w : Word) :
    prepared s ps w .error = tally (OwnerSetup.data ps.length w).2.2.2 := by
  have h : setupResult s ps w .error = tally (OwnerSetup.data ps.length w).2.2.2 := by
    change setupResult s ps w (setupSlots .errors) = _
    simp only [setupResult, withFrame_get setupSlots setupSlots.injective, OwnerSetup.frame]
  unfold prepared
  split <;> simpa [Function.update_of_ne (by decide : Register.error ≠ .replayInput),
    Function.update_of_ne (by decide : Register.error ≠ .validationCount)] using h

private theorem prepared_fields (s : Store Register) (ps : List Nat) (w : Word)
    (n : Nat) (os : List Nat) (rest : Word)
    (h : readOwnerSetup ps.length w = some (n, os, rest)) :
    let t := prepared s ps w
    t .input = rest ∧ t .replayInput = rest ∧ t .ownerCount = tally n ∧
      t .validationCount = tally n ∧ t .ownerList = os.flatMap unary ∧
      t .profile = ps.flatMap unary ∧ t .targetCount = tally ps.length ∧ t .error = [] := by
  have hd := OwnerSetup.data_some h
  have hprofile : setupResult s ps w .profile = ps.flatMap unary := by
    unfold setupResult
    rw [frame_other setupSlots _ _ _ (by intro i; cases i <;> decide)]
    simp [setupBase]
  have hcount : setupResult s ps w .targetCount = tally ps.length := by
    unfold setupResult
    rw [frame_other setupSlots _ _ _ (by intro i; cases i <;> decide)]
    simp [setupBase]
  have hi : setupResult s ps w .input = rest := by
    change setupResult s ps w (setupSlots .input) = _
    simp only [setupResult, hd, withFrame_get setupSlots setupSlots.injective, OwnerSetup.frame]
  have hn : setupResult s ps w .ownerCount = tally n := by
    change setupResult s ps w (setupSlots .number) = _
    simp only [setupResult, hd, withFrame_get setupSlots setupSlots.injective, OwnerSetup.frame]
  have ho : setupResult s ps w .ownerList = os.flatMap unary := by
    change setupResult s ps w (setupSlots .owners) = _
    simp only [setupResult, hd, withFrame_get setupSlots setupSlots.injective, OwnerSetup.frame]
  have he : prepared s ps w .error = [] := by rw [prepared_error, hd]; rfl
  have ht : prepared s ps w =
      Function.update (Function.update (setupResult s ps w) .replayInput rest) .validationCount (tally n) := by
    simp [prepared, hd]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, he⟩
  all_goals rw [ht]; first | rfl | simp [hi, hn, ho, hprofile, hcount, Function.update_of_ne]

private theorem prepared_blank (s : Store Register) (ps : List Nat) (w : Word)
    (hs : HeaderFrame s) (k : Register)
    (hh : ∀ i, Register.header i ≠ k)
    (hk : k ∉ ([.input, .error, .profile, .ownerCount, .ownerList, .replayInput, .validationCount,
      .targetCount] : List Register)) :
    prepared s ps w k = [] := by
  have hi : k ≠ .input := fun he => hk (by simp [he])
  have hprofile : k ≠ .profile := fun he => hk (by simp [he])
  have htarget : k ≠ .targetCount := fun he => hk (by simp [he])
  have hreplay : k ≠ .replayInput := fun he => hk (by simp [he])
  have hvalidation : k ≠ .validationCount := fun he => hk (by simp [he])
  have ht : setupResult s ps w k = [] := by
    by_cases hx : ∃ i, setupSlots i = k
    · obtain ⟨i, rfl⟩ := hx
      simp only [setupResult, withFrame_get setupSlots setupSlots.injective]
      cases i <;> first
        | rfl
        | exact (hk (by decide)).elim
        | exact (hh .total rfl).elim
    · unfold setupResult
      rw [frame_other setupSlots _ _ _ (fun i hi => hx ⟨i, hi⟩)]
      by_cases hl : k = .headerLabels
      · subst k
        simp [setupBase]
      · rw [setupBase, Function.update_of_ne htarget, Function.update_of_ne hprofile,
          Function.update_of_ne hl]
        exact hs.blank k hh hi hl
  unfold prepared
  split <;> simpa only [Function.update_of_ne hreplay, Function.update_of_ne hvalidation] using ht

private theorem prepared_ready (s : PayloadStore) (ps : List Nat) (w : Word)
    (hs : HeaderFrame s) (n : Nat) (os : List Nat) (rest : Word)
    (hr : readOwnerSetup ps.length w = some (n, os, rest)) :
    RowsReady (prepared s ps w) ps n os rest := by
  obtain ⟨hin, hrep, hc, hv, ho, hp, ht, he⟩ := prepared_fields s ps w n os rest hr
  refine ⟨hin, hrep, hc, ho, hv, ht, hp, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try exact prepared_blank s ps w hs _ (by intro i hi; cases hi) (by simp)
  intro j
  exact prepared_blank s ps w hs _ (by intro i hi; cases hi) (by simp)

private theorem prepared_error_flag (s : PayloadStore) (ps : List Nat) (w : Word) :
    ((prepared s ps w .error).head?.isSome = false) ↔ (readOwnerSetup ps.length w).isSome := by
  rw [prepared_error, tally_head]
  simp only [decide_eq_false_iff_not, not_not]
  cases h : readOwnerSetup ps.length w with
  | none =>
    constructor
    · intro hc
      obtain ⟨os, hs, _⟩ := (OwnerSetup.data_exact ps.length w).mp hc
      rw [h] at hs
      cases hs
    · simp
  | some q =>
    obtain ⟨n, os, tail⟩ := q
    simp [OwnerSetup.data_some h]

end BodyCore

namespace CountedReplay

open StackProgram

/-- Accumulate the emitted word backwards while advancing the ordinal (if any)
carried by the frame. -/
private def replayResult {α : Type} (advance : Nat → Nat) (emit : Nat → α → Word) :
    List α → Nat → Word → Nat × Word
  | [], ordinal, out => (ordinal, out)
  | a :: items, ordinal, out =>
    replayResult advance emit items (advance ordinal) ((emit ordinal a).reverse ++ out)

private theorem replayResult_fixed {α : Type} (emit : Nat → α → Word)
    (items : List α) (v : Nat) (out : Word) :
    replayResult id emit items v out =
      (v, (items.flatMap (emit v)).reverse ++ out) := by
  induction items generalizing out with
  | nil => simp [replayResult]
  | cons a items ih =>
    simp only [replayResult, id_eq, ih, List.flatMap_cons, List.reverse_append, List.append_assoc]

private theorem replayResult_succ {α : Type} (emit : Nat → α → Word)
    (items : List α) (v : Nat) (out : Word) :
    replayResult Nat.succ emit items v out =
      (v + items.length,
        ((items.zipIdx v).flatMap fun (a, i) => emit i a).reverse ++ out) := by
  induction items generalizing v out with
  | nil => simp [replayResult]
  | cons a items ih =>
    simp only [replayResult, ih, List.length_cons, List.zipIdx_cons, List.flatMap_cons,
      List.reverse_append, List.append_assoc]
    congr 1
    omega

private def replayItems {K : Type} (count : K) (body : Code K) : Code K :=
  .loop count Option.isSome (.seq (.action (.pop count)) body)

private theorem replayItems_run {K α : Type} [DecidableEq K]
    (count : K) (body : Code K) (enc : α → Word) (valid : α → Prop)
    (advance : Nat → Nat) (emit : Nat → α → Word)
    (frame : Word → Word → Nat → Store K)
    (emptyCount : ∀ w o v, frame w o v count = [])
    (advanceBound : ∀ v, advance v ≤ v + 1) (N O B : Nat)
    (bodyRun : ∀ (a : α) (w o : Word) (v n : Nat), valid a →
      (enc a ++ w).length ≤ N → v ≤ O →
      ∃ steps ≤ B, body.Runs
        (Function.update (frame (enc a ++ w) o v) count (tally n))
        (Function.update (frame w ((emit v a).reverse ++ o) (advance v)) count (tally n)) steps)
    (items : List α) (w o : Word) (v : Nat)
    (well : ∀ a ∈ items, valid a)
    (inputBound : (items.flatMap enc ++ w).length ≤ N)
    (ordinalBound : v + items.length ≤ O) :
    let result := replayResult advance emit items v o
    ∃ steps ≤ (B + 2) * items.length + 1,
      (replayItems count body).Runs
        (Function.update (frame (items.flatMap enc ++ w) o v) count (tally items.length))
        (frame w result.2 result.1) steps := by
  induction items generalizing v o with
  | nil =>
    have he : Function.update (frame w o v) count [] = frame w o v :=
      Function.update_eq_self_iff.mpr (emptyCount w o v).symm
    refine ⟨1, by simp, ?_⟩
    simp only [List.flatMap_nil, List.nil_append, List.length_nil, tally, List.replicate_zero,
      replayResult, he]
    exact Code.Runs.stop (by simp [emptyCount])
  | cons a items ih =>
    have hlen : (enc a ++ (items.flatMap enc ++ w)).length ≤ N := by
      simpa only [List.flatMap_cons, List.append_assoc] using inputBound
    have htail : (items.flatMap enc ++ w).length ≤ N := by
      rw [List.length_append] at hlen
      omega
    have hvo : v ≤ O := by omega
    have hva : advance v + items.length ≤ O := by
      have h := advanceBound v
      simp only [List.length_cons] at ordinalBound
      omega
    obtain ⟨p, hp, hr⟩ := bodyRun a (items.flatMap enc ++ w) o v items.length
      (well a (by simp)) hlen hvo
    obtain ⟨q, hq, hs⟩ := ih ((emit v a).reverse ++ o) (advance v)
      (fun a ha => well a (List.mem_cons_of_mem _ ha)) htail hva
    let s := frame (enc a ++ (items.flatMap enc ++ w)) o v
    have hpop := Code.Runs.action (.pop count) (Function.update s count (tally (items.length + 1)))
    simp only [Action.perform, Function.update_self, tally, List.replicate_succ, List.tail_cons,
      Function.update_idem] at hpop
    have hrun := Code.Runs.again (k := count) (f := Option.isSome)
      (by simp [tally, List.replicate_succ] :
        (Function.update s count (tally (items.length + 1)) count).head?.isSome = true)
      (Code.Runs.seq hpop hr) hs
    refine ⟨1 + (1 + p) + q, ?_, ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]
      omega
    · simpa only [replayItems, replayResult, List.length_cons, List.flatMap_cons,
        List.append_assoc, s] using hrun

private def countedReplay {K : Type}
    (input count error output scratch : K) (body : Code K) : Code K :=
  .seq (readUnaryInto input count error)
    (.seq (copyStack count output scratch)
      (.seq (.action (.push output false)) (replayItems count body)))

/-- The data have already been checked by the first pass. Re-emit the count
before replaying the counted records, in reverse-output storage order. -/
private theorem countedReplay_run {K α : Type} [DecidableEq K]
    (input count error output scratch : K)
    (hic : input ≠ count) (hco : count ≠ output) (hcs : count ≠ scratch) (hos : output ≠ scratch)
    (body : Code K) (enc : α → Word) (valid : α → Prop)
    (advance : Nat → Nat) (emit : Nat → α → Word)
    (frame : Word → Word → Nat → Store K)
    (emptyCount : ∀ w o v, frame w o v count = [])
    (emptyScratch : ∀ w o v, frame w o v scratch = [])
    (getOutput : ∀ w o v, frame w o v output = o)
    (setInput : ∀ w o v w', Function.update (frame w o v) input w' = frame w' o v)
    (setOutput : ∀ w o v o', Function.update (frame w o v) output o' = frame w o' v)
    (advanceBound : ∀ v, advance v ≤ v + 1) (N O B : Nat)
    (bodyRun : ∀ (a : α) (w o : Word) (v n : Nat), valid a →
      (enc a ++ w).length ≤ N → v ≤ O →
      ∃ steps ≤ B, body.Runs
        (Function.update (frame (enc a ++ w) o v) count (tally n))
        (Function.update (frame w ((emit v a).reverse ++ o) (advance v)) count (tally n)) steps)
    (items : List α) (w o : Word) (v : Nat)
    (well : ∀ a ∈ items, valid a)
    (inputBound : (items.flatMap enc ++ w).length ≤ N)
    (ordinalBound : v + items.length ≤ O) :
    let result := replayResult advance emit items v ((unary items.length).reverse ++ o)
    ∃ steps ≤ (B + 10) * items.length + 7,
      (countedReplay input count error output scratch body).Runs
        (frame (unary items.length ++ (items.flatMap enc ++ w)) o v)
        (frame w result.2 result.1) steps := by
  let tail := items.flatMap enc ++ w
  let n := items.length
  let start := frame (unary n ++ tail) o v
  let counted := Function.update (frame tail o v) count (tally n)
  have hread := readUnaryInto_some input count error hic start n tail
  simp only [start, setInput, emptyCount, List.append_nil] at hread
  have hcopy := copyStack_run count output scratch hco hcs hos counted
    (by simp [counted, hcs.symm, emptyScratch])
  simp only [counted, Function.update_self, Function.update_of_ne hco.symm, getOutput,
    List.length_replicate] at hcopy
  have hput (o' : Word) :
      Function.update counted output o' = Function.update (frame tail o' v) count (tally n) := by
    simp only [counted, Function.update_comm hco, setOutput]
  rw [hput] at hcopy
  simp only [tally, List.length_replicate] at hcopy
  let copied := Function.update (frame tail (tally n ++ o) v) count (tally n)
  have hpush := Code.Runs.action (.push output false) copied
  have hr : (unary n).reverse ++ o = false :: (tally n ++ o) := by simp [unary, tally]
  have hput' :
      Function.update copied output (false :: copied output) =
        Function.update (frame tail ((unary n).reverse ++ o) v) count (tally n) := by
    simp only [copied, Function.update_of_ne hco.symm, getOutput, hr,
      Function.update_comm hco, setOutput]
  simp only [Action.perform, hput'] at hpush
  obtain ⟨q, hq, hloop⟩ := replayItems_run count body enc valid advance emit frame emptyCount
    advanceBound N O B bodyRun items w ((unary n).reverse ++ o) v well inputBound ordinalBound
  refine ⟨(2 * n + 3) + ((6 * n + 2) + (1 + q)), ?_, ?_⟩
  · change _ ≤ (B + 10) * n + 7
    rw [show B + 10 = (B + 2) + 8 by omega, Nat.add_mul]
    dsimp [n] at *
    omega
  · exact Code.Runs.seq hread (Code.Runs.seq hcopy (Code.Runs.seq hpush hloop))

end CountedReplay

namespace StackProgram

variable {K : Type} [DecidableEq K]

/-- The residual tallies are nonempty exactly when the compared values differ. -/
private def markResidual (left right mismatch : K) : Code K :=
  .test left Option.isSome (.action (.push mismatch true))
    (.test right Option.isSome (.action (.push mismatch true)) (.action .skip))

private theorem markResidual_run (left right mismatch : K)
    (hlr : left ≠ right) (hlm : left ≠ mismatch) (hrm : right ≠ mismatch)
    (s : Store K) (a b : Nat) :
    ∃ steps ≤ 3, (markResidual left right mismatch).Runs
      (tallyPair s left right (a - b) (b - a))
      (tallyPair (if a = b then s else Function.update s mismatch (true :: s mismatch))
        left right (a - b) (b - a)) steps := by
  let u := tallyPair s left right (a - b) (b - a)
  have huL : u left = List.replicate (a - b) true := by simp [u, tallyPair, hlr]
  have huR : u right = List.replicate (b - a) true := by simp [u, tallyPair]
  have hpush := Code.Runs.action (.push mismatch true) u
  have hup : (.push mismatch true : Action K).perform u =
      tallyPair (Function.update s mismatch (true :: s mismatch)) left right (a - b) (b - a) := by
    simp only [Action.perform, u, tallyPair, Function.update_of_ne hlm.symm,
      Function.update_of_ne hrm.symm]
    rw [Function.update_comm hrm, Function.update_comm hlm]
  rw [hup] at hpush
  rcases lt_trichotomy a b with hab | hab | hab
  · have hL : (u left).head?.isSome = false := by
      simp [huL, Nat.sub_eq_zero_of_le hab.le]
    have hR : (u right).head?.isSome = true := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show b - a ≠ 0 by omega)
      simp [huR, hn, List.replicate_succ]
    refine ⟨3, le_rfl, ?_⟩
    simpa only [markResidual, ite_eq_right hab.ne] using
      Code.Runs.no hL (Code.Runs.yes (b := .action .skip) hR hpush)
  · subst b
    have hL : (u left).head?.isSome = false := by simp [huL]
    have hR : (u right).head?.isSome = false := by simp [huR]
    refine ⟨3, le_rfl, ?_⟩
    simpa only [markResidual, ite_true, Action.perform] using
      Code.Runs.no (a := .action (.push mismatch true)) hL
        (Code.Runs.no (a := .action (.push mismatch true)) hR (Code.Runs.action .skip u))
  · have hL : (u left).head?.isSome = true := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show a - b ≠ 0 by omega)
      simp [huL, hn, List.replicate_succ]
    refine ⟨2, by decide, ?_⟩
    simpa only [markResidual, ite_eq_right hab.ne'] using
      Code.Runs.yes (b := .test right Option.isSome (.action (.push mismatch true))
        (.action .skip)) hL hpush

/-- Compare two unary tallies, clear both stacks and flag inequality. -/
private def compareTallies (left right guard mismatch : K) : Code K :=
  .seq (cancelOnes left right guard) (.seq (markResidual left right mismatch)
    (.seq (clearStack left) (clearStack right)))

private theorem compareTallies_run (left right guard mismatch : K)
    (hlr : left ≠ right) (hlg : left ≠ guard) (hrg : right ≠ guard)
    (hlm : left ≠ mismatch) (hrm : right ≠ mismatch)
    (s : Store K) (hg : (s guard).head? ≠ some true) (a b : Nat) :
    ∃ steps ≤ 7 * (a + b) + 11,
      (compareTallies left right guard mismatch).Runs (tallyPair s left right a b)
        (tallyPair (if a = b then s else Function.update s mismatch (true :: s mismatch))
          left right 0 0) steps := by
  obtain ⟨p, hp, hcancel⟩ := cancelOnes_run left right guard hlr hlg hrg s hg a b
  obtain ⟨q, hq, hmark⟩ := markResidual_run left right mismatch hlr hlm hrm s a b
  let t := if a = b then s else Function.update s mismatch (true :: s mismatch)
  let v := tallyPair t left right (a - b) (b - a)
  let v' := tallyPair t left right 0 (b - a)
  have hleft : v left = List.replicate (a - b) true := by simp [v, tallyPair, hlr]
  have hright : v' right = List.replicate (b - a) true := by simp [v', tallyPair]
  have hi : Function.update v left [] = v' := by
    change Function.update (Function.update (Function.update t left (List.replicate (a - b) true))
      right (List.replicate (b - a) true)) left [] = _
    rw [Function.update_comm hlr.symm, Function.update_idem]
    rfl
  have hj : Function.update v' right [] = tallyPair t left right 0 0 := by
    simp [v', tallyPair]
  have hc₁ := clearStack_run left v
  rw [hi, hleft, List.length_replicate] at hc₁
  have hc₂ := clearStack_run right v'
  rw [hj, hright, List.length_replicate] at hc₂
  refine ⟨p + (q + ((2 * (a - b) + 1) + (2 * (b - a) + 1))), ?_, ?_⟩
  · have hm := Nat.min_le_left a b
    omega
  · exact Code.Runs.seq hcancel (Code.Runs.seq hmark (Code.Runs.seq hc₁ hc₂))

end StackProgram

namespace CompareRows

open StackProgram

private inductive Slot
  | input | ordinal | owners | mask | target | emit
  | ownerCursor | maskCursor | targetCursor
  | ownerCell | expectedOwner | valueCell | targetCell | guard | ownerMismatch | mismatch
  deriving DecidableEq

variable {K : Type} [DecidableEq K] (reg : Slot ↪ K) (base : Store K)

private def frame (w : Word) (i : Nat) (os b ts out : Word) : Store Slot
  | .input => w
  | .ordinal => List.replicate i true
  | .owners => os
  | .mask => b
  | .target => ts
  | .emit => out
  | _ => []

private def cursors (v : Store Slot) (os bs ts err : Word) : Store Slot
  | .ownerCursor => os
  | .maskCursor => bs
  | .targetCursor => ts
  | .mismatch => err
  | k => v k

private theorem injects {a b : Slot} (h : a ≠ b) : reg a ≠ reg b :=
  fun hab => h (reg.injective hab)

private theorem upd (v : Store Slot) (k : Slot) (w : Word) :
    withFrame reg base (Function.update v k w) =
      Function.update (withFrame reg base v) (reg k) w :=
  (withFrame_update reg reg.injective base v k w).symm

private theorem get (v : Store Slot) (k : Slot) :
    withFrame reg base v (reg k) = v k :=
  withFrame_get reg reg.injective base v k

private theorem copy (v : Store Slot) (a b : Slot) (hab : a ≠ b)
    (hag : a ≠ .guard) (hbg : b ≠ .guard) (hg : v .guard = []) :
    (copyStack (reg a) (reg b) (reg .guard)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update v b (v a ++ v b))) (6 * (v a).length + 2) := by
  have h := copyStack_run (reg a) (reg b) (reg .guard) (injects reg hab)
    (injects reg hag) (injects reg hbg) (withFrame reg base v) (by rw [get, hg])
  simpa only [get, ← upd] using h

private theorem read (v : Store Slot) (a b : Slot) (hab : a ≠ b)
    (n : Nat) (tail : Word) (ha : v a = unary n ++ tail) (hb : v b = []) :
    (readUnaryInto (reg a) (reg b) (reg .guard)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update (Function.update v a tail) b
        (List.replicate n true))) (2 * n + 3) := by
  have h := readUnaryInto_some (reg a) (reg b) (reg .guard) (injects reg hab)
    (withFrame reg base v) n tail
  have hset : Function.update (withFrame reg base v) (reg a) (unary n ++ tail) =
      withFrame reg base v := by rw [← ha, ← get reg base v a, Function.update_eq_self]
  rw [hset] at h
  simpa only [get, hb, List.append_nil, ← upd] using h

private theorem compare (v : Store Slot) (a b err : Slot) (hab : a ≠ b)
    (hag : a ≠ .guard) (hbg : b ≠ .guard) (hae : a ≠ err) (hbe : b ≠ err)
    (x y : Nat) (ha : v a = List.replicate x true) (hb : v b = List.replicate y true)
    (hg : v .guard = []) :
    ∃ steps ≤ 7 * (x + y) + 11,
      (compareTallies (reg a) (reg b) (reg .guard) (reg err)).Runs (withFrame reg base v)
      (withFrame reg base (Function.update (Function.update
        (if x = y then v else Function.update v err (true :: v err)) a []) b [])) steps := by
  obtain ⟨steps, hsteps, hrun⟩ := compareTallies_run (reg a) (reg b) (reg .guard) (reg err)
    (injects reg hab) (injects reg hag) (injects reg hbg) (injects reg hae) (injects reg hbe)
    (withFrame reg base v) (by simp [get, hg]) x y
  have hstart : tallyPair (withFrame reg base v) (reg a) (reg b) x y = withFrame reg base v := by
    simp only [tallyPair, ← ha, ← hb, ← get reg base v a, ← get reg base v b,
      Function.update_eq_self]
  rw [hstart] at hrun
  refine ⟨steps, hsteps, ?_⟩
  by_cases h : x = y <;> simpa [h, tallyPair, get, ← upd] using hrun

private def init : Code K :=
  .seq (copyStack (reg .owners) (reg .ownerCursor) (reg .guard))
    (.seq (copyStack (reg .mask) (reg .maskCursor) (reg .guard))
      (copyStack (reg .target) (reg .targetCursor) (reg .guard)))

private theorem init_run (w : Word) (i : Nat) (os bs ts out : Word) :
    (init reg).Runs (withFrame reg base (frame w i os bs ts out))
      (withFrame reg base (cursors (frame w i os bs ts out) os bs ts []))
      (6 * os.length + 2 + ((6 * bs.length + 2) + (6 * ts.length + 2))) := by
  let v := frame w i os bs ts out
  let v₁ := Function.update v Slot.ownerCursor os
  let v₂ := Function.update v₁ Slot.maskCursor bs
  have h₁ := copy reg base v .owners .ownerCursor (by decide) (by decide) (by decide) rfl
  rw [show v .owners = os from rfl, show v .ownerCursor = [] from rfl, List.append_nil] at h₁
  have h₂ := copy reg base v₁ .mask .maskCursor (by decide) (by decide) (by decide) rfl
  rw [show v₁ .mask = bs from rfl, show v₁ .maskCursor = [] from rfl, List.append_nil] at h₂
  have h₃ := copy reg base v₂ .target .targetCursor (by decide) (by decide) (by decide) rfl
  have he : Function.update v₂ Slot.targetCursor ts = cursors v os bs ts [] := by
    funext j
    cases j <;> rfl
  rw [show v₂ .target = ts from rfl, show v₂ .targetCursor = [] from rfl, List.append_nil] at h₃
  rw [he] at h₃
  exact Code.Runs.seq h₁ (Code.Runs.seq h₂ h₃)

private def clearValues : Code K :=
  .seq (clearStack (reg .valueCell)) (clearStack (reg .targetCell))

private def checkPair : Code K :=
  .seq (copyStack (reg .ordinal) (reg .expectedOwner) (reg .guard))
    (.seq (compareTallies (reg .ownerCell) (reg .expectedOwner) (reg .guard) (reg .ownerMismatch))
      (.test (reg .ownerMismatch) Option.isSome
        (.seq (.action (.pop (reg .ownerMismatch))) (clearValues reg))
        (compareTallies (reg .valueCell) (reg .targetCell) (reg .guard) (reg .mismatch))))

private def tallyCells (v : Store Slot) (o x y : Nat) : Store Slot :=
  Function.update (Function.update (Function.update v .ownerCell
    (List.replicate o true)) .valueCell (List.replicate x true)) .targetCell (List.replicate y true)

private theorem checkPair_run (w : Word) (i o x y : Nat) (os bs ts out oc bc tc e : Word) :
    ∃ steps ≤ 25 * (i + o + x + y) + 35,
      (checkPair reg).Runs
        (withFrame reg base (tallyCells (cursors (frame w i os bs ts out) oc bc tc e) o x y))
        (withFrame reg base (cursors (frame w i os bs ts out) oc bc tc
          (if o = i ∧ x ≠ y then true :: e else e))) steps := by
  let v := cursors (frame w i os bs ts out) oc bc tc e
  let u := tallyCells v o x y
  let u₁ := Function.update u Slot.expectedOwner (List.replicate i true)
  have h₁ := copy reg base u .ordinal .expectedOwner (by decide) (by decide) (by decide) rfl
  have hEq : u .ordinal ++ u .expectedOwner = List.replicate i true := by
    change List.replicate i true ++ [] = _
    simp
  rw [hEq] at h₁
  rw [show u .ordinal = List.replicate i true from rfl, List.length_replicate] at h₁
  obtain ⟨p, hp, h₂⟩ := compare reg base u₁ .ownerCell .expectedOwner .ownerMismatch
    (by decide) (by decide) (by decide) (by decide) (by decide) o i rfl rfl rfl
  let cmp := Code.test (reg .ownerMismatch) Option.isSome
    (.seq (.action (.pop (reg .ownerMismatch))) (clearValues reg))
    (compareTallies (reg .valueCell) (reg .targetCell) (reg .guard) (reg .mismatch))
  by_cases h : o = i
  · have hpost : Function.update (Function.update u₁ Slot.ownerCell []) Slot.expectedOwner [] =
        tallyCells v 0 x y := by
      funext j
      cases j <;> rfl
    have h₂' :
        (compareTallies (reg .ownerCell) (reg .expectedOwner) (reg .guard) (reg .ownerMismatch)).Runs
          (withFrame reg base u₁) (withFrame reg base (tallyCells v 0 x y)) p := by
      simpa only [ite_eq_left h, hpost] using h₂
    obtain ⟨q, hq, h₃⟩ := compare reg base (tallyCells v 0 x y) .valueCell .targetCell .mismatch
      (by decide) (by decide) (by decide) (by decide) (by decide) x y rfl rfl rfl
    let dest := cursors (frame w i os bs ts out) oc bc tc (if o = i ∧ x ≠ y then true :: e else e)
    have he :
        Function.update (Function.update
          (if x = y then tallyCells v 0 x y else
            Function.update (tallyCells v 0 x y) Slot.mismatch (true :: e))
          Slot.valueCell []) Slot.targetCell [] = dest := by
      by_cases hh : x = y
      · rw [ite_eq_left hh]
        have H : ¬ (o = i ∧ x ≠ y) := fun H => H.2 hh
        simp only [dest, ite_eq_right H]
        funext j
        cases j <;> rfl
      · rw [ite_eq_right hh]
        simp only [dest, ite_eq_left (And.intro h hh)]
        funext j
        cases j <;> rfl
    change (compareTallies ..).Runs _ (withFrame reg base
      (Function.update (Function.update
        (if x = y then tallyCells v 0 x y else
          Function.update (tallyCells v 0 x y) Slot.mismatch (true :: e))
        Slot.valueCell []) Slot.targetCell [])) _ at h₃
    rw [he] at h₃
    have ht : cmp.Runs (withFrame reg base (tallyCells v 0 x y))
        (withFrame reg base dest) (1 + q) :=
      Code.Runs.no (by simp [get, tallyCells, v, cursors, frame, Function.update_of_ne
        (by decide : Slot.ownerMismatch ≠ .targetCell), Function.update_of_ne
        (by decide : Slot.ownerMismatch ≠ .valueCell), Function.update_of_ne
        (by decide : Slot.ownerMismatch ≠ .ownerCell)]) h₃
    exact ⟨6 * i + 2 + (p + (1 + q)), by omega,
      Code.Runs.seq h₁ (Code.Runs.seq h₂' ht)⟩
  · let u₂ := Function.update (tallyCells v 0 x y) Slot.ownerMismatch [true]
    have hpost :
        Function.update (Function.update (Function.update u₁ Slot.ownerMismatch [true])
          Slot.ownerCell []) Slot.expectedOwner [] = u₂ := by
      funext j
      cases j <;> rfl
    have h₂' :
        (compareTallies (reg .ownerCell) (reg .expectedOwner) (reg .guard) (reg .ownerMismatch)).Runs
          (withFrame reg base u₁) (withFrame reg base u₂) p := by
      simpa only [ite_eq_right h, show u₁ .ownerMismatch = [] from rfl, hpost] using h₂
    have hp := framePop_run reg reg.injective base u₂ .ownerMismatch
    have hp' : (Code.action (.pop (reg .ownerMismatch))).Runs (withFrame reg base u₂)
        (withFrame reg base (tallyCells v 0 x y)) 1 := by
      convert hp using 2
      funext k
      cases k <;> rfl
    have hx := frameClear_run reg reg.injective base (tallyCells v 0 x y) .valueCell
    have hy := frameClear_run reg reg.injective base (tallyCells v 0 0 y) .targetCell
    have hx' : (clearStack (reg .valueCell)).Runs (withFrame reg base (tallyCells v 0 x y))
        (withFrame reg base (tallyCells v 0 0 y)) (2 * x + 1) := by
      convert hx using 2
      · funext k
        cases k <;> rfl
      · simp [show tallyCells v 0 x y Slot.valueCell = List.replicate x true from rfl]
    have hy' : (clearStack (reg .targetCell)).Runs (withFrame reg base (tallyCells v 0 0 y))
        (withFrame reg base v) (2 * y + 1) := by
      convert hy using 2
      · funext k
        cases k <;> rfl
      · simp [show tallyCells v 0 0 y Slot.targetCell = List.replicate y true from rfl]
    have ht : cmp.Runs (withFrame reg base u₂) (withFrame reg base v)
        (1 + (1 + ((2 * x + 1) + (2 * y + 1)))) :=
      Code.Runs.yes (by simp [get, u₂]) (Code.Runs.seq hp' (Code.Runs.seq hx' hy'))
    simp only [h, false_and, ite_false]
    exact ⟨6 * i + 2 + (p + _), by omega, Code.Runs.seq h₁ (Code.Runs.seq h₂' ht)⟩


private def step : Code K :=
  .seq (readUnaryInto (reg .input) (reg .valueCell) (reg .guard))
    (.seq (readUnaryInto (reg .ownerCursor) (reg .ownerCell) (reg .guard))
      (.seq (.test (reg .maskCursor) (· == some true)
        (.seq (readUnaryInto (reg .targetCursor) (reg .targetCell) (reg .guard)) (checkPair reg))
        (.seq (clearStack (reg .ownerCell)) (clearStack (reg .valueCell))))
        (.action (.pop (reg .maskCursor)))))

private theorem step_run (w : Word) (i o x y : Nat) (os bs ts out oc bc tc e : Word)
    (b : Bool) (hy : b = false → y = 0) :
    ∃ steps ≤ 40 * (i + o + x + y + 2),
      (step reg).Runs
        (withFrame reg base (cursors (frame (unary x ++ w) i os bs ts out)
          (unary o ++ oc) (b :: bc) (if b then unary y ++ tc else tc) e))
        (withFrame reg base (cursors (frame w i os bs ts out) oc bc tc
          (if b = true ∧ o = i ∧ x ≠ y then true :: e else e))) steps := by
  let tg := if b then unary y ++ tc else tc
  let before := cursors (frame (unary x ++ w) i os bs ts out) (unary o ++ oc) (b :: bc) tg e
  let v₁ := cursors (frame w i os bs ts out) (unary o ++ oc) (b :: bc) tg e
  let v₂ := cursors (frame w i os bs ts out) oc (b :: bc) tg e
  let u₁ := tallyCells v₁ 0 x 0
  let u₂ := tallyCells v₂ o x 0
  have h₁ := read reg base before .input .valueCell (by decide) x w rfl rfl
  have h1 : Function.update (Function.update before Slot.input w) Slot.valueCell
      (List.replicate x true) = u₁ := by
    funext j
    cases j <;> rfl
  rw [h1] at h₁
  have h₂ := read reg base u₁ .ownerCursor .ownerCell (by decide) o oc rfl rfl
  have h2 : Function.update (Function.update u₁ Slot.ownerCursor oc) Slot.ownerCell
      (List.replicate o true) = u₂ := by
    funext j
    cases j <;> rfl
  rw [h2] at h₂
  let branch := Code.test (reg .maskCursor) (· == some true)
    (.seq (readUnaryInto (reg .targetCursor) (reg .targetCell) (reg .guard)) (checkPair reg))
    (.seq (clearStack (reg .ownerCell)) (clearStack (reg .valueCell)))
  let newError := if b = true ∧ o = i ∧ x ≠ y then true :: e else e
  let v := cursors (frame w i os bs ts out) oc (b :: bc) tc newError
  have hpop := framePop_run reg reg.injective base v .maskCursor
  have hp : (Code.action (.pop (reg .maskCursor))).Runs (withFrame reg base v)
      (withFrame reg base (cursors (frame w i os bs ts out) oc bc tc newError)) 1 := by
    convert hpop using 2
    funext j
    cases j <;> rfl
  have hbranch : ∃ q ≤ 25 * (i + o + x + y) + (2 * y + 39),
      branch.Runs (withFrame reg base u₂) (withFrame reg base v) q := by
    cases b with
    | false =>
      have h₁ := frameClear_run reg reg.injective base u₂ .ownerCell
      let a := tallyCells v₂ 0 x 0
      have h₁' : (clearStack (reg .ownerCell)).Runs (withFrame reg base u₂)
          (withFrame reg base a) (2 * o + 1) := by
        convert h₁ using 2
        · funext j
          cases j <;> rfl
        · simp [show u₂ .ownerCell = List.replicate o true from rfl]
      have h₂ := frameClear_run reg reg.injective base a .valueCell
      have h₂' : (clearStack (reg .valueCell)).Runs (withFrame reg base a)
          (withFrame reg base v) (2 * x + 1) := by
        convert h₂ using 2
        · funext j
          cases j <;> rfl
        · simp [show a .valueCell = List.replicate x true from rfl]
      have htest : ((withFrame reg base u₂ (reg .maskCursor)).head? == some true) = false := by
        rw [get]
        rfl
      exact ⟨1 + ((2 * o + 1) + (2 * x + 1)), by omega,
        Code.Runs.no htest (Code.Runs.seq h₁' h₂')⟩
    | true =>
      let t := tallyCells (cursors (frame w i os bs ts out) oc (true :: bc) tc e) o x y
      have h₁ := read reg base u₂ .targetCursor .targetCell (by decide) y tc rfl rfl
      have hread : Function.update (Function.update u₂ Slot.targetCursor tc) Slot.targetCell
          (List.replicate y true) = t := by
        funext j
        cases j <;> rfl
      rw [hread] at h₁
      obtain ⟨p, hp, hcheck⟩ := checkPair_run reg base w i o x y os bs ts out oc (true :: bc) tc e
      have htest : ((withFrame reg base u₂ (reg .maskCursor)).head? == some true) = true := by
        rw [get]
        rfl
      have hcheck' : (checkPair reg).Runs (withFrame reg base t) (withFrame reg base v) p := by
        simpa only [v, newError, true_and, ite_true] using hcheck
      exact ⟨1 + ((2 * y + 3) + p), by omega,
        Code.Runs.yes htest (Code.Runs.seq h₁ hcheck')⟩
  obtain ⟨q, hq, hb⟩ := hbranch
  exact ⟨(2 * x + 3) + ((2 * o + 3) + (q + 1)), by omega,
    Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq hb hp))⟩

private def scan : Code K :=
  .loop (reg .maskCursor) Option.isSome (step reg)

private theorem scan_run (w : Word) (i : Nat) (os bs ts out : Word) (owners row : List Nat)
    (bits : Word) (target : List Nat) (aligned : List (Option Nat)) (e : Word)
    (ho : owners.length = bits.length) (hr : row.length = bits.length)
    (ht : inflateSelected bits target = some aligned) :
    ∃ e' steps, e'.isEmpty = (e.isEmpty && testMaskScalars i owners row aligned) ∧
      e'.length ≤ e.length + bits.length ∧
      steps ≤ 40 * ((owners.flatMap unary).length + (row.flatMap unary).length +
        (target.flatMap unary).length + (i + 1) * bits.length) + 1 ∧
      (scan reg).Runs
        (withFrame reg base (cursors (frame (row.flatMap unary ++ w) i os bs ts out)
          (owners.flatMap unary) bits (target.flatMap unary) e))
        (withFrame reg base (cursors (frame w i os bs ts out) [] [] [] e')) steps := by
  induction bits generalizing owners row target aligned e with
  | nil =>
    cases owners with
    | cons => simp at ho
    | nil =>
      cases row with
      | cons => simp at hr
      | nil =>
        cases target with
        | cons => simp [inflateSelected] at ht
        | nil =>
          obtain rfl : aligned = [] := by simpa [inflateSelected] using ht.symm
          refine ⟨e, 1, by simp [testMaskScalars], by simp, by simp, ?_⟩
          apply Code.Runs.stop
          simp [get, cursors]
  | cons b bits ih =>
    cases owners with
    | nil => simp at ho
    | cons o owners =>
      cases row with
      | nil => simp at hr
      | cons x row =>
        have ho' : owners.length = bits.length := Nat.succ.inj ho
        have hr' : row.length = bits.length := Nat.succ.inj hr
        let oc := owners.flatMap unary
        let r := row.flatMap unary ++ w
        have htest (tg : Word) :
            ((withFrame reg base (cursors (frame (unary x ++ r) i os bs ts out)
              (unary o ++ oc) (b :: bits) tg e)) (reg .maskCursor)).head?.isSome = true := by
          simp [get, cursors]
        cases b with
        | false =>
          cases hta : inflateSelected bits target with
          | none => simp [inflateSelected, hta] at ht
          | some al =>
            have hal : aligned = none :: al := by simpa [inflateSelected, hta] using ht.symm
            subst aligned
            obtain ⟨q, hq, hstep⟩ := step_run reg base r i o x 0 os bs ts out oc bits
              (target.flatMap unary) e false (by simp)
            obtain ⟨e', p, he, hel, hp, hscan⟩ := ih owners row target al e ho' hr' hta
            simp only [Bool.false_eq_true, false_and, ite_false] at hstep
            refine ⟨e', 1 + q + p, ?_, ?_, ?_, ?_⟩
            · simpa only [testMaskScalars, Bool.true_and] using he
            · simp only [List.length_cons]
              omega
            · simp only [List.flatMap_cons, List.length_append, unaryLength,
                List.length_cons, Nat.mul_succ]
              omega
            · simpa only [scan, List.flatMap_cons, List.append_assoc] using
                Code.Runs.again (htest (target.flatMap unary)) hstep hscan
        | true =>
          cases target with
          | nil => simp [inflateSelected] at ht
          | cons y target =>
            cases hta : inflateSelected bits target with
            | none => simp [inflateSelected, hta] at ht
            | some al =>
              have hal : aligned = some y :: al := by simpa [inflateSelected, hta] using ht.symm
              subst aligned
              let e₁ := if o = i ∧ x ≠ y then true :: e else e
              obtain ⟨q, hq, hstep⟩ := step_run reg base r i o x y os bs ts out oc bits
                (target.flatMap unary) e true (by simp)
              obtain ⟨e', p, he, hel, hp, hscan⟩ := ih owners row target al e₁ ho' hr' hta
              simp only [true_and, ite_true] at hstep
              have he₁ : e₁.isEmpty = (e.isEmpty && ((o != i) || (x == y))) := by
                by_cases h : o = i <;> by_cases h' : x = y <;> simp [e₁, h, h']
              have hl₁ : e₁.length ≤ e.length + 1 := by
                simp only [e₁]
                split <;> simp
              refine ⟨e', 1 + q + p, ?_, ?_, ?_, ?_⟩
              · simpa only [he₁, testMaskScalars, Bool.and_assoc] using he
              · simp only [List.length_cons]
                omega
              · simp only [List.flatMap_cons, List.length_append, unaryLength,
                  List.length_cons, Nat.mul_succ]
                omega
              · simpa only [scan, List.flatMap_cons, List.append_assoc] using
                  Code.Runs.again (htest (unary y ++ target.flatMap unary)) hstep hscan

private def finish : Code K :=
  .seq (.test (reg .mismatch) Option.isSome (.action (.push (reg .emit) false))
    (.action (.push (reg .emit) true))) (clearStack (reg .mismatch))

private theorem finish_run (w : Word) (i : Nat) (os bs ts out e : Word) :
    (finish reg).Runs (withFrame reg base (cursors (frame w i os bs ts out) [] [] [] e))
      (withFrame reg base (frame w i os bs ts (e.isEmpty :: out))) (2 + (2 * e.length + 1)) := by
  let v := cursors (frame w i os bs ts out) [] [] [] e
  let t := cursors (frame w i os bs ts (e.isEmpty :: out)) [] [] [] e
  have hpush := framePush_run reg reg.injective base v .emit e.isEmpty
  have ht : Function.update v Slot.emit (e.isEmpty :: v .emit) = t := by
    funext k
    cases k <;> rfl
  rw [ht] at hpush
  have htest : (Code.test (reg .mismatch) Option.isSome (.action (.push (reg .emit) false))
      (.action (.push (reg .emit) true))).Runs (withFrame reg base v) (withFrame reg base t) 2 := by
    cases e with
    | nil => exact Code.Runs.no (by simp [get, v, cursors]) hpush
    | cons b e => exact Code.Runs.yes (by simp [get, v, cursors]) hpush
  have hclear := frameClear_run reg reg.injective base t .mismatch
  have hf : Function.update t Slot.mismatch [] = frame w i os bs ts (e.isEmpty :: out) := by
    funext j
    cases j <;> rfl
  rw [hf] at hclear
  exact Code.Runs.seq htest hclear

private def code : Code K :=
  .seq (init reg) (.seq (scan reg) (finish reg))

private theorem run (w out : Word) (i : Nat) (owners row : List Nat) (bits : Word)
    (target : List Nat) (aligned : List (Option Nat))
    (hown : owners.length = bits.length) (hrow : row.length = bits.length)
    (htarg : inflateSelected bits target = some aligned) :
    ∃ steps ≤ 100 * ((owners.flatMap unary).length + (row.flatMap unary).length +
      (target.flatMap unary).length + (i + 1) * (bits.length + 1) + 1),
      (code reg).Runs (withFrame reg base (frame (row.flatMap unary ++ w) i
        (owners.flatMap unary) bits (target.flatMap unary) out))
        (withFrame reg base (frame w i (owners.flatMap unary) bits (target.flatMap unary)
          (testMaskScalars i owners row aligned :: out))) steps := by
  let os := owners.flatMap unary
  let ts := target.flatMap unary
  have hinit := init_run reg base (row.flatMap unary ++ w) i os bits ts out
  obtain ⟨e, p, he, hel, hp, hscan⟩ := scan_run reg base w i os bits ts out owners row
    bits target aligned [] hown hrow htarg
  have hf := finish_run reg base w i os bits ts out e
  have hb : e.isEmpty = testMaskScalars i owners row aligned := by simpa using he
  rw [hb] at hf
  refine ⟨(6 * os.length + 2 + ((6 * bits.length + 2) + (6 * ts.length + 2))) +
    (p + (2 + (2 * e.length + 1))), ?_, Code.Runs.seq hinit (Code.Runs.seq hscan hf)⟩
  have hd : bits.length ≤ (i + 1) * bits.length := by
    simpa using Nat.mul_le_mul_right bits.length (show 1 ≤ i + 1 by omega)
  simp only [List.length_nil, Nat.zero_add] at hel
  simp only [os, ts, Nat.mul_succ]
  omega

end CompareRows

namespace OwnerReplay

open StackProgram CountedReplay

private inductive Control
  | ownerCount | rowCount | readError | scratch
  deriving DecidableEq

private abbrev Register := CompareRows.Slot ⊕ Control

variable {K : Type} [DecidableEq K] (reg : Register ↪ K)

private def compareSlots : CompareRows.Slot ↪ K :=
  ⟨fun k => reg (.inl k), reg.injective.comp Sum.inl_injective⟩

private abbrev extra (k : Control) : K := reg (.inr k)

private theorem compare_ne_extra (k : CompareRows.Slot) (r : Control) :
    compareSlots reg k ≠ extra reg r := reg.injective.ne (by simp [compareSlots])

private def oneOwner : Code K :=
  .seq (countedReplay (compareSlots reg .input) (extra reg .rowCount) (extra reg .readError)
      (compareSlots reg .emit) (extra reg .scratch) (CompareRows.code (compareSlots reg)))
    (.action (.push (compareSlots reg .ordinal) true))

private def code : Code K :=
  replayItems (extra reg .ownerCount) (oneOwner reg)

private noncomputable def atReplay (base : Store K) (owners : List Nat) (bits : Word) (target : List Nat)
    (w o : Word) (i : Nat) : Store K :=
  withFrame (compareSlots reg) base
    (CompareRows.frame w i (owners.flatMap unary) bits (target.flatMap unary) o)

private theorem frame_extra (base : Store K) (owners : List Nat) (bits : Word) (target : List Nat)
    (w o : Word) (i : Nat) (k : Control) :
    atReplay reg base owners bits target w o i (extra reg k) = base (extra reg k) := by
  classical
  have h : ¬ ∃ j, compareSlots reg j = extra reg k :=
    fun ⟨j, hj⟩ => compare_ne_extra reg j k hj
  simp [atReplay, withFrame, h]

private theorem frame_update_extra (base : Store K)
    (owners : List Nat) (bits : Word) (target : List Nat)
    (w o : Word) (i : Nat) (k : Control) (b : Word) :
    Function.update (atReplay reg base owners bits target w o i) (extra reg k) b =
      atReplay reg (Function.update base (extra reg k) b) owners bits target w o i := by
  classical
  funext j
  by_cases h : ∃ r, compareSlots reg r = j
  · obtain ⟨r, rfl⟩ := h
    simp only [atReplay, Function.update_of_ne (compare_ne_extra reg r k),
      withFrame_get _ (compareSlots reg).injective]
  · by_cases he : j = extra reg k
    · subst j
      simp [frame_extra]
    · simp [atReplay, withFrame, h, he]

private theorem setInput (base : Store K) (owners : List Nat) (bits : Word) (target : List Nat)
    (w o w' : Word) (i : Nat) :
    Function.update (atReplay reg base owners bits target w o i) (compareSlots reg .input) w' =
      atReplay reg base owners bits target w' o i := by
  rw [atReplay, withFrame_update _ (compareSlots reg).injective]
  congr 1
  funext k
  cases k <;> rfl

private theorem setEmit (base : Store K) (owners : List Nat) (bits : Word) (target : List Nat)
    (w o o' : Word) (i : Nat) :
    Function.update (atReplay reg base owners bits target w o i) (compareSlots reg .emit) o' =
      atReplay reg base owners bits target w o' i := by
  rw [atReplay, withFrame_update _ (compareSlots reg).injective]
  congr 1
  funext k
  cases k <;> rfl

private theorem getEmit (base : Store K) (owners : List Nat) (bits : Word) (target : List Nat)
    (w o : Word) (i : Nat) :
    atReplay reg base owners bits target w o i (compareSlots reg .emit) = o := by
  rw [atReplay, withFrame_get _ (compareSlots reg).injective]
  rfl

private theorem advanceOwner (base : Store K) (owners : List Nat) (bits : Word) (target : List Nat)
    (w o : Word) (i : Nat) :
    (Code.action (.push (compareSlots reg .ordinal) true)).Runs
      (atReplay reg base owners bits target w o i)
      (atReplay reg base owners bits target w o (i + 1)) 1 := by
  have h := framePush_run (compareSlots reg) (compareSlots reg).injective base
    (CompareRows.frame w i (owners.flatMap unary) bits (target.flatMap unary) o) .ordinal true
  have he :
      Function.update (CompareRows.frame w i (owners.flatMap unary) bits (target.flatMap unary) o)
        CompareRows.Slot.ordinal (true :: tally i) =
      CompareRows.frame w (i+1) (owners.flatMap unary) bits (target.flatMap unary) o := by
    funext k
    cases k <;> rfl
  change _ at h
  simpa only [atReplay, show (CompareRows.frame w i (owners.flatMap unary) bits
    (target.flatMap unary) o .ordinal) = tally i from rfl, he] using h

private def emitRow (owners : List Nat) (aligned : List (Option Nat)) (i : Nat)
    (row : List Nat) : Word :=
  [testMaskScalars i owners row aligned]

private def emitOwner (owners : List Nat) (aligned : List (Option Nat)) (i : Nat)
    (rows : List (List Nat)) : Word :=
  encodeList (emitRow owners aligned i) rows

private def compareBound (N : Nat) : Nat :=
  100 * (3 * N + (2 * N + 1) * (N + 1) + 1)

private theorem compareRow_run (base : Store K) (owners : List Nat) (bits : Word)
    (target : List Nat) (aligned : List (Option Nat))
    (hown : owners.length = bits.length) (htarget : inflateSelected bits target = some aligned)
    (N : Nat) (hOwners : (owners.flatMap unary).length ≤ N)
    (hBits : bits.length ≤ N) (hTarget : (target.flatMap unary).length ≤ N)
    (row : List Nat) (w o : Word) (i n : Nat)
    (hrow : row.length = bits.length)
    (hl : (row.flatMap unary ++ w).length ≤ N) (hi : i ≤ 2 * N) :
    ∃ steps ≤ compareBound N, (CompareRows.code (compareSlots reg)).Runs
      (Function.update (atReplay reg base owners bits target (row.flatMap unary ++ w) o i)
        (extra reg .rowCount) (tally n))
      (Function.update
        (atReplay reg base owners bits target w ((emitRow owners aligned i row).reverse ++ o) i)
        (extra reg .rowCount) (tally n)) steps := by
  obtain ⟨steps, hsteps, hrun⟩ := CompareRows.run (compareSlots reg)
    (Function.update base (extra reg .rowCount) (tally n)) w o i owners row bits target
    aligned hown hrow htarget
  refine ⟨steps, ?_, ?_⟩
  · have hmul : (i + 1) * (bits.length + 1) ≤ (2 * N + 1) * (N + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [List.length_append] at hl
    unfold compareBound
    omega
  · rw [frame_update_extra, frame_update_extra]
    simpa only [atReplay, emitRow, List.reverse_singleton, List.singleton_append] using hrun

private theorem oneOwner_run (base : Store K)
    (hRowCount : base (extra reg .rowCount) = [])
    (hScratch : base (extra reg .scratch) = [])
    (owners : List Nat) (bits : Word) (target : List Nat) (aligned : List (Option Nat))
    (hown : owners.length = bits.length) (htarget : inflateSelected bits target = some aligned)
    (N : Nat) (hOwners : (owners.flatMap unary).length ≤ N)
    (hBits : bits.length ≤ N) (hTarget : (target.flatMap unary).length ≤ N)
    (rows : List (List Nat)) (w o : Word) (i n : Nat)
    (hrows : ∀ row ∈ rows, row.length = bits.length)
    (hl : (encodeList (List.flatMap unary) rows ++ w).length ≤ N) (hi : i ≤ N) :
    ∃ steps ≤ (compareBound N + 10) * N + 8, (oneOwner reg).Runs
      (Function.update (atReplay reg base owners bits target (encodeList (List.flatMap unary) rows ++ w) o i)
        (extra reg .ownerCount) (tally n))
      (Function.update
        (atReplay reg base owners bits target w ((emitOwner owners aligned i rows).reverse ++ o) (i + 1))
        (extra reg .ownerCount) (tally n)) steps := by
  let nextBase := Function.update base (extra reg .ownerCount) (tally n)
  let frame := atReplay reg nextBase owners bits target
  have hc : ∀ w o v, frame w o v (extra reg .rowCount) = [] := by
    intro w o v
    change atReplay reg nextBase owners bits target w o v _ = []
    rw [frame_extra]
    simpa [nextBase, (reg.injective.ne (by decide) :
      extra reg .rowCount ≠ extra reg .ownerCount)] using hRowCount
  have hs : ∀ w o v, frame w o v (extra reg .scratch) = [] := by
    intro w o v
    change atReplay reg nextBase owners bits target w o v _ = []
    rw [frame_extra]
    simpa [nextBase, (reg.injective.ne (by decide) :
      extra reg .scratch ≠ extra reg .ownerCount)] using hScratch
  have hl' : (rows.flatMap (List.flatMap unary) ++ w).length ≤ N := by
    simp only [encodeList, List.length_append] at hl ⊢
    omega
  have hcount : rows.length ≤ N := by
    simp only [encodeList, List.length_append, unaryLength] at hl
    omega
  obtain ⟨p, hp, hinner⟩ := countedReplay_run
    (compareSlots reg .input) (extra reg .rowCount) (extra reg .readError)
    (compareSlots reg .emit) (extra reg .scratch)
    (compare_ne_extra reg _ _) (compare_ne_extra reg _ _).symm
    (reg.injective.ne (by decide)) (compare_ne_extra reg _ _)
    (CompareRows.code (compareSlots reg)) (List.flatMap unary)
    (fun row => row.length = bits.length) id (emitRow owners aligned) frame hc hs
    (getEmit reg nextBase owners bits target)
    (fun w o i w' => setInput reg nextBase owners bits target w o w' i)
    (fun w o i o' => setEmit reg nextBase owners bits target w o o' i) (by intro v; simp)
    N (2 * N) (compareBound N)
    (compareRow_run reg nextBase owners bits target aligned hown htarget N hOwners hBits hTarget)
    rows w o i hrows hl' (by omega)
  have hOut : (rows.flatMap (emitRow owners aligned i)).reverse ++
      ((unary rows.length).reverse ++ o) = (emitOwner owners aligned i rows).reverse ++ o := by
    simp [emitOwner, encodeList, List.reverse_append, List.append_assoc]
  simp only [replayResult_fixed, Prod.fst, Prod.snd, hOut] at hinner
  have hOrdinal := advanceOwner reg nextBase owners bits target w
    ((emitOwner owners aligned i rows).reverse ++ o) i
  refine ⟨p + 1, ?_, ?_⟩
  · have hh := Nat.mul_le_mul_left (compareBound N + 10) hcount
    omega
  · simpa only [oneOwner, frame, List.append_assoc, encodeList, ← frame_update_extra, nextBase]
      using Code.Runs.seq hinner hOrdinal

private theorem emitOwner_agreement (owners : List Nat) (aligned : List (Option Nat))
    (i : Nat) (rows : List (List Nat)) :
    emitOwner owners aligned i rows =
      encodeList (fun b => [b]) (rows.map (fun row => testMaskScalars i owners row aligned)) := by
  simp only [emitOwner, encodeList, List.length_map, List.flatMap_map]
  rfl

private def stepBound (N : Nat) : Nat :=
  ((compareBound N + 10) * N + 10) * N + 1

private theorem run (base : Store K)
    (hOwnerCount : base (extra reg .ownerCount) = [])
    (hRowCount : base (extra reg .rowCount) = [])
    (hScratch : base (extra reg .scratch) = [])
    (owners : List Nat) (bits : Word) (target : List Nat) (aligned : List (Option Nat))
    (hown : owners.length = bits.length) (htarget : inflateSelected bits target = some aligned)
    (N : Nat) (hOwners : (owners.flatMap unary).length ≤ N)
    (hBits : bits.length ≤ N) (hTarget : (target.flatMap unary).length ≤ N)
    (values : List (List (List Nat))) (w : Word)
    (hrows : ∀ rows ∈ values, ∀ row ∈ rows, row.length = bits.length)
    (hl : (values.flatMap (encodeList (List.flatMap unary)) ++ w).length ≤ N)
    (hv : values.length ≤ N) :
    ∃ steps ≤ stepBound N, (code reg).Runs
      (Function.update
        (atReplay reg base owners bits target (values.flatMap (encodeList (List.flatMap unary)) ++ w) [] 0)
        (extra reg .ownerCount) (tally values.length))
      (atReplay reg base owners bits target w
        ((maskAnswers owners aligned values).tail).reverse values.length) steps := by
  obtain ⟨p, hp, hrun⟩ := replayItems_run (extra reg .ownerCount) (oneOwner reg)
    (encodeList (List.flatMap unary)) (fun rows => ∀ row ∈ rows, row.length = bits.length)
    Nat.succ (emitOwner owners aligned) (atReplay reg base owners bits target)
    (fun w o v => by rw [frame_extra, hOwnerCount]) (by intro v; rfl)
    N N ((compareBound N + 10) * N + 8)
    (oneOwner_run reg base hRowCount hScratch owners bits target aligned hown htarget
      N hOwners hBits hTarget)
    values w [] 0 hrows hl (by simpa using hv)
  refine ⟨p, ?_, ?_⟩
  · unfold stepBound
    have hbound := Nat.mul_le_mul_left (((compareBound N + 10) * N + 8) + 2) hv
    calc
      p ≤ _ := hp
      _ ≤ _ := Nat.add_le_add_right hbound 1
  · simpa [code, replayResult_succ, maskAnswers, emitOwner_agreement] using hrun

end OwnerReplay

namespace BodyCore

open StackProgram

private def replaySlots : OwnerReplay.Register ↪ Register where
  toFun
    | .inl .input => .replayInput
    | .inl .ordinal => .ownerOrdinal
    | .inl .owners => .ownerList
    | .inl .mask => .mask
    | .inl .target => .target
    | .inl .emit => .emit
    | .inl .ownerCursor => .scratch 8
    | .inl .maskCursor => .scratch 9
    | .inl .targetCursor => .scratch 10
    | .inl .ownerCell => .scratch 11
    | .inl .expectedOwner => .scratch 12
    | .inl .valueCell => .scratch 13
    | .inl .targetCell => .scratch 14
    | .inl .guard => .scratch 15
    | .inl .ownerMismatch => .scratch 16
    | .inl .mismatch => .scratch 17
    | .inr .ownerCount => .ownerCount
    | .inr .rowCount => .rowCount
    | .inr .readError => .scratch 19
    | .inr .scratch => .scratch 18
  inj' := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j <;> cases i <;> cases j <;>
      first | rfl | contradiction | exact False.elim (by simpa using h)

private theorem decisionStream_length (owners : List Nat) (aligned : List (Option Nat))
    (values : List (List (List Nat))) (i : Nat) :
    ((values.zipIdx i).flatMap
      (fun (rows, j) => OwnerReplay.emitOwner owners aligned j rows)).length ≤
        2 * (values.flatMap (encodeList (List.flatMap unary))).length := by
  induction values generalizing i with
  | nil => simp
  | cons rows values ih =>
    have hi := ih (i + 1)
    have hrow :
        (OwnerReplay.emitOwner owners aligned i rows).length = rows.length + 1 + rows.length := by
      simp [OwnerReplay.emitOwner, OwnerReplay.emitRow, encodeList, unaryLength, List.length_flatMap]
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, hrow,
      encodeList, unaryLength] at *
    omega

private theorem answer_length (owners : List Nat) (aligned : List (Option Nat))
    (values : List (List (List Nat))) :
    (maskAnswers owners aligned values).tail.length ≤
      2 * (values.flatMap (encodeList (List.flatMap unary))).length := by
  simpa only [maskAnswers, List.tail_cons, OwnerReplay.emitOwner_agreement]
    using decisionStream_length owners aligned values 0

private def replayCleanKeys : List Register :=
  rejectKeys.filter (· != .output)

private def finishReplay : Code Register :=
  .seq (moveStack .emit .output)
    (.seq (.action (.push .output true)) (clearKeys replayCleanKeys))

private theorem finishReplay_run (s : PayloadStore) (B : Nat) (hs : Bounded s B)
    (out : Word) (hout : s .output = []) (hemit : s .emit = out.reverse) :
    ∃ steps ≤ (2 * B + 1) * replayCleanKeys.length + 2 * B + 3,
      finishReplay.Runs s (only .output (true :: out)) steps := by
  let t := Function.update (Function.update s Register.emit []) Register.output out
  let u := Function.update (Function.update s Register.emit []) Register.output (true :: out)
  have hmove := moveStack_run Register.emit Register.output (by decide) s
  rw [hout, hemit, List.reverse_reverse, List.append_nil, List.length_reverse] at hmove
  change (moveStack Register.emit Register.output).Runs s t (2 * out.length + 1) at hmove
  have hpush := Code.Runs.action (.push Register.output true) t
  have htu : (Action.push Register.output true).perform t = u := by
    simp only [Action.perform, t, u, Function.update_self, Function.update_idem]
  rw [htu] at hpush
  have hkey (k : Register) : k ∈ replayCleanKeys ↔ k ≠ .output := by
    simp [replayCleanKeys, rejectKeys_mem]
  have husize : ∀ k ∈ replayCleanKeys, (u k).length ≤ B := by
    intro k hk
    have hko := (hkey k).mp hk
    by_cases hke : k = .emit
    · simp [u, hko, hke]
    · simpa only [u, Function.update_of_ne hko, Function.update_of_ne hke] using hs k
  obtain ⟨q, hq, hclear⟩ := clearKeys_run replayCleanKeys u B husize
  have hclean : withoutKeys replayCleanKeys u = only .output (true :: out) := by
    funext k
    by_cases hk : k = .output
    · simp [withoutKeys, only, hkey, hk, u]
    · simp [withoutKeys, only, hkey, hk]
  rw [hclean] at hclear
  have ho : out.length ≤ B := by simpa [hemit] using hs .emit
  refine ⟨(2 * out.length + 1) + (1 + q), ?_,
    Code.Runs.seq hmove (Code.Runs.seq hpush hclear)⟩
  omega

private def replay : Code Register := .seq (OwnerReplay.code replaySlots) finishReplay

private noncomputable def replayBudget : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  let compare := 100 * (3 * X + (2 * X + 1) * (X + 1) + 1)
  ((compare + 10) * X + 10) * X + 1 +
    (4 * X + 1) * Polynomial.C replayCleanKeys.length + 4 * X + 3

private theorem replay_run : ReplayContract replay replayBudget.eval := by
  intro s B hb owners w bits target aligned values howners hrows htarget hready
  let base := Function.update s Register.ownerCount []
  let payload := values.flatMap (encodeList (List.flatMap unary)) ++ w
  let out := (maskAnswers owners aligned values).tail
  let t := OwnerReplay.atReplay replaySlots base owners bits target w out.reverse values.length
  have hOwnCount : base (OwnerReplay.extra replaySlots .ownerCount) = [] := by
    change base .ownerCount = []
    simp [base]
  have hRowCount : base (OwnerReplay.extra replaySlots .rowCount) = [] := by
    change base .rowCount = []
    simpa [base] using hready.rowCount
  have hScratch : base (OwnerReplay.extra replaySlots .scratch) = [] := by
    change base (.scratch 18) = []
    simpa [base] using hready.scratch 18
  have hO : (owners.flatMap unary).length ≤ B := by simpa [hready.ownerList] using hb .ownerList
  have hBs : bits.length ≤ B := by simpa [hready.mask] using hb .mask
  have hT : (target.flatMap unary).length ≤ B := by simpa [hready.target] using hb .target
  have hV : values.length ≤ B := by simpa [hready.ownerCount, tally] using hb .ownerCount
  have hP : payload.length ≤ B := by simpa [payload, hready.input] using hb .replayInput
  obtain ⟨p, hp, hrun⟩ := OwnerReplay.run replaySlots base hOwnCount hRowCount hScratch
    owners bits target aligned howners htarget B hO hBs hT values w hrows hP hV
  have hFrame : OwnerReplay.atReplay replaySlots base owners bits target payload [] 0 = base := by
    apply withFrame_initial _ (OwnerReplay.compareSlots replaySlots).injective
    intro i
    cases i <;> first
      | exact hready.input
      | exact hready.ordinal
      | exact hready.ownerList
      | exact hready.mask
      | exact hready.target
      | exact hready.emit
      | exact hready.scratch _
      | decide
  change (OwnerReplay.code replaySlots).Runs
      (Function.update (OwnerReplay.atReplay replaySlots base owners bits target payload [] 0)
        Register.ownerCount (tally values.length)) t p at hrun
  rw [hFrame, show Function.update base Register.ownerCount (tally values.length) = s by
    simp [base, Function.update_idem, ← hready.ownerCount, Function.update_eq_self]] at hrun
  have htOut : t .output = [] := by
    change (withFrame (OwnerReplay.compareSlots replaySlots) base
      (CompareRows.frame w values.length (owners.flatMap unary) bits
        (target.flatMap unary) out.reverse)) .output = []
    rw [frame_other _ _ _ _ (fun i => by cases i <;> decide)]
    change base .output = []
    simpa [base] using hready.output
  have htEmit : t .emit = out.reverse :=
    OwnerReplay.getEmit replaySlots base owners bits target w out.reverse values.length
  have hsOut : out.length ≤ 2 * B := by
    apply (answer_length owners aligned values).trans
    simp only [payload, List.length_append] at hP
    omega
  have hsInput : w.length ≤ B := by
    simp only [payload, List.length_append] at hP
    omega
  have hBase : Bounded base (2 * B) :=
    put_bounded s .ownerCount [] _ (fun k => (hb k).trans (by omega)) (by simp)
  have hEnd : Bounded t (2 * B) := by
    apply frame_bounded (OwnerReplay.compareSlots replaySlots) base _ _ hBase
    intro i
    cases i <;> simp only [CompareRows.frame, tally, List.length_replicate,
      List.length_reverse, List.length_nil] <;> omega
  obtain ⟨q, hq, hfinish⟩ := finishReplay_run t (2 * B) hEnd out htOut htEmit
  have hOut : true :: out = maskAnswers owners aligned values := rfl
  rw [hOut] at hfinish
  refine ⟨p + q, ?_, Code.Runs.seq hrun hfinish⟩
  simp only [replayBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, OwnerReplay.stepBound,
    OwnerReplay.compareBound] at *
  rw [show 2 * (2 * B) + 1 = 4 * B + 1 by omega] at hq
  omega

end BodyCore


namespace BodyCore

open StackProgram

/-- The header provides a reversed stream of unary prime labels and a
separately counted ambient dimension. -/
private def onBody (labels : Word) (d : Nat) (w : Word) : Word :=
  match readList readUnary d labels.reverse with
  | some (ps, []) => maskBody ps w
  | _ => []

private theorem onBody_correct (ps : List Nat) (w : Word) :
    onBody (ps.flatMap unary).reverse ps.length w = maskBody ps w := by
  have hread : readList readUnary ps.length (ps.flatMap unary) = some (ps, []) := by
    apply (readList_exact (fun {_ _ _} => readUnary_exact) ps (ps.flatMap unary) []).mpr
    simp
  simp [onBody, hread]

private def code (replay : Code Register) : Code Register :=
  .seq prepare (.test .error Option.isSome rejection (completeValues replay))

private def preparationBound (B : Nat) : Nat :=
  (29 * B + 28) * B + 45 * B + 20

private theorem preparationBound_mono {A B : Nat} (h : A ≤ B) :
    preparationBound A ≤ preparationBound B := by
  have h₁ := Nat.mul_le_mul (show 29 * A + 28 ≤ 29 * B + 28 by omega) h
  unfold preparationBound
  omega

private theorem body_run (s : PayloadStore) (B₀ : Nat) (hs : Bounded s B₀)
    (ps : List Nat) (rev : s .headerLabels = (ps.flatMap unary).reverse)
    (hd : ps.length = (s (.header .total)).length)
    (hf : HeaderFrame s) (machine : Code Register) (budget : Nat → Nat)
    (hreplay : ReplayContract machine budget) :
    let B := B₀ + 1
    ∃ steps ≤ preparationBound B + 1 + rejectBound B + validatedBound B (budget B),
      (code machine).Runs s
        (only .output (onBody (s .headerLabels) (s (.header .total)).length (s .input))) steps := by
  let w := s Register.input
  let B := B₀ + 1
  let t := prepared s ps w
  have hprof : (ps.flatMap unary).length ≤ B₀ := by
    simpa only [rev, List.length_reverse] using hs .headerLabels
  have hdim := (MaskRows.countProfile ps).trans hprof
  have ht : Bounded t B := prepared_size s ps w B₀ hs hprof hdim (hs .input)
  obtain ⟨p, hp, hpRun⟩ := prepare_run s ps w B₀ hs rev rfl (hd ▸ hf.2) hf
  have hp' : p ≤ preparationBound B :=
    hp.trans (preparationBound_mono (show B₀ ≤ B by omega))
  have ho : onBody (s .headerLabels) (s (.header .total)).length (s .input) =
      maskBody ps w := by
    rw [rev, ← hd]
    exact onBody_correct ps w
  rw [ho]
  cases hr : readOwnerSetup ps.length w with
  | none =>
    have he : (t .error).head?.isSome = true := by
      cases hh : (t .error).head?.isSome
      · have hm := (prepared_error_flag s ps w).mp hh
        simp [hr] at hm
      · rfl
    obtain ⟨q, hq, hqRun⟩ := reject_run t B ht
    have hw : maskBody ps w = [] := by simp [maskBody, hr]
    rw [hw]
    refine ⟨p + (1 + q), ?_, ?_⟩
    · change p + (1 + q) ≤ preparationBound B + 1 + rejectBound B + validatedBound B (budget B)
      omega
    · exact Code.Runs.seq hpRun (Code.Runs.yes (k := Register.error) (f := Option.isSome)
        (b := completeValues machine) he hqRun)
  | some a =>
    obtain ⟨n, owners, rest⟩ := a
    have he : (t .error).head?.isSome = false :=
      (prepared_error_flag s ps w).mpr (by simp [hr])
    have h := prepared_ready s ps w hf n owners rest hr
    have hlen := (readOwnerSetup_exact.mp hr).1
    have hw : maskBody ps w = valuesAnswer ps owners n rest := by
      unfold maskBody valuesAnswer targetAnswer
      simp only [hr, bind, Option.bind_some]
      cases hk : readMaskValues ps n rest with
      | none => simp
      | some a =>
        obtain ⟨values, tail⟩ := a
        cases ht : readMaskTail ps tail <;> simp [ht]
    obtain ⟨q, hq, hqRun⟩ := completeValues_run t B ht ps owners n rest hlen h
      machine budget hreplay
    rw [hw]
    refine ⟨p + (1 + q), ?_, ?_⟩
    · change p + (1 + q) ≤ preparationBound B + 1 + rejectBound B + validatedBound B (budget B)
      omega
    · exact Code.Runs.seq hpRun (Code.Runs.no (k := Register.error) (f := Option.isSome)
        (a := rejection) he hqRun)

private noncomputable def bodyBudget (budget : Polynomial Nat) : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  let cleanup := (2 * X + 1) * Polynomial.C rejectKeys.length + 1
  (((29 * X + 28) * X + 45 * X + 20) + 1 + cleanup +
    ((((51 * X + 20) * X + 10) * X + 1) + 64 * X + 15 + cleanup + budget)).comp
      ((X + 1) * X + 2)

private theorem bodyBudget_eval (budget : Polynomial Nat) (N : Nat) :
    let B := (N + 1) * N + 1 + 1
    (bodyBudget budget).eval N =
      preparationBound B + 1 + rejectBound B + validatedBound B (budget.eval B) := by
  simp only [bodyBudget, preparationBound, rejectBound, validatedBound, valuesBound,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.add_assoc]
  rfl

private theorem dispatch_polyTime {m : Nat} (hm : 3 ≤ m) (machine : Code Register)
    (budget : Polynomial Nat) (hr : ReplayContract machine budget.eval) :
    TimeModelSpec.polyTime id id (HeaderEntry.ownerDispatch m onBody) := by
  apply HeaderEntry.ownerRequest_polyTime headerSlots
    .input .headerCount .headerLabels .headerBuffer .output
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro i h; cases h) (by intro i h; cases h)
    (by intro i h; cases h) (by intro i h; cases h)
    hm (code machine) (bodyBudget budget) onBody
  intro s N _ _ _ htotal hother hsize hlabels
  obtain ⟨ps, hps, hdim⟩ := hlabels
  have hf : HeaderFrame s := ⟨hother, htotal⟩
  obtain ⟨t, ht, hrun⟩ := body_run s ((N + 1) * N + 1) hsize ps hps hdim hf machine
    budget.eval hr
  exact ⟨t, (bodyBudget_eval budget N).symm ▸ ht, hrun⟩

end BodyCore


/-- The finite-alphabet tag 8 routine has exact typed output and rejects every
word outside its valid codec. -/
theorem wordSubroutine : ScopedOwnerMaskWordsSpec.WordSubroutine := by
  apply wordSubroutine_of_dispatch
  intro m hm
  refine ⟨BodyCore.onBody, BodyCore.dispatch_polyTime hm BodyCore.replay
    BodyCore.replayBudget BodyCore.replay_run, ?_⟩
  intro P w _
  exact BodyCore.onBody_correct (scalarLabels P) w

end TopicsUA.CSP.Runtime.ScopedOwnerMaskWords
