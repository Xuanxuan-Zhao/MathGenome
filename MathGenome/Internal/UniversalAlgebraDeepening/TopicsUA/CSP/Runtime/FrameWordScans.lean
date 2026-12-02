import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace TopicsUA.CSP.FrameWordScansSpec

open TimeModelSpec (Word unary readUnary readList)
open Turing TM2.Stmt
open Function (update)

variable {K Label : Type} [DecidableEq K]

namespace Runs

theorem one {code : Label → Instruction K Label} {a b : Config K Label}
    (h : TM2.step (compile code) a = some b) : Runs code a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem append {code : Label → Instruction K Label} {a b c : Config K Label} {m n : ℕ}
    (h : Runs code a b m) (h' : Runs code b c n) : Runs code a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h h'⟩

end Runs

namespace ExactRuns

theorem one {code : Label → Instruction K Label} {a b : Config K Label}
    (h : TM2.step (compile code) a = some b) : ExactRuns code a b 1 := h

theorem append {code : Label → Instruction K Label} {a b c : Config K Label} {m n : ℕ}
    (h : ExactRuns code a b m) (h' : ExactRuns code b c n) : ExactRuns code a c (m + n) := by
  unfold ExactRuns at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

theorem bounded {code : Label → Instruction K Label} {a b : Config K Label} {m n : ℕ}
    (h : ExactRuns code a b m) (hmn : m ≤ n) : Runs code a b n :=
  ⟨⟨⟨m, h⟩, hmn⟩⟩

end ExactRuns

theorem discard_runs (code : Label → Instruction K Label) (here next : Label) (k : K)
    (hcode : code here = .discard k next) (stk : K → Word) (r : Option Bool) :
    ExactRuns code ⟨some here, r, stk⟩ ⟨some next, none, update stk k []⟩ ((stk k).length + 1) := by
  generalize hlen : (stk k).length = n
  induction n generalizing stk r with
  | zero =>
    have hempty : stk k = [] := List.length_eq_zero_iff.mp hlen
    apply ExactRuns.one
    simp [compile, hcode, hempty]
  | succ n ih =>
    cases hstk : stk k with
    | nil => simp [hstk] at hlen
    | cons bit tail =>
      have hstep : ExactRuns code ⟨some here, r, stk⟩ ⟨some here, some bit, update stk k tail⟩ 1 := by
        apply ExactRuns.one
        simp [compile, hcode, hstk]
      have hrest := ih (update stk k tail) (some bit) (by simpa [hstk] using hlen)
      simpa only [Function.update_idem, Nat.add_comm 1 (n+1)] using hstep.append hrest

theorem transfer_runs (code : Label → Instruction K Label) (here next : Label)
    (src dst : K) (hne : src ≠ dst) (hcode : code here = .transfer src dst hne next)
    (stk : K → Word) (r : Option Bool) :
    ExactRuns code ⟨some here, r, stk⟩
      ⟨some next, none, update (update stk src []) dst ((stk src).reverse ++ stk dst)⟩
      ((stk src).length + 1) := by
  generalize hlen : (stk src).length = n
  induction n generalizing stk r with
  | zero =>
    have hempty : stk src = [] := List.length_eq_zero_iff.mp hlen
    have heq : update (update stk src []) dst (stk dst) = update stk src [] := by
      have hd : update stk src ([] : Word) dst = stk dst := Function.update_of_ne hne.symm _ _
      rw [← hd]
      exact Function.update_eq_self _ _
    apply ExactRuns.one
    simp [compile, hcode, hempty, heq]
  | succ n ih =>
    cases hstk : stk src with
    | nil => simp [hstk] at hlen
    | cons bit tail =>
      let new := update (update stk src tail) dst (bit :: stk dst)
      have hs : new src = tail := by simp [new, Function.update_of_ne hne]
      have hd : new dst = bit :: stk dst := by simp [new]
      have hstep : ExactRuns code ⟨some here, r, stk⟩ ⟨some here, some bit, new⟩ 1 := by
        apply ExactRuns.one
        simp [compile, hcode, hstk, new, Function.update_of_ne hne.symm]
      have hrest := ih new (some bit) (by simpa [hs, hstk] using hlen)
      have heq : update (update new src []) dst ((new src).reverse ++ new dst) =
          update (update stk src []) dst ((stk src).reverse ++ stk dst) := by
        funext k
        rcases eq_or_ne k dst with rfl | hkd
        · simp [hs, hd, hstk, List.reverse_cons, List.append_assoc]
        rcases eq_or_ne k src with rfl | hks
        · simp [Function.update_of_ne hkd]
        · simp [new, Function.update_of_ne hkd, Function.update_of_ne hks]
      simpa only [heq, hstk, Nat.add_comm 1 (n+1)] using hstep.append hrest

private theorem duplicate_runs (code : Label → Instruction K Label) (here next : Label)
    (src dst buf : K) (hsd : src ≠ dst) (hsb : src ≠ buf) (hdb : dst ≠ buf)
    (hcode : code here = .duplicate src dst buf hsd hsb hdb next)
    (stk : K → Word) (r : Option Bool) :
    ExactRuns code ⟨some here, r, stk⟩
      ⟨some next, none, update (update (update stk src []) dst ((stk src).reverse ++ stk dst))
        buf ((stk src).reverse ++ stk buf)⟩ ((stk src).length + 1) := by
  generalize hlen : (stk src).length = n
  induction n generalizing stk r with
  | zero =>
    have hempty : stk src = [] := List.length_eq_zero_iff.mp hlen
    have heq : update (update (update stk src []) dst (stk dst)) buf (stk buf) =
        update stk src [] := by
      funext k
      rcases eq_or_ne k buf with rfl | hk
      · simp [Function.update_of_ne hsb.symm]
      rcases eq_or_ne k dst with rfl | hd
      · simp [Function.update_of_ne hsd.symm, Function.update_of_ne hk]
      · simp [Function.update_of_ne hk, Function.update_of_ne hd]
    apply ExactRuns.one
    simp [compile, hcode, hempty, heq]
  | succ n ih =>
    cases hstk : stk src with
    | nil => simp [hstk] at hlen
    | cons bit tail =>
      let new := update (update (update stk src tail) dst (bit :: stk dst)) buf (bit :: stk buf)
      have hs : new src = tail := by simp [new, Function.update_of_ne hsd, Function.update_of_ne hsb]
      have hd : new dst = bit :: stk dst := by simp [new, Function.update_of_ne hdb]
      have hb : new buf = bit :: stk buf := by simp [new]
      have hstep : ExactRuns code ⟨some here, r, stk⟩ ⟨some here, some bit, new⟩ 1 := by
        apply ExactRuns.one
        simp [compile, hcode, hstk, new, Function.update_of_ne hsd.symm, Function.update_of_ne hsb.symm,
          Function.update_of_ne hdb.symm]
      have hrest := ih new (some bit) (by simpa [hs, hstk] using hlen)
      have heq : update (update (update new src []) dst ((new src).reverse ++ new dst))
            buf ((new src).reverse ++ new buf) =
          update (update (update stk src []) dst ((stk src).reverse ++ stk dst))
            buf ((stk src).reverse ++ stk buf) := by
        funext k
        rcases eq_or_ne k buf with rfl | hkb
        · simp [hs, hb, hstk, List.reverse_cons, List.append_assoc]
        rcases eq_or_ne k dst with rfl | hkd
        · simp [hs, hd, hstk, List.reverse_cons, List.append_assoc, Function.update_of_ne hkb]
        rcases eq_or_ne k src with rfl | hks
        · simp [Function.update_of_ne hkb, Function.update_of_ne hkd]
        · simp [new, Function.update_of_ne hkb, Function.update_of_ne hkd, Function.update_of_ne hks]
      simpa only [heq, hstk, Nat.add_comm 1 (n + 1)] using hstep.append hrest

/-- Copy an encoded record to an observation or argument stack, keeping
the caller's original record. Only two empty scratch stock are used. -/
theorem copy_runs (code : Label → Instruction K Label)
    (src dst a b : K)
    (hsd : src ≠ dst) (hsa : src ≠ a) (hsb : src ≠ b)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hab : a ≠ b)
    (start restore emit next : Label)
    (hstart : code start = .duplicate src a b hsa hsb hab restore)
    (hrestore : code restore = .transfer a src hsa.symm emit)
    (hemit : code emit = .transfer b dst hdb.symm next)
    (stk : K → Word) (ha : stk a = []) (hb : stk b = []) (r : Option Bool) :
    ExactRuns code ⟨some start, r, stk⟩
      ⟨some next, none, update stk dst ((stk src) ++ stk dst)⟩ (3 * ((stk src).length + 1)) := by
  let afterRead := update (update (update stk src []) a ((stk src).reverse ++ stk a))
    b ((stk src).reverse ++ stk b)
  let afterRestore := update (update afterRead a []) src ((afterRead a).reverse ++ afterRead src)
  have first := duplicate_runs code start restore src a b hsa hsb hab hstart stk r
  have second := transfer_runs code restore emit a src hsa.symm hrestore afterRead none
  have third := transfer_runs code emit next b dst hdb.symm hemit afterRestore none
  have hread (v : K) (hv : v ≠ b) (hs : v ≠ a) (ht : v ≠ src) :
      afterRead v = stk v := by
    simp [afterRead, Function.update_of_ne hv, Function.update_of_ne hs, Function.update_of_ne ht]
  have hafterA : afterRead a = (stk src).reverse := by
    simp [afterRead, ha, Function.update_of_ne hab]
  have hafterB : afterRestore b = (stk src).reverse := by
    simp [afterRestore, afterRead, hb, Function.update_of_ne hsb.symm, Function.update_of_ne hab.symm]
  have hd : afterRestore dst = stk dst := by
    simpa [afterRestore, Function.update_of_ne hsd.symm, Function.update_of_ne hda] using
      hread dst hdb hda hsd.symm
  have hstk : update (update afterRestore b []) dst ((afterRestore b).reverse ++ afterRestore dst) =
      update stk dst ((stk src) ++ stk dst) := by
    funext k
    rcases eq_or_ne k dst with rfl | hkd
    · simp [hafterB, hd]
    rcases eq_or_ne k b with rfl | hkb
    · simp [hb, Function.update_of_ne hkd]
    rcases eq_or_ne k src with rfl | hks
    · simp [afterRestore, afterRead, hafterA, Function.update_of_ne hkd, Function.update_of_ne hkb,
        Function.update_of_ne hsa]
    rcases eq_or_ne k a with rfl | hka
    · simp [afterRestore, ha, Function.update_of_ne hkd, Function.update_of_ne hkb,
        Function.update_of_ne hks]
    · simp [afterRestore, Function.update_of_ne hkd, Function.update_of_ne hkb,
        Function.update_of_ne hks, Function.update_of_ne hka, hread k hkb hka hks]
  have second' : ExactRuns code ⟨some restore, none, afterRead⟩
      ⟨some emit, none, afterRestore⟩ ((stk src).length + 1) := by
    have hlen : (afterRead a).length = (stk src).length := by rw [hafterA, List.length_reverse]
    rwa [hlen] at second
  have third' : ExactRuns code ⟨some emit, none, afterRestore⟩
      ⟨some next, none, update stk dst ((stk src) ++ stk dst)⟩ ((stk src).length + 1) := by
    rw [hstk] at third
    simpa only [hafterB, List.length_reverse] using third
  have elapsed : ((stk src).length + 1) + ((stk src).length + 1) + ((stk src).length + 1) =
      3 * ((stk src).length + 1) := by omega
  rw [← elapsed]
  exact (first.append second').append third'

private theorem unary_prefix_runs (code : Label → Instruction K Label)
    (src ctr : K) (hne : src ≠ ctr) (read increment done malformed : Label)
    (hread : code read = .pop src (unaryNext increment done malformed))
    (hinc : code increment = .push ctr true read)
    (stk : K → Word) (r : Option Bool) (n : ℕ) (rest : Word) :
    Runs code ⟨some read, r, update stk src (List.replicate n true ++ rest)⟩
      ⟨some read, if n = 0 then r else some true,
        update (update stk ctr (List.replicate n true ++ stk ctr)) src rest⟩ (2 * n) := by
  induction n generalizing stk r with
  | zero =>
    have hctr : update stk ctr (stk ctr) = stk := Function.update_eq_self _ _
    simpa [hctr, Runs] using
      (show Nonempty (StateTransition.EvalsToInTime (TM2.step (compile code))
        (⟨some read, r, update stk src rest⟩ : Config K Label) (some ⟨some read, r, update stk src rest⟩)
        0) from ⟨StateTransition.EvalsToInTime.refl _ _⟩)
  | succ n ih =>
    let next := update stk ctr (true :: stk ctr)
    let tail := List.replicate n true ++ rest
    have hstep : Runs code ⟨some read, r, update stk src (true :: tail)⟩
        ⟨some increment, some true, update stk src tail⟩ 1 := by
      apply Runs.one
      simp [compile, hread, unaryNext, Function.update_idem]
    have hpush : Runs code ⟨some increment, some true, update stk src tail⟩
        ⟨some read, some true, update next src tail⟩ 1 := by
      apply Runs.one
      simp [compile, hinc, next, Function.update_of_ne hne.symm, Function.update_comm hne]
    have he :
        update (update next ctr (List.replicate n true ++ next ctr)) src rest =
          update (update stk ctr (List.replicate (n + 1) true ++ stk ctr)) src rest := by
      simp [next, List.replicate_succ', List.append_assoc]
    have hh := (hstep.append hpush).append (ih next (some true))
    simp only [ite_self, he] at hh
    simpa only [List.replicate_succ, List.cons_append, Nat.succ_ne_zero, ite_false, tail,
      Nat.mul_succ, Nat.add_comm (1+1), show 1+1 = 2 from rfl] using hh

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readUnary_none_word (bits : Word) (h : TimeModelSpec.readUnary bits = none) :
    bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [TimeModelSpec.readUnary] at h
    · simp only [TimeModelSpec.readUnary, Option.map_eq_none_iff] at h
      change true :: bs = true :: List.replicate bs.length true
      rw [List.cons.injEq]
      exact ⟨rfl, ih h⟩

/-- A correct unary-read subroutine. It consumes a prefix and its delimiter
and increments the unary counter once per true bit. A missing delimiter
runs the malformed-input continuation after the full scan. -/
theorem readUnary_runs (code : Label → Instruction K Label)
    (src ctr : K) (hne : src ≠ ctr) (read increment done malformed : Label)
    (hread : code read = .pop src (unaryNext increment done malformed))
    (hinc : code increment = .push ctr true read)
    (stk : K → Word) (r : Option Bool) (input : Word) :
    let finish : Config K Label :=
      match TimeModelSpec.readUnary input with
      | none =>
        ⟨some malformed, none, update (update stk ctr (List.replicate input.length true ++ stk ctr)) src []⟩
      | some (n, rest) =>
        ⟨some done, some false, update (update stk ctr (List.replicate n true ++ stk ctr)) src rest⟩
    Runs code ⟨some read, r, update stk src input⟩ finish (2 * input.length + 1) := by
  dsimp only
  cases h : TimeModelSpec.readUnary input with
  | none =>
    have he := readUnary_none_word input h
    let stored := update stk ctr (List.replicate input.length true ++ stk ctr)
    have pre := unary_prefix_runs code src ctr hne read increment done malformed hread hinc
      stk r input.length []
    have tail : Runs code ⟨some read, if input.length = 0 then r else some true, update stored src []⟩
        ⟨some malformed, none, update stored src []⟩ 1 := by
      apply Runs.one
      simp [compile, hread, unaryNext, Function.update_idem]
    have combined := pre.append tail
    rw [List.append_nil, ← he] at combined
    exact combined
  | some output =>
    obtain ⟨n, rest⟩ := output
    have he := readUnary_exact.mp h
    let stored := update stk ctr (List.replicate n true ++ stk ctr)
    have pre := unary_prefix_runs code src ctr hne read increment done malformed hread hinc
      stk r n (false :: rest)
    have tail : Runs code ⟨some read, if n = 0 then r else some true, update stored src (false :: rest)⟩
        ⟨some done, some false, update stored src rest⟩ 1 := by
      apply Runs.one
      simp [compile, hread, unaryNext, Function.update_idem]
    have combined := pre.append tail
    have hsuf : List.replicate n true ++ false :: rest = input := by
      simp [he, TimeModelSpec.unary]
    rw [hsuf] at combined
    have hn : n ≤ input.length := by simp [he, TimeModelSpec.unary]
    obtain ⟨hr⟩ := combined
    exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1)⟩⟩

/-- Scan a unary token when its value is unnecessary. The continuation sees
the suffix on success and the empty stack if the delimiter is missing. -/
theorem skipUnary_runs (code : Label → Instruction K Label) (source : K)
    (read done malformed : Label)
    (hread : code read = .pop source (unaryNext read done malformed))
    (stk : K → Word) (r : Option Bool) (input : Word) :
    match TimeModelSpec.readUnary input with
    | none => ExactRuns code ⟨some read, r, update stk source input⟩
        ⟨some malformed, none, update stk source []⟩ (input.length + 1)
    | some (n, rest) => ExactRuns code ⟨some read, r, update stk source input⟩
        ⟨some done, some false, update stk source rest⟩ (n + 1) := by
  induction input generalizing r with
  | nil =>
    apply ExactRuns.one
    simp [compile, hread, unaryNext]
  | cons b tail ih =>
    cases b
    · apply ExactRuns.one
      simp [compile, hread, unaryNext, Function.update_idem]
    · have h := ih (some true)
      have hp : ExactRuns code
          ⟨some read, r, update stk source (true :: tail)⟩
          ⟨some read, some true, update stk source tail⟩ 1 := by
        apply ExactRuns.one
        simp [compile, hread, unaryNext, Function.update_idem]
      cases hparse : TimeModelSpec.readUnary tail with
      | none =>
        rw [hparse] at h
        simpa [TimeModelSpec.readUnary, hparse, Nat.add_comm, Nat.add_left_comm] using hp.append h
      | some result =>
        obtain ⟨n, rest⟩ := result
        rw [hparse] at h
        simpa [TimeModelSpec.readUnary, hparse, Nat.add_comm, Nat.add_left_comm] using hp.append h


namespace Runs

theorem mono {code : Label → Instruction K Label} {s t : Config K Label} {n m : Nat}
    (h : Runs code s t n) (hm : n ≤ m) : Runs code s t m := by
  obtain ⟨hr⟩ := h
  exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans hm⟩⟩

end Runs

private theorem unary_token_length {input : Word} {n : Nat} {rest : Word}
    (h : TimeModelSpec.readUnary input = some (n, rest)) :
    input.length = (n + 1) + rest.length := by
  rw [readUnary_exact.mp h]
  simp [TimeModelSpec.unary, Nat.add_comm, Nat.add_left_comm]

private theorem readUnary_token_runs (code : Label → Instruction K Label)
    (source counter : K) (hne : source ≠ counter) (read inc done malformed : Label)
    (hread : code read = .pop source (unaryNext inc done malformed))
    (hinc : code inc = .push counter true read)
    (stk : K → Word) (r : Option Bool) {input rest : Word} {n : Nat}
    (h : TimeModelSpec.readUnary input = some (n, rest)) :
    Runs code ⟨some read, r, update stk source input⟩
      ⟨some done, some false, update (update stk counter (List.replicate n true ++ stk counter))
        source rest⟩ (2 * n + 1) := by
  let saved := update stk counter (List.replicate n true ++ stk counter)
  have hprefix := unary_prefix_runs code source counter hne read inc done malformed hread hinc
    stk r n (false :: rest)
  have hlast : Runs code
      ⟨some read, if n = 0 then r else some true, update saved source (false :: rest)⟩
      ⟨some done, some false, update saved source rest⟩ 1 := by
    apply Runs.one
    simp [compile, hread, unaryNext, Function.update_idem]
  rw [readUnary_exact.mp h]
  have he : unary n ++ rest = List.replicate n true ++ false :: rest := by
    simp [TimeModelSpec.unary, List.append_assoc]
  rw [he]
  exact hprefix.append hlast


theorem scans_unary (code : Label → Instruction K Label) (source : K)
    (entry done malformed : Label)
    (hcode : code entry = .pop source (unaryNext entry done malformed)) :
    Scans code source ∅ entry done malformed TimeModelSpec.readUnary 1 := by
  intro stk reg input _
  have hr := skipUnary_runs code source entry done malformed hcode stk reg input
  cases he : TimeModelSpec.readUnary input with
  | none =>
    rw [he] at hr
    refine ⟨_, rfl, ?_, hr.bounded (by simp)⟩
    intro k hk _
    exact Function.update_of_ne hk _ _
  | some a =>
    obtain ⟨n, rest⟩ := a
    rw [he] at hr
    have hl := unary_token_length he
    exact ⟨by omega, some false, hr.bounded (by omega)⟩

private theorem readList_succ_of_some {X : Type} (read : Word → Option (X × Word))
    (n : Nat) {input tail : Word} {x : X} (hu : read input = some (x, tail)) :
    TimeModelSpec.readList read (n + 1) input =
      (TimeModelSpec.readList read n tail).map (fun (xs, rest) => (x :: xs, rest)) := by
  rw [TimeModelSpec.readList, hu]
  change (TimeModelSpec.readList read n tail).bind _ = _
  cases TimeModelSpec.readList read n tail <;> rfl

private theorem scan_loop_runs (code : Label → Instruction K Label) (source counter : K)
    (hsc : source ≠ counter) (scratch : Finset K) (hc : counter ∉ scratch)
    (loop read done malformed : Label) {X : Type}
    (reader : Word → Option (X × Word)) (rate : Nat)
    (hcode : code loop = .pop counter (fun b => if b.isSome then read else done))
    (hscan : Scans code source scratch read loop malformed reader rate)
    (stk : K → Word) (hstk : ∀ k ∈ scratch, stk k = [])
    (reg : Option Bool) (n : Nat) (input : Word) :
    let mem (i : Nat) (bits : Word) := update (update stk counter (List.replicate i true)) source bits
    match TimeModelSpec.readList reader n input with
    | some (_, rest) => rest.length ≤ input.length ∧
        Runs code ⟨some loop, reg, mem n input⟩ ⟨some done, none, mem 0 rest⟩
          (rate * (input.length - rest.length) + n + 1)
    | none => ∃ result : Config K Label, result.l = some malformed ∧
        (∀ k, k ≠ source → k ≠ counter → k ∉ scratch → result.stk k = stk k) ∧
        Runs code ⟨some loop, reg, mem n input⟩ result (rate * (input.length + 1) + n + 1) := by
  let mem (i : Nat) (bits : Word) := update (update stk counter (List.replicate i true)) source bits
  have hctr (i : Nat) (bits : Word) : mem i bits counter = List.replicate i true := by
    simp [mem, Function.update_of_ne hsc.symm]
  have hpop (i j : Nat) (bits : Word) :
      update (mem i bits) counter (List.replicate j true) = mem j bits := by
    dsimp only [mem]
    rw [Function.update_comm hsc, Function.update_idem]
  change match TimeModelSpec.readList reader n input with
  | some (_, rest) => rest.length ≤ input.length ∧
      Runs code ⟨some loop, reg, mem n input⟩ ⟨some done, none, mem 0 rest⟩
        (rate * (input.length - rest.length) + n + 1)
  | none => ∃ result : Config K Label, result.l = some malformed ∧
      (∀ k, k ≠ source → k ≠ counter → k ∉ scratch → result.stk k = stk k) ∧
      Runs code ⟨some loop, reg, mem n input⟩ result (rate * (input.length + 1) + n + 1)
  induction n generalizing reg input with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    apply Runs.one
    simp [compile, hcode, hctr]
  | succ n ih =>
    have hp : Runs code ⟨some loop, reg, mem (n + 1) input⟩
        ⟨some read, some true, mem n input⟩ 1 := by
      apply Runs.one
      simp [compile, hcode, hctr, List.replicate_succ, hpop]
    have hw : ∀ k ∈ scratch, update stk counter (List.replicate n true) k = [] := by
      intro k hk
      have hkc : k ≠ counter := fun he => hc (he ▸ hk)
      simpa [Function.update_of_ne hkc] using hstk k hk
    have hbody := hscan (update stk counter (List.replicate n true)) (some true) input hw
    cases he : reader input with
    | none =>
      rw [he] at hbody
      obtain ⟨result, hr, hpast, h⟩ := hbody
      rw [TimeModelSpec.readList, he]
      refine ⟨result, hr, ?_, (hp.append h).mono (by omega)⟩
      intro k hk hkc hnot
      exact (hpast k hk hnot).trans (Function.update_of_ne hkc _ _)
    | some value =>
      obtain ⟨x, tail⟩ := value
      rw [he] at hbody
      obtain ⟨htail, reg', h⟩ := hbody
      rw [readList_succ_of_some reader n he]
      have hs := ih reg' tail
      cases hlist : TimeModelSpec.readList reader n tail with
      | none =>
        rw [hlist] at hs
        obtain ⟨result, hr, hkeep, hs⟩ := hs
        refine ⟨result, hr, hkeep, ((hp.append h).append hs).mono ?_⟩
        have heq : input.length - tail.length + (tail.length + 1) = input.length + 1 := by omega
        rw [← heq]
        simp only [Nat.mul_add]
        omega
      | some out =>
        obtain ⟨xs, rest⟩ := out
        rw [hlist] at hs
        obtain ⟨hrest, hs⟩ := hs
        refine ⟨hrest.trans htail.le, ((hp.append h).append hs).mono ?_⟩
        have heq : input.length - tail.length + (tail.length - rest.length) =
            input.length - rest.length := by omega
        rw [← heq]
        simp only [Nat.mul_add]
        omega

/-- Compile the fixed count loop around a scanner using a separate counter.
The displayed bound holds even if a missing delimiter occurs inside a list. -/
theorem scans_counted (code : Label → Instruction K Label) (source counter : K)
    (hsc : source ≠ counter) (scratch : Finset K) (hc : counter ∉ scratch)
    (entry inc loop read done malformed : Label) {X : Type}
    (reader : Word → Option (X × Word)) (rate : Nat)
    (hentry : code entry = .pop source (unaryNext inc loop malformed))
    (hinc : code inc = .push counter true entry)
    (hloop : code loop = .pop counter (fun b => if b.isSome then read else done))
    (hscan : Scans code source scratch read loop malformed reader rate) :
    Scans code source (insert counter scratch) entry done malformed (readCountedWith reader) (rate + 3) := by
  intro stk reg input hstk
  have hzero := hstk counter (Finset.mem_insert_self _ _)
  have hclear (k : K) (hk : k ∈ scratch) : stk k = [] :=
    hstk k (Finset.mem_insert_of_mem hk)
  cases he : TimeModelSpec.readUnary input with
  | none =>
    have hp := readUnary_runs code source counter hsc entry inc loop malformed hentry hinc stk reg input
    rw [he] at hp
    have hcount : readCountedWith reader input = none := by
      unfold readCountedWith
      rw [he]
      rfl
    rw [hcount]
    refine ⟨_, rfl, ?_, hp.mono ?_⟩
    · intro k hs hc'
      have hkc : k ≠ counter := fun he => hc' (he ▸ Finset.mem_insert_self _ _)
      simp [Function.update_of_ne hs, Function.update_of_ne hkc]
    · rw [Nat.add_mul]
      omega
  | some value =>
    obtain ⟨n, tail⟩ := value
    have hlen := unary_token_length he
    have hp := readUnary_token_runs code source counter hsc entry inc loop malformed hentry hinc stk reg he
    rw [hzero, List.append_nil] at hp
    have hs := scan_loop_runs code source counter hsc scratch hc loop read done malformed
      reader rate hloop hscan stk hclear (some false) n tail
    have hcount : readCountedWith reader input = TimeModelSpec.readList reader n tail := by
      unfold readCountedWith
      rw [he]
      rfl
    rw [hcount]
    cases hlist : TimeModelSpec.readList reader n tail with
    | none =>
      rw [hlist] at hs
      obtain ⟨out, he, hkeep, hs⟩ := hs
      refine ⟨out, he, ?_, (hp.append hs).mono ?_⟩
      · intro k hk hn
        exact hkeep k hk (fun eq => hn (eq ▸ Finset.mem_insert_self _ _))
          (fun hm => hn (Finset.mem_insert_of_mem hm))
      · rw [Nat.add_mul]
        have hr := Nat.mul_le_mul_left rate (show tail.length + 1 ≤ input.length + 1 by omega)
        omega
    | some out =>
      obtain ⟨xs, rest⟩ := out
      rw [hlist] at hs
      obtain ⟨hr, hs⟩ := hs
      have hbase : update stk counter ([] : Word) = stk := by
        rw [← hzero, Function.update_eq_self]
      simp only [List.replicate_zero, hbase] at hs
      refine ⟨by omega, none, (hp.append hs).mono ?_⟩
      rw [Nat.add_mul]
      have hh := Nat.mul_le_mul_left rate
        (show tail.length - rest.length ≤ input.length - rest.length by omega)
      omega


theorem scans_then (code : Label → Instruction K Label) (source : K)
    (leftScratch rightScratch : Finset K) (entry between done malformed : Label)
    {X Y Z : Type} (combine : X → Y → Z)
    (left : Word → Option (X × Word)) (right : Word → Option (Y × Word))
    (leftRate rightRate : Nat)
    (hleft : Scans code source leftScratch entry between malformed left leftRate)
    (hright : Scans code source rightScratch between done malformed right rightRate) :
    Scans code source (leftScratch ∪ rightScratch) entry done malformed
      (readThen combine left right) (leftRate + rightRate) := by
  intro stk reg input hstk
  have hl := hleft stk reg input (fun k hk => hstk k (Finset.mem_union_left _ hk))
  cases h : left input with
  | none =>
    rw [h] at hl
    obtain ⟨out, hlabel, hkeep, hr⟩ := hl
    unfold readThen
    rw [h]
    refine ⟨out, hlabel, ?_, hr.mono ?_⟩
    · intro k hk hu
      exact hkeep k hk (fun hm => hu (Finset.mem_union_left _ hm))
    · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  | some result =>
    obtain ⟨x, tail⟩ := result
    rw [h] at hl
    obtain ⟨hlen, reg', hl⟩ := hl
    have hr := hright stk reg' tail (fun k hk => hstk k (Finset.mem_union_right _ hk))
    have he : readThen combine left right input =
        (right tail).map (fun (y, rest) => (combine x y, rest)) := by
      unfold readThen
      rw [h]
      change (right tail).bind _ = _
      cases right tail <;> rfl
    rw [he]
    cases h' : right tail with
    | none =>
      rw [h'] at hr
      obtain ⟨out, hlabel, hkeep, hr⟩ := hr
      refine ⟨out, hlabel, ?_, (hl.append hr).mono ?_⟩
      · intro k hk hu
        exact hkeep k hk (fun hm => hu (Finset.mem_union_right _ hm))
      · rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    | some result =>
      obtain ⟨y, rest⟩ := result
      rw [h'] at hr
      obtain ⟨hlen', reg'', hr⟩ := hr
      refine ⟨hlen'.trans hlen, reg'', (hl.append hr).mono ?_⟩
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

private def writes : TM2.Stmt (fun _ : K => Bool) Label (Option Bool) → Nat
  | .push _ _ tail => writes tail + 1
  | .pop _ _ tail | .peek _ _ tail | .load _ tail => writes tail
  | .branch _ l r => max (writes l) (writes r)
  | .goto _ | .halt => 0

private theorem stepAux_stackLength_le (st : TM2.Stmt (fun _ : K => Bool) Label (Option Bool))
    (reg : Option Bool) (mem : K → Word) (k : K) :
    ((TM2.stepAux st reg mem).stk k).length ≤ (mem k).length + writes st := by
  induction st generalizing reg mem with
  | halt | goto => simp [writes]
  | load a st ih => exact ih _ _
  | peek p f st ih => exact ih _ _
  | pop p f st ih =>
    refine (ih _ _).trans (Nat.add_le_add_right ?_ _)
    by_cases h : k = p
    · subst k
      simp [List.length_tail]
    · simp [Function.update_of_ne h]
  | push p f st ih =>
    refine (ih _ _).trans ?_
    by_cases h : k = p
    · subst k
      simp only [writes, Function.update_self, List.length_cons]
      omega
    · simp [writes, Function.update_of_ne h]
  | branch f left right hil hir =>
    cases he : f reg
    · simpa [he, writes] using (hir reg mem).trans
        (Nat.add_le_add_left (le_max_right (writes left) (writes right)) _)
    · simpa [he, writes] using (hil reg mem).trans
        (Nat.add_le_add_left (le_max_left (writes left) (writes right)) _)

omit [DecidableEq K] in
private theorem compile_writes_le (code : Label → Instruction K Label) (label : Label) :
    writes (compile code label) ≤ 2 := by
  unfold compile
  cases code label <;> simp [writes]

private theorem step_stackLength_le (code : Label → Instruction K Label) {s t : Config K Label}
    (h : TM2.step (compile code) s = some t) (k : K) :
    (t.stk k).length ≤ (s.stk k).length + 2 := by
  obtain ⟨l, reg, stk⟩ := s
  cases l with
  | none => simp at h
  | some label =>
    obtain rfl : TM2.stepAux (compile code label) reg stk = t := Option.some.inj h
    exact (stepAux_stackLength_le _ _ _ _).trans (Nat.add_le_add_left (compile_writes_le _ _) _)

theorem ExactRuns.stackLength_le (code : Label → Instruction K Label) {s t : Config K Label}
    {n : Nat} (h : ExactRuns code s t n) (k : K) :
    (t.stk k).length ≤ (s.stk k).length + 2 * n := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = t := Option.some.inj h
    simp
  | succ n ih =>
    unfold ExactRuns at h
    rw [Function.iterate_succ_apply] at h
    cases he : TM2.step (compile code) s with
    | none =>
      have hn : ∀ m, (flip Option.bind (TM2.step (compile code)))^[m] none = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih]
          rfl
      change (flip Option.bind (TM2.step (compile code)))^[n] (TM2.step (compile code) s) = some t at h
      simp [he, hn] at h
    | some z =>
      change (flip Option.bind (TM2.step (compile code)))^[n] (TM2.step (compile code) s) = some t at h
      rw [he] at h
      have ht := ih h
      have hz := step_stackLength_le code he k
      omega

theorem Runs.stackLength_le {code : Label → Instruction K Label} {s t : Config K Label}
    {n : Nat} (h : Runs code s t n) (k : K) :
    (t.stk k).length ≤ (s.stk k).length + 2 * n := by
  obtain ⟨hr⟩ := h
  have he : ExactRuns code s t hr.steps := hr.evals_in_steps
  exact (he.stackLength_le code k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hr.steps_le_m) _)

theorem tagTransfer_runs (code : Label → Instruction K Label) (here done : Label)
    (source dest : K) (hne : source ≠ dest)
    (hcode : code here = .tagTransfer source dest hne done)
    (stk : K → Word) (reg : Option Bool) :
    ExactRuns code ⟨some here, reg, stk⟩
      ⟨some done, none, update (update stk source []) dest
        ((stk source).reverse.flatMap (fun b => [true, b]) ++ stk dest)⟩
      ((stk source).length + 1) := by
  generalize hlen : (stk source).length = n
  induction n generalizing stk reg with
  | zero =>
    have hs := List.length_eq_zero_iff.mp hlen
    have he : update (update stk source []) dest (stk dest) = update stk source [] := by
      rw [← Function.update_of_ne hne.symm (f := stk) (v := ([] : Word)), Function.update_eq_self]
    apply ExactRuns.one
    simp [compile, hcode, hs, he]
  | succ n ih =>
    cases hs : stk source with
    | nil => simp [hs] at hlen
    | cons bit tail =>
      let next := update (update stk source tail) dest (true :: bit :: stk dest)
      have ht : next source = tail := by simp [next, Function.update_of_ne hne]
      have hd : next dest = true :: bit :: stk dest := by simp [next]
      have hfirst : ExactRuns code ⟨some here, reg, stk⟩ ⟨some here, some bit, next⟩ 1 := by
        apply ExactRuns.one
        simp [compile, hcode, hs, next, Function.update_of_ne hne.symm]
      have hrest := ih next (some bit) (by simpa [hs, ht] using hlen)
      have he : update (update next source ([] : Word)) dest
            ((next source).reverse.flatMap (fun b => [true, b]) ++ next dest) =
          update (update stk source ([] : Word)) dest
            ((stk source).reverse.flatMap (fun b => [true, b]) ++ stk dest) := by
        rw [ht, hd, hs]
        simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
        rw [Function.update_comm hne.symm, Function.update_idem]
        simp [Function.update_idem]
      simpa only [he, hs, Nat.add_comm 1 (n + 1)] using hfirst.append hrest

theorem words_polyTime_of_runs [Fintype K] [Fintype Label] (code : Label → Instruction K Label) (input output : K)
    (entry : Label) (p : Polynomial Nat) (f : Word → Word)
    (h : ∀ w : Word, Runs code (initList (machine code input output entry) w)
        (haltList (machine code input output entry) (f w)) (p.eval w.length)) :
    TimeModelSpec.polyTime id id f := by
  let tm := machine code input output entry
  let M : Turing.TM2ComputableInPolyTime id id f :=
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := p
      outputsFun := fun w => by
        change TM2OutputsInTime tm (w.map id) (some ((f w).map id)) (p.eval w.length)
        simp only [List.map_id_fun]
        exact Classical.choice (h w) }
  refine ⟨M, ⟨fun _ => ?_⟩⟩
  change Fintype Bool
  exact Bool.fintype


theorem clear_runs (code : Label → Instruction K Label) (done : Label)
    (path : List (Label × K)) (hcode : clears code done path)
    (stk : K → Word) (reg : Option Bool) (bound : Nat)
    (hsize : ∀ p, (stk p).length ≤ bound) :
    ∃ r : Option Bool, Runs code ⟨some (clearEntry done path), reg, stk⟩
      ⟨some done, r, fun p => if p ∈ path.map Prod.snd then [] else stk p⟩
      (path.length * (bound + 1)) := by
  induction path generalizing stk reg with
  | nil =>
    refine ⟨reg, ?_⟩
    simpa [clearEntry, Runs] using
      (show Nonempty (StateTransition.EvalsToInTime (TM2.step (compile code))
        (⟨some done, reg, stk⟩ : Config K Label) (some ⟨some done, reg, stk⟩) 0) from
          ⟨StateTransition.EvalsToInTime.refl _ _⟩)
  | cons instruction rest ih =>
    obtain ⟨here, p⟩ := instruction
    have hsize' (k : K) : ((update stk p []) k).length ≤ bound := by
      by_cases hk : k = p
      · simp [hk]
      · simpa [Function.update_of_ne hk] using hsize k
    obtain ⟨r, h⟩ := ih hcode.2 (update stk p []) none hsize'
    have hdrop := discard_runs code here (clearEntry done rest) p hcode.1 stk reg
    have hout : (fun k => if k ∈ rest.map Prod.snd then [] else update stk p [] k) =
        (fun k => if k ∈ ((here, p) :: rest).map Prod.snd then [] else stk k) := by
      funext k
      by_cases hk : k = p
      · simp [hk]
      · by_cases hr : k ∈ rest.map Prod.snd
        · simp [hr]
        · simp [hk, hr]
    have hr := (hdrop.bounded le_rfl).append h
    rw [hout] at hr
    refine ⟨r, hr.mono ?_⟩
    simp only [List.length_cons, Nat.succ_mul]
    have hh := hsize p
    omega


end TopicsUA.CSP.FrameWordScansSpec

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word unary readUnary readList unpairWords pairWords separatePair)
open Function (update)
open Turing

open private readUnary_exact readUnary_encode readList_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem unpairWords_append_exact {w x tail : Word} :
    unpairWords w = some (x, tail) ↔ w = pairWords x [] ++ tail := by
  rw [unpairWords_exact, eq_comm]
  simp [TimeModelSpec.pairWords, List.append_assoc]

theorem codec : Codec := by
  constructor
  · intro records rest
    have hlist : readList unpairWords records.length
        ((records.flatMap fun w => pairWords w []) ++ rest) = some (records, rest) :=
      (readList_exact (@unpairWords_append_exact) records _ _).2 rfl
    simp [readCounted, readCountedWith, writeCounted, List.append_assoc, readUnary_encode, hlist]
  · constructor
    · intro w records rest h
      unfold readCounted readCountedWith at h
      cases hu : readUnary w with
      | none => simp [hu] at h
      | some p =>
        obtain ⟨n, tail⟩ := p
        have hlist : readList unpairWords n tail = some (records, rest) := by simpa [hu] using h
        have hn := readList_length _ hlist
        subst n
        have ht := (readList_exact (@unpairWords_append_exact) records tail rest).1 hlist
        rw [readUnary_exact.mp hu, ht, writeCounted, List.append_assoc]
    · intro w x y
      exact (unpairWords_exact w x y).trans eq_comm

theorem separatePairCodec : SeparatePairCodec := by
  intro w x y
  constructor
  · intro h
    induction w using readSeparatePair.induct generalizing x y with
    | case1 tail =>
      obtain ⟨rfl, rfl⟩ : x = [] ∧ y = tail := by
        simpa [readSeparatePair, eq_comm] using h
      rfl
    | case2 b rest ih =>
      cases hrest : readSeparatePair rest with
      | none => simp [readSeparatePair, hrest] at h
      | some result =>
        obtain ⟨xs, ys⟩ := result
        obtain ⟨rfl, rfl⟩ : b :: xs = x ∧ ys = y := by
          simpa [readSeparatePair, hrest] using h
        simp [ih xs ys hrest, TimeModelSpec.separatePair]
    | case3 b hnil hcons =>
      rw [readSeparatePair.eq_def] at h
      split at h <;> simp_all
  · rintro rfl
    induction x with
    | nil => rfl
    | cons b x ih =>
      change readSeparatePair (true :: b :: separatePair (x, y)) = _
      simp [readSeparatePair, ih]

theorem unaryScan : UnaryScan := by
  intro K Label eqK
  exact scans_unary

theorem countedScan : CountedScan := by
  intro K Label eqK
  exact scans_counted

theorem consecutiveScan : ConsecutiveScan := by
  intro K Label eqK code source leftScratch rightScratch entry middle done malformed X Y Z
    left right combine leftRate rightRate
  exact scans_then code source leftScratch rightScratch entry middle done malformed
    combine left right leftRate rightRate

theorem copyTime : CopyTime := by
  intro K Label eqK
  exact copy_runs

theorem stackSizeBound : StackSizeBoundStatement := by
  intro K Label eqK code start finish t h
  exact h.stackLength_le

theorem clearTime : ClearTimeStatement := by
  intro K Label eqK code
  exact clear_runs code

theorem machineTime : MachineTimeStatement := by
  intro K Label eqK finK finLabel code
  exact words_polyTime_of_runs code

private theorem polynomial_eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

theorem sequenceTime : SequenceTimeStatement := by
  intro K Label eqK code X start middle finish inputSize middleSize first second size
    hfirst hsize hsecond x
  have hbound := polynomial_eval_mono second (hsize x)
  simpa only [Polynomial.eval_add, Polynomial.eval_comp] using
    (hfirst x).append ((hsecond x).mono hbound)

theorem countedLoop : CountedLoopStatement := by
  intro K Label eqK code counter entry bodyEntry done reject hentry X body memory rejected
    invariant initialSize size bodyTime _hsize hinv _hreject hbody x hx n hn r
  let limit := size.eval initialSize
  let time := bodyTime.eval limit
  change n ≤ limit at hn
  induction n generalizing x r with
  | zero =>
    refine ⟨.inl x, rfl, ?_⟩
    simp only [Nat.zero_mul, Nat.zero_add]
    apply Runs.one
    simp [compile, hentry, unaryNext, Function.update_idem]
  | succ n ih =>
    have hend : n ≤ limit := by omega
    have hp : Runs code
        ⟨some entry, r, update (memory x) counter (List.replicate (n + 1) true)⟩
        ⟨some bodyEntry, some true, update (memory x) counter (List.replicate n true)⟩ 1 := by
      apply Runs.one
      simp [compile, hentry, unaryNext, List.replicate_succ, Function.update_idem]
    obtain ⟨r', hb⟩ := hbody x hx n hend
    cases h : body x with
    | none =>
      rw [h] at hb
      refine ⟨.inr x, by simp [repeatUntil, h], (hp.append hb).mono ?_⟩
      change 1 + time ≤ (n + 1) * (time + 1) + 1
      rw [Nat.succ_mul]
      omega
    | some y =>
      rw [h] at hb
      obtain ⟨result, hresult, hrun⟩ := ih y (hinv x y hx h) r' hend
      refine ⟨result, ?_, ((hp.append hb).append hrun).mono ?_⟩
      · cases result <;> simpa [repeatUntil, h] using hresult
      · change 1 + time + (n * (time + 1) + 1) ≤ (n + 1) * (time + 1) + 1
        rw [Nat.succ_mul]
        omega

theorem accumulateTime : AccumulateTime := by
  intro K Label eqK code item accumulator count hia hic hac entry inc done hentry hinc stk r
  let middle := update (update stk item []) accumulator ((stk item).reverse ++ stk accumulator)
  have first := transfer_runs code entry inc item accumulator hia hentry stk r
  have second : ExactRuns code ⟨some inc, none, middle⟩
      ⟨some done, none, update middle count (true :: stk count)⟩ 1 := by
    apply ExactRuns.one
    simp [compile, hinc, middle, Function.update_of_ne hic.symm, Function.update_of_ne hac.symm]
  exact first.append second

theorem finishCountedTime : FinishCountedTime := by
  intro K Label eqK code accumulator count output hac hao hco entry delimiter prepend done
    hentry hdelimiter hprepend stk r
  let moved := update (update stk accumulator []) output ((stk accumulator).reverse ++ stk output)
  let delimited := update moved output (false :: ((stk accumulator).reverse ++ stk output))
  have first := transfer_runs code entry delimiter accumulator output hao hentry stk r
  have second : ExactRuns code ⟨some delimiter, none, moved⟩ ⟨some prepend, none, delimited⟩ 1 := by
    apply ExactRuns.one
    simp [compile, hdelimiter, moved, delimited]
  have third := transfer_runs code prepend done count output hco hprepend delimited none
  have hcount : delimited count = stk count := by
    simp [delimited, moved, Function.update_of_ne hac.symm, Function.update_of_ne hco]
  have hout : delimited output = false :: ((stk accumulator).reverse ++ stk output) := by
    simp [delimited]
  have hmem : update (update delimited count []) output
        ((stk count).reverse ++ false :: ((stk accumulator).reverse ++ stk output)) =
      update (update (update stk accumulator []) count []) output
        ((stk count).reverse ++ false :: ((stk accumulator).reverse ++ stk output)) := by
    simp [delimited, moved, Function.update_comm hco, Function.update_idem]
  rw [hcount, hout, hmem] at third
  have elapsed : ((stk accumulator).length + 1 + 1) + ((stk count).length + 1) =
      (stk accumulator).length + (stk count).length + 3 := by
    omega
  simpa only [elapsed] using (first.append second).append third

theorem finishRetainingTime : FinishRetainingTime := by
  intro K Label eqK code source scratch output hsb hso hbo entry reverse tag done
    hentry hreverse htag stk r hclear
  let delimited := update stk output (false :: stk output)
  let reversed := update (update delimited source []) scratch (stk source).reverse
  have first : ExactRuns code ⟨some entry, r, stk⟩ ⟨some reverse, r, delimited⟩ 1 := by
    apply ExactRuns.one
    simp [compile, hentry, delimited]
  have second := transfer_runs code reverse tag source scratch hsb hreverse delimited r
  have hsrc : delimited source = stk source := Function.update_of_ne hso _ _
  have hbuf : delimited scratch = [] := by simpa [delimited, Function.update_of_ne hbo] using hclear
  rw [hsrc, hbuf, List.append_nil] at second
  have third := tagTransfer_runs code tag done scratch output hbo htag reversed none
  have hbuf' : reversed scratch = (stk source).reverse := by simp [reversed]
  have hout : reversed output = false :: stk output := by
    simp [reversed, delimited, Function.update_of_ne hso.symm, Function.update_of_ne hbo.symm]
  have hmem : update (update reversed scratch []) output (separatePair (stk source, stk output)) =
      update (update stk source []) output (separatePair (stk source, stk output)) := by
    funext k
    by_cases ko : k = output
    · subst k
      simp
    by_cases ks : k = source
    · subst k
      simp [reversed, Function.update_of_ne ko, Function.update_of_ne hsb]
    by_cases kb : k = scratch
    · subst k
      simp [Function.update_of_ne ko, Function.update_of_ne ks, hclear]
    simp [reversed, delimited, Function.update_of_ne ko, Function.update_of_ne ks,
      Function.update_of_ne kb]
  rw [hbuf', hout, List.reverse_reverse, List.length_reverse] at third
  change ExactRuns code _ ⟨some done, none, update (update reversed scratch []) output
    (separatePair (stk source, stk output))⟩ _ at third
  rw [hmem] at third
  have elapsed : 1 + ((stk source).length + 1) + ((stk source).length + 1) =
      2 * (stk source).length + 3 := by omega
  simpa only [elapsed] using (first.append second).append third

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word splitPrefix)
open Function (update)
open Turing

variable {K Label : Type} [DecidableEq K]

/-- The counter belongs to this fragment. Each iteration consumes one counter
bit and moves one input bit to the reversed prefix. -/
theorem splitPrefix_runs (code : Label → Instruction K Label)
    (source counter buffer : K) (hsc : source ≠ counter)
    (hsb : source ≠ buffer) (hcb : counter ≠ buffer)
    (loop read putFalse putTrue done reject : Label)
    (hloop : code loop = .pop counter (fun b => if b.isSome then read else done))
    (hread : code read = .pop source (unaryNext putTrue putFalse reject))
    (hfalse : code putFalse = .push buffer false loop)
    (htrue : code putTrue = .push buffer true loop)
    (stk : K → Word) (r : Option Bool) (n : Nat) (input : Word) :
    let mem := fun m (bits reversed : Word) =>
      update (update (update stk counter (List.replicate m true)) source bits) buffer reversed
    Runs code ⟨some loop, r, mem n input (stk buffer)⟩
      (match splitPrefix n input with
        | none => ⟨some reject, none, mem (n - (input.length + 1)) [] (input.reverse ++ stk buffer)⟩
        | some (x, rest) => ⟨some done, none, mem 0 rest (x.reverse ++ stk buffer)⟩)
      (3 * n + 1) := by
  let mem := fun m (bits reversed : Word) =>
    update (update (update stk counter (List.replicate m true)) source bits) buffer reversed
  suffices general : ∀ (n : Nat) (input acc : Word) (r : Option Bool),
      Runs code ⟨some loop, r, mem n input acc⟩
        (match splitPrefix n input with
          | none => ⟨some reject, none, mem (n - (input.length + 1)) [] (input.reverse ++ acc)⟩
          | some (x, rest) => ⟨some done, none, mem 0 rest (x.reverse ++ acc)⟩)
        (3 * n + 1) from general n input (stk buffer) r
  have getCounter (m : Nat) (bits acc : Word) :
      mem m bits acc counter = List.replicate m true := by
    simp [mem, Function.update_of_ne hsc.symm, Function.update_of_ne hcb]
  have getSource (m : Nat) (bits acc : Word) : mem m bits acc source = bits := by
    simp [mem, Function.update_of_ne hsb]
  have writeCounter (m m' : Nat) (bits acc : Word) :
      update (mem m bits acc) counter (List.replicate m' true) = mem m' bits acc := by
    simp [mem, Function.update_comm hcb.symm, Function.update_comm hsc, Function.update_idem]
  have writeSource (m : Nat) (bits bits' acc : Word) :
      update (mem m bits acc) source bits' = mem m bits' acc := by
    simp [mem, Function.update_comm hsb.symm, Function.update_idem]
  intro n
  induction n with
  | zero =>
    intro input acc r
    apply Runs.one
    simp [splitPrefix, compile, hloop, getCounter]
  | succ n ih =>
    intro input acc r
    have popCounter : Runs code ⟨some loop, r, mem (n + 1) input acc⟩
        ⟨some read, some true, mem n input acc⟩ 1 := by
      apply Runs.one
      simp [compile, hloop, getCounter, List.replicate_succ, writeCounter]
    cases input with
    | nil =>
      have last : Runs code ⟨some read, some true, mem n [] acc⟩ ⟨some reject, none, mem n [] acc⟩ 1 := by
        apply Runs.one
        simp [compile, hread, unaryNext, getSource]
      simp only [splitPrefix, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
        List.reverse_nil, List.nil_append]
      exact (popCounter.append last).mono (by omega)
    | cons b input =>
      have popBit : Runs code ⟨some read, some true, mem n (b :: input) acc⟩
          ⟨some (if b then putTrue else putFalse), some b, mem n input acc⟩ 1 := by
        apply Runs.one
        cases b <;> simp [compile, hread, unaryNext, getSource, writeSource]
      have pushBit : Runs code ⟨some (if b then putTrue else putFalse), some b, mem n input acc⟩
          ⟨some loop, some b, mem n input (b :: acc)⟩ 1 := by
        apply Runs.one
        cases b <;> simp [compile, hfalse, htrue, mem, Function.update_idem]
      have next := ih input (b :: acc) (some b)
      have htime : 1 + 1 + 1 + (3 * n + 1) = 3 * (n + 1) + 1 := by omega
      have hr := ((popCounter.append popBit).append pushBit).append next
      cases h : splitPrefix n input with
      | none =>
        simpa [h, splitPrefix, List.reverse_cons, List.append_assoc, htime,
          Nat.succ_sub_succ_eq_sub] using hr
      | some p =>
        obtain ⟨x, rest⟩ := p
        simpa [h, splitPrefix, List.reverse_cons, List.append_assoc, htime] using hr

def compareNext (loop : Label) (done : Ordering → Label) (x y : Option Bool) : Label :=
  if x.isSome && x == y then loop else done (compare x y)

/-- The finite control remembers one optional bit and compares it with the
next bit on the right. The caller can clear the two remaining suffixes. -/
theorem compare_runs (code : Label → Instruction K Label) (left right : K) (hlr : left ≠ right)
    (entry : Label) (readRight : Option Bool → Label) (done : Ordering → Label)
    (hleft : code entry = .pop left readRight)
    (hright : ∀ b, code (readRight b) = .pop right (compareNext entry done b))
    (stk : K → Word) (r : Option Bool) (x y : Word) :
    let mem := fun a b => update (update stk left a) right b
    ∃ x' y' r', Runs code ⟨some entry, r, mem x y⟩
      ⟨some (done (compare x y)), r', mem x' y'⟩ (2 * (x.length + 1)) := by
  let mem := fun a b => update (update stk left a) right b
  have leftStep (x y : Word) (r : Option Bool) : Runs code ⟨some entry, r, mem x y⟩
      ⟨some (readRight x.head?), x.head?, mem x.tail y⟩ 1 := by
    apply Runs.one
    cases x with
    | nil => simp [compile, hleft, mem, Function.update_of_ne hlr]
    | cons b xs =>
      simp [compile, hleft, mem, Function.update_of_ne hlr,
        Function.update_comm hlr.symm, Function.update_idem]
  have rightStep (b : Option Bool) (x y : Word) : Runs code
      ⟨some (readRight b), b, mem x y⟩
      ⟨some (compareNext entry done b y.head?), y.head?, mem x y.tail⟩ 1 := by
    apply Runs.one
    cases y <;> simp [compile, hright, mem, Function.update_idem]
  induction x generalizing y r with
  | nil =>
    have hr := (leftStep [] y r).append (rightStep none [] y)
    cases y with
    | nil => exact ⟨[], [], none, hr⟩
    | cons b y => exact ⟨[], y, some b, hr⟩
  | cons a x ih =>
    have hr := (leftStep (a :: x) y r).append (rightStep (some a) x y)
    cases y with
    | nil =>
      refine ⟨x, [], none, hr.mono ?_⟩
      simp
    | cons b y =>
      by_cases h : a = b
      · subst b
        have hcode : compareNext entry done (some a) (some a) = entry := by simp [compareNext]
        have heq : compare (a :: x) (a :: y) = compare x y := by
          cases a <;> rfl
        have hr' : Runs code ⟨some entry, r, mem (a :: x) (a :: y)⟩
            ⟨some entry, some a, mem x y⟩ 2 := by
          simpa only [List.head?_cons, List.tail_cons, hcode] using hr
        obtain ⟨x', y', r', next⟩ := ih (some a) y
        refine ⟨x', y', r', ?_⟩
        rw [heq]
        have elapsed : 2 + 2 * (x.length + 1) = 2 * ((a :: x).length + 1) := by
          simp only [List.length_cons]; omega
        exact elapsed ▸ hr'.append next
      · have hd : compareNext entry done (some a) (some b) = done (compare (a :: x) (b :: y)) := by
          cases a <;> cases b
          · exact False.elim (h rfl)
          · rfl
          · rfl
          · exact False.elim (h rfl)
        have hr' : Runs code ⟨some entry, r, mem (a :: x) (b :: y)⟩
            ⟨some (done (compare (a :: x) (b :: y))), some b, mem x y⟩ 2 := by
          simpa only [List.head?_cons, List.tail_cons, hd] using hr
        exact ⟨x, y, some b, hr'.mono (by simp only [List.length_cons]; omega)⟩

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word)
open Function (update)

theorem separatePairDecodeTime : SeparatePairDecodeTime := by
  intro K Label eqK code source destination buffer hsd hsb hbd
    entry read pushFalse pushTrue restore done reject hentry hread hfalse htrue hrestore
    stk reg input hbuf
  let mem := fun bits rev => update (update stk source bits) buffer rev
  have sourceValue (bits rev : Word) : mem bits rev source = bits := by
    simp [mem, Function.update_of_ne hsb]
  have sourceWrite (bits tail rev : Word) : update (mem bits rev) source tail = mem tail rev := by
    simp [mem, Function.update_comm hsb.symm, Function.update_idem]
  have keep (bits rev : Word) (k : K) (hs : k ≠ source) (hb : k ≠ buffer) :
      mem bits rev k = stk k := by
    simp [mem, Function.update_of_ne hs, Function.update_of_ne hb]
  have general (input acc : Word) (reg : Option Bool) :
      match readSeparatePair input with
      | some (x, y) => Runs code ⟨some entry, reg, mem input acc⟩
          ⟨some done, none, update (mem y []) destination (acc.reverse ++ x ++ stk destination)⟩
          (4 * (input.length + 1) + acc.length)
      | none => ∃ result : Config K Label, result.l = some reject ∧
          (∀ k, k ≠ source → k ≠ buffer → result.stk k = stk k) ∧
          Runs code ⟨some entry, reg, mem input acc⟩ result (4 * (input.length + 1) + acc.length) := by
    induction input using readSeparatePair.induct generalizing acc reg with
    | case1 tail =>
      have consume : Runs code ⟨some entry, reg, mem (false :: tail) acc⟩
          ⟨some restore, some false, mem tail acc⟩ 1 := by
        apply Runs.one
        simp [compile, hentry, unaryNext, sourceValue, sourceWrite]
      have finish := transfer_runs code restore done buffer destination hbd hrestore (mem tail acc) (some false)
      have hout := keep tail acc destination hsd.symm hbd.symm
      have hreadBuffer : mem tail acc buffer = acc := by simp [mem]
      rw [hreadBuffer, hout] at finish
      simp only [mem, Function.update_idem] at finish
      simp only [readSeparatePair, List.append_nil, List.length_cons]
      exact (consume.append (finish.bounded le_rfl)).mono (by omega)
    | case2 bit tail ih =>
      have first : Runs code ⟨some entry, reg, mem (true :: bit :: tail) acc⟩
          ⟨some read, some true, mem (bit :: tail) acc⟩ 1 := by
        apply Runs.one
        simp [compile, hentry, unaryNext, sourceValue, sourceWrite]
      have second : Runs code ⟨some read, some true, mem (bit :: tail) acc⟩
          ⟨some (if bit then pushTrue else pushFalse), some bit, mem tail acc⟩ 1 := by
        apply Runs.one
        cases bit <;> simp [compile, hread, unaryNext, sourceValue, sourceWrite]
      have third : Runs code ⟨some (if bit then pushTrue else pushFalse), some bit, mem tail acc⟩
          ⟨some entry, some bit, mem tail (bit :: acc)⟩ 1 := by
        apply Runs.one
        cases bit <;> simp [compile, hfalse, htrue, mem, Function.update_idem]
      have sub := ih (bit :: acc) (some bit)
      have hbudget : 1 + 1 + 1 + (4 * (tail.length + 1) + (bit :: acc).length) ≤
          4 * ((true :: bit :: tail).length + 1) + acc.length := by
        simp only [List.length_cons]
        omega
      cases h : readSeparatePair tail with
      | none =>
        rw [h] at sub
        obtain ⟨out, hl, hp, hr⟩ := sub
        simp only [readSeparatePair, h, Option.map_none]
        exact ⟨out, hl, hp, (((first.append second).append third).append hr).mono hbudget⟩
      | some p =>
        obtain ⟨x, y⟩ := p
        rw [h] at sub
        simpa only [readSeparatePair, h, Option.map_some, List.reverse_cons, List.append_assoc,
          List.singleton_append] using (((first.append second).append third).append sub).mono hbudget
    | case3 input notFalse notTagged =>
      cases input with
      | nil =>
        simp only [readSeparatePair]
        refine ⟨⟨some reject, none, mem [] acc⟩, rfl, keep [] acc, ?_⟩
        apply Runs.mono (m := 4 * ([].length + 1) + acc.length) (n := 1)
        · apply Runs.one
          simp [compile, hentry, unaryNext, sourceValue]
        · simp only [List.length_nil]; omega
      | cons a tail =>
        cases a
        · exact False.elim (notFalse tail rfl)
        cases tail with
        | cons b tail => exact False.elim (notTagged b tail rfl)
        | nil =>
          have first : Runs code ⟨some entry, reg, mem [true] acc⟩
              ⟨some read, some true, mem [] acc⟩ 1 := by
            apply Runs.one
            simp [compile, hentry, unaryNext, sourceValue, sourceWrite]
          have second : Runs code ⟨some read, some true, mem [] acc⟩
              ⟨some reject, none, mem [] acc⟩ 1 := by
            apply Runs.one
            simp [compile, hread, unaryNext, sourceValue]
          simp only [readSeparatePair]
          exact ⟨_, rfl, keep [] acc, (first.append second).mono (by simp only [List.length_cons, List.length_nil]; omega)⟩
  have hmem (bits : Word) : mem bits [] = update stk source bits := by
    funext k
    by_cases hk : k = buffer
    · subst k
      simp [mem, Function.update_of_ne hsb.symm, hbuf]
    · simp [mem, Function.update_of_ne hk]
  have hr := general input [] reg
  cases h : readSeparatePair input with
  | none =>
    rw [h] at hr
    simpa only [hmem, List.length_nil, Nat.add_zero] using hr
  | some p =>
    obtain ⟨x, y⟩ := p
    rw [h] at hr
    simpa only [hmem, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] using hr

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScansSpec.Scoped

open Function (update)
open Turing

variable {K L R : Type} [DecidableEq K] {Γ : K → Type}

omit [DecidableEq K] in
@[simp] theorem stackContents_inl (tm : FinTM2) (ls : ∀ k, List (tm.Γ k))
    (rs : ∀ k, List (Γ k)) (k : tm.K) : stackContents tm ls rs (.inl k) = ls k := rfl

omit [DecidableEq K] in
@[simp] theorem stackContents_inr (tm : FinTM2) (ls : ∀ k, List (tm.Γ k))
    (rs : ∀ k, List (Γ k)) (k : K) : stackContents tm ls rs (.inr k) = rs k := rfl

private theorem updateLocal (tm : FinTM2) (ls : ∀ k, List (tm.Γ k))
    (rs : ∀ k, List (Γ k)) (k : tm.K) (value : List (tm.Γ k)) :
    update (stackContents tm ls rs) (.inl k) value = stackContents tm (update ls k value) rs := by
  funext i
  cases i with
  | inl i =>
    obtain rfl | h := eq_or_ne i k
    · rw [Function.update_self, stackContents_inl, Function.update_self]
    · have hs : (Sum.inl i : tm.K ⊕ K) ≠ .inl k := fun he => h (Sum.inl.inj he)
      rw [Function.update_of_ne hs, stackContents_inl, stackContents_inl, Function.update_of_ne h]
  | inr i =>
    rw [Function.update_of_ne (Sum.inr_ne_inl : (Sum.inr i : tm.K ⊕ K) ≠ Sum.inl k)]
    rfl

private theorem lift_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (ls : ∀ k, List (tm.Γ k))
    (rs : ∀ k, List (Γ k)) (s : tm.σ) (r : R) (b : Option Bool) :
    TM2.stepAux (liftLocal (L := L) tm q) (s, r, b) (stackContents tm ls rs) =
      liftConfiguration tm (TM2.stepAux q s ls) rs r b := by
  induction q generalizing ls s with
  | push k f q ih => simpa only [liftLocal, TM2.stepAux, stackContents_inl, updateLocal] using ih _ _
  | pop k f q ih => simpa only [liftLocal, TM2.stepAux, stackContents_inl, updateLocal] using ih _ _
  | peek k f q ih => simpa only [liftLocal, TM2.stepAux, stackContents_inl] using ih _ _
  | load f q ih => simpa only [liftLocal, TM2.stepAux, stackContents_inl] using ih _ _
  | branch f q q' ih ih' =>
    cases hf : f s
    · simpa [liftLocal, hf] using ih' ls s
    · simpa [liftLocal, hf] using ih ls s
  | goto f => rfl
  | halt => rfl

private theorem iterate_none {C : Type} (step : C → Option C) (n : Nat) :
    (flip Option.bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem local_simulation (tm : FinTM2)
    (hostCode : Phase tm.Λ L → Statement tm Γ L R)
    (hcode : ∀ l, hostCode (.localRun l) = liftLocal tm (tm.m l))
    (caller : ∀ k, List (Γ k)) (state : R) (reg : Option Bool)
    {start finish : tm.Cfg} {n : Nat}
    (h : (flip Option.bind tm.step)^[n] (some start) = some finish) :
    (flip Option.bind (TM2.step hostCode))^[n]
      (some (liftConfiguration tm start caller state reg)) =
      some (liftConfiguration tm finish caller state reg) := by
  induction n generalizing start with
  | zero =>
    have he : start = finish := Option.some.inj h
    subst finish
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨l, s, ls⟩ := start
    cases l with
    | none =>
      change (flip Option.bind tm.step)^[n] none = some finish at h
      rw [iterate_none] at h
      contradiction
    | some l =>
      let after : tm.Cfg := TM2.stepAux (tm.m l) s ls
      change (flip Option.bind tm.step)^[n] (some after) = some finish at h
      rw [show (flip Option.bind (TM2.step hostCode))
          (some (liftConfiguration tm ⟨some l, s, ls⟩ caller state reg)) =
            some (liftConfiguration tm after caller state reg) by
        change some (TM2.stepAux (hostCode (.localRun l)) (s, state, reg)
          (stackContents tm ls caller)) = _
        rw [hcode]
        exact congrArg some (lift_stepAux tm (tm.m l) ls caller s state reg)]
      exact ih h

end TopicsUA.CSP.FrameWordScansSpec.Scoped

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec

theorem scopedLocalSimulation : Scoped.LocalSimulation := by
  intro tm K L R eqK Γ hostCode hcode caller state reg start finish time h
  obtain ⟨h⟩ := h
  exact ⟨⟨⟨h.steps, Scoped.local_simulation tm hostCode hcode caller state reg h.evals_in_steps⟩,
    h.steps_le_m⟩⟩

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScansSpec.Scoped

open Function (update)
open Turing

variable {K L R : Type} [DecidableEq K] {Γ : K → Type}

abbrev Memory (tm : FinTM2) (Γ : K → Type) :=
  ∀ k, List (Alphabet tm Γ k)

def Steps {tm : FinTM2} (program : Phase tm.Λ L → Statement tm Γ L R)
    (a b : Configuration tm Γ L R) (n : Nat) : Prop :=
  (flip Option.bind (TM2.step program))^[n] (some a) = some b

theorem Steps.one {tm : FinTM2} {program : Phase tm.Λ L → Statement tm Γ L R}
    {a b : Configuration tm Γ L R} (h : TM2.step program a = some b) : Steps program a b 1 := h

theorem Steps.append {tm : FinTM2} {program : Phase tm.Λ L → Statement tm Γ L R}
    {a b c : Configuration tm Γ L R} {m n : Nat}
    (h : Steps program a b m) (h' : Steps program b c n) : Steps program a c (m + n) := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

theorem move_steps (tm : FinTM2) (program : Phase tm.Λ L → Statement tm Γ L R)
    (source dest : tm.K ⊕ K) (hne : source ≠ dest)
    (a : Alphabet tm Γ source ≃ Bool) (b : Alphabet tm Γ dest ≃ Bool)
    (entry done : Phase tm.Λ L) (hcode : program entry = move tm source dest a b entry done)
    (stk : Memory tm Γ) (state : tm.σ) (hostState : R) (r : Option Bool) :
    let bits := (stk source).reverse.map (fun x => b.symm (a x))
    Steps program ⟨some entry, (state, hostState, r), stk⟩
      ⟨some done, (state, hostState, none), update (update stk source []) dest (bits ++ stk dest)⟩
      ((stk source).length + 1) := by
  dsimp only
  generalize he : (stk source).length = n
  induction n generalizing stk r with
  | zero =>
    have hs : stk source = [] := List.length_eq_zero_iff.mp he
    have hd : update (update stk source []) dest (stk dest) = update stk source [] := by
      rw [← Function.update_of_ne hne.symm (v := ([] : List (Alphabet tm Γ source))) (f := stk),
        Function.update_eq_self]
    apply Steps.one
    simp [hcode, move, hs, hd]
  | succ n ih =>
    cases hs : stk source with
    | nil => simp [hs] at he
    | cons bit tail =>
      let next := update (update stk source tail) dest (b.symm (a bit) :: stk dest)
      have ht : next source = tail := by simp [next, Function.update_of_ne hne]
      have hd : next dest = b.symm (a bit) :: stk dest := by simp [next]
      have first : Steps program ⟨some entry, (state, hostState, r), stk⟩
          ⟨some entry, (state, hostState, some (a bit)), next⟩ 1 := by
        apply Steps.one
        simp [hcode, move, hs, next, Function.update_of_ne hne.symm]
      have second := ih next (some (a bit)) (by simpa [hs, ht] using he)
      have hmem : update (update next source []) dest
          ((next source).reverse.map (fun x => b.symm (a x)) ++ next dest) =
          update (update stk source []) dest
            ((stk source).reverse.map (fun x => b.symm (a x)) ++ stk dest) := by
        funext k
        obtain rfl | hkd := eq_or_ne k dest
        · simp [ht, hd, hs, List.reverse_cons, List.append_assoc]
        obtain rfl | hks := eq_or_ne k source
        · simp [Function.update_of_ne hkd]
        · simp [next, Function.update_of_ne hkd, Function.update_of_ne hks]
      simpa only [hmem, hs, Nat.add_comm 1 (n + 1)] using first.append second

theorem copy_steps (tm : FinTM2) (program : Phase tm.Λ L → Statement tm Γ L R)
    (source first second : tm.K ⊕ K) (hsf : source ≠ first) (hss : source ≠ second)
    (hfs : first ≠ second)
    (a : Alphabet tm Γ source ≃ Bool) (b : Alphabet tm Γ first ≃ Bool)
    (c : Alphabet tm Γ second ≃ Bool)
    (entry done : Phase tm.Λ L)
    (hcode : program entry = copy tm source first second a b c entry done)
    (stk : Memory tm Γ) (state : tm.σ) (hostState : R) (r : Option Bool) :
    let expose := fun stock => update (update (update stock source []) first
      ((stock source).reverse.map (fun x => b.symm (a x)) ++ stock first))
      second ((stock source).reverse.map (fun x => c.symm (a x)) ++ stock second)
    Steps program ⟨some entry, (state, hostState, r), stk⟩
      ⟨some done, (state, hostState, none), expose stk⟩ ((stk source).length + 1) := by
  let expose := fun stock : Memory tm Γ => update (update (update stock source []) first
    ((stock source).reverse.map (fun x => b.symm (a x)) ++ stock first))
    second ((stock source).reverse.map (fun x => c.symm (a x)) ++ stock second)
  change Steps program _ ⟨some done, (state, hostState, none), expose stk⟩ _
  generalize he : (stk source).length = n
  induction n generalizing stk r with
  | zero =>
    have hs := List.length_eq_zero_iff.mp he
    have hout : expose stk = update stk source [] := by
      funext k
      obtain rfl | h2 := eq_or_ne k second
      · simp [expose, hs, Function.update_of_ne hss.symm]
      obtain rfl | h1 := eq_or_ne k first
      · simp [expose, hs, Function.update_of_ne hsf.symm, Function.update_of_ne h2]
      · simp [expose, Function.update_of_ne h1, Function.update_of_ne h2]
    apply Steps.one
    simp [hcode, copy, hs, hout]
  | succ n ih =>
    cases hs : stk source with
    | nil => simp [hs] at he
    | cons bit tail =>
      let next := update (update (update stk source tail) first (b.symm (a bit) :: stk first))
        second (c.symm (a bit) :: stk second)
      have ht : next source = tail := by
        simp [next, Function.update_of_ne hsf, Function.update_of_ne hss]
      have h₁ : next first = b.symm (a bit) :: stk first := by
        simp [next, Function.update_of_ne hfs]
      have h₂ : next second = c.symm (a bit) :: stk second := by simp [next]
      have firstRun : Steps program ⟨some entry, (state, hostState, r), stk⟩
          ⟨some entry, (state, hostState, some (a bit)), next⟩ 1 := by
        apply Steps.one
        simp [hcode, copy, hs, next, Function.update_of_ne hsf.symm,
          Function.update_of_ne hss.symm, Function.update_of_ne hfs.symm]
      have restRun := ih next (some (a bit)) (by simpa [hs, ht] using he)
      have hout : expose next = expose stk := by
        funext k
        obtain rfl | h2 := eq_or_ne k second
        · simp [expose, ht, h₂, hs, List.reverse_cons, List.append_assoc]
        obtain rfl | h1 := eq_or_ne k first
        · simp [expose, ht, h₁, hs, Function.update_of_ne h2, List.reverse_cons, List.append_assoc]
        obtain rfl | h0 := eq_or_ne k source
        · simp [expose, Function.update_of_ne h1, Function.update_of_ne h2]
        · simp [expose, next, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
      simpa only [hout, Nat.add_comm 1 (n + 1)] using firstRun.append restRun

private def writes {I Q S : Type} {γ : I → Type} : TM2.Stmt γ Q S → Nat
  | .push _ _ q => writes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => writes q
  | .branch _ q r => max (writes q) (writes r)
  | .goto _ | .halt => 0

private theorem stepAux_bound {I Q S : Type} [DecidableEq I] {γ : I → Type}
    (st : TM2.Stmt γ Q S) (reg : S) (mem : ∀ i, List (γ i)) (k : I) :
    ((TM2.stepAux st reg mem).stk k).length ≤ (mem k).length + writes st := by
  induction st generalizing reg mem with
  | halt | goto => simp [writes]
  | load a q ih => exact ih _ _
  | peek p f q ih => exact ih _ _
  | pop p f q ih =>
    refine (ih _ _).trans (Nat.add_le_add_right ?_ _)
    by_cases h : k = p
    · subst k
      simp [List.length_tail]
    · simp [Function.update_of_ne h]
  | push p f q ih =>
    refine (ih _ _).trans ?_
    by_cases h : k = p
    · subst k
      simp only [writes, Function.update_self, List.length_cons]
      omega
    · simp [writes, Function.update_of_ne h]
  | branch f yes no hy hn =>
    cases h : f reg
    · simpa [h, writes] using (hn reg mem).trans
        (Nat.add_le_add_left (le_max_right (writes yes) (writes no)) _)
    · simpa [h, writes] using (hy reg mem).trans
        (Nat.add_le_add_left (le_max_left (writes yes) (writes no)) _)

private def maxWrites (tm : FinTM2) : Nat :=
  (@Finset.univ tm.Λ tm.ΛFin).sup (fun q => writes (tm.m q))

private theorem step_bound (tm : FinTM2) {s t : tm.Cfg} (h : tm.step s = some t) (k : tm.K) :
    (t.stk k).length ≤ (s.stk k).length + maxWrites tm := by
  obtain ⟨l, reg, mem⟩ := s
  cases l with
  | none => simp at h
  | some q =>
    obtain rfl : TM2.stepAux (tm.m q) reg mem = t := Option.some.inj h
    have hmax : writes (tm.m q) ≤ maxWrites tm :=
      Finset.le_sup (f := fun l => writes (tm.m l)) (@Finset.mem_univ _ tm.ΛFin q)
    exact (stepAux_bound _ _ _ _).trans (Nat.add_le_add_left hmax _)

private theorem iterate_bound (tm : FinTM2) {s t : tm.Cfg} {n : Nat}
    (h : (flip Option.bind tm.step)^[n] (some s) = some t) (k : tm.K) :
    (t.stk k).length ≤ (s.stk k).length + maxWrites tm * n := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = t := Option.some.inj h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip Option.bind tm.step)^[n] (tm.step s) = some t at h
    cases hs : tm.step s with
    | none =>
      rw [hs, iterate_none] at h
      contradiction
    | some z =>
      rw [hs] at h
      have hstart := step_bound tm hs k
      have htail := ih h
      rw [Nat.mul_succ]
      omega

private theorem init_memory (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    (initList tm w).stk = update (fun _ => []) tm.k₀ w := by
  funext k
  by_cases h : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

private theorem halt_memory (tm : FinTM2) (w : List (tm.Γ tm.k₁)) :
    (haltList tm w).stk = update (fun _ => []) tm.k₁ w := by
  funext k
  by_cases h : k = tm.k₁
  · subst k
    simp [haltList]
  · simp [haltList, h]

private theorem length_update_empty {I : Type} [DecidableEq I] {γ : I → Type}
    (p k : I) (w : List (γ p)) :
    ((update (fun i => ([] : List (γ i))) p w) k).length ≤ w.length := by
  by_cases h : k = p
  · subst k
    simp
  · simp [Function.update_of_ne h]

private theorem output_length_bound
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length + maxWrites m.tm * m.time.eval (ea a).length := by
  let h := m.outputsFun a
  have hsize := iterate_bound m.tm h.evals_in_steps m.tm.k₁
  have ht : ((haltList m.tm ((eb (f a)).map m.outputAlphabet.symm)).stk m.tm.k₁).length =
      (eb (f a)).length := by simp [haltList]
  have hi : ((initList m.tm ((ea a).map m.inputAlphabet.symm)).stk m.tm.k₁).length ≤
      (ea a).length := by
    rw [init_memory]
    simpa only [List.length_map] using length_update_empty m.tm.k₀ m.tm.k₁
      ((ea a).map m.inputAlphabet.symm)
  change ((haltList m.tm ((eb (f a)).map m.outputAlphabet.symm)).stk m.tm.k₁).length ≤ _ at hsize
  rw [ht] at hsize
  exact hsize.trans (Nat.add_le_add hi (Nat.mul_le_mul_left _ h.steps_le_m))

end TopicsUA.CSP.FrameWordScansSpec.Scoped

namespace TopicsUA.CSP.FrameWordScansSpec.Scoped

open Function (update)
open Turing

variable {K L R : Type} [DecidableEq K] {Γ : K → Type}

private theorem updateCaller (tm : FinTM2) (ls : ∀ k, List (tm.Γ k))
    (rs : ∀ k, List (Γ k)) (k : K) (value : List (Γ k)) :
    update (stackContents tm ls rs) (.inr k) value = stackContents tm ls (update rs k value) := by
  funext i
  cases i with
  | inl i =>
    rw [Function.update_of_ne (Sum.inl_ne_inr : (Sum.inl i : tm.K ⊕ K) ≠ Sum.inr k)]
    rfl
  | inr i =>
    obtain rfl | h := eq_or_ne i k
    · rw [Function.update_self, stackContents_inr, Function.update_self]
    · have hs : (Sum.inr i : tm.K ⊕ K) ≠ .inr k := fun he => h (Sum.inr.inj he)
      rw [Function.update_of_ne hs, stackContents_inr, stackContents_inr, Function.update_of_ne h]

theorem call_time : CallTime := by
  intro α β ea eb f m _finite K L R dec Γ p host next
  let tm := m.tm
  let program := code m p host next
  let := tm.kDecidableEq
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) + 1 + m.time +
    Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxWrites tm) * m.time + 1), ?_⟩
  intro args caller state harg hsaved hbuffer
  let w := ea args
  let z := eb (f args)
  let wArg := w.map p.argumentAlphabet.symm
  let wSaved := w.reverse.map p.savedAlphabet.symm
  let wBuffer := w.reverse.map p.bufferAlphabet.symm
  let wIn := w.map m.inputAlphabet.symm
  let zBuffer := z.reverse.map p.bufferAlphabet.symm
  let zOut := z.map m.outputAlphabet.symm
  let emptyLocal : ∀ k, List (tm.Γ k) := fun _ => []
  let saved := update (update (update caller p.argument []) p.saved wSaved) p.buffer wBuffer
  let restored := update caller p.buffer wBuffer
  let received := update caller p.buffer zBuffer
  let finished := update caller p.result (z.map p.resultAlphabet.symm ++ caller p.result)
  let atPhase := fun (q : Phase tm.Λ L) (l : ∀ k, List (tm.Γ k))
      (r : ∀ k, List (Γ k)) =>
    (⟨some q, (tm.initialState, state, none), stackContents tm l r⟩ : Configuration tm Γ L R)
  have hc : Steps program (atPhase .copy emptyLocal caller) (atPhase .restore emptyLocal saved)
      (w.length + 1) := by
    have h := copy_steps tm program (.inr p.argument) (.inr p.saved) (.inr p.buffer)
      (fun h => p.argumentNeSaved (Sum.inr.inj h))
      (fun h => p.argumentNeBuffer (Sum.inr.inj h))
      (fun h => p.savedNeBuffer (Sum.inr.inj h))
      p.argumentAlphabet p.savedAlphabet p.bufferAlphabet .copy .restore rfl
      (stackContents tm emptyLocal caller) tm.initialState state none
    simpa [atPhase, saved, wSaved, wBuffer, harg, hsaved, hbuffer, ← List.map_reverse,
      List.map_map, Function.comp_def, updateCaller] using h
  have hRestore : update (update saved p.saved []) p.argument wArg = restored := by
    funext k
    obtain rfl | ha := eq_or_ne k p.argument
    · simp [restored, wArg, w, harg, Function.update_of_ne p.argumentNeBuffer]
    obtain rfl | hb := eq_or_ne k p.buffer
    · simp [saved, restored, Function.update_of_ne ha,
        Function.update_of_ne p.savedNeBuffer.symm]
    obtain rfl | hs := eq_or_ne k p.saved
    · simp [restored, hsaved, Function.update_of_ne ha,
        Function.update_of_ne p.savedNeBuffer]
    · simp [saved, restored, Function.update_of_ne ha, Function.update_of_ne hb,
        Function.update_of_ne hs]
  have hr : Steps program (atPhase .restore emptyLocal saved)
      (atPhase .send emptyLocal restored) (w.length + 1) := by
    have h := move_steps tm program (.inr p.saved) (.inr p.argument)
      (fun h => p.argumentNeSaved (Sum.inr.inj h).symm)
      p.savedAlphabet p.argumentAlphabet .restore .send rfl
      (stackContents tm emptyLocal saved) tm.initialState state none
    have hsa : saved p.saved = wSaved := by
      simp [saved, Function.update_of_ne p.savedNeBuffer]
    have haa : saved p.argument = [] := by
      simp [saved, Function.update_of_ne p.argumentNeSaved,
        Function.update_of_ne p.argumentNeBuffer]
    simpa [atPhase, updateCaller, hsa, haa, wSaved, ← List.map_reverse,
      List.map_map, Function.comp_def, ← show wArg = w.map p.argumentAlphabet.symm from rfl,
      hRestore] using h
  have hSend : update restored p.buffer [] = caller := by
    funext k
    obtain rfl | hk := eq_or_ne k p.buffer
    · simp [hbuffer]
    · simp [restored, Function.update_of_ne hk]
  have hReceived : update received p.buffer [] = caller := by
    funext k
    obtain rfl | hk := eq_or_ne k p.buffer
    · simp [hbuffer]
    · simp [received, Function.update_of_ne hk]
  have hstart : Steps program (atPhase .send emptyLocal restored)
      (atPhase .start (initList tm wIn).stk caller) (w.length + 1) := by
    have h := move_steps tm program (.inr p.buffer) (.inl tm.k₀) Sum.inr_ne_inl
      p.bufferAlphabet m.inputAlphabet .send .start rfl
      (stackContents tm emptyLocal restored) tm.initialState state none
    have hbuf : restored p.buffer = wBuffer := Function.update_self _ _ _
    simpa [atPhase, updateLocal, updateCaller, hbuf, hSend, wBuffer, wIn,
      ← List.map_reverse, List.map_map, Function.comp_def, init_memory, emptyLocal] using h
  have hgo : Steps program (atPhase .start (initList tm wIn).stk caller)
      (liftConfiguration tm (initList tm wIn) caller state none) 1 := Steps.one rfl
  let checked := m.outputsFun args
  have hrun : Steps program (liftConfiguration tm (initList tm wIn) caller state none)
      (liftConfiguration tm (haltList tm zOut) caller state none) checked.steps :=
    local_simulation tm program (fun _ => rfl) caller state none checked.evals_in_steps
  have hreceive : Steps program (liftConfiguration tm (haltList tm zOut) caller state none)
      (atPhase .finish emptyLocal received) (z.length + 1) := by
    have h := move_steps tm program (.inl tm.k₁) (.inr p.buffer) Sum.inl_ne_inr
      m.outputAlphabet p.bufferAlphabet .receive .finish rfl
      (stackContents tm (haltList tm zOut).stk caller) tm.initialState state none
    have hclear : update (haltList tm zOut).stk tm.k₁ [] = emptyLocal := by
      rw [halt_memory, Function.update_idem, Function.update_eq_self]
    have hz : (haltList tm zOut).stk tm.k₁ = zOut := by simp [haltList]
    change Steps program (atPhase .receive (haltList tm zOut).stk caller) _ _
    simpa [atPhase, updateLocal, updateCaller,
      hclear, hz, hbuffer, received, zOut, zBuffer, ← List.map_reverse,
      List.map_map, Function.comp_def] using h
  have hfinish : Steps program (atPhase .finish emptyLocal received)
      (atPhase (.caller next) emptyLocal finished) (z.length + 1) := by
    have h := move_steps tm program (.inr p.buffer) (.inr p.result)
      (fun h => p.resultNeBuffer (Sum.inr.inj h).symm)
      p.bufferAlphabet p.resultAlphabet .finish (.caller next) rfl
      (stackContents tm emptyLocal received) tm.initialState state none
    have hbuf : received p.buffer = zBuffer := Function.update_self _ _ _
    have hres : received p.result = caller p.result := Function.update_of_ne p.resultNeBuffer _ _
    simpa [atPhase, updateCaller, hbuf, hres, hReceived, finished, zBuffer,
      ← List.map_reverse, List.map_map, Function.comp_def] using h
  let exactTime := (w.length + 1) + (w.length + 1) + (w.length + 1) +
    1 + checked.steps + (z.length + 1) + (z.length + 1)
  have htime : Steps program (atPhase .copy emptyLocal caller)
      (atPhase (.caller next) emptyLocal finished) exactTime :=
    (((((hc.append hr).append hstart).append hgo).append hrun).append hreceive).append hfinish
  refine ⟨⟨⟨exactTime, htime⟩, ?_⟩⟩
  have ht : checked.steps ≤ m.time.eval w.length := checked.steps_le_m
  have hz : z.length ≤ w.length + maxWrites tm * m.time.eval w.length := output_length_bound m args
  change exactTime ≤ _
  simp only [← show w = ea args from rfl, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  dsimp only [exactTime]
  omega

end TopicsUA.CSP.FrameWordScansSpec.Scoped

namespace TopicsUA.CSP.FrameWordScans

theorem scopedCallTime : FrameWordScansSpec.Scoped.CallTime := FrameWordScansSpec.Scoped.call_time

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScansSpec.ProgramRuns

open Turing

variable {K L S : Type} [DecidableEq K] {Γ : K → Type}

theorem one {code : L → TM2.Stmt Γ L S} {a b : TM2.Cfg Γ L S}
    (h : TM2.step code a = some b) : ProgramRuns code a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem append {code : L → TM2.Stmt Γ L S} {a b c : TM2.Cfg Γ L S} {m n : Nat}
    (h : ProgramRuns code a b m) (h' : ProgramRuns code b c n) :
    ProgramRuns code a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h h'⟩

theorem mono {code : L → TM2.Stmt Γ L S} {a b : TM2.Cfg Γ L S} {m n : Nat}
    (h : ProgramRuns code a b m) (hle : m ≤ n) : ProgramRuns code a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hle⟩⟩

end TopicsUA.CSP.FrameWordScansSpec.ProgramRuns

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open Function (update)

theorem programSequenceTime : ProgramSequenceTime := by
  intro K L S X eqK Γ code start middle finish inputSize middleSize first second size
    hfirst hsize hsecond x
  have hbound := polynomial_eval_mono second (hsize x)
  simpa only [Polynomial.eval_add, Polynomial.eval_comp] using
    (hfirst x).append ((hsecond x).mono hbound)

theorem programCountedLoop : ProgramCountedLoop := by
  intro K L S X eqK Γ code counter tick entry bodyEntry done reject recordTest present htest hentry
    body memory state rejected invariant inputSize size bodyTime
  dsimp only
  intro _hsize hinvariant _hreject hbody x hx n hn
  let limit := size.eval inputSize
  let time := bodyTime.eval limit
  let contents := fun x n => update (memory x) counter (List.replicate n tick)
  change n ≤ limit at hn
  induction n generalizing x with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, loopResult, Sum.elim_inl]
    apply ProgramRuns.one
    simp [hentry, htest, Function.update_idem]
  | succ n ih =>
    have hremain : n ≤ limit := by omega
    have hpop : ProgramRuns code ⟨some entry, state x, contents x (n + 1)⟩
        ⟨some bodyEntry, recordTest (state x) (some tick), contents x n⟩ 1 := by
      apply ProgramRuns.one
      simp [hentry, htest, contents, List.replicate_succ, Function.update_idem]
    have hrun := hbody x hx n hremain
    cases h : body x with
    | none =>
      rw [h] at hrun
      simp only [loopResult, h, Sum.elim_inr]
      apply (hpop.append hrun).mono
      change 1 + time ≤ (n + 1) * (time + 1) + 1
      rw [Nat.succ_mul]
      omega
    | some y =>
      rw [h] at hrun
      simp only [loopResult, h]
      apply ((hpop.append hrun).append (ih y (hinvariant x y hx h) hremain)).mono
      change 1 + time + (n * (time + 1) + 1) ≤ (n + 1) * (time + 1) + 1
      rw [Nat.succ_mul]
      omega

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word separatePair readUnary splitPrefix)
open Turing
open Function (update)
open Polynomial (C X)

namespace WordPrimitive

private abbrev Register := Fin 8

private inductive Label (L : Type)
  | copy | restore | deliver
  | body (label : L)
  | clear (i : Fin 6)
  | retain | reverse | tag | stop
  deriving Fintype

private abbrev Program (L : Type) := Label L → Instruction Register (Label L)

private def scratch (i : Fin 6) : Register := ⟨i.val + 2, by omega⟩

private def afterClear {L : Type} (i : Fin 6) : Label L :=
  if h : i.val + 1 < 6 then .clear ⟨i.val + 1, h⟩ else .retain

private def wrapped {L : Type} (entry : L)
    (body : L → Instruction Register (Label L)) : Program L
  | .copy => .duplicate 0 3 4 (by decide) (by decide) (by decide) .restore
  | .restore => .transfer 3 0 (by decide) .deliver
  | .deliver => .transfer 4 2 (by decide) (.body entry)
  | .body l => body l
  | .clear i => .discard (scratch i) (afterClear i)
  | .retain => .push 1 false .reverse
  | .reverse => .transfer 0 2 (by decide) .tag
  | .tag => .tagTransfer 2 1 (by decide) .stop
  | .stop => .stop

private def empty : Register → Word := fun _ => []

private def inputMemory (w : Word) : Register → Word := update empty 0 w
private def bodyMemory (w : Word) : Register → Word := update (inputMemory w) 2 w

private def clearPath {L : Type} : List (Label L × Register) :=
  [(.clear 0, 2), (.clear 1, 3), (.clear 2, 4), (.clear 3, 5), (.clear 4, 6), (.clear 5, 7)]

private theorem initial_cfg {L : Type} [Fintype L] (code : Program L) (w : Word) :
    initList (machine code 0 1 .copy) w = (⟨some .copy, none, inputMemory w⟩ : Config Register (Label L)) := by
  unfold initList
  congr 1
  funext k
  change Register at k
  fin_cases k <;> rfl

private theorem final_cfg {L : Type} [Fintype L] (code : Program L) (w : Word) :
    haltList (machine code 0 1 .copy) w = (⟨none, none, update empty 1 w⟩ : Config Register (Label L)) := by
  unfold haltList
  congr 1
  funext k
  change Register at k
  fin_cases k <;> rfl

private theorem retaining {L : Type} [Fintype L] (entry : L)
    (body : L → Instruction Register (Label L)) (p : Polynomial Nat) (f : Word → Word)
    (run : ∀ w, ∃ (s : Register → Word) (r : Option Bool),
      s 0 = w ∧ s 1 = f w ∧ Runs (wrapped entry body) ⟨some (.body entry), none, bodyMemory w⟩
        ⟨some (.clear 0), r, s⟩ (p.eval w.length)) :
    RetainingTime f := by
  let code := wrapped entry body
  classical
  apply words_polyTime_of_runs code 0 1 .copy
    (C 47 * X + C 13 * p + C 49)
  intro w
  have hcopy : ExactRuns code ⟨some .copy, none, inputMemory w⟩
      ⟨some (.body entry), none, bodyMemory w⟩ (3 * (w.length + 1)) := by
    simpa [bodyMemory, inputMemory, empty, Function.update_of_ne (show (2 : Register) ≠ 0 by decide)] using
      copyTime code 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) .copy .restore .deliver (.body entry)
      rfl rfl rfl (inputMemory w) rfl rfl none
  obtain ⟨s, r, hs0, hs1, hbody⟩ := run w
  have preRun := (hcopy.bounded le_rfl).append hbody
  let b := w.length + 2 * (3 * (w.length + 1) + (p.eval w.length))
  have hsize (k : Register) : (s k).length ≤ b := by
    have h := Runs.stackLength_le preRun k
    have hi : (inputMemory w k).length ≤ w.length := by
      by_cases hk : k = 0
      · subst k
        simp [inputMemory]
      · simp [inputMemory, empty, Function.update_of_ne hk]
    exact h.trans (Nat.add_le_add_right hi _)
  have hclears : clears code .retain clearPath := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨r', hclear⟩ := clearTime code .retain clearPath hclears s r b hsize
  let cleared := update (inputMemory w) 1 (f w)
  have hmem : (fun k => if k ∈ (clearPath (L := L)).map Prod.snd then [] else s k) = cleared := by
    funext k
    fin_cases k <;> first | exact hs0 | exact hs1 | rfl
  change Runs code ⟨some (.clear 0), r, s⟩
    ⟨some .retain, r', fun k => if k ∈ (clearPath (L := L)).map Prod.snd then [] else s k⟩
    (6 * (b + 1)) at hclear
  rw [hmem] at hclear
  have hret : ExactRuns code ⟨some .retain, r', cleared⟩
      ⟨some .stop, none, update empty 1 (separatePair (w, f w))⟩
      (2 * w.length + 3) := by
    have h := finishRetainingTime code 0 2 1 (by decide) (by decide) (by decide)
      .retain .reverse .tag .stop rfl rfl rfl cleared r' rfl
    have he : update (update cleared 0 []) 1 (separatePair (w, f w)) =
        update empty 1 (separatePair (w, f w)) := by
      funext k
      fin_cases k <;> rfl
    change ExactRuns code _ ⟨some .stop, none,
      update (update cleared 0 []) 1 (separatePair (w, f w))⟩ _ at h
    rwa [he] at h
  have hstop : Runs code ⟨some .stop, none, update empty 1 (separatePair (w, f w))⟩
      ⟨none, none, update empty 1 (separatePair (w, f w))⟩ 1 := by
    apply Runs.one
    rfl
  rw [initial_cfg, final_cfg]
  refine ((((preRun.append hclear).append (hret.bounded le_rfl)).append hstop).mono ?_)
  simp [b, Nat.mul_add]
  omega

end WordPrimitive

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word readUnary unpairWords splitPrefix)
open Function (update)
open Turing

namespace WordPrimitive

open private readUnary_exact splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem unary_length {w rest : Word} {n : Nat} (h : readUnary w = some (n, rest)) :
    w.length = n + 1 + rest.length := by
  simp [readUnary_exact.mp h, TimeModelSpec.unary]
  omega

private def payloadFinish {K L : Type} [DecidableEq K]
    (s : K → Word) (source counter buffer : K) (done reject : L) (w : Word) :
    Config K L :=
  match readUnary w with
  | none => ⟨some reject, none, update (update s counter (List.replicate w.length true)) source []⟩
  | some (n, tail) =>
    match splitPrefix n tail with
    | none =>
      ⟨some reject, none, update (update (update s counter
        (List.replicate (n - (tail.length + 1)) true)) source []) buffer (tail.reverse ++ s buffer)⟩
    | some (x, rest) =>
      ⟨some done, none, update (update (update s counter []) source rest) buffer (x.reverse ++ s buffer)⟩

private theorem payload_runs {K L : Type} [DecidableEq K]
    (code : L → Instruction K L) (source counter buffer : K)
    (hsc : source ≠ counter) (hsb : source ≠ buffer) (hcb : counter ≠ buffer)
    (read increment loop take putFalse putTrue done reject : L)
    (hread : code read = .pop source (unaryNext increment loop reject))
    (hinc : code increment = .push counter true read)
    (hloop : code loop = .pop counter (fun b => if b.isSome then take else done))
    (htake : code take = .pop source (unaryNext putTrue putFalse reject))
    (hfalse : code putFalse = .push buffer false loop)
    (htrue : code putTrue = .push buffer true loop)
    (s : K → Word) (r : Option Bool) (w : Word) (hc : s counter = []) :
    Runs code ⟨some read, r, update s source w⟩
      (payloadFinish s source counter buffer done reject w) (5 * w.length + 2) := by
  have readRun := readUnary_runs code source counter hsc read increment loop reject hread hinc s r w
  cases hu : readUnary w with
  | none =>
    refine (show Runs _ _ _ (2 * w.length + 1) from ?_).mono (by omega)
    simpa [hu, hc, payloadFinish] using readRun
  | some p =>
    obtain ⟨n, tail⟩ := p
    have splitRun := splitPrefix_runs code source counter buffer hsc hsb hcb loop take putFalse putTrue
      done reject hloop htake hfalse htrue s (some false) n tail
    have readRun' : Runs code ⟨some read, r, update s source w⟩
        ⟨some loop, some false, update (update s counter (List.replicate n true)) source tail⟩
        (2 * w.length + 1) := by simpa [hu, hc] using readRun
    have hs (m : Nat) (rest : Word) :
        update (update (update s counter (List.replicate m true)) source rest) buffer (s buffer) =
        update (update s counter (List.replicate m true)) source rest := by
      let t := update (update s counter (List.replicate m true)) source rest
      have ht : t buffer = s buffer := by
        simp only [t, Function.update_of_ne hsb.symm, Function.update_of_ne hcb.symm]
      simpa only [ht] using Function.update_eq_self buffer t
    have hsize := unary_length hu
    cases hp : splitPrefix n tail with
    | none =>
      simp only [hp, hs] at splitRun
      simpa [payloadFinish, hu, hp] using
        (readRun'.append splitRun).mono (m := 5 * w.length + 2) (by omega)
    | some p =>
      obtain ⟨x, rest⟩ := p
      simp only [hp, hs, List.replicate_zero] at splitRun
      simpa [payloadFinish, hu, hp] using
        (readRun'.append splitRun).mono (m := 5 * w.length + 2) (by omega)

private inductive CompareLabel
  | wordRead | wordInc | wordLoop | wordTake | wordPut (b : Bool) | wordForward
  | firstRead | firstInc | secondRead | secondInc | identifierEnd
  | compare | compareRight (b : Option Bool)
  | low (order : Ordering) | high (order : Ordering) | accept
  deriving Fintype

private def cmpBody (identifier : Bool) : CompareLabel → Instruction Register (Label CompareLabel)
  | .wordRead => .pop 2 (unaryNext (.body .wordInc) (.body .wordLoop) (.clear 0))
  | .wordInc => .push 3 true (.body .wordRead)
  | .wordLoop => .pop 3 (fun b => if b.isSome then .body .wordTake else .body .wordForward)
  | .wordTake => .pop 2 (unaryNext (.body (.wordPut true)) (.body (.wordPut false)) (.clear 0))
  | .wordPut b => .push 4 b (.body .wordLoop)
  | .wordForward => .transfer 4 5 (by decide) (.body .compare)
  | .firstRead => .pop 2 (unaryNext (.body .firstInc) (.body .secondRead) (.clear 0))
  | .firstInc => .push 5 true (.body .firstRead)
  | .secondRead => .pop 2 (unaryNext (.body .secondInc) (.body .identifierEnd) (.clear 0))
  | .secondInc => .push 6 true (.body .secondRead)
  | .identifierEnd => .pop 2 (fun b => if b.isSome then .clear 0 else .body .compare)
  | .compare => .pop 5 (fun b => .body (.compareRight b))
  | .compareRight b => .pop (if identifier then 6 else 2)
      (compareNext (.body .compare) (fun o => .body (.low o)) b)
  | .low o => .push 1 (o == .eq) (.body (.high o))
  | .high o => .push 1 (o == .gt) (.body .accept)
  | .accept => .push 1 true (.clear 0)

private def cmpCode (identifier : Bool) : Program CompareLabel :=
  wrapped (if identifier then .firstRead else .wordRead) (cmpBody identifier)

private theorem emitOrder (identifier : Bool) (s : Register → Word) (r : Option Bool)
    (o : Ordering) (hs : s 1 = []) :
    Runs (cmpCode identifier) ⟨some (.body (.low o)), r, s⟩
      ⟨some (.clear 0), r, update s 1 (reply (some (orderCode o)))⟩ 3 := by
  let s₁ := update s 1 [o == .eq]
  let s₂ := update s 1 [o == .gt, o == .eq]
  have h1 : Runs (cmpCode identifier) ⟨some (.body (.low o)), r, s⟩ ⟨some (.body (.high o)), r, s₁⟩ 1 := by
    apply Runs.one
    simp [compile, cmpCode, wrapped, cmpBody, s₁, hs]
  have h2 : Runs (cmpCode identifier) ⟨some (.body (.high o)), r, s₁⟩ ⟨some (.body .accept), r, s₂⟩ 1 := by
    apply Runs.one
    simp [compile, cmpCode, wrapped, cmpBody, s₁, s₂, Function.update_idem]
  have h3 : Runs (cmpCode identifier) ⟨some (.body .accept), r, s₂⟩
      ⟨some (.clear 0), r, update s 1 (reply (some (orderCode o)))⟩ 1 := by
    apply Runs.one
    cases o <;> simp [compile, cmpCode, wrapped, cmpBody, s₂, Function.update_idem, orderCode, reply]
  exact (h1.append h2).append h3

private theorem compare_finish (identifier : Bool) (s : Register → Word) (r : Option Bool)
    (hs : s 1 = []) :
    let right : Register := if identifier then 6 else 2
    ∃ (t : Register → Word) (r' : Option Bool), t 0 = s 0 ∧
      t 1 = reply (some (orderCode (compare (s 5) (s right)))) ∧
      Runs (cmpCode identifier) ⟨some (.body .compare), r, s⟩ ⟨some (.clear 0), r', t⟩
        (2 * (s 5).length + 5) := by
  let right : Register := if identifier then 6 else 2
  have hn : (5 : Register) ≠ right := by cases identifier <;> decide
  have h0 : (0 : Register) ≠ right := by cases identifier <;> decide
  have h1 : (1 : Register) ≠ right := by cases identifier <;> decide
  have h := compare_runs (cmpCode identifier) 5 right hn (.body .compare)
    (fun b => .body (.compareRight b)) (fun o => .body (.low o)) rfl (fun _ => rfl)
    s r (s 5) (s right)
  simp only [Function.update_eq_self] at h
  obtain ⟨x, y, r', hr⟩ := h
  let mid := update (update s 5 x) right y
  have hs' : mid 1 = [] := by
    simpa only [mid, Function.update_of_ne h1, Function.update_of_ne (show (1 : Register) ≠ 5 by decide)] using hs
  have he := emitOrder identifier mid r' (compare (s 5) (s right)) hs'
  refine ⟨_, r', ?_, Function.update_self .., (hr.append he).mono (by omega)⟩
  simp only [mid, Function.update_of_ne (show (0 : Register) ≠ 1 by decide),
    Function.update_of_ne h0, Function.update_of_ne (show (0 : Register) ≠ 5 by decide)]

private theorem word_compare_time : CompareWordsTime := by
  unfold CompareWordsTime
  apply retaining .wordRead (cmpBody false) (Polynomial.C 8 * Polynomial.X + Polynomial.C 8)
  intro w
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let s := inputMemory w
  have step := payload_runs (cmpCode false) 2 3 4 (by decide) (by decide) (by decide)
    (.body .wordRead) (.body .wordInc) (.body .wordLoop) (.body .wordTake)
    (.body (.wordPut false)) (.body (.wordPut true)) (.body .wordForward) (.clear 0)
    rfl rfl rfl rfl rfl rfl s none w rfl
  have hs4 : s 4 = [] := rfl
  cases hu : readUnary w with
  | none =>
    let t := update (update s 3 (List.replicate w.length true)) 2 []
    refine ⟨t, none, rfl, ?_, ?_⟩
    · simp [compareWords, TimeModelSpec.unpairWords, hu, reply]
      rfl
    · simp only [payloadFinish, hu] at step
      exact step.mono (m := 8 * w.length + 8) (by omega)
  | some result =>
    obtain ⟨n, tail⟩ := result
    cases hp : splitPrefix n tail with
    | none =>
      let t := update (update (update s 3 (List.replicate (n - (tail.length + 1)) true)) 2 []) 4 tail.reverse
      refine ⟨t, none, rfl, ?_, ?_⟩
      · simp [compareWords, TimeModelSpec.unpairWords, hu, hp, reply]
        rfl
      · simp only [payloadFinish, hu, hp, hs4, List.append_nil] at step
        exact step.mono (m := 8 * w.length + 8) (by omega)
    | some result =>
      obtain ⟨x, rest⟩ := result
      let t := update (update (update s 3 []) 2 rest) 4 x.reverse
      let u := update (update t 4 []) 5 x
      have t₄ : t 4 = x.reverse := rfl
      have t₅ : t 5 = [] := rfl
      have move := transfer_runs (cmpCode false) (.body .wordForward) (.body .compare)
        4 5 (by decide) rfl t none
      rw [t₄, t₅, List.length_reverse, List.reverse_reverse, List.append_nil] at move
      obtain ⟨v, r, h₀, h₁, finish⟩ := compare_finish false u none rfl
      change v 0 = w at h₀
      change v 1 = reply (some (orderCode (compare x rest))) at h₁
      change Runs _ _ _ (2 * x.length + 5) at finish
      simp only [payloadFinish, hu, hp, hs4, List.append_nil] at step
      have size : x.length ≤ w.length := by
        have hₙ := unary_length hu
        have hx := (splitPrefix_exact.mp hp).1
        omega
      refine ⟨v, r, h₀, ?_, ((step.append (move.bounded le_rfl)).append finish).mono (by omega)⟩
      simpa [compareWords, TimeModelSpec.unpairWords, hu, hp] using h₁

private theorem compare_unary (i j : Nat) :
    compare (List.replicate i true) (List.replicate j true) = compare i j := by
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change compare (List.replicate i true) (List.replicate j true) = compare (i + 1) (j + 1)
      rw [ih]
      simp [Nat.compare_eq_ite_lt]

private theorem identifier_compare_time : CompareIdentifiersTime := by
  unfold CompareIdentifiersTime
  apply retaining .firstRead (cmpBody true) (Polynomial.C 6 * Polynomial.X + Polynomial.C 10)
  intro w
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let s := inputMemory w
  have first := readUnary_runs (cmpCode true) 2 5 (by decide) (.body .firstRead) (.body .firstInc)
    (.body .secondRead) (.clear 0) rfl rfl s none w
  have hs5 : s 5 = [] := rfl
  cases hu : readUnary w with
  | none =>
    let t := update (update s 5 (List.replicate w.length true)) 2 []
    refine ⟨t, none, rfl, ?_, ?_⟩
    · simp [compareIdentifiers, hu, reply]
      rfl
    · simp only [hu, hs5, List.append_nil] at first
      exact first.mono (m := 6 * w.length + 10) (by omega)
  | some result =>
    obtain ⟨i, tail⟩ := result
    let t := update s 5 (List.replicate i true)
    have first' : Runs (cmpCode true) ⟨some (.body .firstRead), none, bodyMemory w⟩
        ⟨some (.body .secondRead), some false, update t 2 tail⟩ (2 * w.length + 1) := by
      change Runs (cmpCode true) ⟨some (.body .firstRead), none, update s 2 w⟩ ⟨some (.body .secondRead), some false,
        update (update s 5 (List.replicate i true)) 2 tail⟩ _
      simpa only [hu, hs5, List.append_nil] using first
    have second := readUnary_runs (cmpCode true) 2 6 (by decide) (.body .secondRead) (.body .secondInc)
      (.body .identifierEnd) (.clear 0) rfl rfl t (some false) tail
    have hlen := unary_length hu
    have ht6 : t 6 = [] := rfl
    cases hj : readUnary tail with
    | none =>
      let u := update (update t 6 (List.replicate tail.length true)) 2 []
      refine ⟨u, none, rfl, ?_, ?_⟩
      · simp [compareIdentifiers, hu, hj, reply]
        rfl
      · simp only [hj, ht6, List.append_nil] at second
        exact (first'.append second).mono (m := 6 * w.length + 10) (by omega)
    | some result =>
      obtain ⟨j, rest⟩ := result
      let u := update t 6 (List.replicate j true)
      have second' : Runs (cmpCode true) ⟨some (.body .secondRead), some false, update t 2 tail⟩
          ⟨some (.body .identifierEnd), some false, update u 2 rest⟩ (2 * tail.length + 1) := by
        simpa only [hj, ht6, List.append_nil] using second
      cases rest with
      | nil =>
        have check : Runs (cmpCode true) ⟨some (.body .identifierEnd), some false, update u 2 []⟩
            ⟨some (.body .compare), none, update u 2 []⟩ 1 := by
          apply Runs.one
          simp [compile, cmpCode, wrapped, cmpBody]
        obtain ⟨v, r, h₀, h₁, finish⟩ := compare_finish true (update u 2 []) none rfl
        change v 0 = w at h₀
        change v 1 = reply (some (orderCode (compare (List.replicate i true) (List.replicate j true)))) at h₁
        rw [compare_unary] at h₁
        change Runs _ _ _ (2 * (List.replicate i true).length + 5) at finish
        rw [List.length_replicate] at finish
        refine ⟨v, r, h₀, ?_, (((first'.append second').append check).append finish).mono (by omega)⟩
        simpa [compareIdentifiers, hu, hj] using h₁
      | cons b rest =>
        have check : Runs (cmpCode true) ⟨some (.body .identifierEnd), some false, update u 2 (b :: rest)⟩
            ⟨some (.clear 0), some b, update u 2 rest⟩ 1 := by
          apply Runs.one
          simp [compile, cmpCode, wrapped, cmpBody, Function.update_idem]
        refine ⟨update u 2 rest, some b, rfl, ?_, ((first'.append second').append check).mono (by omega)⟩
        simp [compareIdentifiers, hu, hj, reply]
        rfl

end WordPrimitive

theorem compareWordsTime : CompareWordsTime := WordPrimitive.word_compare_time

theorem compareIdentifiersTime : CompareIdentifiersTime := WordPrimitive.identifier_compare_time

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScansSpec

open TimeModelSpec (Word readUnary readList splitPrefix unpairWords)
open Function (update)

variable {K Label : Type} [DecidableEq K]

private def readBit : Word → Option (Bool × Word)
  | [] => none
  | b :: bits => some (b, bits)

private theorem bitList_eq_split (n : Nat) (w : Word) :
    readList readBit n w = splitPrefix n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons b bits =>
      simp only [readList, readBit, ih, splitPrefix]
      change (splitPrefix n bits).bind _ = _
      cases splitPrefix n bits <;> rfl

private theorem bit_scans (code : Label → Instruction K Label) (source : K)
    (entry done reject : Label)
    (hentry : code entry = .pop source (fun b => if b.isSome then done else reject)) :
    Scans code source ∅ entry done reject readBit 1 := by
  intro stk reg input _
  cases input with
  | nil =>
    refine ⟨⟨some reject, none, update stk source []⟩, rfl, ?_, ?_⟩
    · intro k hk _
      exact Function.update_of_ne hk _ _
    · apply Runs.one
      simp [compile, hentry]
  | cons bit rest =>
    refine ⟨by simp, some bit, ?_⟩
    have hsub : (bit :: rest).length - rest.length = 1 := by simp
    simp only [hsub, Nat.mul_one]
    apply Runs.one
    simp [compile, hentry, Function.update_idem]

/-- Consume a length-delimited record. On success both the suffix and
all unrelated stacks are preserved. -/
theorem scansRecord (code : Label → Instruction K Label) (source length : K)
    (hsl : source ≠ length)
    (entry inc loop read done reject : Label)
    (hentry : code entry = .pop source (unaryNext inc loop reject))
    (hinc : code inc = .push length true entry)
    (hloop : code loop = .pop length (fun b => if b.isSome then read else done))
    (hread : code read = .pop source (fun b => if b.isSome then loop else reject)) :
    Scans code source {length} entry done reject unpairWords 4 := by
  have hscan := scans_counted code source length hsl ∅ (by simp) entry inc loop read done reject
    readBit 1 hentry hinc hloop (bit_scans code source read loop reject hread)
  have reader : readCountedWith readBit = unpairWords := by
    funext w
    cases h : readUnary w with
    | none => simp [readCountedWith, TimeModelSpec.unpairWords, h]
    | some p =>
      obtain ⟨n, bits⟩ := p
      simpa [readCountedWith, TimeModelSpec.unpairWords, h] using bitList_eq_split n bits
  simpa [reader] using hscan

/-- Validate the entire counted list of length-delimited words. The
source and two counters are empty on success. On failure, the caller
can clear these three stacks while preserving all other stacks. -/
theorem validateCountedWords (code : Label → Instruction K Label)
    (source count length : K) (hsc : source ≠ count)
    (hsl : source ≠ length) (hcl : count ≠ length)
    (entry countInc listLoop record lengthInc lengthLoop read check done reject : Label)
    (hentry : code entry = .pop source (unaryNext countInc listLoop reject))
    (hcountInc : code countInc = .push count true entry)
    (hlistLoop : code listLoop = .pop count (fun b => if b.isSome then record else check))
    (hrecord : code record = .pop source (unaryNext lengthInc lengthLoop reject))
    (hlengthInc : code lengthInc = .push length true record)
    (hlengthLoop : code lengthLoop = .pop length (fun b => if b.isSome then read else listLoop))
    (hread : code read = .pop source (fun b => if b.isSome then lengthLoop else reject))
    (hcheck : code check = .pop source (fun b => if b.isSome then reject else done))
    (stk : K → Word) (reg : Option Bool) (input : Word) (hc : stk count = []) (hl : stk length = []) :
    match readWhole input with
    | some _ =>
        Runs code ⟨some entry, reg, update stk source input⟩
          ⟨some done, none, update stk source []⟩ (7 * (input.length + 1))
    | none => ∃ result : Config K Label, result.l = some reject ∧
        (∀ k, k ≠ source → k ≠ count → k ≠ length → result.stk k = stk k) ∧
        Runs code ⟨some entry, reg, update stk source input⟩ result (7 * (input.length + 1)) := by
  have hscan := scans_counted code source count hsc {length} (by simpa)
    entry countInc listLoop record check reject unpairWords 4 hentry hcountInc hlistLoop
    (scansRecord code source length hsl record lengthInc lengthLoop read listLoop reject
      hrecord hlengthInc hlengthLoop hread)
  have hclear : ∀ k ∈ insert count ({length} : Finset K), stk k = [] := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hc
    · exact hl
  have hscan := hscan stk reg input hclear
  have hcounted : readCountedWith unpairWords input = readCounted input := rfl
  rw [hcounted] at hscan
  cases h : readCounted input with
  | none =>
    rw [h] at hscan
    obtain ⟨out, hlabel, hkeep, hr⟩ := hscan
    simp only [readWhole, h]
    refine ⟨out, hlabel, ?_, hr⟩
    intro k hs hc' hl'
    exact hkeep k hs (by simp [hc', hl'])
  | some p =>
    obtain ⟨xs, rest⟩ := p
    rw [h] at hscan
    obtain ⟨hlen, r', hr⟩ := hscan
    cases rest with
    | nil =>
      simp only [readWhole, h]
      have htest : Runs code ⟨some check, r', update stk source []⟩
          ⟨some done, none, update stk source []⟩ 1 := by
        apply Runs.one
        simp [compile, hcheck]
      exact (hr.append htest).mono (by simp only [List.length_nil, Nat.sub_zero]; omega)
    | cons b bits =>
      simp only [readWhole, h]
      have htest : Runs code ⟨some check, r', update stk source (b :: bits)⟩
          ⟨some reject, some b, update stk source bits⟩ 1 := by
        apply Runs.one
        simp [compile, hcheck, Function.update_idem]
      refine ⟨_, rfl, fun k hs _ _ => Function.update_of_ne hs _ _, (hr.append htest).mono ?_⟩
      omega

end TopicsUA.CSP.FrameWordScansSpec

namespace TopicsUA.CSP.FrameWordScansSpec.Scoped

open Turing
open Function (update)

variable {K Label Caller R : Type} [DecidableEq K]

private theorem updateBoolean (tm : FinTM2) (ls : ∀ k, List (tm.Γ k))
    (rs : K → List Bool) (k : K) (value : List Bool) :
    update (stackContents tm ls rs) (.inr k) value = stackContents tm ls (update rs k value) := by
  funext i
  cases i with
  | inl i =>
    rw [Function.update_of_ne (Sum.inl_ne_inr : (Sum.inl i : tm.K ⊕ K) ≠ Sum.inr k)]
    rfl
  | inr i =>
    obtain rfl | h := eq_or_ne i k
    · rw [Function.update_self, stackContents_inr, Function.update_self]
    · have hs : (Sum.inr i : tm.K ⊕ K) ≠ .inr k := fun he => h (Sum.inr.inj he)
      rw [Function.update_of_ne hs, stackContents_inr, stackContents_inr, Function.update_of_ne h]

private theorem liftBoolean_stepAux (tm : FinTM2) (route : Label → Phase tm.Λ Caller)
    (q : TM2.Stmt (fun _ : K => Bool) Label (Option Bool)) (ls : ∀ k, List (tm.Γ k))
    (rs : K → List Bool) (s : tm.σ) (r : R) (b : Option Bool) :
    TM2.stepAux (liftBoolean tm route q) (s, r, b) (stackContents tm ls rs) =
      liftBooleanConfiguration tm route ls s r (TM2.stepAux q b rs) := by
  induction q generalizing rs b with
  | push k f q ih => simpa only [liftBoolean, TM2.stepAux, stackContents_inr, updateBoolean] using ih _ _
  | pop k f q ih => simpa only [liftBoolean, TM2.stepAux, stackContents_inr, updateBoolean] using ih _ _
  | peek k f q ih => simpa only [liftBoolean, TM2.stepAux, stackContents_inr] using ih _ _
  | load f q ih => simpa only [liftBoolean, TM2.stepAux] using ih _ _
  | branch f q q' ih ih' =>
    cases hf : f b
    · simpa [liftBoolean, hf] using ih' rs b
    · simpa [liftBoolean, hf] using ih rs b
  | goto f => rfl
  | halt => rfl

private theorem liftBoolean_runs (tm : FinTM2)
    (code : Label → Instruction K Label)
    (host : Phase tm.Λ Caller → Statement tm (fun _ : K => Bool) Caller R)
    (route : Label → Phase tm.Λ Caller)
    (hcode : ∀ l, code l ≠ .stop → host (route l) = liftBoolean tm route (compile code l))
    (ls : ∀ k, List (tm.Γ k)) (s : tm.σ) (r : R)
    {start finish : Config K Label} {n : Nat}
    (hf : finish.l.isSome = true)
    (h : (flip Option.bind (TM2.step (compile code)))^[n] (some start) = some finish) :
    (flip Option.bind (TM2.step host))^[n]
      (some (liftBooleanConfiguration tm route ls s r start)) =
      some (liftBooleanConfiguration tm route ls s r finish) := by
  induction n generalizing start with
  | zero =>
    have he : start = finish := Option.some.inj h
    subst finish
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨l, b, rs⟩ := start
    cases l with
    | none =>
      change (flip Option.bind (TM2.step (compile code)))^[n] none = some finish at h
      rw [iterate_none] at h
      contradiction
    | some l =>
      by_cases hstop : code l = .stop
      · let stopped : Config K Label := ⟨none, none, rs⟩
        change (flip Option.bind (TM2.step (compile code)))^[n]
          (some (TM2.stepAux (compile code l) b rs)) = some finish at h
        have hnext : TM2.stepAux (compile code l) b rs = stopped := by simp [compile, hstop, stopped]
        rw [hnext] at h
        cases n with
        | zero =>
          have he : stopped = finish := Option.some.inj h
          simp [← he, stopped] at hf
        | succ n =>
          rw [Function.iterate_succ_apply] at h
          change (flip Option.bind (TM2.step (compile code)))^[n] none = some finish at h
          rw [iterate_none] at h
          contradiction
      · let after : Config K Label := TM2.stepAux (compile code l) b rs
        change (flip Option.bind (TM2.step (compile code)))^[n] (some after) = some finish at h
        rw [show (flip Option.bind (TM2.step host))
            (some (liftBooleanConfiguration tm route ls s r ⟨some l, b, rs⟩)) =
            some (liftBooleanConfiguration tm route ls s r after) by
          change some (TM2.stepAux (host (route l)) (s, r, b) (stackContents tm ls rs)) = _
          rw [hcode l hstop]
          exact congrArg some (liftBoolean_stepAux tm route _ ls rs s r b)]
        exact ih h

theorem boolean_simulation : BooleanSimulation := by
  intro tm K Label Caller R eqK code host route hcode ls s r start finish time hf h
  obtain ⟨h⟩ := h
  exact ⟨⟨⟨h.steps, liftBoolean_runs tm code host route hcode ls s r hf h.evals_in_steps⟩,
    h.steps_le_m⟩⟩

end TopicsUA.CSP.FrameWordScansSpec.Scoped

namespace TopicsUA.CSP.FrameWordScans

theorem scopedBooleanSimulation : FrameWordScansSpec.Scoped.BooleanSimulation :=
  FrameWordScansSpec.Scoped.boolean_simulation

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word readUnary readList splitPrefix)
open Function (update)
open Turing
open Polynomial (C X)

namespace WordPrimitive

open private splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private inductive Visit
  | skip | capture | retained
  deriving DecidableEq

private instance : Fintype Visit where
  elems := {.skip, .capture, .retained}
  complete x := by cases x <;> simp

private inductive AccessLabel
  | indexRead | indexInc | countRead | countInc
  | loop (found : Bool) | choose
  | recordRead (mode : Visit) | recordInc (mode : Visit)
  | recordLoop (mode : Visit) | recordTake (mode : Visit)
  | recordPut (mode : Visit) (b : Bool) | recordEnd (mode : Visit)
  | endCheck (found : Bool) | reverseSelected | emitSelected | succeeded
  deriving Fintype

private def accessBody : AccessLabel → Instruction Register (Label AccessLabel)
  | .indexRead => .pop 2 (unaryNext (.body .indexInc) (.body .countRead) (.clear 0))
  | .indexInc => .push 5 true (.body .indexRead)
  | .countRead => .pop 2 (unaryNext (.body .countInc) (.body (.loop false)) (.clear 0))
  | .countInc => .push 6 true (.body .countRead)
  | .loop found => .pop 6 (fun b =>
    if b.isSome then
      if found then .body (.recordRead .retained) else .body .choose
    else .body (.endCheck found))
  | .choose => .pop 5 (fun b => if b.isSome then .body (.recordRead .skip) else .body (.recordRead .capture))
  | .recordRead m => .pop 2
      (unaryNext (.body (.recordInc m)) (.body (.recordLoop m)) (.clear 0))
  | .recordInc m => .push 3 true (.body (.recordRead m))
  | .recordLoop m => .pop 3 (fun b => if b.isSome then .body (.recordTake m) else .body (.recordEnd m))
  | .recordTake m => .pop 2
      (unaryNext (.body (.recordPut m true)) (.body (.recordPut m false)) (.clear 0))
  | .recordPut m b => .push 4 b (.body (.recordLoop m))
  | .recordEnd .skip => .discard 4 (.body (.loop false))
  | .recordEnd .capture => .transfer 4 7 (by decide) (.body (.loop true))
  | .recordEnd .retained => .discard 4 (.body (.loop true))
  | .endCheck found => .pop 2 (fun b => if found && b.isNone then .body .reverseSelected else .clear 0)
  | .reverseSelected => .transfer 7 4 (by decide) (.body .emitSelected)
  | .emitSelected => .transfer 4 1 (by decide) (.body .succeeded)
  | .succeeded => .push 1 true (.clear 0)

private def accessCode : Program AccessLabel := wrapped .indexRead accessBody

/-- The cursor is a unary ordinal until the requested record is found. Afterwards it
stores the selected payload while the machine validates the rest of the list. -/
private abbrev Cursor := Nat ⊕ Word

private def cursorIndex : Cursor → Nat
  | .inl i => i
  | .inr _ => 0

private def cursorValue : Cursor → Word
  | .inl _ => []
  | .inr x => x

private def found : Cursor → Bool
  | .inl _ => false
  | .inr _ => true

private def visitMode : Cursor → Visit
  | .inl 0 => .capture
  | .inl (_ + 1) => .skip
  | .inr _ => .retained

private def visitCursor : Cursor → Cursor
  | .inl (i + 1) => .inl i
  | q => q

private def advance (q : Cursor) (x : Word) : Cursor :=
  match q with
  | .inl 0 => .inr x
  | .inl (i + 1) => .inl i
  | .inr y => .inr y

private def accessMemory (arg : Word) (q : Cursor) (n : Nat) (rest : Word) : Register → Word :=
  update (update (update (update (inputMemory arg) 5 (List.replicate (cursorIndex q) true))
    6 (List.replicate n true)) 7 (cursorValue q)) 2 rest

private def listAnswer (q : Cursor) (xs : List Word) (rest : Word) : Option Word :=
  match rest with
  | [] => match q with
    | .inl i => xs[i]?
    | .inr x => some x
  | _ :: _ => none

private def answer (q : Cursor) (n : Nat) (w : Word) : Option Word :=
  (readList TimeModelSpec.unpairWords n w).bind fun (xs, rest) => listAnswer q xs rest

private theorem answer_succ {q : Cursor} {n : Nat} {w x rest : Word}
    (h : TimeModelSpec.unpairWords w = some (x, rest)) :
    answer q (n + 1) w = answer (advance q x) n rest := by
  simp only [answer, readList, h, Option.bind_eq_bind, Option.bind_some]
  cases htail : readList TimeModelSpec.unpairWords n rest with
  | none => rfl
  | some p =>
    obtain ⟨xs, tail⟩ := p
    cases tail with
    | cons b tail => rfl
    | nil =>
      cases q with
      | inr x => rfl
      | inl i => cases i <;> rfl

private theorem route_record (arg w : Word) (q : Cursor) (n : Nat) (r : Option Bool) :
    ∃ r', Runs accessCode ⟨some (.body (.loop (found q))), r, accessMemory arg q (n + 1) w⟩
      ⟨some (.body (.recordRead (visitMode q))), r', accessMemory arg (visitCursor q) n w⟩ 2 := by
  have popCounter (q : Cursor) :
      update (accessMemory arg q (n + 1) w) 6 (List.replicate n true) = accessMemory arg q n w := by
    funext k
    fin_cases k <;> rfl
  cases q with
  | inr x =>
    have step : Runs accessCode ⟨some (.body (.loop true)), r, accessMemory arg (.inr x) (n + 1) w⟩
        ⟨some (.body (.recordRead .retained)), some true, accessMemory arg (.inr x) n w⟩ 1 := by
      apply Runs.one
      change some (⟨some (.body (.recordRead .retained)), some true,
        update (accessMemory arg (.inr x) (n + 1) w) 6 (List.replicate n true)⟩ :
        Config Register (Label AccessLabel)) = _
      rw [popCounter]
    exact ⟨some true, step.mono (by decide)⟩
  | inl i =>
    have first : Runs accessCode ⟨some (.body (.loop false)), r, accessMemory arg (.inl i) (n + 1) w⟩
        ⟨some (.body .choose), some true, accessMemory arg (.inl i) n w⟩ 1 := by
      apply Runs.one
      change some (⟨some (.body .choose), some true,
        update (accessMemory arg (.inl i) (n + 1) w) 6 (List.replicate n true)⟩ :
        Config Register (Label AccessLabel)) = _
      rw [popCounter]
    cases i with
    | zero =>
      have step : Runs accessCode ⟨some (.body .choose), some true, accessMemory arg (.inl 0) n w⟩
          ⟨some (.body (.recordRead .capture)), none, accessMemory arg (.inl 0) n w⟩ 1 := by
        apply Runs.one
        have h : accessMemory arg (.inl 0) n w 5 = [] := rfl
        simp [compile, accessCode, wrapped, accessBody, h]
      exact ⟨none, first.append step⟩
    | succ i =>
      have step : Runs accessCode ⟨some (.body .choose), some true, accessMemory arg (.inl (i + 1)) n w⟩
          ⟨some (.body (.recordRead .skip)), some true, accessMemory arg (.inl i) n w⟩ 1 := by
        apply Runs.one
        have e : update (accessMemory arg (.inl (i + 1)) n w) 5 (List.replicate i true) =
            accessMemory arg (.inl i) n w := by
          funext k
          fin_cases k <;> rfl
        change some (⟨some (.body (.recordRead .skip)), some true,
          update (accessMemory arg (.inl (i + 1)) n w) 5 (List.replicate i true)⟩ :
          Config Register (Label AccessLabel)) = _
        rw [e]
      exact ⟨some true, first.append step⟩

private theorem visit_record (arg w : Word) (q : Cursor) (n : Nat) (r : Option Bool) :
    match TimeModelSpec.unpairWords w with
    | none => ∃ t r', t 0 = arg ∧ t 1 = [] ∧
        Runs accessCode ⟨some (.body (.loop (found q))), r, accessMemory arg q (n + 1) w⟩
          ⟨some (.clear 0), r', t⟩ (6 * w.length + 5)
    | some (x, rest) => ∃ r', Runs accessCode
        ⟨some (.body (.loop (found q))), r, accessMemory arg q (n + 1) w⟩
        ⟨some (.body (.loop (found (advance q x)))), r', accessMemory arg (advance q x) n rest⟩
        (6 * w.length + 5) := by
  obtain ⟨r', route⟩ := route_record arg w q n r
  let m := visitMode q
  let s := accessMemory arg (visitCursor q) n []
  have hs : update s 2 w = accessMemory arg (visitCursor q) n w := by
    exact Function.update_idem ..
  have read := payload_runs accessCode 2 3 4 (by decide) (by decide) (by decide)
    (.body (.recordRead m)) (.body (.recordInc m)) (.body (.recordLoop m)) (.body (.recordTake m))
    (.body (.recordPut m false)) (.body (.recordPut m true)) (.body (.recordEnd m)) (.clear 0)
    rfl rfl rfl rfl rfl rfl s r' w rfl
  rw [hs] at read
  cases hu : readUnary w with
  | none =>
    let t := update (update s 3 (List.replicate w.length true)) 2 []
    have hup : TimeModelSpec.unpairWords w = none := by simp [TimeModelSpec.unpairWords, hu]
    rw [hup]
    simp only [payloadFinish, hu] at read
    exact ⟨t, none, rfl, rfl, (route.append read).mono (by omega)⟩
  | some p =>
    obtain ⟨len, tail⟩ := p
    cases hp : splitPrefix len tail with
    | none =>
      let t := update (update (update s 3 (List.replicate (len - (tail.length + 1)) true)) 2 [])
        4 tail.reverse
      have hup : TimeModelSpec.unpairWords w = none := by simp [TimeModelSpec.unpairWords, hu, hp]
      rw [hup]
      have he : s 4 = [] := rfl
      simp only [payloadFinish, hu, hp, he, List.append_nil] at read
      exact ⟨t, none, rfl, rfl, (route.append read).mono (by omega)⟩
    | some p =>
      obtain ⟨x, rest⟩ := p
      let t := update (update (update s 3 []) 2 rest) 4 x.reverse
      have hup : TimeModelSpec.unpairWords w = some (x, rest) := by simp [TimeModelSpec.unpairWords, hu, hp]
      rw [hup]
      have he : s 4 = [] := rfl
      simp only [payloadFinish, hu, hp, he, List.append_nil] at read
      have done : Runs accessCode ⟨some (.body (.recordEnd m)), none, t⟩
          ⟨some (.body (.loop (found (advance q x)))), none, accessMemory arg (advance q x) n rest⟩
          (x.length + 1) := by
        have ht : (t 4).length = x.length := List.length_reverse
        cases q with
        | inl i =>
          cases i with
          | zero =>
            have e : update (update t 4 []) 7 ((t 4).reverse ++ t 7) =
                accessMemory arg (.inr x) n rest := by
              change update (update t 4 []) 7 (x.reverse.reverse ++ []) = _
              rw [List.reverse_reverse, List.append_nil]
              funext k
              fin_cases k <;> rfl
            have move := transfer_runs accessCode (.body (.recordEnd .capture)) (.body (.loop true))
              4 7 (by decide) rfl t none
            rw [ht, e] at move
            exact move.bounded le_rfl
          | succ i =>
            have e : update t 4 [] = accessMemory arg (.inl i) n rest := by
              funext k
              fin_cases k <;> rfl
            have discard := discard_runs accessCode (.body (.recordEnd .skip)) (.body (.loop false))
              4 rfl t none
            rw [ht, e] at discard
            exact discard.bounded le_rfl
        | inr y =>
          have e : update t 4 [] = accessMemory arg (.inr y) n rest := by
            funext k
            fin_cases k <;> rfl
          have discard := discard_runs accessCode (.body (.recordEnd .retained)) (.body (.loop true))
            4 rfl t none
          rw [ht, e] at discard
          exact discard.bounded le_rfl
      have hlen := unary_length hu
      have hs := (splitPrefix_exact.mp hp).1
      exact ⟨none, ((route.append read).append done).mono (by omega)⟩
private theorem access_complete (arg w : Word) (q : Cursor) (r : Option Bool) :
    ∃ t r', t 0 = arg ∧ t 1 = reply (answer q 0 w) ∧
      Runs accessCode ⟨some (.body (.loop (found q))), r, accessMemory arg q 0 w⟩
        ⟨some (.clear 0), r', t⟩ (2 * (cursorValue q).length + 5) := by
  let s := accessMemory arg q 0 w
  have first : Runs accessCode ⟨some (.body (.loop (found q))), r, s⟩
      ⟨some (.body (.endCheck (found q))), none, s⟩ 1 := by
    apply Runs.one
    have h : s 6 = [] := rfl
    simp [compile, accessCode, wrapped, accessBody, h]
  have hs : s 2 = w := rfl
  cases w with
  | cons bit tail =>
    have check : Runs accessCode ⟨some (.body (.endCheck (found q))), none, s⟩
        ⟨some (.clear 0), some bit, update s 2 tail⟩ 1 := by
      apply Runs.one
      simp [compile, accessCode, wrapped, accessBody, hs]
    exact ⟨_, some bit, rfl, rfl, (first.append check).mono (by omega)⟩
  | nil =>
    cases q with
    | inl i =>
      have check : Runs accessCode ⟨some (.body (.endCheck false)), none, s⟩
          ⟨some (.clear 0), none, s⟩ 1 := by
        apply Runs.one
        simp [compile, accessCode, wrapped, accessBody, hs]
      refine ⟨s, none, rfl, ?_, (first.append check).mono (by omega)⟩
      change [] = reply (([][i]? : Option Word))
      simp [reply]
    | inr x =>
      let t := update (update s 7 []) 4 x.reverse
      let u := update (update t 4 []) 1 x
      have check : Runs accessCode ⟨some (.body (.endCheck true)), none, s⟩
          ⟨some (.body .reverseSelected), none, s⟩ 1 := by
        apply Runs.one
        simp [compile, accessCode, wrapped, accessBody, hs]
      have hs7 : s 7 = x := rfl
      have hs4 : s 4 = [] := rfl
      have reverse := transfer_runs accessCode (.body .reverseSelected) (.body .emitSelected)
        7 4 (by decide) rfl s none
      rw [hs7, hs4, List.append_nil] at reverse
      have ht4 : t 4 = x.reverse := rfl
      have ht1 : t 1 = [] := rfl
      have forward := transfer_runs accessCode (.body .emitSelected) (.body .succeeded)
        4 1 (by decide) rfl t none
      rw [ht4, ht1, List.length_reverse, List.reverse_reverse, List.append_nil] at forward
      have last : Runs accessCode ⟨some (.body .succeeded), none, u⟩
          ⟨some (.clear 0), none, update u 1 (true :: x)⟩ 1 := by
        apply Runs.one
        rfl
      refine ⟨_, none, rfl, rfl,
        ((((first.append check).append (reverse.bounded le_rfl)).append
          (forward.bounded le_rfl)).append last).mono ?_⟩
      change _ ≤ 2 * x.length + 5
      omega

private theorem access_loop (arg : Word) (bound n : Nat) (q : Cursor) (w : Word) (r : Option Bool)
    (hw : w.length ≤ bound) (hq : (cursorValue q).length ≤ bound) :
    ∃ t r', t 0 = arg ∧ t 1 = reply (answer q n w) ∧
      Runs accessCode ⟨some (.body (.loop (found q))), r, accessMemory arg q n w⟩
        ⟨some (.clear 0), r', t⟩ (n * (6 * bound + 5) + (2 * bound + 5)) := by
  induction n generalizing q w r with
  | zero =>
    obtain ⟨t, r', ht0, ht1, run⟩ := access_complete arg w q r
    exact ⟨t, r', ht0, ht1, run.mono (by omega)⟩
  | succ n ih =>
    have step := visit_record arg w q n r
    cases h : TimeModelSpec.unpairWords w with
    | none =>
      rw [h] at step
      obtain ⟨t, r', ht0, ht1, run⟩ := step
      have he : answer q (n + 1) w = none := by simp [answer, readList, h]
      refine ⟨t, r', ht0, by simpa [he, reply] using ht1, run.mono ?_⟩
      simp only [Nat.succ_mul]
      omega
    | some result =>
      obtain ⟨x, rest⟩ := result
      have hw' : w.length = 2 * x.length + 1 + rest.length := by
        rw [(codec.2.2 w x rest).1 h]
        simp [TimeModelSpec.pairWords]
        omega
      have hq' : (cursorValue (advance q x)).length ≤ bound := by
        cases q with
        | inl i => cases i with
          | zero => change x.length ≤ bound; omega
          | succ i => simp [advance, cursorValue]
        | inr y => exact hq
      rw [h] at step
      obtain ⟨sreg, run⟩ := step
      obtain ⟨t, r', ht0, ht1, finish⟩ := ih (advance q x) rest sreg (by omega) hq'
      refine ⟨t, r', ht0, ?_, (run.append finish).mono ?_⟩
      · simpa [answer_succ h] using ht1
      · simp only [Nat.succ_mul]
        omega

private theorem access_time : AccessTime := by
  unfold AccessTime
  apply retaining .indexRead accessBody (C 6 * X * X + C 11 * X + C 7)
  intro w
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let s := inputMemory w
  have first := readUnary_runs accessCode 2 5 (by decide) (.body .indexRead) (.body .indexInc)
    (.body .countRead) (.clear 0) rfl rfl s none w
  have hs5 : s 5 = [] := rfl
  cases hu : readUnary w with
  | none =>
    let t := update (update s 5 (List.replicate w.length true)) 2 []
    refine ⟨t, none, rfl, ?_, ?_⟩
    · simp [access, hu, reply]
      rfl
    · simp only [hu, hs5, List.append_nil] at first
      exact first.mono (m := 6 * w.length * w.length + 11 * w.length + 7) (by omega)
  | some result =>
    obtain ⟨i, tail⟩ := result
    let t := update s 5 (List.replicate i true)
    have first' : Runs accessCode ⟨some (.body .indexRead), none, bodyMemory w⟩
        ⟨some (.body .countRead), some false, update t 2 tail⟩ (2 * w.length + 1) := by
      change Runs accessCode ⟨some (.body .indexRead), none, update s 2 w⟩
        ⟨some (.body .countRead), some false, update (update s 5 (List.replicate i true)) 2 tail⟩ _
      simpa only [hu, hs5, List.append_nil] using first
    have second := readUnary_runs accessCode 2 6 (by decide) (.body .countRead) (.body .countInc)
      (.body (.loop false)) (.clear 0) rfl rfl t (some false) tail
    have hsize := unary_length hu
    have ht6 : t 6 = [] := rfl
    cases hn : readUnary tail with
    | none =>
      let u := update (update t 6 (List.replicate tail.length true)) 2 []
      refine ⟨u, none, rfl, ?_, ?_⟩
      · simp [access, hu, readWhole, readCounted, readCountedWith, hn, reply]
        rfl
      · simp only [hn, ht6, List.append_nil] at second
        exact (first'.append second).mono (m := 6 * w.length * w.length + 11 * w.length + 7) (by omega)
    | some result =>
      obtain ⟨n, rest⟩ := result
      have hsize' := unary_length hn
      have hmem : update (update t 6 (List.replicate n true)) 2 rest =
          accessMemory w (.inl i) n rest := by
        funext k
        fin_cases k <;> rfl
      simp only [hn, ht6, List.append_nil, hmem] at second
      obtain ⟨u, r, h0, h1, finish⟩ := access_loop w w.length n (.inl i) rest (some false) (by omega) (by simp [cursorValue])
      refine ⟨u, r, h0, ?_, ((first'.append second).append finish).mono ?_⟩
      · rw [h1]
        congr 1
        simp only [hu, readWhole, readCounted, readCountedWith, answer,
          Option.bind_eq_bind, Option.bind_some, hn]
        cases hb : readList TimeModelSpec.unpairWords n rest with
        | none => rfl
        | some p =>
          obtain ⟨rs, tail⟩ := p
          cases tail <;> rfl
      · have hle : n * (6 * w.length + 5) ≤ w.length * (6 * w.length + 5) :=
          Nat.mul_le_mul_right _ (by omega)
        have hm : w.length * (6 * w.length + 5) =
            6 * w.length * w.length + 5 * w.length := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm w.length 6, Nat.mul_comm w.length 5]
        rw [hm] at hle
        omega


end WordPrimitive

theorem accessTime : AccessTime := WordPrimitive.access_time

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScansSpec.Scoped

open Turing

theorem program_stack_size : ProgramStackSize := by
  intro tm
  refine ⟨maxWrites tm, ?_⟩
  intro start finish time h k
  obtain ⟨h⟩ := h
  exact (iterate_bound tm h.evals_in_steps k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

theorem encoded_output_size : EncodedOutputSize := by
  intro α β ea eb f h
  obtain ⟨m, _⟩ := h
  refine ⟨Polynomial.X + Polynomial.C (maxWrites m.tm) * m.time, ?_⟩
  intro x
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    using output_length_bound m x

end TopicsUA.CSP.FrameWordScansSpec.Scoped

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec

theorem programStackSize : ProgramStackSize := Scoped.program_stack_size

theorem encodedOutputSize : EncodedOutputSize := Scoped.encoded_output_size

theorem programMachineTime : ProgramMachineTime := by
  classical
  intro tm alphabet α β ea eb f inputAlphabet outputAlphabet time run
  exact ⟨{
    tm
    inputAlphabet
    outputAlphabet
    time
    outputsFun := fun x => (run x).some }, ⟨alphabet⟩⟩

end TopicsUA.CSP.FrameWordScans
namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word unary readUnary splitPrefix)
open Function (update)
open Turing
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
open private readUnary_exact readUnary_encode splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

variable {K L : Type} [DecidableEq K]

/-- Read a unary field into a counter, saving each consumed bit in a separate
reversed stream. Both that counter and the saved stream may already hold data. -/
private theorem scanMarkedUnary (code : L → Instruction K L)
    (src ctr acc : K) (hsc : src ≠ ctr) (hsa : src ≠ acc) (hca : ctr ≠ acc)
    (entry increment recordTrue recordFalse done reject : L)
    (hentry : code entry = .pop src (unaryNext increment recordFalse reject))
    (hinc : code increment = .push ctr true recordTrue)
    (htrue : code recordTrue = .push acc true entry)
    (hfalse : code recordFalse = .push acc false done)
    (stk : K → Word) (r : Option Bool) (input : Word) :
    let mem := fun (bits count rev : Word) => update (update (update stk src bits) ctr count) acc rev
    match readUnary input with
    | none => ∃ out : Config K L, out.l = some reject ∧
        (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → out.stk k = stk k) ∧
        Runs code ⟨some entry, r, update stk src input⟩ out (3 * input.length + 2)
    | some (n, rest) => Runs code ⟨some entry, r, update stk src input⟩
        ⟨some done, some false, mem rest (List.replicate n true ++ stk ctr)
          ((unary n).reverse ++ stk acc)⟩ (3 * n + 2) := by
  let mem := fun (bits count rev : Word) => update (update (update stk src bits) ctr count) acc rev
  have source (bits count rev : Word) : mem bits count rev src = bits := by
    simp [mem, Function.update_of_ne hsc, Function.update_of_ne hsa]
  have counter (bits count rev : Word) : mem bits count rev ctr = count := by
    simp [mem, Function.update_of_ne hca]
  have writeSrc (bits bits' count rev : Word) :
      update (mem bits count rev) src bits' = mem bits' count rev := by
    simp [mem, Function.update_comm hsa.symm, Function.update_comm hsc.symm, Function.update_idem]
  have writeCtr (bits count count' rev : Word) :
      update (mem bits count rev) ctr count' = mem bits count' rev := by
    simp [mem, Function.update_comm hca.symm, Function.update_idem]
  have keep (bits count rev : Word) (k : K) (hs : k ≠ src) (hc : k ≠ ctr) (ha : k ≠ acc) :
      mem bits count rev k = stk k := by
    simp [mem, Function.update_of_ne hs, Function.update_of_ne hc, Function.update_of_ne ha]
  have main (input count rev : Word) (r : Option Bool) :
      match readUnary input with
      | none => ∃ out : Config K L, out.l = some reject ∧
          (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → out.stk k = stk k) ∧
          Runs code ⟨some entry, r, mem input count rev⟩ out (3 * input.length + 2)
      | some (n, rest) => Runs code ⟨some entry, r, mem input count rev⟩
          ⟨some done, some false, mem rest (List.replicate n true ++ count)
            ((unary n).reverse ++ rev)⟩ (3 * n + 2) := by
    induction input generalizing count rev r with
    | nil =>
      refine ⟨⟨some reject, none, mem [] count rev⟩, rfl, keep [] count rev, ?_⟩
      exact (Runs.one (by simp [compile, hentry, unaryNext, source])).mono (by simp)
    | cons b bits ih =>
      cases b with
      | false =>
        have first : Runs code ⟨some entry, r, mem (false :: bits) count rev⟩
            ⟨some recordFalse, some false, mem bits count rev⟩ 1 :=
          Runs.one (by simp [compile, hentry, unaryNext, source, writeSrc])
        have second : Runs code ⟨some recordFalse, some false, mem bits count rev⟩
            ⟨some done, some false, mem bits count (false :: rev)⟩ 1 :=
          Runs.one (by simp [compile, hfalse, mem, Function.update_idem])
        exact first.append second
      | true =>
        have first : Runs code ⟨some entry, r, mem (true :: bits) count rev⟩
            ⟨some increment, some true, mem bits count rev⟩ 1 :=
          Runs.one (by simp [compile, hentry, unaryNext, source, writeSrc])
        have second : Runs code ⟨some increment, some true, mem bits count rev⟩
            ⟨some recordTrue, some true, mem bits (true :: count) rev⟩ 1 :=
          Runs.one (by simp [compile, hinc, counter, writeCtr])
        have third : Runs code ⟨some recordTrue, some true, mem bits (true :: count) rev⟩
            ⟨some entry, some true, mem bits (true :: count) (true :: rev)⟩ 1 :=
          Runs.one (by simp [compile, htrue, mem, Function.update_idem])
        have next := ih (true :: count) (true :: rev) (some true)
        cases hu : readUnary bits with
        | none =>
          rw [hu] at next
          obtain ⟨out, ho, hk, hr⟩ := next
          simp only [readUnary, hu, Option.map_none]
          exact ⟨out, ho, hk, (((first.append second).append third).append hr).mono
            (by simp only [List.length_cons]; omega)⟩
        | some p =>
          obtain ⟨n, rest⟩ := p
          rw [hu] at next
          have hrep (suffix : Word) :
              List.replicate n true ++ true :: suffix = List.replicate (n + 1) true ++ suffix := by
            rw [List.replicate_succ']
            simp
          have haver : (unary n).reverse ++ true :: rev = (unary (n + 1)).reverse ++ rev := by
            simp only [unary, List.reverse_append, List.reverse_replicate]
            simp [← hrep]
          dsimp only at next
          rw [hrep, haver] at next
          simp only [readUnary, hu, Option.map_some]
          exact (((first.append second).append third).append next).mono (by omega)
  have initial : mem input (stk ctr) (stk acc) = update stk src input := by
    funext k
    rcases eq_or_ne k acc with rfl | ha
    · simp [mem, Function.update_of_ne hsa.symm]
    rcases eq_or_ne k ctr with rfl | hc
    · simp [mem, Function.update_of_ne hsc.symm, Function.update_of_ne ha]
    · simp [mem, Function.update_of_ne ha, Function.update_of_ne hc]
  simpa only [initial] using main input (stk ctr) (stk acc) r

/-- Consume one length-delimited record, appending its complete encoded span
to a reversed accumulator. The empty counter is restored on success. -/
theorem scanMarkedRecord (code : L → Instruction K L)
    (src ctr acc : K) (hsc : src ≠ ctr) (hsa : src ≠ acc) (hca : ctr ≠ acc)
    (entry increment recordTrue recordFalse loop read putFalse putTrue done reject : L)
    (hentry : code entry = .pop src (unaryNext increment recordFalse reject))
    (hinc : code increment = .push ctr true recordTrue)
    (htrue : code recordTrue = .push acc true entry)
    (hfalse : code recordFalse = .push acc false loop)
    (hloop : code loop = .pop ctr (fun b => if b.isSome then read else done))
    (hread : code read = .pop src (unaryNext putTrue putFalse reject))
    (hputFalse : code putFalse = .push acc false loop)
    (hputTrue : code putTrue = .push acc true loop)
    (stk : K → Word) (r : Option Bool) (input : Word) (hctr : stk ctr = []) :
    match TimeModelSpec.unpairWords input with
    | none => ∃ out : Config K L, out.l = some reject ∧
        (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → out.stk k = stk k) ∧
        Runs code ⟨some entry, r, update stk src input⟩ out (6 * (input.length + 1))
    | some (x, rest) => Runs code ⟨some entry, r, update stk src input⟩
        ⟨some done, none, update (update stk src rest) acc ((TimeModelSpec.pairWords x []).reverse ++ stk acc)⟩
        (3 * (input.length - rest.length)) := by
  have hfirst := scanMarkedUnary code src ctr acc hsc hsa hca entry increment recordTrue recordFalse
    loop reject hentry hinc htrue hfalse stk r input
  cases hu : readUnary input with
  | none =>
    rw [hu] at hfirst
    obtain ⟨out, hl, hp, hr⟩ := hfirst
    simp only [TimeModelSpec.unpairWords, hu]
    exact ⟨out, hl, hp, hr.mono (by omega)⟩
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    simp only [hu] at hfirst
    rw [hctr, List.append_nil] at hfirst
    let saved := update stk acc ((unary n).reverse ++ stk acc)
    let mem := fun (m : Nat) (bits rev : Word) =>
      update (update (update saved ctr (List.replicate m true)) src bits) acc rev
    have stage : mem n tail (saved acc) =
        update (update (update stk src tail) ctr (List.replicate n true)) acc
          ((unary n).reverse ++ stk acc) := by
      simp [mem, saved, Function.update_comm hca.symm, Function.update_comm hsa.symm,
        Function.update_comm hsc, Function.update_idem]
    have hnext := splitPrefix_runs code src ctr acc hsc hsa hca loop read putFalse putTrue done reject
      hloop hread hputFalse hputTrue saved (some false) n tail
    change Runs code ⟨some loop, some false, mem n tail (saved acc)⟩ _ _ at hnext
    rw [stage] at hnext
    have hsum : input.length = n + 1 + tail.length := by
      rw [readUnary_exact.mp hu]
      simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
    have hp : TimeModelSpec.unpairWords input = splitPrefix n tail := by
      unfold TimeModelSpec.unpairWords
      rw [hu]
      rfl
    cases hs : splitPrefix n tail with
    | none =>
      rw [hp, hs]
      simp only [hs] at hnext
      let out : Config K L := ⟨some reject, none,
        mem (n - (tail.length + 1)) [] (tail.reverse ++ saved acc)⟩
      have hp (k : K) (ha : k ≠ src) (hb : k ≠ ctr) (hc : k ≠ acc) : out.stk k = stk k := by
        simp [out, mem, saved, Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]
      exact ⟨out, rfl, hp, (hfirst.append hnext).mono (by omega)⟩
    | some p =>
      obtain ⟨x, rest⟩ := p
      rw [hp, hs]
      simp only [hs] at hnext
      obtain ⟨hlen, ht⟩ := splitPrefix_exact.mp hs
      have hend : mem 0 rest (x.reverse ++ saved acc) =
          update (update stk src rest) acc ((TimeModelSpec.pairWords x []).reverse ++ stk acc) := by
        have hab : x.reverse ++ saved acc = (TimeModelSpec.pairWords x []).reverse ++ stk acc := by
          simp only [saved, Function.update_self, TimeModelSpec.pairWords, List.append_nil, hlen, unary,
            List.reverse_append, List.append_assoc]
        rw [hab]
        funext k
        rcases eq_or_ne k acc with rfl | ha
        · simp [mem]
        rcases eq_or_ne k src with rfl | hb
        · simp [mem, Function.update_of_ne ha]
        rcases eq_or_ne k ctr with rfl | hc
        · simp [mem, Function.update_of_ne ha, Function.update_of_ne hb, hctr]
        · simp [mem, saved, Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]
      change Runs code _ ⟨some done, none, mem 0 rest (x.reverse ++ saved acc)⟩ _ at hnext
      rw [hend] at hnext
      have htail : tail.length = n + rest.length := by rw [ht, List.length_append, hlen]
      exact (hfirst.append hnext).mono (by omega)


def recordStream (records : List Word) : Word :=
  records.flatMap fun w => TimeModelSpec.pairWords w []

private theorem record_bits {input x tail : Word}
    (h : TimeModelSpec.unpairWords input = some (x, tail)) :
    input = TimeModelSpec.pairWords x [] ++ tail := by
  simpa [TimeModelSpec.pairWords, List.append_assoc] using ((unpairWords_exact input x tail).1 h).symm

private theorem record_decreases {input x tail : Word}
    (h : TimeModelSpec.unpairWords input = some (x, tail)) : tail.length < input.length := by
  rw [record_bits h]
  simp [TimeModelSpec.pairWords]
  omega

/-- Repeatedly scan one complete record and add to the accumulator and count
until EOF. On malformed input, only the parser and accumulator stacks vary. -/
private theorem accumulateMarkedStream (code : L → Instruction K L)
    (src ctr acc count : K)
    (hsc : src ≠ ctr) (hsa : src ≠ acc) (hca : ctr ≠ acc) (hcn : ctr ≠ count)
    (hsn : src ≠ count) (han : acc ≠ count)
    (entry scan tick done fail : L) (restore : Bool → L)
    (hentry : code entry = .pop src (fun b => b.elim done restore))
    (hrestore : ∀ b, code (restore b) = .push src b scan)
    (htick : code tick = .push count true entry)
    (hscan : ∀ (stk : K → Word) (r : Option Bool) (input : Word), stk ctr = [] →
      match TimeModelSpec.unpairWords input with
      | none => ∃ out : Config K L, out.l = some fail ∧
          (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → out.stk k = stk k) ∧
          Runs code ⟨some scan, r, update stk src input⟩ out (6 * (input.length + 1))
      | some (x, rest) => Runs code ⟨some scan, r, update stk src input⟩
          ⟨some tick, none, update (update stk src rest) acc
            ((TimeModelSpec.pairWords x []).reverse ++ stk acc)⟩ (3 * (input.length - rest.length)))
    (stk : K → Word) (hctr : stk ctr = []) :
    ∀ (fuel : Nat) (input rev : Word) (n : Nat) (r : Option Bool), input.length ≤ fuel →
    let mem := fun bits saved cnt =>
      update (update (update stk src bits) acc saved) count (List.replicate cnt true)
    match readStream fuel input with
    | none => ∃ out : Config K L, out.l = some fail ∧
        (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → k ≠ count → out.stk k = stk k) ∧
        Runs code ⟨some entry, r, mem input rev n⟩ out (6 * input.length + 8)
    | some records => Runs code ⟨some entry, r, mem input rev n⟩
        ⟨some done, none, mem [] ((recordStream records).reverse ++ rev) (n + records.length)⟩
        (6 * input.length + 8) := by
  let mem := fun (bits saved : Word) cnt =>
    update (update (update stk src bits) acc saved) count (List.replicate cnt true)
  have source (bits rev : Word) (n : Nat) : mem bits rev n src = bits := by
    simp [mem, Function.update_of_ne hsa, Function.update_of_ne hsn]
  have keep (bits rev : Word) (n : Nat) (k : K) (hs : k ≠ src) (ha : k ≠ acc) (hn : k ≠ count) :
      mem bits rev n k = stk k := by
    simp [mem, Function.update_of_ne hs, Function.update_of_ne ha, Function.update_of_ne hn]
  have sourceWrite (bits bits' rev : Word) (n : Nat) : update (mem bits rev n) src bits' =
      mem bits' rev n := by
    simp [mem, Function.update_comm hsn.symm, Function.update_comm hsa.symm, Function.update_idem]
  have accValue (bits rev : Word) (n : Nat) : mem bits rev n acc = rev := by
    simp [mem, Function.update_of_ne han]
  have accWrite (bits rev rev' : Word) (n : Nat) :
      update (mem bits rev n) acc rev' = mem bits rev' n := by
    simp [mem, Function.update_comm han.symm, Function.update_idem]
  have stop (rev : Word) (n : Nat) (r : Option Bool) : Runs code
      ⟨some entry, r, mem [] rev n⟩ ⟨some done, none, mem [] rev n⟩ 1 := by
    apply Runs.one
    simp [compile, hentry, source]
  intro fuel
  induction fuel with
  | zero =>
    intro input rev n r hlen
    have hi : input = [] := List.length_eq_zero_iff.mp (by omega)
    subst input
    exact (stop rev n r).mono (by simp)
  | succ fuel ih =>
    intro input rev n r hlen
    change match readStream (fuel + 1) input with
      | none => ∃ out : Config K L, out.l = some fail ∧
          (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → k ≠ count → out.stk k = stk k) ∧
          Runs code ⟨some entry, r, mem input rev n⟩ out (6 * input.length + 8)
      | some records => Runs code ⟨some entry, r, mem input rev n⟩
          ⟨some done, none, mem [] ((recordStream records).reverse ++ rev) (n + records.length)⟩
          (6 * input.length + 8)
    cases input with
    | nil => exact (stop rev n r).mono (by simp)
    | cons b input =>
      let bits := b :: input
      have hfirst : Runs code ⟨some entry, r, mem bits rev n⟩
          ⟨some (restore b), some b, mem input rev n⟩ 1 := by
        apply Runs.one
        simp [compile, hentry, bits, source, sourceWrite]
      have hsecond : Runs code ⟨some (restore b), some b, mem input rev n⟩
          ⟨some scan, some b, mem bits rev n⟩ 1 := by
        apply Runs.one
        simp [compile, hrestore, bits, source, sourceWrite]
      have hr := hscan (mem bits rev n) (some b) bits (by
        simpa only [keep bits rev n ctr hsc.symm hca hcn] using hctr)
      rw [sourceWrite] at hr
      change match readStream (fuel + 1) bits with
        | none => ∃ out : Config K L, out.l = some fail ∧
            (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → k ≠ count → out.stk k = stk k) ∧
            Runs code ⟨some entry, r, mem bits rev n⟩ out (6 * bits.length + 8)
        | some records => Runs code ⟨some entry, r, mem bits rev n⟩
            ⟨some done, none, mem [] ((recordStream records).reverse ++ rev) (n + records.length)⟩
            (6 * bits.length + 8)
      cases hp : TimeModelSpec.unpairWords bits with
      | none =>
        have he : readStream (fuel + 1) bits = none := by
          change (TimeModelSpec.unpairWords bits).bind _ = none
          rw [hp]
          rfl
        rw [he]
        rw [hp] at hr
        obtain ⟨out, ho, hk, hx⟩ := hr
        exact ⟨out, ho, fun k hs hc ha hn => (hk k hs hc ha).trans (keep bits rev n k hs ha hn),
          ((hfirst.append hsecond).append hx).mono (by omega)⟩
      | some pair =>
        obtain ⟨x, tail⟩ := pair
        rw [hp] at hr
        simp only [sourceWrite, accValue, accWrite] at hr
        let rev' := (TimeModelSpec.pairWords x []).reverse ++ rev
        have step : Runs code ⟨some tick, none, mem tail rev' n⟩
            ⟨some entry, none, mem tail rev' (n + 1)⟩ 1 := by
          apply Runs.one
          simp [compile, htick, mem, Function.update_idem, List.replicate_succ]
        have smaller := record_decreases hp
        have htail : tail.length ≤ fuel := by
          change bits.length ≤ fuel + 1 at hlen
          omega
        have next := ih tail rev' (n + 1) none htail
        change match readStream fuel tail with
          | none => ∃ out : Config K L, out.l = some fail ∧
              (∀ k, k ≠ src → k ≠ ctr → k ≠ acc → k ≠ count → out.stk k = stk k) ∧
              Runs code ⟨some entry, none, mem tail rev' (n + 1)⟩ out (6 * tail.length + 8)
          | some records => Runs code ⟨some entry, none, mem tail rev' (n + 1)⟩
              ⟨some done, none, mem [] ((recordStream records).reverse ++ rev')
                (n + 1 + records.length)⟩ (6 * tail.length + 8) at next
        have hprefix :=  (((hfirst.append hsecond).append hr).append step)
        have hb : 1 + 1 + 3 * (bits.length - tail.length) + 1 + (6 * tail.length + 8) ≤
            6 * bits.length + 8 := by omega
        have he : readStream (fuel + 1) bits =
            (readStream fuel tail).map (List.cons x) := by
          change (TimeModelSpec.unpairWords bits).bind _ = _
          rw [hp]
          change (readStream fuel tail).bind (fun rs => some (x :: rs)) = _
          cases readStream fuel tail <;> rfl
        rw [he]
        cases he' : readStream fuel tail with
        | none =>
          rw [he'] at next
          obtain ⟨out, ho, hk, hx⟩ := next
          exact ⟨out, ho, hk, (hprefix.append hx).mono hb⟩
        | some records =>
          rw [he'] at next
          have hcount : n + 1 + records.length = n + (x :: records).length := by
            simp only [List.length_cons]; omega
          have hstream : (recordStream records).reverse ++ rev' =
              (recordStream (x :: records)).reverse ++ rev := by
            simp [recordStream, rev', List.reverse_append, List.append_assoc]
          simpa only [hcount, hstream, Option.map_some] using (hprefix.append next).mono hb


private inductive RetainStack where
  | original | source | length | accumulator | count | a | b | output
  | candidate | search | comparison | trial | searchLength
  deriving DecidableEq

private instance : Fintype RetainStack := Fintype.ofList
  [.original, .source, .length, .accumulator, .count, .a, .b, .output, .candidate, .search,
    .comparison, .trial, .searchLength] (by intro k; cases k <;> simp)

private inductive RetainLabel (Body : Type) where
  | start | restore | copy
  | body (label : Body)
  | finish | delimiter | prepend | success
  | rejectSource | rejectLength | rejectAccum | rejectCount
  | retain | reverse | tag | halt
  deriving Fintype

private abbrev RetainCode (Body : Type) := RetainLabel Body → Instruction RetainStack (RetainLabel Body)

private def retainingCode {Body : Type}
    (entry : Body) (core : Body → Instruction RetainStack (RetainLabel Body)) :
    RetainCode Body
  | .start => .duplicate .original .a .b (by decide) (by decide) (by decide) .restore
  | .restore => .transfer .a .original (by decide) .copy
  | .copy => .transfer .b .source (by decide) (.body entry)
  | .body label => core label
  | .finish => .transfer .accumulator .output (by decide) .delimiter
  | .delimiter => .push .output false .prepend
  | .prepend => .transfer .count .output (by decide) .success
  | .success => .push .output true .retain
  | .rejectSource => .discard .source .rejectLength
  | .rejectLength => .discard .length .rejectAccum
  | .rejectAccum => .discard .accumulator .rejectCount
  | .rejectCount => .discard .count .retain
  | .retain => .push .output false .reverse
  | .reverse => .transfer .original .a (by decide) .tag
  | .tag => .tagTransfer .a .output (by decide) .halt
  | .halt => .stop

private def retainInput (input : Word) : RetainStack → Word
  | .original => input
  | _ => []

private def retainOutput (output : Word) : RetainStack → Word
  | .output => output
  | _ => []

private def retainWork (input source acc count : Word) : RetainStack → Word
  | .original => input
  | .source => source
  | .accumulator => acc
  | .count => count
  | _ => []

private def isParserStack : RetainStack → Prop
  | .source | .length | .accumulator | .count => True
  | _ => False

private theorem retainInit {Body : Type} [Fintype Body] (code : RetainCode Body) (w : Word) :
    initList (machine code .original .output .start) w =
       ⟨some .start, none, retainInput w⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

private theorem retainHalt {Body : Type} [Fintype Body] (code : RetainCode Body) (w : Word) :
    haltList (machine code .original .output .start) w =
       ⟨none, none, retainOutput w⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private def rejectPath {Body : Type} : List (RetainLabel Body × RetainStack) :=
  [(.rejectSource, .source), (.rejectLength, .length), (.rejectAccum, .accumulator), (.rejectCount, .count)]

private theorem retainWork_value (input : Word) : retainWork input [] [] [] = retainInput input := by
  funext k
  cases k <;> rfl

private theorem retainReturn {Body : Type}
    (entry : Body) (core : Body → Instruction RetainStack (RetainLabel Body))
    (input output : Word) (r : Option Bool) :
    Runs (retainingCode entry core)
      ⟨some .retain, r, update (retainInput input) .output output⟩
      ⟨none, none, retainOutput (TimeModelSpec.separatePair (input, output))⟩
      (2 * input.length + 4) := by
  let code := retainingCode entry core
  have hreturn := finishRetainingTime code .original .a .output (by decide) (by decide) (by decide)
    .retain .reverse .tag .halt rfl rfl rfl (update (retainInput input) .output output) r rfl
  have hm : update (update (update (retainInput input) .output output) .original []) .output
      (TimeModelSpec.separatePair (input, output)) =
      retainOutput (TimeModelSpec.separatePair (input, output)) := by
    funext k
    cases k <;> rfl
  change ExactRuns code _ ⟨some .halt, none, update (update (update (retainInput input) .output output)
    .original []) .output (TimeModelSpec.separatePair (input, output))⟩ (2 * input.length + 3) at hreturn
  rw [hm] at hreturn
  have hhalt : Runs code
      ⟨some .halt, none, retainOutput (TimeModelSpec.separatePair (input, output))⟩
      ⟨none, none, retainOutput (TimeModelSpec.separatePair (input, output))⟩ 1 := Runs.one rfl
  exact (hreturn.bounded le_rfl).append hhalt

private theorem retainingCountedTime {Body : Type} [Fintype Body]
    (entry : Body) (core : Body → Instruction RetainStack (RetainLabel Body))
    (f : Word → Option (List Word)) (bodyTime : Polynomial Nat)
    (hbody : ∀ input,
      let code := retainingCode entry core
      let start : Config RetainStack (RetainLabel Body) :=
        ⟨some (.body entry), none, retainWork input input [] []⟩
      match f input with
      | none => ∃ out : Config RetainStack (RetainLabel Body), out.l = some .rejectSource ∧
          (∀ k, ¬ isParserStack k → out.stk k = retainInput input k) ∧
          Runs code start out (bodyTime.eval input.length)
      | some records => Runs code start ⟨some .finish, none, retainWork input []
            (recordStream records).reverse (List.replicate records.length true)⟩
          (bodyTime.eval input.length)) :
    RetainingTime (fun input => reply ((f input).map writeCounted)) := by
  let code := retainingCode entry core
  let p : Polynomial Nat := 20 * Polynomial.X + 10 * bodyTime + 30
  apply words_polyTime_of_runs code .original .output .start p
  intro input
  rw [retainInit, retainHalt]
  have init := copy_runs code .original .source .a .b (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) .start .restore .copy (.body entry) rfl rfl rfl
    (retainInput input) rfl rfl none
  have hm : update (retainInput input) .source input = retainWork input input [] [] := by
    funext k
    cases k <;> rfl
  simp only [retainInput, List.append_nil] at init
  change ExactRuns code _ ⟨some (.body entry), none, update (retainInput input) .source input⟩
    (3 * (input.length + 1)) at init
  rw [hm] at init
  have hr := hbody input
  have hp : p.eval input.length = 20 * input.length + 10 * bodyTime.eval input.length + 30 := by
    simp [p]
  rw [hp]
  cases h : f input with
  | none =>
    rw [h] at hr
    obtain ⟨out, ho, hk, hrun⟩ := hr
    have hsize (k : RetainStack) : (out.stk k).length ≤ input.length + 2 * bodyTime.eval input.length := by
      have hh := hrun.stackLength_le k
      cases k <;> simp_all only [retainWork, List.length_nil] <;> omega
    obtain ⟨reg, drop⟩ := clear_runs code .retain (rejectPath (Body := Body)) (by exact ⟨rfl, rfl, rfl, rfl, trivial⟩)
      out.stk out.var _ hsize
    have hout : (fun k => if k ∈ (rejectPath (Body := Body)).map Prod.snd then [] else out.stk k) =
        update (retainInput input) .output [] := by
      funext k
      cases k <;> first | rfl | simpa [rejectPath, retainInput] using hk _ (by simp [isParserStack])
    rw [hout] at drop
    have hstart : (⟨some (clearEntry .retain (rejectPath (Body := Body))), out.var, out.stk⟩ :
        Config RetainStack (RetainLabel Body)) = out := by
      cases out
      simp_all [clearEntry, rejectPath]
    rw [hstart] at drop
    have keep := retainReturn entry core input [] reg
    have full := (((init.bounded le_rfl).append hrun).append drop).append keep
    simp only [h, Option.map_none, reply]
    exact full.mono (by simp only [rejectPath, List.length_cons, List.length_nil]; omega)
  | some records =>
    rw [h] at hr
    let acc := (recordStream records).reverse
    let count := List.replicate records.length true
    let time := bodyTime.eval input.length
    have hlenA : acc.length ≤ 2 * time := by
      simpa [retainWork, acc, time] using hr.stackLength_le .accumulator
    have hlenC : count.length ≤ 2 * time := by
      simpa [retainWork, count, time] using hr.stackLength_le .count
    have finish := finishCountedTime code .accumulator .count .output
      (by decide) (by decide) (by decide) .finish .delimiter .prepend .success rfl rfl rfl
      (retainWork input [] acc count) none
    have hf : count.reverse ++ false :: acc.reverse = writeCounted records := by
      simp [count, acc, recordStream, writeCounted, unary, List.append_assoc]
    have hm : update (update (update (retainWork input [] acc count) .accumulator []) .count []) .output
        (writeCounted records) = update (retainInput input) .output (writeCounted records) := by
      funext k
      cases k <;> rfl
    simp only [retainWork, List.append_nil] at finish
    change ExactRuns code _
      ⟨some .success, none, update (update (update (retainWork input [] acc count) .accumulator []) .count [])
        .output (count.reverse ++ false :: acc.reverse)⟩ (acc.length + count.length + 3) at finish
    rw [hf, hm] at finish
    have flag : Runs code ⟨some .success, none, update (retainInput input) .output (writeCounted records)⟩
        ⟨some .retain, none, update (retainInput input) .output (true :: writeCounted records)⟩ 1 := by
      apply Runs.one
      simp [code, retainingCode, compile, Function.update_idem]
    have keep := retainReturn entry core input (true :: writeCounted records) none
    have full := ((((init.bounded le_rfl).append hr).append (finish.bounded le_rfl)).append flag).append keep
    simp only [h, Option.map_some, reply]
    exact full.mono (by dsimp only [time] at hlenA hlenC; omega)

private inductive EmitLabel where
  | start | restore (bit : Bool) | read | inc | saveTrue | saveFalse | loop
  | payload | writeBit (bit : Bool) | tick
  deriving Fintype

private def emitCode : EmitLabel → Instruction RetainStack (RetainLabel EmitLabel)
  | .start => .pop .source (fun b => b.elim .finish (fun bit => .body (.restore bit)))
  | .restore bit => .push .source bit (.body .read)
  | .read => .pop .source (unaryNext (.body .inc) (.body .saveFalse) .rejectSource)
  | .inc => .push .length true (.body .saveTrue)
  | .saveTrue => .push .accumulator true (.body .read)
  | .saveFalse => .push .accumulator false (.body .loop)
  | .loop => .pop .length (fun b => if b.isSome then .body .payload else .body .tick)
  | .payload => .pop .source (unaryNext (.body (.writeBit true)) (.body (.writeBit false)) .rejectSource)
  | .writeBit bit => .push .accumulator bit (.body .loop)
  | .tick => .push .count true (.body .start)

theorem emitTime : EmitTime := by
  change RetainingTime (fun input => reply ((readStream input.length input).map writeCounted))
  apply retainingCountedTime .start emitCode (fun input => readStream input.length input)
    (6 * Polynomial.X + 8)
  intro input
  have hr := accumulateMarkedStream (retainingCode .start emitCode)
    .source .length .accumulator .count (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.body .start) (.body .read) (.body .tick) .finish .rejectSource
      (fun b => .body (.restore b)) rfl (fun _ => rfl) rfl
    (scanMarkedRecord (retainingCode .start emitCode) .source .length .accumulator (by decide) (by decide) (by decide)
      (.body .read) (.body .inc) (.body .saveTrue) (.body .saveFalse) (.body .loop)
      (.body .payload) (.body (.writeBit false)) (.body (.writeBit true)) (.body .tick)
      .rejectSource rfl rfl rfl rfl rfl rfl rfl rfl)
    (retainInput input) rfl input.length input [] 0 none le_rfl
  have hm (source acc count : Word) :
      update (update (update (retainInput input) .source source) .accumulator acc) .count count =
        retainWork input source acc count := by
    funext k
    cases k <;> rfl
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  cases h : readStream input.length input with
  | none =>
    rw [h] at hr
    obtain ⟨out, ho, hk, hrun⟩ := hr
    refine ⟨out, ho, ?_, ?_⟩
    · intro k hn
      cases k <;> first | exact False.elim (hn trivial) |
        exact hk _ (by decide) (by decide) (by decide) (by decide)
    · simpa only [List.replicate_zero, hm] using hrun
  | some records =>
    rw [h] at hr
    simpa only [Nat.zero_add, List.append_nil, List.replicate_zero, hm] using hr

end TopicsUA.CSP.FrameWordScans
namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word)
open Function (update)
open Turing

inductive SearchPort where
  | input | counter | candidate | item | left | saved | buffer
  deriving DecidableEq

inductive SearchLabel where
  | probe | restoreHead (bit : Bool)
  | record | increment | recordTrue | recordFalse
  | loop | read | putFalse | putTrue
  | copy | restore | send
  | compare | right (bit : Option Bool)
  | clearLeft (found : Bool) | clearItem (found : Bool) | clearInput
  deriving DecidableEq, Fintype

variable {K L : Type} [DecidableEq K]

def searchCode (slot : SearchPort → K) (inj : Function.Injective slot)
    (label : SearchLabel → L) (done : Bool → L) (reject : L) : SearchLabel → Instruction K L
  | .probe => .pop (slot .input) (fun b => b.elim (done false) (fun a => label (.restoreHead a)))
  | .restoreHead b => .push (slot .input) b (label .record)
  | .record => .pop (slot .input) (unaryNext (label .increment) (label .recordFalse) reject)
  | .increment => .push (slot .counter) true (label .recordTrue)
  | .recordTrue => .push (slot .item) true (label .record)
  | .recordFalse => .push (slot .item) false (label .loop)
  | .loop => .pop (slot .counter) (fun b => if b.isSome then label .read else label .copy)
  | .read => .pop (slot .input) (unaryNext (label .putTrue) (label .putFalse) reject)
  | .putFalse => .push (slot .item) false (label .loop)
  | .putTrue => .push (slot .item) true (label .loop)
  | .copy => .duplicate (slot .candidate) (slot .saved) (slot .buffer)
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (label .restore)
  | .restore => .transfer (slot .saved) (slot .candidate) (inj.ne (by decide)) (label .send)
  | .send => .transfer (slot .buffer) (slot .left) (inj.ne (by decide)) (label .compare)
  | .compare => .pop (slot .left) (fun b => label (.right b))
  | .right b => .pop (slot .item) (compareNext (label .compare)
      (fun o => label (.clearLeft (o == .eq))) b)
  | .clearLeft b => .discard (slot .left) (label (.clearItem b))
  | .clearItem b => .discard (slot .item) (if b then label .clearInput else label .probe)
  | .clearInput => .discard (slot .input) (done true)

private theorem cons_recordStream (x : Word) (xs : List Word) :
    recordStream (x :: xs) = TimeModelSpec.pairWords x (recordStream xs) := by
  simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]

private theorem recordStream_cons_ne_nil (x : Word) (xs : List Word) :
    recordStream (x :: xs) ≠ [] := by
  rw [cons_recordStream]
  simp [TimeModelSpec.pairWords]

private theorem recordStream_cons_length (x : Word) (xs : List Word) :
    (recordStream (x :: xs)).length =
      (TimeModelSpec.pairWords x []).length + (recordStream xs).length := by
  simp [recordStream]

private theorem compare_encoded_equal (x y : Word) :
    (compare (TimeModelSpec.pairWords x []).reverse (TimeModelSpec.pairWords y []).reverse == .eq) = decide (x = y) := by
  by_cases h : x = y
  · subst y
    simp
  · simp only [h, decide_false]
    apply Bool.eq_false_iff.mpr
    intro hc
    have he : (TimeModelSpec.pairWords x []).reverse = (TimeModelSpec.pairWords y []).reverse :=
      Std.compare_eq_iff_eq.mp (beq_iff_eq.mp hc)
    have hp := congrArg List.reverse he
    simp only [List.reverse_reverse] at hp
    have hx := codec.2.2 _ x [] |>.2 rfl
    have hy := codec.2.2 _ y [] |>.2 rfl
    rw [hp, hy] at hx
    exact h ((Option.some.inj hx).symm |> congrArg Prod.fst)

private theorem searchCompare (code : L → Instruction K L)
    (slot : SearchPort → K) (inj : Function.Injective slot)
    (label : SearchLabel → L) (done : Bool → L) (reject : L)
    (hc : ∀ l, code (label l) = searchCode slot inj label done reject l)
    (stk : K → Word) (r : Option Bool) (x y : Word)
    (hcand : stk (slot .candidate) = (TimeModelSpec.pairWords x []).reverse)
    (hitem : stk (slot .item) = (TimeModelSpec.pairWords y []).reverse)
    (hleft : stk (slot .left) = [])
    (hsaved : stk (slot .saved) = [])
    (hbuf : stk (slot .buffer) = []) :
    Runs code ⟨some (label .copy), r, stk⟩
      ⟨some (if x = y then label .clearInput else label .probe), none,
        update stk (slot .item) []⟩
      (15 * ((TimeModelSpec.pairWords x []).length + 1) + (TimeModelSpec.pairWords y []).length) := by
  let l := slot .left
  let item := slot .item
  let cx := (TimeModelSpec.pairWords x []).reverse
  let cy := (TimeModelSpec.pairWords y []).reverse
  have hn : l ≠ item := inj.ne (by decide)
  have c := copy_runs code (slot .candidate) l (slot .saved) (slot .buffer)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (label .copy) (label .restore) (label .send) (label .compare)
    (hc .copy) (hc .restore) (hc .send) stk hsaved hbuf r
  have copyStep : Runs code ⟨some (label .copy), r, stk⟩
      ⟨some (label .compare), none, update stk l cx⟩
      (3 * ((TimeModelSpec.pairWords x []).length + 1)) := by
    exact (by simpa [hcand, l, hleft, cx] using c : ExactRuns code _ _ _).bounded le_rfl
  let mem := fun a b : Word => update (update stk l a) item b
  have hmem : mem cx cy = update stk l cx := by
    dsimp [mem]
    have hi : (update stk l cx) item = cy := by simpa [Function.update_of_ne hn.symm, item, cy] using hitem
    rw [← hi, Function.update_eq_self]
  obtain ⟨leftover, rem, r', cmp⟩ := compare_runs code l item hn (label .compare)
    (fun b => label (.right b)) (fun o => label (.clearLeft (o == .eq)))
    (hc .compare) (fun b => hc (.right b)) stk none cx cy
  change Runs code ⟨some (label .compare), none, mem cx cy⟩
    ⟨some (label (.clearLeft (compare cx cy == .eq))), r', mem leftover rem⟩ _ at cmp
  have cmpFlag : (compare cx cy == .eq) = decide (x = y) := compare_encoded_equal x y
  rw [hmem, cmpFlag] at cmp
  have hl : (mem leftover rem) l = leftover := by simp [mem, Function.update_of_ne hn]
  have hi : (mem leftover rem) item = rem := by simp [mem]
  have hcl : update (mem leftover rem) l [] = update stk item rem := by
    simp only [mem, Function.update_comm hn.symm, Function.update_idem]
    change update (update stk (slot .left) []) item rem = update stk item rem
    rw [← hleft, Function.update_eq_self]
  have hcl' : update (update stk item rem) item [] = update stk item [] := by
    rw [Function.update_idem]
  have tleft := discard_runs code (label (.clearLeft (decide (x = y))))
    (label (.clearItem (decide (x = y)))) l (hc _) (mem leftover rem) r'
  rw [hcl, hl] at tleft
  have titem := discard_runs code (label (.clearItem (decide (x = y))))
    (if decide (x = y) then label .clearInput else label .probe) item (hc _)
    (update stk item rem) none
  rw [hcl', Function.update_self] at titem
  have bleft := stackSizeBound code cmp l
  have bitem := stackSizeBound code cmp item
  simp only [hl, Function.update_self] at bleft
  simp only [hi, Function.update_of_ne hn.symm] at bitem
  change rem.length ≤ (stk (slot .item)).length + _ at bitem
  rw [hitem] at bitem
  simp only [List.length_reverse] at bitem
  have elapsed := ((copyStep.append cmp).append (tleft.bounded le_rfl)).append (titem.bounded le_rfl)
  have leTime : 3 * ((TimeModelSpec.pairWords x []).length + 1) + 2 * (cx.length + 1) +
      (leftover.length + 1) + (rem.length + 1) ≤
      15 * ((TimeModelSpec.pairWords x []).length + 1) + (TimeModelSpec.pairWords y []).length := by
    simp only [cx, List.length_reverse] at bleft bitem ⊢
    omega
  simpa only [decide_eq_true_eq] using elapsed.mono leTime

/-- Scan the encoded tail for a later copy of the candidate. The search stack
is consumed on either outcome and the other stacks are restored. -/
theorem searchMember_runs (code : L → Instruction K L)
    (slot : SearchPort → K) (inj : Function.Injective slot)
    (label : SearchLabel → L) (done : Bool → L) (reject : L)
    (hc : ∀ l, code (label l) = searchCode slot inj label done reject l)
    (stk : K → Word) (x : Word)
    (hcand : stk (slot .candidate) = (TimeModelSpec.pairWords x []).reverse)
    (hctr : stk (slot .counter) = []) (hitem : stk (slot .item) = [])
    (hleft : stk (slot .left) = []) (hsaved : stk (slot .saved) = [])
    (hbuf : stk (slot .buffer) = []) (xs : List Word) (r : Option Bool) :
    Runs code ⟨some (label .probe), r, update stk (slot .input) (recordStream xs)⟩
      ⟨some (done (decide (x ∈ xs))), none, update stk (slot .input) []⟩
      (xs.length * (15 * ((TimeModelSpec.pairWords x []).length + 1) + 3) + 5 * (recordStream xs).length + 1) := by
  have ne (a b : SearchPort) : slot a ≠ slot b ↔ a ≠ b :=
    not_congr inj.eq_iff
  let inp := slot .input
  let ctr := slot .counter
  let item := slot .item
  let width := 15 * ((TimeModelSpec.pairWords x []).length + 1) + 3
  let mem := fun w => update stk inp w
  change Runs code ⟨some (label .probe), r, mem (recordStream xs)⟩
    ⟨some (done (decide (x ∈ xs))), none, mem []⟩
    (xs.length * width + 5 * (recordStream xs).length + 1)
  induction xs generalizing r with
  | nil =>
    simp only [recordStream, List.flatMap_nil, List.length_nil, Nat.zero_mul,
      Nat.zero_add, List.not_mem_nil, decide_false]
    apply Runs.one
    simp [mem, inp, compile, hc, searchCode]
  | cons y ys ih =>
    let w := recordStream (y :: ys)
    let tail := recordStream ys
    let raw := TimeModelSpec.pairWords y []
    have lw : w.length = raw.length + tail.length := recordStream_cons_length y ys
    obtain ⟨b, bits, hw⟩ := List.exists_cons_of_ne_nil (recordStream_cons_ne_nil y ys)
    change w = b :: bits at hw
    have probe : Runs code ⟨some (label .probe), r, mem w⟩
        ⟨some (label (.restoreHead b)), some b, mem bits⟩ 1 := by
      apply Runs.one
      simp [mem, inp, hw, compile, hc, searchCode, Function.update_idem]
    have restore : Runs code ⟨some (label (.restoreHead b)), some b, mem bits⟩
        ⟨some (label .record), some b, mem w⟩ 1 := by
      apply Runs.one
      simp [mem, inp, hw, compile, hc, searchCode, Function.update_idem]
    have hread : TimeModelSpec.unpairWords w = some (y, tail) :=
      (codec.2.2 w y tail).2 (cons_recordStream y ys)
    have scan := scanMarkedRecord code inp ctr item
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (label .record) (label .increment) (label .recordTrue) (label .recordFalse)
      (label .loop) (label .read) (label .putFalse) (label .putTrue) (label .copy) reject
      (hc .record) (hc .increment) (hc .recordTrue) (hc .recordFalse) (hc .loop)
      (hc .read) (hc .putFalse) (hc .putTrue) stk (some b) w hctr
    rw [hread] at scan
    have hitem' : stk item = [] := hitem
    let after := update (mem tail) item raw.reverse
    have parsed : Runs code ⟨some (label .record), some b, mem w⟩
        ⟨some (label .copy), none, after⟩ (3 * raw.length) := by
      simpa [after, mem, hitem', ← show raw = TimeModelSpec.pairWords y [] from rfl, lw] using scan
    have keep (p : SearchPort) (hi : p ≠ .item) (hs : p ≠ .input) :
        after (slot p) = stk (slot p) := by
      simp [after, mem, item, inp, ne, hi, hs]
    have clearAfter : update after item [] = mem tail := by
      simp [after, mem, item, inp, Function.update_idem, Function.update_of_ne,
        ne, hitem]
    have comparison := searchCompare code slot inj label done reject hc after none x y
      ((keep .candidate (by decide) (by decide)).trans hcand) (Function.update_self _ _ _)
      ((keep .left (by decide) (by decide)).trans hleft)
      ((keep .saved (by decide) (by decide)).trans hsaved)
      ((keep .buffer (by decide) (by decide)).trans hbuf)
    rw [clearAfter] at comparison
    have elapsed := (((probe.append restore).append parsed).append comparison)
    have art : (y :: ys).length * width + 5 * (recordStream (y :: ys)).length + 1 =
        ys.length * width + width + 5 * (raw.length + tail.length) + 1 := by
      rw [← show w = recordStream (y :: ys) from rfl, lw, List.length_cons, Nat.succ_mul]
    rw [art]
    by_cases eq : x = y
    · rw [ite_eq_left eq] at elapsed
      have finish := discard_runs code (label .clearInput) (done true) inp (hc .clearInput)
        (mem tail) none
      have hin : (mem tail) inp = tail := by simp [mem]
      have hout : update (mem tail) inp [] = mem [] := by simp [mem, Function.update_idem]
      rw [hin, hout] at finish
      have outcome : decide (x ∈ y :: ys) = true := by simp [eq]
      rw [outcome]
      apply (elapsed.append (finish.bounded le_rfl)).mono
      dsimp only [width]
      change 1 + 1 + 3 * raw.length + (15 * ((TimeModelSpec.pairWords x []).length + 1) + raw.length) +
        (tail.length + 1) ≤
          ys.length * (15 * ((TimeModelSpec.pairWords x []).length + 1) + 3) +
          (15 * ((TimeModelSpec.pairWords x []).length + 1) + 3) + 5 * (raw.length + tail.length) + 1
      omega
    · rw [ite_eq_right eq] at elapsed
      have outcome : decide (x ∈ y :: ys) = decide (x ∈ ys) := by simp [eq]
      rw [outcome]
      apply (elapsed.append (ih none)).mono
      dsimp only [width]
      change 1 + 1 + 3 * raw.length + (15 * ((TimeModelSpec.pairWords x []).length + 1) + raw.length) +
        (ys.length * (15 * ((TimeModelSpec.pairWords x []).length + 1) + 3) + 5 * tail.length + 1) ≤
          ys.length * (15 * ((TimeModelSpec.pairWords x []).length + 1) + 3) +
          (15 * ((TimeModelSpec.pairWords x []).length + 1) + 3) + 5 * (raw.length + tail.length) + 1
      omega

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word unary readUnary)
open Function (update)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private inductive CountedWorkLabel (Work : Type)
  | validate | countInc | countLoop | readRecord | lengthInc | lengthLoop | readBit | eof
  | recopy | restore | send | skip
  | work (stage : Work)
  deriving Fintype

private def countedWorkCode {Work : Type} (start : Work)
    (work : (Work → RetainLabel (CountedWorkLabel Work)) →
      RetainLabel (CountedWorkLabel Work) → RetainLabel (CountedWorkLabel Work) →
      Work → Instruction RetainStack (RetainLabel (CountedWorkLabel Work))) :
    CountedWorkLabel Work → Instruction RetainStack (RetainLabel (CountedWorkLabel Work))
  | .validate => .pop .source (unaryNext (.body .countInc) (.body .countLoop) .rejectSource)
  | .countInc => .push .count true (.body .validate)
  | .countLoop => .pop .count (fun b => if b.isSome then .body .readRecord else .body .eof)
  | .readRecord => .pop .source (unaryNext (.body .lengthInc) (.body .lengthLoop) .rejectSource)
  | .lengthInc => .push .length true (.body .readRecord)
  | .lengthLoop => .pop .length (fun b => if b.isSome then .body .readBit else .body .countLoop)
  | .readBit => .pop .source (fun b => if b.isSome then .body .lengthLoop else .rejectSource)
  | .eof => .pop .source (fun b => if b.isSome then .rejectSource else .body .recopy)
  | .recopy => .duplicate .original .a .b (by decide) (by decide) (by decide) (.body .restore)
  | .restore => .transfer .a .original (by decide) (.body .send)
  | .send => .transfer .b .source (by decide) (.body .skip)
  | .skip => .pop .source (unaryNext (.body .skip) (.body (.work start)) .rejectSource)
  | .work stage => work (fun w => .body (.work w)) .finish .rejectSource stage

private theorem countedWorkTime {Work : Type} [Fintype Work] (entry : Work)
    (work : (Work → RetainLabel (CountedWorkLabel Work)) →
      RetainLabel (CountedWorkLabel Work) → RetainLabel (CountedWorkLabel Work) →
      Work → Instruction RetainStack (RetainLabel (CountedWorkLabel Work)))
    (g : List Word → List Word) (time : Polynomial Nat)
    (run : ∀ input (records : List Word),
      Runs (retainingCode .validate (countedWorkCode entry work))
        ⟨some (.body (.work entry)), some false, retainWork input (recordStream records) [] []⟩
        ⟨some .finish, none, retainWork input [] (recordStream (g records)).reverse
          (List.replicate (g records).length true)⟩ (time.eval (recordStream records).length)) :
    RetainingTime (fun input => reply (((readWhole input).map g).map writeCounted)) := by
  let core := countedWorkCode entry work
  let code := retainingCode .validate core
  refine retainingCountedTime .validate core (fun input => (readWhole input).map g)
    (Polynomial.C 11 * (Polynomial.X + 1) + time) ?_
  intro input
  have validate := validateCountedWords code .source .count .length
    (by decide) (by decide) (by decide) (.body .validate) (.body .countInc) (.body .countLoop)
    (.body .readRecord) (.body .lengthInc) (.body .lengthLoop) (.body .readBit)
    (.body .eof) (.body .recopy) .rejectSource
    rfl rfl rfl rfl rfl rfl rfl rfl (retainInput input) none input rfl rfl
  have hm (w : Word) : update (retainInput input) .source w = retainWork input w [] [] := by
    funext k
    cases k <;> rfl
  rw [hm input, hm [], retainWork_value] at validate
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  cases h : readWhole input with
  | none =>
    rw [h] at validate
    obtain ⟨out, hl, hk, hr⟩ := validate
    refine ⟨out, hl, ?_, hr.mono ?_⟩
    · intro k hn
      cases k <;> first | exact False.elim (hn trivial) |
        exact hk _ (by decide) (by decide) (by decide)
    · omega
  | some records =>
    simp only [h, Option.map_some] at validate ⊢
    have counted : readCounted input = some (records, []) := by
      cases hc : readCounted input with
      | none => simp [readWhole, hc] at h
      | some p =>
        obtain ⟨xs, tail⟩ := p
        cases tail with
        | nil => simpa [readWhole, hc] using h
        | cons b tail => simp [readWhole, hc] at h
    have word := codec.2.1 input records [] counted
    rw [List.append_nil] at word
    have parse : readUnary input = some (records.length, recordStream records) := by
      rw [word]
      exact readUnary_encode records.length (recordStream records)
    have size : input.length = records.length + 1 + (recordStream records).length := by
      rw [word]
      simp [writeCounted, unary, recordStream]
      omega
    have copy := copy_runs code .original .source .a .b (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (.body .recopy) (.body .restore) (.body .send)
      (.body .skip) rfl rfl rfl (retainInput input) rfl rfl none
    change ExactRuns code _ ⟨some (.body .skip), none,
      update (retainInput input) .source (input ++ [])⟩ (3 * (input.length + 1)) at copy
    rw [List.append_nil, hm] at copy
    have skip := skipUnary_runs code .source (.body .skip) (.body (.work entry)) .rejectSource
      rfl (retainInput input) none input
    simp only [parse] at skip
    rw [hm input, hm (recordStream records)] at skip
    have htime : time.eval (recordStream records).length ≤ time.eval input.length :=
      polynomial_eval_mono time (by omega)
    have htotal := (((validate.append (copy.bounded le_rfl)).append (skip.bounded le_rfl)).append
      ((run input records).mono htime))
    exact htotal.mono (by omega)

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open TimeModelSpec (Word)
open Function (update)
open Turing

private inductive DedupStage where
  | start | restoreHead (bit : Bool) | record | increment | saveTrue | saveFalse
  | loop | collect | saveBit (bit : Bool)
  | copy | restore | send | membership (stage : SearchLabel)
  | drop | itemForward | append | tick
  deriving Fintype

private def dedupSearchSlots : SearchPort → RetainStack
  | .input => .search
  | .counter => .searchLength
  | .candidate => .candidate
  | .item => .comparison
  | .left => .trial
  | .saved => .a
  | .buffer => .b

private theorem dedupSearchSlots_injective : Function.Injective dedupSearchSlots := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

private def dedupWorkCode {Label : Type} (label : DedupStage → Label)
    (finish reject : Label) : DedupStage → Instruction RetainStack Label
  | .start => .pop .source (fun b => b.elim finish (fun bit => label (.restoreHead bit)))
  | .restoreHead bit => .push .source bit (label .record)
  | .record => .pop .source (unaryNext (label .increment) (label .saveFalse) reject)
  | .increment => .push .length true (label .saveTrue)
  | .saveTrue => .push .candidate true (label .record)
  | .saveFalse => .push .candidate false (label .loop)
  | .loop => .pop .length (fun b => if b.isSome then label .collect else label .copy)
  | .collect => .pop .source (unaryNext (label (.saveBit true)) (label (.saveBit false)) reject)
  | .saveBit bit => .push .candidate bit (label .loop)
  | .copy => .duplicate .source .a .b (by decide) (by decide) (by decide) (label .restore)
  | .restore => .transfer .a .source (by decide) (label .send)
  | .send => .transfer .b .search (by decide) (label (.membership .probe))
  | .membership stage => searchCode dedupSearchSlots dedupSearchSlots_injective
      (fun l => label (.membership l)) (fun found => if found then label .drop else label .itemForward)
      reject stage
  | .drop => .discard .candidate (label .start)
  | .itemForward => .transfer .candidate .trial (by decide) (label .append)
  | .append => .transfer .trial .accumulator (by decide) (label .tick)
  | .tick => .push .count true (label .start)

private theorem recordStream_length_ge (xs : List Word) : xs.length ≤ (recordStream xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, recordStream_cons_length]
    have hx : 1 ≤ (TimeModelSpec.pairWords x []).length := by
      simp [TimeModelSpec.pairWords]
      omega
    omega

private theorem dedupTraverseBound {Label : Type} (code : Label → Instruction RetainStack Label)
    (label : DedupStage → Label) (finish reject : Label)
    (hc : ∀ l, code (label l) = dedupWorkCode label finish reject l)
    (input : Word) (budget : Nat) (records : List Word) (hbudget : (recordStream records).length ≤ budget)
    (rev : Word) (count : Nat) (r : Option Bool) :
    Runs code
      ⟨some (label .start), r, retainWork input (recordStream records) rev (List.replicate count true)⟩
      ⟨some finish, none, retainWork input [] ((recordStream records.dedup).reverse ++ rev)
          (List.replicate (count + records.dedup.length) true)⟩
      ((recordStream records).length * (100 * (budget + 1)) + 1) := by
  induction records generalizing rev count r with
  | nil =>
    simp only [recordStream, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.zero_add,
      List.dedup_nil, List.reverse_nil, List.nil_append, Nat.add_zero]
    apply Runs.one
    simp [compile, hc, dedupWorkCode, retainWork]
  | cons x xs ih =>
    let raw := TimeModelSpec.pairWords x []
    let tail := recordStream xs
    let bits := recordStream (x :: xs)
    let mem := fun stream => retainWork input stream rev (List.replicate count true)
    let candidate := update (mem tail) .candidate raw.reverse
    have hlen : bits.length = raw.length + tail.length := recordStream_cons_length x xs
    have hraw : 1 ≤ raw.length := by
      simp [raw, TimeModelSpec.pairWords]
      omega
    change bits.length ≤ budget at hbudget
    have htail : tail.length ≤ budget := by omega
    have hn : xs.length ≤ budget := (recordStream_length_ge xs).trans htail
    have hnonempty : bits ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    obtain ⟨bit, rest, hbits⟩ := List.exists_cons_of_ne_nil hnonempty
    have probe : Runs code ⟨some (label .start), r, mem bits⟩
        ⟨some (label (.restoreHead bit)), some bit, mem rest⟩ 1 := by
      apply Runs.one
      simp [compile, hc, dedupWorkCode, hbits, mem, retainWork]
      funext k
      cases k <;> rfl
    have restoreHead : Runs code ⟨some (label (.restoreHead bit)), some bit, mem rest⟩
        ⟨some (label .record), some bit, mem bits⟩ 1 := by
      apply Runs.one
      simp [compile, hc, dedupWorkCode, hbits, mem, retainWork]
      funext k
      cases k <;> rfl
    have hdecode : TimeModelSpec.unpairWords bits = some (x, tail) := by
      apply (codec.2.2 _ _ _).2
      simp [bits, tail, recordStream, TimeModelSpec.pairWords, List.append_assoc]
    have hscan := scanMarkedRecord code .source .length .candidate (by decide) (by decide) (by decide)
      (label .record) (label .increment) (label .saveTrue) (label .saveFalse) (label .loop)
      (label .collect) (label (.saveBit false)) (label (.saveBit true)) (label .copy) reject
      (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (mem bits) (some bit) bits rfl
    rw [hdecode] at hscan
    have hsource (stream : Word) : update (mem bits) .source stream = mem stream := by
      funext k
      cases k <;> rfl
    have parsed : Runs code ⟨some (label .record), some bit, mem bits⟩
        ⟨some (label .copy), none, candidate⟩ (3 * raw.length) := by
      simpa [hsource, candidate, mem, retainWork, raw, hlen] using hscan
    have hcopy := copy_runs code .source .search .a .b
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (label .copy) (label .restore) (label .send) (label (.membership .probe))
      (hc _) (hc _) (hc _) candidate rfl rfl none
    have copied : Runs code ⟨some (label .copy), none, candidate⟩
        ⟨some (label (.membership .probe)), none, update candidate .search tail⟩
        (3 * (tail.length + 1)) := by
      apply ExactRuns.bounded _ le_rfl
      simpa [candidate, mem, retainWork] using hcopy
    have searched := searchMember_runs code dedupSearchSlots dedupSearchSlots_injective
      (fun l => label (.membership l)) (fun found => if found then label .drop else label .itemForward)
      reject (fun l => hc (.membership l)) candidate x rfl rfl rfl rfl rfl rfl xs none
    have hclearSearch : update candidate .search [] = candidate := by
      exact Function.update_eq_self _ _
    let searchTime := xs.length * (15 * (raw.length + 1) + 3) + 5 * tail.length + 1
    have searchStep : Runs code ⟨some (label (.membership .probe)), none, update candidate .search tail⟩
        ⟨some (if x ∈ xs then label .drop else label .itemForward), none, candidate⟩ searchTime := by
      simpa only [tail, searchTime, raw, dedupSearchSlots, hclearSearch, decide_eq_true_eq] using searched
    have first := ((((probe.append restoreHead).append parsed).append copied).append searchStep)
    have firstBound : 1 + 1 + 3 * raw.length + 3 * (tail.length + 1) + searchTime +
        (2 * raw.length + 3) ≤ raw.length * (100 * (budget + 1)) := by
      have hcost := Nat.mul_le_mul hn (show 15 * (raw.length + 1) + 3 ≤ 33 * raw.length by omega)
      rw [← Nat.mul_assoc, Nat.mul_comm budget 33, Nat.mul_assoc, Nat.mul_comm budget raw.length] at hcost
      have hplane := Nat.le_mul_of_pos_right (budget + 1) (show 0 < raw.length by omega)
      have hplane' : budget + 1 ≤ raw.length * (budget + 1) := by simpa [Nat.mul_comm] using hplane
      have hproduct : raw.length * budget ≤ raw.length * (budget + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hp := Nat.mul_le_mul_left 33 hproduct
      have hwidth := Nat.le_mul_of_pos_right raw.length (show 0 < budget + 1 by omega)
      rw [Nat.mul_left_comm raw.length 100]
      dsimp only [searchTime]
      omega
    have hrecTime : raw.length * (100 * (budget + 1)) + (tail.length * (100 * (budget + 1)) + 1) =
        bits.length * (100 * (budget + 1)) + 1 := by rw [hlen, Nat.add_mul, Nat.add_assoc]
    by_cases hmem : x ∈ xs
    · rw [ite_eq_left hmem] at first
      have drop := discard_runs code (label .drop) (label .start) .candidate (hc _) candidate none
      have hdrop : Runs code ⟨some (label .drop), none, candidate⟩
          ⟨some (label .start), none, mem tail⟩ (raw.length + 1) := by
        apply ExactRuns.bounded _ le_rfl
        have hmem' : update candidate .candidate [] = mem tail := by
          rw [show candidate = update (mem tail) .candidate raw.reverse from rfl,
            Function.update_idem]
          exact Function.update_eq_self _ _
        rw [hmem'] at drop
        simpa [candidate] using drop
      have ready := (first.append hdrop).mono (by omega : _ ≤ raw.length * (100 * (budget + 1)))
      have next := ih htail rev count none
      rw [List.dedup_cons_of_mem hmem]
      exact hrecTime ▸ ready.append next
    · rw [ite_eq_right hmem] at first
      let forward := update (mem tail) .trial raw
      have hreverse := transfer_runs code (label .itemForward) (label .append) .candidate .trial
        (by decide) (hc _) candidate none
      have hforward : Runs code ⟨some (label .itemForward), none, candidate⟩
          ⟨some (label .append), none, forward⟩ (raw.length + 1) := by
        apply ExactRuns.bounded _ le_rfl
        have hmem' : update candidate .candidate [] = mem tail := by
          rw [show candidate = update (mem tail) .candidate raw.reverse from rfl,
            Function.update_idem]
          exact Function.update_eq_self _ _
        rw [hmem'] at hreverse
        simpa [candidate, mem, retainWork, forward] using hreverse
      have hsave := transfer_runs code (label .append) (label .tick) .trial .accumulator
        (by decide) (hc _) forward none
      let rev' := raw.reverse ++ rev
      let active := retainWork input tail rev' (List.replicate count true)
      have saved : Runs code ⟨some (label .append), none, forward⟩
          ⟨some (label .tick), none, active⟩ (raw.length + 1) := by
        apply ExactRuns.bounded _ le_rfl
        have hs : forward .trial = raw := by rfl
        have ha : forward .accumulator = rev := by rfl
        rw [hs, ha] at hsave
        have hm : update (update forward .trial []) .accumulator (raw.reverse ++ rev) = active := by
          funext k
          cases k <;> rfl
        rwa [hm] at hsave
      have tick : Runs code ⟨some (label .tick), none, active⟩
          ⟨some (label .start), none, retainWork input tail rev' (List.replicate (count + 1) true)⟩ 1 := by
        apply Runs.one
        simp [compile, hc, dedupWorkCode, active, retainWork, List.replicate_succ]
        funext k
        cases k <;> rfl
      have ready := (((first.append hforward).append saved).append tick).mono
        (by omega : _ ≤ raw.length * (100 * (budget + 1)))
      have next := ih htail rev' (count + 1) none
      have hs : (recordStream xs.dedup).reverse ++ rev' =
          (recordStream (x :: xs.dedup)).reverse ++ rev := by
        simp [recordStream, rev', raw, List.reverse_append, List.append_assoc]
      have hn : count + 1 + xs.dedup.length = count + (x :: xs.dedup).length := by
        simp only [List.length_cons]; omega
      rw [List.dedup_cons_of_notMem hmem]
      have full := hrecTime ▸ ready.append next
      simpa only [hs, hn] using full

private theorem dedupTraverse {Label : Type} (code : Label → Instruction RetainStack Label)
    (label : DedupStage → Label) (finish reject : Label)
    (hc : ∀ l, code (label l) = dedupWorkCode label finish reject l)
    (input : Word) (records : List Word) (r : Option Bool) :
    Runs code ⟨some (label .start), r, retainWork input (recordStream records) [] []⟩
      ⟨some finish, none, retainWork input [] (recordStream records.dedup).reverse
        (List.replicate records.dedup.length true)⟩
      (100 * ((recordStream records).length + 1)^2) := by
  let n := (recordStream records).length
  have h := dedupTraverseBound code label finish reject hc input n records le_rfl [] 0 r
  have hbound : n * (100 * (n + 1)) + 1 ≤ 100 * (n + 1)^2 := by
    rw [pow_two, Nat.mul_left_comm 100]
    simp only [Nat.mul_comm 100 (n + 1), Nat.succ_mul]
    have hpos : 1 ≤ 100 * (n + 1) := by omega
    omega
  simpa [n] using h.mono hbound

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec
open Polynomial (C X)

theorem dedupTime : DedupTime := by
  unfold DedupTime FrameWordScansSpec.dedup
  simp only [← Option.map_map]
  apply countedWorkTime .start dedupWorkCode List.dedup (C 100 * (X + 1)^2)
  intro input records
  have h := dedupTraverse (retainingCode .validate (countedWorkCode .start dedupWorkCode))
    (fun phase => .body (.work phase)) .finish .rejectSource (fun _ => rfl) input records (some false)
  simpa only [recordStream, recordStream, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h

end TopicsUA.CSP.FrameWordScans

namespace TopicsUA.CSP.FrameWordScansSpec.Scoped

open Turing
open Function (update)
open Polynomial (C X)
open TimeModelSpec (Word polyTime)

private inductive SecondPhase (L : Type) where
  | send | run (label : L)
  deriving Fintype

private abbrev RightAlphabet (n : FinTM2) : Option n.K → Type
  | none => Bool
  | some k => n.Γ k

private def rightMemory (n : FinTM2) (right : ∀ k, List (n.Γ k)) (buffer : Word) :
    ∀ k, List (RightAlphabet n k)
  | none => buffer
  | some k => right k

@[simp] private theorem rightMemory_none (n : FinTM2) (right : ∀ k, List (n.Γ k)) (buffer : Word) :
    rightMemory n right buffer none = buffer := rfl

@[simp] private theorem rightMemory_some (n : FinTM2) (right : ∀ k, List (n.Γ k)) (buffer : Word) (k : n.K) :
    rightMemory n right buffer (some k) = right k := rfl

private theorem updateRightBuffer (n : FinTM2) (right : ∀ k, List (n.Γ k)) (buffer value : Word) :
    update (rightMemory n right buffer) none value = rightMemory n right value := by
  funext k
  cases k with
  | none => exact Function.update_self _ _ _
  | some k => exact Function.update_of_ne (Option.some_ne_none k) _ _

private theorem updateRightMemory (n : FinTM2) (right : ∀ k, List (n.Γ k)) (buffer : Word)
    (k : n.K) (value : List (n.Γ k)) :
    update (rightMemory n right buffer) (some k) value = rightMemory n (update right k value) buffer := by
  funext i
  cases i with
  | none => exact Function.update_of_ne (by simp : none ≠ some k) _ _
  | some i =>
    obtain rfl | h := eq_or_ne i k
    · rw [Function.update_self, rightMemory_some, Function.update_self]
    · rw [Function.update_of_ne (fun he => h (Option.some.inj he)), rightMemory_some,
        rightMemory_some, Function.update_of_ne h]

private abbrev LinkedStatement (m n : FinTM2) :=
  Statement m (RightAlphabet n) (SecondPhase n.Λ) n.σ

private abbrev LinkedConfiguration (m n : FinTM2) :=
  Configuration m (RightAlphabet n) (SecondPhase n.Λ) n.σ

private def liftRight (m n : FinTM2) : TM2.Stmt n.Γ n.Λ n.σ → LinkedStatement m n
  | .push k f q => .push (.inr (some k)) (fun s => f s.2.1) (liftRight m n q)
  | .peek k f q => .peek (.inr (some k)) (fun s a => (s.1, f s.2.1 a, s.2.2)) (liftRight m n q)
  | .pop k f q => .pop (.inr (some k)) (fun s a => (s.1, f s.2.1 a, s.2.2)) (liftRight m n q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (liftRight m n q)
  | .branch f q r => .branch (fun s => f s.2.1) (liftRight m n q) (liftRight m n r)
  | .goto f => .goto (fun s => .caller (.run (f s.2.1)))
  | .halt => .halt

private def liftRightConfiguration (m n : FinTM2) (left : ∀ k, List (m.Γ k))
    (localState : m.σ) (buffer : Word) (b : Option Bool) (right : n.Cfg) : LinkedConfiguration m n :=
  ⟨right.l.map (fun l => .caller (.run l)), (localState, right.var, b),
    stackContents m left (rightMemory n right.stk buffer)⟩

private theorem liftRight_stepAux (m n : FinTM2) (q : TM2.Stmt n.Γ n.Λ n.σ)
    (left : ∀ k, List (m.Γ k)) (right : ∀ k, List (n.Γ k)) (localState : m.σ)
    (hostState : n.σ) (buffer : Word) (b : Option Bool) :
    TM2.stepAux (liftRight m n q) (localState, hostState, b)
      (stackContents m left (rightMemory n right buffer)) =
    liftRightConfiguration m n left localState buffer b (TM2.stepAux q hostState right) := by
  induction q generalizing right hostState with
  | push k f q ih =>
    simpa only [liftRight, TM2.stepAux, stackContents_inr, updateCaller, updateRightMemory,
      rightMemory_some] using ih _ _
  | peek k f q ih =>
    simpa only [liftRight, TM2.stepAux, stackContents_inr, rightMemory_some] using ih _ _
  | pop k f q ih =>
    simpa only [liftRight, TM2.stepAux, stackContents_inr, updateCaller, updateRightMemory,
      rightMemory_some] using ih _ _
  | load f q ih => simpa only [liftRight, TM2.stepAux] using ih _ _
  | branch f p q ihp ihq =>
    cases h : f hostState
    · simpa [liftRight, h] using ihq right hostState
    · simpa [liftRight, h] using ihp right hostState
  | goto => rfl
  | halt => rfl

private theorem right_simulation (m n : FinTM2)
    (program : Phase m.Λ (SecondPhase n.Λ) → LinkedStatement m n)
    (hcode : ∀ l, program (.caller (.run l)) = liftRight m n (n.m l))
    (left : ∀ k, List (m.Γ k)) (localState : m.σ) (buffer : Word) (b : Option Bool)
    {start finish : n.Cfg} {time : Nat}
    (h : (flip Option.bind n.step)^[time] (some start) = some finish) :
    Steps program (liftRightConfiguration m n left localState buffer b start)
      (liftRightConfiguration m n left localState buffer b finish) time := by
  unfold Steps
  induction time generalizing start with
  | zero =>
    have he : start = finish := Option.some.inj h
    subst finish
    rfl
  | succ time ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨l, s, right⟩ := start
    cases l with
    | none =>
      change (flip Option.bind n.step)^[time] none = some finish at h
      rw [iterate_none] at h
      contradiction
    | some l =>
      let next := TM2.stepAux (n.m l) s right
      change (flip Option.bind n.step)^[time] (some next) = some finish at h
      have step : (flip Option.bind (TM2.step program))
          (some (liftRightConfiguration m n left localState buffer b ⟨some l, s, right⟩)) =
            some (liftRightConfiguration m n left localState buffer b next) := by
        change some (TM2.stepAux (program (.caller (.run l))) (localState, s, b)
          (stackContents m left (rightMemory n right buffer))) = _
        rw [hcode]
        exact congrArg some (liftRight_stepAux m n _ left right localState s buffer b)
      rw [step]
      exact ih h

private def composedCode {α β γ : Type} {ea : α → Word} {em : β → Word} {eb : γ → Word}
    {f : α → β} {g : β → γ}
    (m : TM2ComputableInPolyTime ea em f) (n : TM2ComputableInPolyTime em eb g) :
    Phase m.tm.Λ (SecondPhase n.tm.Λ) → LinkedStatement m.tm n.tm
  | .localRun l => liftLocal m.tm (m.tm.m l)
  | .receive => move m.tm (.inl m.tm.k₁) (.inr none)
      m.outputAlphabet (Equiv.refl Bool) .receive (.caller .send)
  | .caller .send => move m.tm (.inr none) (.inr (some n.tm.k₀))
      (Equiv.refl Bool) n.inputAlphabet (.caller .send) (.caller (.run n.tm.main))
  | .caller (.run l) => liftRight m.tm n.tm (n.tm.m l)
  | _ => .halt

private def composedMachine {α β γ : Type} {ea : α → Word} {em : β → Word} {eb : γ → Word}
    {f : α → β} {g : β → γ}
    (m : TM2ComputableInPolyTime ea em f) (n : TM2ComputableInPolyTime em eb g) : FinTM2 := by
  letI := m.tm.kFin
  letI := m.tm.ΛFin
  letI := m.tm.σFin
  letI := n.tm.kFin
  letI := n.tm.ΛFin
  letI := n.tm.σFin
  exact {
    K := m.tm.K ⊕ Option n.tm.K
    k₀ := .inl m.tm.k₀
    k₁ := .inr (some n.tm.k₁)
    Γ := Alphabet m.tm (RightAlphabet n.tm)
    Λ := Phase m.tm.Λ (SecondPhase n.tm.Λ)
    main := .localRun m.tm.main
    σ := State m.tm n.tm.σ
    initialState := (m.tm.initialState, n.tm.initialState, none)
    Γk₀Fin := m.tm.Γk₀Fin
    m := composedCode m n }

private theorem composed_initial {α β γ : Type} {ea : α → Word} {em : β → Word} {eb : γ → Word}
    {f : α → β} {g : β → γ}
    (m : TM2ComputableInPolyTime ea em f) (n : TM2ComputableInPolyTime em eb g)
    (x : List (m.tm.Γ m.tm.k₀)) :
    initList (composedMachine m n) x =
      (liftConfiguration m.tm (initList m.tm x) (rightMemory n.tm (fun _ => []) [])
        n.tm.initialState none : LinkedConfiguration m.tm n.tm) := by
  unfold initList liftConfiguration
  congr 1
  funext k
  change m.tm.K ⊕ Option n.tm.K at k
  cases k with
  | inl k =>
    by_cases h : k = m.tm.k₀
    · subst k; simp [composedMachine]; rfl
    · simp [composedMachine, h]
  | inr k =>
    cases k <;> simp [composedMachine]

private theorem composed_final {α β γ : Type} {ea : α → Word} {em : β → Word} {eb : γ → Word}
    {f : α → β} {g : β → γ}
    (m : TM2ComputableInPolyTime ea em f) (n : TM2ComputableInPolyTime em eb g)
    (z : List (n.tm.Γ n.tm.k₁)) :
    haltList (composedMachine m n) z =
      liftRightConfiguration m.tm n.tm (fun _ => []) m.tm.initialState [] none (haltList n.tm z) := by
  unfold haltList liftRightConfiguration
  congr 1
  funext k
  change m.tm.K ⊕ Option n.tm.K at k
  cases k with
  | inl k => simp [composedMachine]
  | inr k =>
    cases k with
    | none => simp [composedMachine]
    | some k =>
      by_cases h : k = n.tm.k₁
      · subst k; simp [composedMachine]; rfl
      · simp [composedMachine, h]

private theorem composed_runs {α β γ : Type} {ea : α → Word} {em : β → Word} {eb : γ → Word}
    {f : α → β} {g : β → γ}
    (m : TM2ComputableInPolyTime ea em f) (n : TM2ComputableInPolyTime em eb g) (a : α) :
    let out := X + C (maxWrites m.tm) * m.time
    let p := m.time + C 2 * (out + 1) + n.time.comp out
    ProgramRuns (composedCode m n)
      (initList (composedMachine m n) ((ea a).map m.inputAlphabet.symm))
      (haltList (composedMachine m n) ((eb (g (f a))).map n.outputAlphabet.symm))
      (p.eval (ea a).length) := by
  dsimp only
  erw [composed_initial m n ((ea a).map m.inputAlphabet.symm),
    composed_final m n ((eb (g (f a))).map n.outputAlphabet.symm)]
  let first := m.tm
  let second := n.tm
  let xs := (ea a).map m.inputAlphabet.symm
  let word := em (f a)
  let y := word.map m.outputAlphabet.symm
  let input := word.map n.inputAlphabet.symm
  let z := (eb (g (f a))).map n.outputAlphabet.symm
  let checkedFirst := m.outputsFun a
  let checkedSecond := n.outputsFun (f a)
  let program := composedCode m n
  let rightEmpty := rightMemory second (fun _ => []) []
  let rightBuffered := rightMemory second (fun _ => []) word.reverse
  let transition : LinkedConfiguration first second :=
    ⟨some (.caller .send), (first.initialState, second.initialState, none),
      stackContents first (fun _ => []) rightBuffered⟩
  have runFirst : Steps program (liftConfiguration first (initList first xs) rightEmpty second.initialState none)
      (liftConfiguration first (haltList first y) rightEmpty second.initialState none) checkedFirst.steps :=
    local_simulation first program (fun _ => rfl) rightEmpty second.initialState none checkedFirst.evals_in_steps
  have receive : Steps program (liftConfiguration first (haltList first y) rightEmpty second.initialState none)
      transition (word.length + 1) := by
    have h := move_steps first program (.inl first.k₁) (.inr none) Sum.inl_ne_inr
      m.outputAlphabet (Equiv.refl Bool) .receive (.caller .send) rfl
      (stackContents first (haltList first y).stk rightEmpty) first.initialState second.initialState none
    have hsrc : (haltList first y).stk first.k₁ = y := by simp [haltList]
    have hclear : update (haltList first y).stk first.k₁ [] = fun _ => [] := by
      rw [halt_memory, Function.update_idem, Function.update_eq_self]
    change Steps program ⟨some .receive, (first.initialState, second.initialState, none),
      stackContents first (haltList first y).stk rightEmpty⟩ _ _
    simpa [transition, updateLocal, updateCaller, hsrc, hclear, rightEmpty, rightBuffered,
      updateRightBuffer, y, ← List.map_reverse, List.map_map, Function.comp_def] using h
  have send : Steps program transition
      (liftRightConfiguration first second (fun _ => []) first.initialState [] none (initList second input))
      (word.length + 1) := by
    have h := move_steps first program (.inr none) (.inr (some second.k₀))
      (fun h => (show (none : Option second.K) ≠ some second.k₀ by simp) (Sum.inr.inj h))
      (Equiv.refl Bool) n.inputAlphabet (.caller .send) (.caller (.run second.main)) rfl
      (stackContents first (fun _ => []) rightBuffered) first.initialState second.initialState none
    change Steps program _ ⟨some (.caller (.run second.main)), (first.initialState, second.initialState, none),
      stackContents first (fun _ => []) (rightMemory second (initList second input).stk [])⟩ _
    simpa [transition, updateCaller, updateRightBuffer, updateRightMemory, rightBuffered, input,
      init_memory] using h
  have runSecond : Steps program
      (liftRightConfiguration first second (fun _ => []) first.initialState [] none (initList second input))
      (liftRightConfiguration first second (fun _ => []) first.initialState [] none (haltList second z))
      checkedSecond.steps :=
    right_simulation first second program (fun _ => rfl) (fun _ => []) first.initialState [] none
      checkedSecond.evals_in_steps
  have both := ((runFirst.append receive).append send).append runSecond
  refine ⟨⟨⟨_, both⟩, ?_⟩⟩
  let outSize := (X + C (maxWrites first) * m.time).eval (ea a).length
  have hsize : word.length ≤ outSize := by
    simpa [outSize, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] using
      output_length_bound m a
  have h₁ : checkedFirst.steps ≤ m.time.eval (ea a).length := checkedFirst.steps_le_m
  have h₂ : checkedSecond.steps ≤ n.time.eval outSize :=
    checkedSecond.steps_le_m.trans (FrameWordScans.polynomial_eval_mono n.time hsize)
  change checkedFirst.steps + (word.length + 1) + (word.length + 1) + checkedSecond.steps ≤ _
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
  change _ ≤ m.time.eval (ea a).length + 2 * (outSize + 1) + n.time.eval outSize
  omega

end TopicsUA.CSP.FrameWordScansSpec.Scoped

namespace TopicsUA.CSP.FrameWordScans

open FrameWordScansSpec.Scoped
open TimeModelSpec (Word polyTime)
open Polynomial (C X)

/-- Link two finite-alphabet transducers with disjoint stacks. The intermediate
word passes through a reverse buffer before the second machine starts. -/
theorem polyTime_comp {α β γ : Type} {ea : α → Word} {em : β → Word} {eb : γ → Word}
    {f : α → β} {g : β → γ} (hf : polyTime ea em f) (hg : polyTime em eb g) :
    polyTime ea eb (g ∘ f) := by
  obtain ⟨m, ⟨hm⟩⟩ := hf
  obtain ⟨n, ⟨hn⟩⟩ := hg
  let out := X + C (maxWrites m.tm) * m.time
  refine ⟨{ tm := composedMachine m n
            inputAlphabet := m.inputAlphabet
            outputAlphabet := n.outputAlphabet
            time := m.time + C 2 * (out + 1) + n.time.comp out
            outputsFun := fun a => Classical.choice (composed_runs m n a) }, ⟨?_⟩⟩
  intro k
  change Fintype (Alphabet m.tm (RightAlphabet n.tm) k)
  cases k with
  | inl k => exact hm k
  | inr k =>
    cases k with
    | none => exact Bool.fintype
    | some k => exact hn k

end TopicsUA.CSP.FrameWordScans
