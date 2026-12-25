import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_SparsePrint
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.ReplacementReduction

open Specs.JointGeometry.BinaryModel
open Specs.JointGeometry.Transducers
open Specs.JointGeometry.ReplacementReduction (SparsePrintTime printInput difference)
open private putStack putStack_other topBit nat_read_inverse bits_nonempty
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

-- Stack 0 carries the success flag. Stacks 1 and 2 are scratch space.
-- Stack 3 holds an individual payload, 4 the word count, and 5 the rule count.
private abbrev Reg := Registers 6
private abbrev Prog := Program 6

private def ready (work : Finset (Fin 6)) (r : Reg) : Prop :=
  ∀ i ∈ work, r.stack i = []

private def keeps (r z : Reg) : Prop :=
  ∀ i : Fin 6, i ≠ 0 → z.stack i = r.stack i

private theorem ready_after {work : Finset (Fin 6)} {r z : Reg}
    (hwork : 0 ∉ work) (hr : ready work r) (hz : keeps r z) : ready work z :=
  fun i hi => (hz i (fun h => hwork (h ▸ hi))).trans (hr i hi)

private def ok (v : View 6) : Bool := v.2 0 == some true

private theorem ok_view (x : Bits) (r : Reg) : ok (r.view x) = topBit r 0 := by
  change ((r.stack 0).head? == some true) = (r.stack 0).head?.getD false
  cases (r.stack 0).head? with
  | none => rfl
  | some b => cases b <;> rfl

private def nop : Prog := scanEdit fun _ => .keep

private theorem nop_runs (x : Bits) (r : Reg) : nop.Executes x r r 1 := by
  simpa [nop, scanEdit, Edit.apply, StackChange.apply, Move.offset] using
    (Program.Executes.edit (input := x) (fun _ => ⟨fun _ => .keep, .stay, none⟩) r)

private def checked (p : Prog) : Prog := .branch ok p nop

private theorem checked_yes {x : Bits} {p : Prog} {r z : Reg} {t : ℕ}
    (h : topBit r 0 = true) (hp : p.Executes x r z t) :
    (checked p).Executes x r z (1 + t) :=
  .yes ((ok_view x r).trans h) hp

private theorem checked_no (x : Bits) (p : Prog) (r : Reg) (h : topBit r 0 = false) :
    (checked p).Executes x r r 2 :=
  .no ((ok_view x r).trans h) (nop_runs x r)

private def scanResult (pre suffix : Bits) (r z : Reg) (result : Option (Bits × Bits)) : Prop :=
  match result with
  | none => topBit z 0 = false
  | some (out, tail) =>
      ∃ part : Bits, suffix = part ++ tail ∧ z.head = ((pre ++ part).length : ℤ) ∧
        topBit z 0 = true ∧ z.reversed = out.reverse ++ r.reversed

/-- A scan restores its work stacks and describes exactly the output and head
position on success. On failure it clears the success flag. -/
private def Runs (work : Finset (Fin 6)) (x : Bits) (p : Prog) (parse : Parser Bits)
    (cost : ℕ) : Prop :=
  ∀ pre suffix r, x = pre ++ suffix → r.head = (pre.length : ℤ) → ready work r →
    topBit r 0 = true →
    ∃ z t, p.Executes x r z t ∧ t ≤ cost ∧ keeps r z ∧
      scanResult pre suffix r z (parse suffix)

private theorem Runs.enlarge {a b : Finset (Fin 6)} {x : Bits} {p : Prog}
    {parse : Parser Bits} {cost : ℕ} (h : Runs a x p parse cost) (hab : a ⊆ b) :
    Runs b x p parse cost :=
  fun pre suffix r hx hh hr hf => h pre suffix r hx hh (fun i hi => hr i (hab hi)) hf

private def appendOutput (p q : Parser Bits) : Parser Bits := fun input => do
  let (a, tail) ← p input
  let (b, rest) ← q tail
  pure (a ++ b, rest)

private def nextScan (p q : Prog) : Prog := .seq p (checked q)

private theorem runs_next {work : Finset (Fin 6)} {x : Bits} {p q : Prog}
    {a b : Parser Bits} {m n : ℕ} (hw : 0 ∉ work)
    (hp : Runs work x p a m) (hq : Runs work x q b n) :
    Runs work x (nextScan p q) (appendOutput a b) (m + n + 2) := by
  intro pre suffix r hx hh hr hf
  obtain ⟨s, t, hs, ht, hsk, hsa⟩ := hp pre suffix r hx hh hr hf
  cases ha : a suffix with
  | none =>
    rw [ha] at hsa
    exact ⟨s, t + 2, .seq hs (checked_no x q s hsa), by omega, hsk,
      by simpa [appendOutput, ha] using hsa⟩
  | some data =>
    obtain ⟨v, tail⟩ := data
    rw [ha] at hsa
    obtain ⟨part, he, hsh, hsf, hso⟩ := hsa
    have hx' : x = (pre ++ part) ++ tail := by rw [hx, he, List.append_assoc]
    obtain ⟨z, u, hz, hu, hzk, hzb⟩ := hq _ _ s hx' hsh (ready_after hw hr hsk) hsf
    refine ⟨z, t + (1 + u), .seq hs (checked_yes hsf hz), by omega,
      fun i hi => (hzk i hi).trans (hsk i hi), ?_⟩
    cases hb : b tail with
    | none =>
      rw [hb] at hzb
      simpa [appendOutput, ha, hb, scanResult] using hzb
    | some data =>
      obtain ⟨w, rest⟩ := data
      rw [hb] at hzb
      obtain ⟨part', he', hzh, hzf, hzo⟩ := hzb
      have hab : appendOutput a b suffix = some (v ++ w, rest) := by simp [appendOutput, ha, hb]
      rw [hab]
      exact ⟨part ++ part', by rw [he, he', List.append_assoc],
        by simpa [List.append_assoc] using hzh, hzf,
        by simp [hzo, hso, List.reverse_append, List.append_assoc]⟩

private def literal : Bits → Prog
  | [] => nop
  | b :: bs => .seq (emitBit b) (literal bs)

private theorem literal_executes (x : Bits) (r : Reg) (bs : Bits) :
    (literal bs).Executes x r {r with reversed := bs.reverse ++ r.reversed} (bs.length + 1) := by
  induction bs generalizing r with
  | nil => simpa [literal] using nop_runs x r
  | cons b bs ih =>
    have hb : (emitBit b).Executes x r {r with reversed := b :: r.reversed} 1 := by
      simpa [emitBit, scanEdit, Edit.apply, StackChange.apply, Move.offset] using
        (Program.Executes.edit (input := x) (fun _ => ⟨fun _ => .keep, .stay, some b⟩) r)
    simpa [literal, List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      Program.Executes.seq hb (ih _)

private def pureOutput (bs : Bits) : Parser Bits := fun inp => some (bs, inp)

private theorem runs_literal (x : Bits) (work : Finset (Fin 6)) (bs : Bits) :
    Runs work x (literal bs) (pureOutput bs) (bs.length + 1) := by
  intro pre suffix r _ hh _ hf
  exact ⟨_, _, literal_executes x r bs, le_rfl, fun _ _ => rfl,
    [], by simp, by simpa using hh, hf, rfl⟩

/-- Re-emit the frame for a canonical payload, retaining the payload for a counted loop. -/
private def emitPayload (src : Fin 6) : Prog :=
  .seq (copyStack src 2 1)
    (.seq (transferStack 2 1) (.seq (prependFrame 1 2) (emitStack 2)))

private theorem emitPayload_executes (x : Bits) (r : Reg) (src : Fin 6)
    (h1 : src ≠ 1) (h2 : src ≠ 2) (hr1 : r.stack 1 = []) (hr2 : r.stack 2 = [])
    (n : ℕ) (hn : r.stack src = n.bits) :
    (emitPayload src).Executes x r
      {r with reversed := (encodeNat n).reverse ++ r.reversed}
      (13 * n.bits.length + 8) := by
  let s := putStack r 2 n.bits
  have hs : (copyStack src 2 1).Executes x r s (4 * n.bits.length + 2) := by
    simpa [s, hn, hr2] using copyStack_executes x r src 2 1 h2 h1 (by decide) hr1
  let u := putStack (putStack s 2 []) 1 n.bits.reverse
  have hu : (transferStack 2 1).Executes x s u (2 * n.bits.length + 1) := by
    simpa [u, s, putStack, hr1, Function.update_of_ne (show (1 : Fin 6) ≠ 2 by decide)] using
      JointGeometry.Transducers.transferStack_correct x 2 1 s (by decide)
  let v := putStack (putStack u 1 []) 2 (encodeNat n)
  have hv : (prependFrame 1 2).Executes x u v (3 * n.bits.length + 2) := by
    simpa [v, u, putStack, encodeNat, Function.update_of_ne (show (2 : Fin 6) ≠ 1 by decide)] using
      prependFrame_executes x u 1 2 (by decide)
  have he := JointGeometry.Transducers.emitStack_correct x 2 v
  have hv2 : v.stack 2 = encodeNat n := by simp [v, putStack]
  rw [hv2, JointGeometry.BinaryModel.encodeNat_length] at he
  have heq : {(putStack v 2 []) with reversed := (encodeNat n).reverse ++ v.reversed} =
      {r with reversed := (encodeNat n).reverse ++ r.reversed} := by
    simp only [v, u, s, putStack]
    congr 1
    funext i
    by_cases h : i = 1
    · subst i; simp [hr1]
    by_cases h' : i = 2
    · subst i; simp [hr2]
    · simp [Function.update_of_ne h, Function.update_of_ne h']
  change (emitStack 2).Executes x v
    {(putStack v 2 []) with reversed := (encodeNat n).reverse ++ v.reversed} _ at he
  rw [heq] at he
  have hh := Program.Executes.seq hs (Program.Executes.seq hu (Program.Executes.seq hv he))
  have htime : (4 * n.bits.length + 2) +
      ((2 * n.bits.length + 1) + ((3 * n.bits.length + 2) + (2 * (2 * n.size + 1) + 1))) =
      13 * n.bits.length + 8 := by
    rw [Nat.size_eq_bits_len]
    omega
  rw [htime] at hh
  exact hh

private def header (src : Fin 6) : Prog :=
  .seq (scanNatBits 1 src 0) (checked (emitPayload src))

private theorem header_executes (x pre suffix : Bits) (r : Reg) (src : Fin 6)
    (h0 : src ≠ 0) (h1 : src ≠ 1) (h2 : src ≠ 2)
    (hx : x = pre ++ suffix) (hh : r.head = (pre.length : ℤ))
    (hr1 : r.stack 1 = []) (hr2 : r.stack 2 = []) (hrc : r.stack src = []) :
    ∃ z t, (header src).Executes x r z t ∧ t ≤ 17 * x.length + 18 ∧
      (z.stack src).length ≤ x.length ∧
      (∀ i : Fin 6, i ≠ 0 → i ≠ src → z.stack i = r.stack i) ∧
      topBit z 0 = (readNat suffix).isSome ∧
      (∀ n tail, readNat suffix = some (n, tail) →
        z.stack src = n.bits ∧ z.head = ((pre ++ encodeNat n).length : ℤ) ∧
        z.reversed = (encodeNat n).reverse ++ r.reversed) := by
  obtain ⟨s, t, hs, ht, hs1, hsflag, hsize, hso, hkeep, hval⟩ :=
    scanNatBits_executes 1 src 0 (by decide) h1.symm h0 suffix pre r hh hr1 hrc
  rw [← hx] at hs
  have hs2 : s.stack 2 = [] := (hkeep 2 (by decide) h2.symm (by decide)).trans hr2
  have hf : topBit s 0 = (readNat suffix).isSome := by simp [topBit, hsflag]
  have hk (i : Fin 6) (hi : i ≠ 0) (hc : i ≠ src) : s.stack i = r.stack i := by
    by_cases he : i = 1
    · subst i; rw [hs1, hr1]
    · exact hkeep i he hc hi
  have hlen : suffix.length ≤ x.length := by rw [hx, List.length_append]; omega
  cases hn : readNat suffix with
  | none =>
    exact ⟨s, t + 2, .seq hs (checked_no x _ s (by simpa [hn] using hf)),
      by omega, by omega, hk, by simpa [hn] using hf, by simp⟩
  | some data =>
    obtain ⟨n, tail⟩ := data
    obtain ⟨hn', hh'⟩ := hval n tail hn
    have hm := emitPayload_executes x s src h1 h2 hs1 hs2 n hn'
    rw [hn'] at hsize
    refine ⟨_, t + (1 + (13 * n.bits.length + 8)),
      .seq hs (checked_yes (by simpa [hn] using hf) hm), by omega, by simpa [hn'] using hsize.trans hlen,
      hk, by simpa [hn, topBit] using hf, ?_⟩
    intro n' tail' he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨hn', by simp [hh', hh], by simp [hso]⟩

private def natOutput : Parser Bits := fun input => do
  let (n, tail) ← readNat input
  pure (encodeNat n, tail)

private def natScan : Prog := .seq (header 3) (clearStack 3)

private abbrev natWork : Finset (Fin 6) := {1, 2, 3}

private theorem runs_nat (x : Bits) : Runs natWork x natScan natOutput (19 * x.length + 19) := by
  intro pre suffix r hx hh hr _
  have h3 : r.stack 3 = [] := hr 3 (by decide)
  obtain ⟨s, t, hs, ht, hsize, hkeep, hflag, hval⟩ :=
    header_executes x pre suffix r 3 (by decide) (by decide) (by decide) hx hh
      (hr 1 (by decide)) (hr 2 (by decide)) h3
  let z := putStack s 3 []
  have hz := clearStack_executes x s 3
  have hzk : keeps r z := by
    intro i hi
    by_cases h : i = 3
    · subst i; simp [z, putStack, h3]
    · exact (putStack_other _ _ _ _ h).trans (hkeep i hi h)
  have hzf : topBit z 0 = topBit s 0 := by
    simp [z, topBit, putStack_other _ _ _ _ (show (0 : Fin 6) ≠ 3 by decide)]
  refine ⟨z, _, .seq hs hz, by omega, hzk, ?_⟩
  cases h : readNat suffix with
  | none => simp [natOutput, h, hzf, hflag, scanResult]
  | some data =>
    obtain ⟨n, tail⟩ := data
    obtain ⟨_, hhead, hout⟩ := hval n tail h
    have hp : natOutput suffix = some (encodeNat n, tail) := by simp [natOutput, h]
    rw [hp]
    exact ⟨encodeNat n, nat_read_inverse _ _ _ h, hhead, by simp [hzf, hflag, h], hout⟩

private def Consumes (p : Parser Bits) : Prop :=
  ∀ {input out tail}, p input = some (out, tail) → tail.length < input.length

private def BoundedSuffix (p : Parser Bits) : Prop :=
  ∀ {input out tail}, p input = some (out, tail) → tail.length ≤ input.length

private theorem nat_consumes : Consumes natOutput := by
  intro input out tail h
  cases hn : readNat input with
  | none => simp [natOutput, hn] at h
  | some data =>
    obtain ⟨n, rest⟩ := data
    simp [natOutput, hn] at h
    obtain ⟨_, rfl⟩ := h
    rw [nat_read_inverse _ _ _ hn, List.length_append, JointGeometry.BinaryModel.encodeNat_length]
    omega

private theorem append_bounded {p q : Parser Bits} (hp : BoundedSuffix p)
    (hq : BoundedSuffix q) : BoundedSuffix (appendOutput p q) := by
  intro input out tail h
  cases h₁ : p input with
  | none => simp [appendOutput, h₁] at h
  | some data =>
    obtain ⟨u, mid⟩ := data
    cases h₂ : q mid with
    | none => simp [appendOutput, h₁, h₂] at h
    | some data =>
      obtain ⟨v, rest⟩ := data
      simp [appendOutput, h₁, h₂] at h
      obtain ⟨_, rfl⟩ := h
      exact (hq h₂).trans (hp h₁)

private theorem append_consumes {p q : Parser Bits} (hp : BoundedSuffix p)
    (hq : Consumes q) : Consumes (appendOutput p q) := by
  intro input out tail h
  cases h₁ : p input with
  | none => simp [appendOutput, h₁] at h
  | some data =>
    obtain ⟨u, mid⟩ := data
    cases h₂ : q mid with
    | none => simp [appendOutput, h₁, h₂] at h
    | some data =>
      obtain ⟨v, rest⟩ := data
      simp [appendOutput, h₁, h₂] at h
      obtain ⟨_, rfl⟩ := h
      exact (hq h₂).trans_le (hp h₁)

private theorem pure_bounded (b : Bits) : BoundedSuffix (pureOutput b) := by
  intro input out tail h
  simp [pureOutput] at h
  rw [← h.2]

private def repetitions (p : Parser Bits) : ℕ → Parser Bits
  | 0 => pureOutput []
  | n + 1 => appendOutput p (repetitions p n)

private theorem repetitions_bounded {p : Parser Bits} (h : BoundedSuffix p) (n : ℕ) :
    BoundedSuffix (repetitions p n) := by
  induction n with
  | zero => exact pure_bounded []
  | succ n ih => exact append_bounded h ih

private def countTest (src : Fin 6) (v : View 6) : Bool := nonemptyStack src v && ok v

/-- Each successful iteration consumes input. A bad item stops the loop even
if the declared count is much larger than the length of the input. -/
private theorem run_repetitions {work : Finset (Fin 6)} {x : Bits} {p : Prog}
    {parse : Parser Bits} {cost : ℕ} {src : Fin 6} (h0 : src ≠ 0) (h1 : src ≠ 1)
    (hw : 0 ∉ work) (hc : src ∉ work) (hs : 1 ∈ work) (hp : Runs work x p parse cost)
    (hprogress : Consumes parse) (width n : ℕ) (pre suffix : Bits) (r : Reg)
    (hx : x = pre ++ suffix) (hh : r.head = (pre.length : ℤ)) (hr : ready work r)
    (hf : topBit r 0 = true) (hn : r.stack src = n.bits) (hlen : n.bits.length ≤ width) :
    ∃ z t, (readCounted src 1 0 p).Executes x r z t ∧
      t ≤ (suffix.length + 1) * (4 * width + 6 + cost) + 1 ∧ (z.stack src).length ≤ width ∧
      (∀ i : Fin 6, i ≠ 0 → i ≠ src → z.stack i = r.stack i) ∧
      scanResult pre suffix r z (repetitions parse n suffix) := by
  induction n generalizing pre suffix r with
  | zero =>
    have hnil : r.stack src = [] := by simpa using hn
    have ht : countTest src (r.view x) = false := by
      simp [countTest, nonemptyStack, Registers.view, hnil]
    refine ⟨r, 1, Program.Executes.done ht, by omega, by simp [hnil], fun _ _ _ => rfl, ?_⟩
    exact ⟨[], by simp, by simpa using hh, hf, by simp⟩
  | succ n ih =>
    let u := putStack r src n.bits
    obtain ⟨a, ha, hdec⟩ := decrementBits_executes x r src 1 h1 (hr 1 hs) (n + 1)
      (Nat.succ_pos _) hn
    have hu : (decrementBits src 1).Executes x r u a := by simpa [u] using hdec
    have huk (i : Fin 6) (hi : i ≠ src) : u.stack i = r.stack i :=
      putStack_other _ _ _ _ hi
    have hur : ready work u := fun i hi => (huk i (fun h => hc (h ▸ hi))).trans (hr i hi)
    have huf : topBit u 0 = true := by simpa [topBit, huk 0 h0.symm] using hf
    obtain ⟨s, b, hps, hb, hsk, hres⟩ := hp pre suffix u hx hh hur huf
    have hsn : s.stack src = n.bits := by rw [hsk src h0]; simp [u, putStack]
    have hwidth : n.bits.length ≤ width := by
      simp only [Nat.size_eq_bits_len] at hlen ⊢
      exact (Nat.size_le_size (Nat.le_succ n)).trans hlen
    have htest : countTest src (r.view x) = true := by
      rw [countTest, ok_view, hf]
      simp [nonemptyStack, Registers.view, hn,
        bits_nonempty _ (Nat.succ_pos _)]
    have hsk' (i : Fin 6) (hi : i ≠ 0) (hi' : i ≠ src) : s.stack i = r.stack i :=
      (hsk i hi).trans (huk i hi')
    let B := 4 * width + 6 + cost
    have hab : 1 + (a + b) ≤ B := by dsimp [B]; omega
    cases hp' : parse suffix with
    | none =>
      rw [hp'] at hres
      have hstop : countTest src (s.view x) = false := by
        change topBit s 0 = false at hres
        simp [countTest, ok_view, hres]
      have hlarge : B ≤ (suffix.length + 1) * B := by rw [Nat.add_mul, one_mul]; omega
      refine ⟨s, 1 + (a + b) + 1, .next htest (.seq hu hps) (.done hstop), ?_,
        by simpa [hsn] using hwidth, hsk', ?_⟩
      · change _ ≤ (suffix.length + 1) * B + 1
        omega
      · simpa [repetitions, appendOutput, hp', scanResult] using hres
    | some data =>
      obtain ⟨out, tail⟩ := data
      rw [hp'] at hres
      obtain ⟨part, he, hsh, hsf, hso⟩ := hres
      have hx' : x = (pre ++ part) ++ tail := by rw [hx, he, List.append_assoc]
      obtain ⟨z, c, hz, htime, hzsize, hzk, hrest⟩ :=
        ih (pre ++ part) tail s hx' hsh (ready_after hw hur hsk) hsf hsn hwidth
      refine ⟨z, 1 + (a + b) + c, .next htest (.seq hu hps) hz, ?_, hzsize,
        fun i hi hi' => (hzk i hi hi').trans (hsk' i hi hi'), ?_⟩
      · have hshort := hprogress hp'
        have hfactor : (tail.length + 1) * B + B ≤ (suffix.length + 1) * B := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        change c ≤ (tail.length + 1) * B + 1 at htime
        change _ ≤ (suffix.length + 1) * B + 1
        omega
      · cases he' : repetitions parse n tail with
        | none =>
          rw [he'] at hrest
          simpa [repetitions, appendOutput, hp', he', scanResult] using hrest
        | some data =>
          obtain ⟨out', rest⟩ := data
          rw [he'] at hrest
          obtain ⟨part', hp'', hzh, hzf, hzo⟩ := hrest
          have hr' : repetitions parse (n + 1) suffix = some (out ++ out', rest) := by
            simp [repetitions, appendOutput, hp', he']
          rw [hr']
          exact ⟨part ++ part', by rw [he, hp'', List.append_assoc],
            by simpa [List.append_assoc] using hzh, hzf,
            by simp [hzo, hso, u, putStack, List.reverse_append, List.append_assoc]⟩

private def countedOutput (p : Parser Bits) : Parser Bits := fun input => do
  let (n, tail) ← readNat input
  let (out, rest) ← repetitions p n tail
  pure (encodeNat n ++ out, rest)

private theorem counted_consumes {p : Parser Bits} (hp : Consumes p) :
    Consumes (countedOutput p) := by
  intro input out tail h
  cases hn : readNat input with
  | none => simp [countedOutput, hn] at h
  | some data =>
    obtain ⟨n, mid⟩ := data
    cases hm : repetitions p n mid with
    | none => simp [countedOutput, hn, hm] at h
    | some data =>
      obtain ⟨v, rest⟩ := data
      simp [countedOutput, hn, hm] at h
      obtain ⟨_, rfl⟩ := h
      have hle := repetitions_bounded (fun h => (hp h).le) n hm
      rw [nat_read_inverse _ _ _ hn, List.length_append, JointGeometry.BinaryModel.encodeNat_length]
      omega

private def countedScan (src : Fin 6) (p : Prog) : Prog :=
  .seq (nextScan (header src) (readCounted src 1 0 p)) (clearStack src)

private def countCost (L cost : ℕ) : ℕ :=
  19 * L + 21 + ((L + 1) * (4 * L + 6 + cost) + 1)

private theorem runs_counted {work : Finset (Fin 6)} {x : Bits} {p : Prog}
    {parse : Parser Bits} {cost : ℕ} {src : Fin 6} (h0 : src ≠ 0) (h1 : src ≠ 1)
    (h2 : src ≠ 2) (hw : 0 ∉ work) (hc : src ∉ work) (hs : 1 ∈ work) (hb : 2 ∈ work)
    (hp : Runs work x p parse cost) (hprogress : Consumes parse) :
    Runs (insert src work) x (countedScan src p) (countedOutput parse) (countCost x.length cost) := by
  intro pre suffix r hx hh hr _
  have hrc := hr src (Finset.mem_insert_self _ _)
  have hr' : ready work r := fun i hi => hr i (Finset.mem_insert_of_mem hi)
  obtain ⟨s, t, ht, htime, hsize, hkeep, hflag, hval⟩ :=
    header_executes x pre suffix r src h0 h1 h2 hx hh (hr' 1 hs) (hr' 2 hb) hrc
  have hfinish (z : Reg) (hz : ∀ i : Fin 6, i ≠ 0 → i ≠ src → z.stack i = r.stack i) :
      keeps r (putStack z src []) := by
    intro i hi
    by_cases hi' : i = src
    · subst i; simp [putStack, hrc]
    · exact (putStack_other _ _ _ _ hi').trans (hz i hi hi')
  have hsame (z : Reg) : topBit (putStack z src []) 0 = topBit z 0 := by
    simp [topBit, putStack_other _ _ _ _ h0.symm]
  cases hn : readNat suffix with
  | none =>
    have hf : topBit s 0 = false := by simpa [hn] using hflag
    refine ⟨_, _, .seq (.seq ht (checked_no x _ s hf)) (clearStack_executes x s src),
      ?_, hfinish s hkeep, ?_⟩
    · unfold countCost
      omega
    · simpa [countedOutput, hn, scanResult, hsame] using hf
  | some data =>
    obtain ⟨n, tail⟩ := data
    obtain ⟨hsc, hsh, hso⟩ := hval n tail hn
    have hsn : n.bits.length ≤ x.length := by simpa [hsc] using hsize
    have hst : topBit s 0 = true := by simpa [hn] using hflag
    have hr'': ready work s := fun i hi =>
      (hkeep i (fun h => hw (h ▸ hi)) (fun h => hc (h ▸ hi))).trans (hr' i hi)
    have he := nat_read_inverse _ _ _ hn
    have hxt : x = (pre ++ encodeNat n) ++ tail := by rw [hx, he, List.append_assoc]
    have htail : tail.length ≤ x.length := by rw [hxt, List.length_append]; omega
    obtain ⟨z, u, hu, hut, hzs, hzk, hzo⟩ :=
      run_repetitions h0 h1 hw hc hs hp hprogress x.length n _ _ s hxt hsh hr'' hst hsc hsn
    have hu' := hut.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right (4 * x.length + 6 + cost) (Nat.add_le_add_right htail 1)) 1)
    refine ⟨_, _, .seq (.seq ht (checked_yes hst hu)) (clearStack_executes x z src),
      by unfold countCost; omega, hfinish z (fun i hi hc' => (hzk i hi hc').trans (hkeep i hi hc')), ?_⟩
    cases ho : repetitions parse n tail with
    | none =>
      rw [ho] at hzo
      simpa [countedOutput, hn, ho, scanResult, hsame] using hzo
    | some data =>
      obtain ⟨out, rest⟩ := data
      rw [ho] at hzo
      obtain ⟨part, hp', hzh, hzf, hzout⟩ := hzo
      have hparse : countedOutput parse suffix = some (encodeNat n ++ out, rest) := by
        simp [countedOutput, hn, ho]
      rw [hparse]
      exact ⟨encodeNat n ++ part, by rw [he, hp', List.append_assoc],
        by simpa [putStack, List.append_assoc] using hzh,
        by simpa [hsame] using hzf,
        by simp [putStack, hzout, hso, List.reverse_append, List.append_assoc]⟩


private def pairOutput : Parser Bits := appendOutput natOutput natOutput
private def pairScan : Prog := nextScan natScan natScan
private def pairCost (L : ℕ) : ℕ := (19 * L + 19) + (19 * L + 19) + 2

private def wordOutput : Parser Bits := countedOutput pairOutput
private def wordScan : Prog := countedScan 4 pairScan
private def wordScanCost (L : ℕ) : ℕ := countCost L (pairCost L)
private abbrev wordWork : Finset (Fin 6) := insert 4 natWork

private theorem runs_word (x : Bits) : Runs wordWork x wordScan wordOutput (wordScanCost x.length) :=
  runs_counted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (runs_next (by decide) (runs_nat x) (runs_nat x))
    (append_consumes (fun h => (nat_consumes h).le) nat_consumes)

private def plusHeader : Bits := encodeNat 2 ++ encodeRat 1
private def minusHeader : Bits := encodeRat (-1)

private def differenceOutput : Parser Bits :=
  appendOutput (pureOutput plusHeader)
    (appendOutput wordOutput (appendOutput (pureOutput minusHeader) wordOutput))

private def differenceScan : Prog :=
  nextScan (literal plusHeader) (nextScan wordScan (nextScan (literal minusHeader) wordScan))

private def differenceCost (L : ℕ) : ℕ :=
  (plusHeader.length + 1) +
    (wordScanCost L + ((minusHeader.length + 1) + wordScanCost L + 2) + 2) + 2

private theorem runs_difference (x : Bits) :
    Runs wordWork x differenceScan differenceOutput (differenceCost x.length) :=
  runs_next (by decide) (runs_literal x wordWork plusHeader)
    (runs_next (by decide) (runs_word x)
      (runs_next (by decide) (runs_literal x wordWork minusHeader) (runs_word x)))

private theorem difference_consumes : Consumes differenceOutput := by
  have hw : Consumes wordOutput :=
    counted_consumes (append_consumes (fun h => (nat_consumes h).le) nat_consumes)
  unfold differenceOutput
  apply append_consumes (pure_bounded plusHeader)
  apply append_consumes (p := wordOutput) (fun h => (hw h).le)
  exact append_consumes (pure_bounded minusHeader) hw

private def rulesOutput : Parser Bits := countedOutput differenceOutput
private def rulesScan : Prog := countedScan 5 differenceScan
private abbrev rulesWork : Finset (Fin 6) := insert 5 wordWork

private def bodyOutput : Parser Bits :=
  appendOutput natOutput (appendOutput rulesOutput differenceOutput)

private def bodyScan : Prog := nextScan natScan (nextScan rulesScan differenceScan)

private def bodyScanCost (L : ℕ) : ℕ :=
  (19 * L + 19) + (countCost L (differenceCost L) + differenceCost L + 2) + 2

private theorem runs_body (x : Bits) : Runs rulesWork x bodyScan bodyOutput (bodyScanCost x.length) := by
  have hr : Runs rulesWork x rulesScan rulesOutput (countCost x.length (differenceCost x.length)) :=
    runs_counted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (runs_difference x) difference_consumes
  exact runs_next (by decide) ((runs_nat x).enlarge (by decide))
    (runs_next (by decide) hr ((runs_difference x).enlarge (by decide)))

private theorem natOutput_code (n : ℕ) (tail : Bits) :
    natOutput (encodeNat n ++ tail) = some (encodeNat n, tail) := by
  simp [natOutput, JointGeometry.BinaryModel.readNat_encodeNat n tail]

private theorem repetitions_code {α : Type} {p : Parser Bits} {enc out : α → Bits}
    (hp : ∀ a tail, p (enc a ++ tail) = some (out a, tail)) (xs : List α) (tail : Bits) :
    repetitions p xs.length (xs.flatMap enc ++ tail) = some (xs.flatMap out, tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [repetitions, appendOutput, List.append_assoc, hp, ih]

private theorem counted_code {α : Type} {p : Parser Bits} {enc out : α → Bits}
    (hp : ∀ a tail, p (enc a ++ tail) = some (out a, tail)) (xs : List α) (tail : Bits) :
    countedOutput p (encodeList enc xs ++ tail) = some (encodeList out xs, tail) := by
  simp [countedOutput, encodeList, List.append_assoc, JointGeometry.BinaryModel.readNat_encodeNat,
    repetitions_code hp]

private theorem wordOutput_code {n : ℕ} (w : WordData n) (tail : Bits) :
    wordOutput (encodeWord w ++ tail) = some (encodeWord w, tail) := by
  apply counted_code
  rintro ⟨i, e⟩ rest
  simp [pairOutput, appendOutput, encodePair, encodeSymbol, List.append_assoc, natOutput_code]

private theorem differenceOutput_code {n : ℕ} (uv : WordData n × WordData n) (tail : Bits) :
    differenceOutput (encodePair encodeWord encodeWord uv ++ tail) =
      some (encodePolynomial (difference uv.1 uv.2), tail) := by
  rcases uv with ⟨u, v⟩
  simp [differenceOutput, pureOutput, appendOutput, encodePolynomial, difference, encodeList,
    encodePair, plusHeader, minusHeader, List.append_assoc, wordOutput_code]

private theorem bodyOutput_code (b : ReplacementInput) (tail : Bits) :
    bodyOutput (encodeReplacement b ++ tail) = some (encodeIdeal (printInput b), tail) := by
  let q := encodePair encodeWord encodeWord (b.left, b.right)
  let rs := encodeList (encodePair encodeWord encodeWord) b.rules
  have hq := differenceOutput_code (b.left, b.right) tail
  change differenceOutput (q ++ tail) =
    some (encodePolynomial (difference b.left b.right), tail) at hq
  have hr := counted_code (fun uv => differenceOutput_code (n := b.arity) uv)
    b.rules (q ++ tail)
  change rulesOutput (rs ++ (q ++ tail)) = _ at hr
  have ha := natOutput_code b.arity (rs ++ (q ++ tail))
  have he : encodeReplacement b ++ tail = encodeNat b.arity ++ (rs ++ (q ++ tail)) := by
    simp [encodeReplacement, rs, q, encodePair, List.append_assoc]
  rw [he]
  unfold bodyOutput appendOutput
  rw [ha]
  dsimp only [Bind.bind, Option.bind]
  rw [hr]
  dsimp only [Bind.bind, Option.bind]
  rw [hq]
  simp [encodeIdeal, printInput, encodeList, List.flatMap_map, List.append_assoc]

private def stripUnary : Bits → Option Bits
  | [] => none
  | false :: tail => some tail
  | true :: tail => stripUnary tail

private theorem stripUnary_code (n : ℕ) (tail : Bits) :
    stripUnary (List.replicate n true ++ [false] ++ tail) = some tail := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, stripUnary] using ih

private def prefixTag (v : View 6) : Bool := v.1 == some true
private def skipOnes : Prog := .loop prefixTag (scanEdit (fun _ => .keep) .right)

private def prefixEnd : Prog := .edit fun v =>
  ⟨fun i => if i = 0 then .push (v.1 == some false) else .keep, .right, none⟩

private def prefixScan : Prog := .seq skipOnes prefixEnd

open private view_prefix from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

private theorem skipOnes_executes (pre suffix : Bits) (r : Reg) (hh : r.head = (pre.length : ℤ)) :
    ∃ (part tail : Bits) (t : ℕ), suffix = part ++ tail ∧
      t ≤ 2 * suffix.length + 1 ∧
      skipOnes.Executes (pre ++ suffix) r {r with head := (pre ++ part).length} t ∧
      (tail = [] ∨ ∃ rest, tail = false :: rest) ∧ stripUnary suffix = stripUnary tail := by
  cases suffix with
  | nil =>
    have hv : (r.view (pre ++ [])).1 = none := by simp [Registers.view, hh]
    have hz : {r with head := (↑(pre ++ ([] : Bits)).length : ℤ)} = r := by
      cases r; simp_all
    refine ⟨[], [], 1, by simp, by simp, ?_, Or.inl rfl, rfl⟩
    rw [hz]
    exact Program.Executes.done (by rw [prefixTag, hv]; decide)
  | cons b bs =>
    have hv := view_prefix r pre bs b hh
    cases b with
    | false =>
      have hz : {r with head := (↑(pre ++ ([] : Bits)).length : ℤ)} = r := by
        cases r; simp_all
      refine ⟨[], false :: bs, 1, by simp, by omega, ?_, Or.inr ⟨bs, rfl⟩, rfl⟩
      rw [hz]
      exact Program.Executes.done (by simp [prefixTag, hv])
    | true =>
      let s : Reg := {r with head := r.head + 1}
      have he : (scanEdit (fun _ => .keep) .right).Executes (pre ++ true :: bs) r s 1 := by
        simpa [s, scanEdit, Edit.apply, StackChange.apply, Move.offset] using
          (Program.Executes.edit (input := pre ++ true :: bs)
            (fun _ => ⟨fun _ => .keep, .right, none⟩) r)
      have hsh : s.head = (↑(pre ++ [true]).length : ℤ) := by simp [s, hh]
      obtain ⟨part, tail, t, hp, ht, hm, htail, hstrip⟩ :=
        skipOnes_executes (pre ++ [true]) bs s hsh
      rw [show (pre ++ [true]) ++ bs = pre ++ true :: bs by simp [List.append_assoc]] at hm
      refine ⟨true :: part, tail, 1 + 1 + t, by simp [hp], by simp; omega, ?_, htail, hstrip⟩
      have htest : prefixTag (r.view (pre ++ true :: bs)) = true := by simp [prefixTag, hv]
      have hrun := Program.Executes.next htest he hm
      simpa [s, skipOnes, List.append_assoc] using hrun

private theorem prefix_executes (x : Bits) :
    ∃ z t, prefixScan.Executes x (Registers.empty 6) z t ∧ t ≤ 2 * x.length + 2 ∧
      z.reversed = [] ∧ ready rulesWork z ∧
      match stripUnary x with
      | none => topBit z 0 = false
      | some tail => ∃ pre, x = pre ++ tail ∧ z.head = (pre.length : ℤ) ∧ topBit z 0 = true := by
  obtain ⟨part, tail, t, hp, ht, hm, htail, hstrip⟩ :=
    skipOnes_executes [] x (Registers.empty 6) rfl
  let s : Reg := {Registers.empty 6 with head := part.length}
  have hs : skipOnes.Executes x (Registers.empty 6) s t := by simpa [s] using hm
  have hsh : s.head = (part.length : ℤ) := rfl
  let z := {putStack s 0 [((s.view x).1 == some false)] with head := s.head + 1}
  have hz : prefixEnd.Executes x s z 1 := by
    let edit : View 6 → Edit 6 := fun v =>
      ⟨fun i => if i = 0 then .push (v.1 == some false) else .keep, .right, none⟩
    have heq : (edit (s.view x)).apply s = z := by
      simp only [edit, Edit.apply, Move.offset, Option.elim_none, z, putStack]
      congr 1
      funext i
      by_cases hi : i = 0
      · subst i; simp [StackChange.apply, s, Registers.empty]
      · simp [hi, StackChange.apply, Function.update_of_ne]
    rw [← heq]
    exact Program.Executes.edit edit s
  refine ⟨z, t + 1, .seq hs hz, by omega, rfl, ?_, ?_⟩
  · intro i hi
    have hn : i ≠ 0 := fun h => (show 0 ∉ rulesWork by decide) (h ▸ hi)
    simp [z, s, Registers.empty, putStack, Function.update_of_ne hn]
  · rw [hstrip]
    rcases htail with rfl | ⟨rest, rfl⟩
    · have hv : (s.view x).1 = none := by simp [Registers.view, hsh, hp]
      simp [stripUnary, z, topBit, putStack, hv]
    · have hv : (s.view x).1 = some false := by rw [hp]; exact view_prefix s part rest false hsh
      exact ⟨part ++ [false], by simpa [List.append_assoc] using hp,
        by simp [z, hsh], by simp [z, topBit, putStack, hv]⟩

private def printer : Prog := nextScan prefixScan bodyScan

private def printerCost (L : ℕ) : ℕ := 2 * L + 2 + bodyScanCost L + 2

private def requestedOutput (x : Bits) : Option Bits := do
  let tail ← stripUnary x
  let (out, _) ← bodyOutput tail
  pure out

private theorem printer_executes (x : Bits) :
    ∃ z t, printer.Executes x (Registers.empty 6) z t ∧ t ≤ printerCost x.length ∧
      (x = [] → z.reversed = []) ∧
      ∀ out, requestedOutput x = some out → z.reversed.reverse = out := by
  obtain ⟨s, t, hs, ht, hso, hsr, hprefix⟩ := prefix_executes x
  cases h : stripUnary x with
  | none =>
    rw [h] at hprefix
    exact ⟨s, t + 2, .seq hs (checked_no x _ s hprefix), by unfold printerCost; omega,
      fun _ => hso, by simp [requestedOutput, h]⟩
  | some tail =>
    rw [h] at hprefix
    obtain ⟨pre, hx, hsh, hsf⟩ := hprefix
    obtain ⟨z, u, hz, hu, _, hbody⟩ := runs_body x pre tail s hx hsh hsr hsf
    refine ⟨z, t + (1 + u), .seq hs (checked_yes hsf hz), by unfold printerCost; omega, ?_, ?_⟩
    · intro he
      simp [he, stripUnary] at h
    · intro out hout
      cases hb : bodyOutput tail with
      | none => simp [requestedOutput, h, hb] at hout
      | some data =>
        obtain ⟨printed, rest⟩ := data
        rw [hb] at hbody
        obtain ⟨_, _, _, _, he⟩ := hbody
        simp [requestedOutput, h, hb] at hout
        simp [he, hso, hout]

private noncomputable def sparsePrint (x : Bits) : Bits :=
  (Classical.choose (printer_executes x)).reversed.reverse

theorem sparsePrint_time : SparsePrintTime := by
  intro d
  refine ⟨sparsePrint, ?_, ?_, ?_⟩
  · let X : Polynomial ℕ := Polynomial.X
    let C := Polynomial.C (R := ℕ)
    let counted (cost : Polynomial ℕ) := 19 * X + 21 + ((X + 1) * (4 * X + 6 + cost) + 1)
    let pair := (19 * X + 19) + (19 * X + 19) + 2
    let difference := C (plusHeader.length + 1) +
      (counted pair + (C (minusHeader.length + 1) + counted pair + 2) + 2) + 2
    let bound := 2 * X + 2 + ((19 * X + 19) +
      (counted difference + difference + 2) + 2) + 2
    apply JointGeometry.Transducers.polynomialPrograms printer sparsePrint bound
    intro x
    obtain ⟨t, ht, hu, _, _⟩ := Classical.choose_spec (printer_executes x)
    have he : bound.eval x.length = printerCost x.length := by
      simp [bound, difference, counted, pair, X, C, printerCost, bodyScanCost,
        differenceCost, wordScanCost, pairCost, countCost, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_natCast]
    exact ⟨_, t, he ▸ hu, ht, rfl⟩
  · obtain ⟨_, _, _, h, _⟩ := Classical.choose_spec (printer_executes [])
    change (Classical.choose (printer_executes [])).reversed.reverse = []
    rw [h rfl]
    rfl
  · intro b _
    have h : requestedOutput (withUnaryArity b) = some (encodeIdeal (printInput b)) := by
      have hb : bodyOutput (encodeReplacement b) = some (encodeIdeal (printInput b), []) := by
        simpa using bodyOutput_code b []
      unfold requestedOutput
      change (stripUnary (List.replicate b.arity true ++ [false] ++ encodeReplacement b) >>= _) = _
      rw [stripUnary_code]
      simp [hb]
    obtain ⟨_, _, _, _, ho⟩ := Classical.choose_spec (printer_executes (withUnaryArity b))
    exact ho _ h

end JointGeometry.ReplacementReduction
