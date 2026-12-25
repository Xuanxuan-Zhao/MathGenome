import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Transducers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_ValidateInput
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fin.VecNotation

namespace JointGeometry.ReplacementReduction

open Specs.JointGeometry.ReplacementReduction
open Specs.JointGeometry.BinaryModel
open Specs.JointGeometry

abbrev withUnaryArity := Specs.JointGeometry.ReplacementReduction.withUnaryArity
abbrev checkReplacement := Specs.JointGeometry.ReplacementReduction.checkReplacement

section FramedInput

open Specs.JointGeometry.Transducers

private def advance {k : ℕ} : Program k :=
  scanEdit (fun _ => .keep) .right

private def takeBit {k : ℕ} (dest : Fin k) : Program k :=
  .edit fun v =>
    ⟨fun i => if i = dest then v.1.elim .keep .push else .keep, .right, none⟩

private def isFrameTag {k : ℕ} (v : View k) : Bool :=
  v.1 == some true

private def frameLoop {k : ℕ} (dest : Fin k) : Program k :=
  .loop isFrameTag (.seq advance (takeBit dest))

/-- Read the framing tags and payloads, then move past the terminating zero. -/
def scanFramedBits {k : ℕ} (dest : Fin k) : Program k :=
  .seq (frameLoop dest) advance

private theorem view_prefix {k : ℕ} (r : Registers k) (pre tail : Bits) (b : Bool)
    (h : r.head = pre.length) : (r.view (pre ++ b :: tail)).1 = some b := by
  simp [Registers.view, h]

private theorem advance_executes {k : ℕ} (x : Bits) (r : Registers k) :
    advance.Executes x r { r with head := r.head + 1 } 1 := by
  simpa [advance, scanEdit, Edit.apply, StackChange.apply, Move.offset] using
    Program.Executes.edit (input := x) (fun _ : View k => ⟨fun _ => .keep, .right, none⟩) r

private theorem takeBit_executes {k : ℕ} (x : Bits) (r : Registers k) (dest : Fin k)
    (b : Bool) (h : (r.view x).1 = some b) :
    (takeBit dest).Executes x r
      { r with head := r.head + 1, stack := Function.update r.stack dest (b :: r.stack dest) } 1 := by
  let e : View k → Edit k := fun v =>
    ⟨fun i => if i = dest then v.1.elim .keep .push else .keep, .right, none⟩
  have hr : (e (r.view x)).apply r =
      { r with head := r.head + 1, stack := Function.update r.stack dest (b :: r.stack dest) } := by
    simp only [e, Edit.apply, Move.offset, h, Option.elim_some, Option.elim_none]
    congr 1
    funext i
    by_cases hi : i = dest <;> simp [hi, StackChange.apply, Function.update]
  rw [← hr]
  exact Program.Executes.edit e r

private theorem frameLoop_executes {k : ℕ} (dest : Fin k) (payload pre tail : Bits)
    (r : Registers k) (hh : r.head = pre.length) :
    (frameLoop dest).Executes (pre ++ frameBits payload ++ tail) r
      { r with
        head := r.head + 2 * (payload.length : ℤ)
        stack := Function.update r.stack dest (payload.reverse ++ r.stack dest) }
      (3 * payload.length + 1) := by
  induction payload generalizing pre r with
  | nil =>
    have hv := view_prefix r pre tail false hh
    have he := Program.Executes.done (input := pre ++ false :: tail)
      (test := isFrameTag) (p := .seq advance (takeBit dest))
      (show isFrameTag (r.view (pre ++ false :: tail)) = false by simp [isFrameTag, hv])
    have hs : Function.update r.stack dest (r.stack dest) = r.stack := by simp
    simpa [frameLoop, frameBits, List.append_assoc, hs] using he
  | cons b bs ih =>
    let x := pre ++ frameBits (b :: bs) ++ tail
    let s := { r with head := r.head + 1 }
    let z := { s with
      head := s.head + 1
      stack := Function.update s.stack dest (b :: s.stack dest) }
    have hx : x = pre ++ true :: b :: frameBits bs ++ tail := by
      simp [x, frameBits, List.append_assoc]
    have hv : isFrameTag (r.view x) = true := by
      rw [hx]
      simp [isFrameTag, view_prefix r pre _ true hh]
    have hs : s.head = (pre ++ [true]).length := by
      simp [s, hh]
    have hxs : x = (pre ++ [true]) ++ b :: (frameBits bs ++ tail) := by
      simp [hx, List.append_assoc]
    have hbody : (Program.seq advance (takeBit dest)).Executes x r z 2 :=
      Program.Executes.seq (advance_executes x r)
        (takeBit_executes x s dest b (hxs ▸ view_prefix s (pre ++ [true]) _ b hs))
    have hz : z.head = (pre ++ [true, b]).length := by
      simp [z, s, hh]
      omega
    have hxt : x = (pre ++ [true, b]) ++ frameBits bs ++ tail := by
      simp [hx, List.append_assoc]
    have htail := ih (pre ++ [true, b]) z hz
    rw [← hxt] at htail
    have he := Program.Executes.next hv hbody htail
    have hstack :
        Function.update z.stack dest (bs.reverse ++ z.stack dest) =
          Function.update r.stack dest ((b :: bs).reverse ++ r.stack dest) := by
      funext i
      by_cases hi : i = dest <;> simp [hi, z, s, Function.update, List.reverse_cons, List.append_assoc]
    have hhead : z.head + 2 * (bs.length : ℤ) = r.head + 2 * ((b :: bs).length : ℤ) := by
      simp only [z, s, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    have ht : 1 + 2 + (3 * bs.length + 1) = 3 * (b :: bs).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [hstack, hhead, ht] at he
    exact he

theorem scanFramedBits_executes {k : ℕ} (dest : Fin k) (payload pre tail : Bits)
    (r : Registers k) (hh : r.head = pre.length) :
    (scanFramedBits dest).Executes (pre ++ frameBits payload ++ tail) r
      { r with
        head := r.head + 2 * (payload.length : ℤ) + 1
        stack := Function.update r.stack dest (payload.reverse ++ r.stack dest) }
      (3 * payload.length + 2) := by
  have h := Program.Executes.seq (frameLoop_executes dest payload pre tail r hh)
    (advance_executes (pre ++ frameBits payload ++ tail)
      { r with
        head := r.head + 2 * (payload.length : ℤ)
        stack := Function.update r.stack dest (payload.reverse ++ r.stack dest) })
  have ht : 3 * payload.length + 1 + 1 = 3 * payload.length + 2 := by omega
  rw [ht] at h
  exact h

private theorem view_past_end {k : ℕ} (r : Registers k) (x : Bits)
    (h : x.length ≤ r.head) : (r.view x).1 = none := by
  have hnonneg : 0 ≤ r.head := (Int.natCast_nonneg _).trans h
  have hn : x.length ≤ r.head.toNat := by omega
  simp [Registers.view, not_lt.mpr hnonneg, List.getElem?_eq_none_iff.mpr hn]

private theorem takeBit_blank {k : ℕ} (x : Bits) (r : Registers k) (dest : Fin k)
    (h : (r.view x).1 = none) :
    (takeBit dest).Executes x r {r with head := r.head + 1} 1 := by
  have he := Program.Executes.edit (input := x)
    (fun v => ⟨fun i => if i = dest then v.1.elim .keep .push else .keep, .right, none⟩) r
  change (takeBit dest).Executes _ _ _ _ at he
  simpa [Edit.apply, h, Move.offset, StackChange.apply] using he

private theorem frameLoop_rejects {k : ℕ} (dest : Fin k) (suffix pre : Bits)
    (r : Registers k) (hh : r.head = pre.length) (h : readBits suffix = none) :
    ∃ z t, (frameLoop dest).Executes (pre ++ suffix) r z t ∧
      (z.view (pre ++ suffix)).1 = none ∧ t ≤ 2 * suffix.length + 2 ∧
      (z.stack dest).length ≤ (r.stack dest).length + suffix.length ∧
      z.reversed = r.reversed ∧
      ∀ i, i ≠ dest → z.stack i = r.stack i := by
  match suffix with
  | [] =>
    have he : (r.view (pre ++ [])).1 = none :=
      view_past_end _ _ (by simp [hh])
    exact ⟨r, 1, Program.Executes.done (show isFrameTag (r.view (pre ++ [])) = false by rw [isFrameTag, he]; rfl), he, by simp, by simp, rfl, fun _ _ => rfl⟩
  | false :: tail => simp [readBits] at h
  | [true] =>
    let x := pre ++ [true]
    let s := {r with head := r.head + 1}
    let z := {s with head := s.head + 1}
    have hs : (s.view x).1 = none := view_past_end s x (by simp [s, x, hh])
    have hz : (z.view x).1 = none := view_past_end z x (by simp [z, s, x, hh])
    have htest : isFrameTag (r.view x) = true := by
      simp [x, isFrameTag, view_prefix r pre [] true hh]
    have he : (frameLoop dest).Executes x r z 4 :=
      Program.Executes.next htest
        (Program.Executes.seq (advance_executes x r) (takeBit_blank x s dest hs))
        (Program.Executes.done (show isFrameTag (z.view x) = false by rw [isFrameTag, hz]; rfl))
    exact ⟨z, 4, he, hz, by decide, Nat.le_succ _, rfl, fun _ _ => rfl⟩
  | true :: b :: bs =>
    have hb : readBits bs = none := by
      cases he : readBits bs <;> simp_all [readBits]
    let x := pre ++ true :: b :: bs
    let s := {r with head := r.head + 1}
    let z := {s with
      head := s.head + 1
      stack := Function.update s.stack dest (b :: s.stack dest)}
    have hv : isFrameTag (r.view x) = true := by
      simp [x, isFrameTag, view_prefix r pre _ true hh]
    have hs : s.head = (pre ++ [true]).length := by simp [s, hh]
    have hxs : x = (pre ++ [true]) ++ b :: bs := by simp [x, List.append_assoc]
    have hbody : (Program.seq advance (takeBit dest)).Executes x r z 2 :=
      Program.Executes.seq (advance_executes x r)
        (takeBit_executes x s dest b (hxs ▸ view_prefix s (pre ++ [true]) _ b hs))
    have hz : z.head = (pre ++ [true, b]).length := by simp [z, s, hh]; omega
    have hxt : x = (pre ++ [true, b]) ++ bs := by simp [x, List.append_assoc]
    obtain ⟨last, t, ht, hl, hbound, hsize, hout, hkeep⟩ := frameLoop_rejects dest bs (pre ++ [true, b]) z hz hb
    rw [← hxt] at ht hl
    refine ⟨last, 1 + 2 + t, Program.Executes.next hv hbody ht, hl, by simp; omega, ?_, hout, ?_⟩
    · simp [z, s] at hsize
      simp
      omega
    · intro i hi
      rw [hkeep i hi]
      simp [z, s, Function.update_of_ne hi]
termination_by suffix.length


private theorem readBits_inverse {suffix payload tail : Bits} (h : readBits suffix = some (payload, tail)) :
    suffix = frameBits payload ++ tail := by
  match suffix with
  | [] => simp [readBits] at h
  | [true] => simp [readBits] at h
  | false :: suffix =>
    have h' : [] = payload ∧ suffix = tail := by simpa [readBits] using h
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  | true :: b :: suffix =>
    cases hr : readBits suffix with
    | none => simp [readBits, hr] at h
    | some bt =>
      obtain ⟨bs, t⟩ := bt
      have h' : b :: bs = payload ∧ t = tail := by simpa [readBits, hr] using h
      obtain ⟨rfl, rfl⟩ := h'
      rw [readBits_inverse hr]
      rfl
termination_by suffix.length

private def finishFrame {k : ℕ} (flag : Fin k) : Program k :=
  .edit fun v => ⟨fun i => if i = flag then .push (v.1 == some false) else .keep, .right, none⟩

/-- Scan one frame and push whether its terminating zero was present. -/
def scanFramedBitsChecked {k : ℕ} (dest flag : Fin k) : Program k :=
  .seq (frameLoop dest) (finishFrame flag)

private theorem finishFrame_executes {k : ℕ} (x : Bits) (r : Registers k) (flag : Fin k) :
    (finishFrame flag).Executes x r
      { r with
        head := r.head + 1
        stack := Function.update r.stack flag (((r.view x).1 == some false) :: r.stack flag) } 1 := by
  let e : View k → Edit k := fun v =>
    ⟨fun i => if i = flag then .push (v.1 == some false) else .keep, .right, none⟩
  have hr : (e (r.view x)).apply r =
      { r with
        head := r.head + 1
        stack := Function.update r.stack flag (((r.view x).1 == some false) :: r.stack flag) } := by
    simp only [e, Edit.apply, Move.offset, Option.elim_none]
    congr 1
    funext i
    by_cases hi : i = flag <;> simp [hi, StackChange.apply, Function.update]
  rw [← hr]
  exact Program.Executes.edit e r

private theorem frameBits_ends_zero (payload : Bits) :
    ∃ u : Bits, frameBits payload = u ++ [false] := by
  induction payload with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨true :: b :: u, by simp [frameBits, hu]⟩

/-- The checked framing scan terminates even on truncated or empty inputs.
On success the reversed payload is on the destination stack. -/
theorem scanFramedBitsChecked_executes {k : ℕ} (dest flag : Fin k)
    (hne : dest ≠ flag) (suffix pre : Bits) (r : Registers k) (hh : r.head = pre.length) :
    ∃ z t, (scanFramedBitsChecked dest flag).Executes (pre ++ suffix) r z t ∧
      t ≤ 2 * suffix.length + 3 ∧
      z.stack flag = (readBits suffix).isSome :: r.stack flag ∧
      (z.stack dest).length ≤ (r.stack dest).length + suffix.length ∧
      z.reversed = r.reversed ∧
      (∀ i, i ≠ dest → i ≠ flag → z.stack i = r.stack i) ∧
      ∀ payload tail, readBits suffix = some (payload, tail) →
        z.head = r.head + 2 * (payload.length : ℤ) + 1 ∧
        z.stack dest = payload.reverse ++ r.stack dest := by
  cases h : readBits suffix with
  | none =>
    obtain ⟨z, t, hm, hz, ht, hsize, hout, hkeep⟩ := frameLoop_rejects dest suffix pre r hh h
    have he := finishFrame_executes (pre ++ suffix) z flag
    rw [hz] at he
    refine ⟨_, t + 1, Program.Executes.seq hm he, by omega, ?_, ?_, hout, ?_, ?_⟩
    · simp [hkeep flag hne.symm]
    · simpa [Function.update_of_ne hne] using hsize
    · intro i hi hf
      simp [Function.update_of_ne hf, hkeep i hi]
    · intro payload tail heq
      contradiction
  | some bt =>
    obtain ⟨payload, tail⟩ := bt
    have hdec := readBits_inverse h
    subst suffix
    let x := pre ++ frameBits payload ++ tail
    let z := {r with
      head := r.head + 2 * (payload.length : ℤ)
      stack := Function.update r.stack dest (payload.reverse ++ r.stack dest)}
    have hm := frameLoop_executes dest payload pre tail r hh
    have hlen : ∀ payload : Bits, (frameBits payload).length = 2 * payload.length + 1 := by
      intro payload
      induction payload with
      | nil => rfl
      | cons b bs ih => simp [frameBits, ih]; omega
    have hex : (z.view x).1 = some false := by
      obtain ⟨u, hu⟩ := frameBits_ends_zero payload
      have hu' : u.length = 2 * payload.length := by
        have hp := hlen payload
        rw [hu] at hp
        simpa using hp
      have hx : x = (pre ++ u) ++ false :: tail := by simp [x, hu, List.append_assoc]
      rw [hx]
      apply view_prefix
      simp [z, hh, hu']
    have hf := finishFrame_executes x z flag
    rw [hex] at hf
    have he := Program.Executes.seq hm hf
    let out := {z with
      head := z.head + 1
      stack := Function.update z.stack flag (true :: z.stack flag)}
    refine ⟨out, 3 * payload.length + 1 + 1, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · simpa [List.append_assoc, scanFramedBitsChecked, out] using he
    · simp only [List.length_append, hlen]
      omega
    · simp [out, z, Function.update_of_ne hne.symm]
    · simp [out, z, Function.update_of_ne hne, hlen]
      omega
    · intro i hi hf
      simp [out, z, Function.update_of_ne hi, Function.update_of_ne hf]
    · intro bs rest h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      simp [out, z, Function.update_of_ne hne]


end FramedInput


private abbrev ReadsOnlyCode {α : Type} (read : Parser α) (encode : α → Bits) : Prop :=
  ∀ input a rest, read input = some (a, rest) → input = encode a ++ rest

private theorem nat_read_inverse : ReadsOnlyCode readNat encodeNat := by
  intro x n rest h
  unfold readNat at h
  cases hr : readBits x with
  | none => simp [hr] at h
  | some bs =>
    obtain ⟨payload, tail⟩ := bs
    rw [hr] at h
    change (if (payload.foldr Nat.bit 0).bits = payload then
      some (payload.foldr Nat.bit 0, tail) else none) = some (n, rest) at h
    split at h
    next hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [readBits_inverse hr, encodeNat, hb]
    next => contradiction

private theorem symbol_read_inverse (n : ℕ) : ReadsOnlyCode (readSymbol n) encodeSymbol := by
  intro x i rest h
  unfold readSymbol at h
  cases hr : readNat x with
  | none => simp [hr] at h
  | some no =>
    obtain ⟨v, tail⟩ := no
    rw [hr] at h
    change (if hv : v < n then some ((⟨v, hv⟩ : Fin n), tail) else none) =
      some (i, rest) at h
    split at h
    next hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact nat_read_inverse x v tail hr
    next => contradiction

private theorem pair_read_inverse {α β : Type} {ra : Parser α} {rb : Parser β}
    {ea : α → Bits} {eb : β → Bits}
    (ha : ReadsOnlyCode ra ea) (hb : ReadsOnlyCode rb eb) :
    ReadsOnlyCode (readPair ra rb) (encodePair ea eb) := by
  intro x ab rest h
  obtain ⟨a, b⟩ := ab
  unfold readPair at h
  cases hra : ra x with
  | none => simp [hra] at h
  | some atail =>
    obtain ⟨a', tail⟩ := atail
    cases hrb : rb tail with
    | none => simp [hra, hrb] at h
    | some br =>
      obtain ⟨b', rest'⟩ := br
      simp [hra, hrb] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rw [ha _ _ _ hra, hb _ _ _ hrb, encodePair, List.append_assoc]

private theorem items_read_inverse {α : Type} {r : Parser α} {e : α → Bits}
    (hr : ReadsOnlyCode r e) (n : ℕ) (x : Bits) (as : List α) (tail : Bits)
    (h : readItems r n x = some (as, tail)) :
    x = as.flatMap e ++ tail ∧ as.length = n := by
  induction n generalizing x as tail with
  | zero =>
    simp [readItems] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    cases hs : r x with
    | none => simp [readItems, hs] at h
    | some atail =>
      obtain ⟨a, rest⟩ := atail
      cases ht : readItems r n rest with
      | none => simp [readItems, hs, ht] at h
      | some bs =>
        obtain ⟨bs, endBits⟩ := bs
        simp [readItems, hs, ht] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨he, hlen⟩ := ih _ _ _ ht
        rw [hr _ _ _ hs, he]
        simp [List.append_assoc, hlen]

private theorem list_read_inverse {α : Type} {r : Parser α} {e : α → Bits}
    (hr : ReadsOnlyCode r e) : ReadsOnlyCode (readList r) (encodeList e) := by
  intro x as tail h
  unfold readList at h
  cases hn : readNat x with
  | none => simp [hn] at h
  | some ns =>
    obtain ⟨n, rest⟩ := ns
    have he : readItems r n rest = some (as, tail) := by simpa [hn] using h
    obtain ⟨he', hlen⟩ := items_read_inverse hr n rest as tail he
    rw [nat_read_inverse _ _ _ hn, he', ← hlen, encodeList, List.append_assoc]

/-- Successful replacement parsing consumes exactly the canonical encoding. -/
theorem replacement_read_inverse : ReadsOnlyCode readReplacement encodeReplacement := by
  intro x a rest h
  unfold readReplacement at h
  cases hn : readNat x with
  | none => simp [hn] at h
  | some ns =>
    obtain ⟨n, afterArity⟩ := ns
    have hw : ReadsOnlyCode (readWord n) encodeWord :=
      list_read_inverse (pair_read_inverse (symbol_read_inverse n) nat_read_inverse)
    let rp := readList (readPair (readWord n) (readWord n))
    have hrp : ReadsOnlyCode rp (encodeList (encodePair encodeWord encodeWord)) :=
      list_read_inverse (pair_read_inverse hw hw)
    cases hr : rp afterArity with
    | none =>
      have hre : readList (readPair (readWord n) (readWord n)) afterArity = none := hr
      simp [hn, hre] at h
    | some rs =>
      obtain ⟨rules, afterRules⟩ := rs
      have hre : readList (readPair (readWord n) (readWord n)) afterArity =
          some (rules, afterRules) := hr
      cases hl : readWord n afterRules with
      | none => simp [hn, hre, hl] at h
      | some ls =>
        obtain ⟨left, afterLeft⟩ := ls
        cases hv : readWord n afterLeft with
        | none => simp [hn, hre, hl, hv] at h
        | some vs =>
          obtain ⟨right, endBits⟩ := vs
          simp [hn, hre, hl, hv] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [nat_read_inverse _ _ _ hn, hrp _ _ _ hr, hw _ _ _ hl, hw _ _ _ hv]
          simp [encodeReplacement, List.append_assoc]


section RecordComparison

open Specs.JointGeometry.Transducers

private def sameTop {k : ℕ} (i j : Fin k) (v : View k) : Bool :=
  (v.2 i).isSome && v.2 i == v.2 j

private def discardPair {k : ℕ} (i j : Fin k) : Program k :=
  scanEdit fun h => if h = i || h = j then .pop else .keep

private def samePrefix {k : ℕ} (i j : Fin k) : Program k :=
  .loop (sameTop i j) (discardPair i j)

private theorem discardPair_executes {k : ℕ} (x : Bits) (i j : Fin k) (hne : i ≠ j)
    (r : Registers k) :
    (discardPair i j).Executes x r
      { r with
        stack := Function.update (Function.update r.stack i (r.stack i).tail) j (r.stack j).tail } 1 := by
  let e : Edit k :=
    ⟨fun h => if h = i || h = j then .pop else .keep, .stay, none⟩
  have h : e.apply r = { r with
      stack := Function.update (Function.update r.stack i (r.stack i).tail) j (r.stack j).tail } := by
    simp only [e, Edit.apply, Move.offset, Int.add_zero, Option.elim_none]
    congr 1
    funext h
    by_cases hi : h = i
    · simp [hi, hne, StackChange.apply, Function.update_of_ne]
    · by_cases hj : h = j
      · simp [hj, StackChange.apply]
      · simp [hi, hj, StackChange.apply, Function.update_of_ne]
  rw [← h]
  exact Program.Executes.edit (fun _ => e) r

private theorem samePrefix_executes {k : ℕ} (x : Bits) (i j : Fin k) (hne : i ≠ j)
    (r : Registers k) (a b : Bits) (ha : r.stack i = a) (hb : r.stack j = b) :
    ∃ z t, (samePrefix i j).Executes x r z t ∧ t ≤ 2 * min a.length b.length + 1 ∧
      ((z.stack i = [] ∧ z.stack j = []) ↔ a = b) ∧
      ∀ h, h ≠ i → h ≠ j → z.stack h = r.stack h := by
  induction a generalizing b r with
  | nil =>
    have htest : sameTop i j (r.view x) = false := by
      simp [sameTop, Registers.view, ha]
    exact ⟨r, 1, Program.Executes.done htest, by simp, by simp [ha, hb, eq_comm], fun _ _ _ => rfl⟩
  | cons A as ih =>
    cases b with
    | nil =>
      have htest : sameTop i j (r.view x) = false := by
        simp [sameTop, Registers.view, ha, hb]
      exact ⟨r, 1, Program.Executes.done htest, by simp, by simp [ha], fun _ _ _ => rfl⟩
    | cons B bs =>
      by_cases he : A = B
      · subst B
        have htest : sameTop i j (r.view x) = true := by simp [sameTop, Registers.view, ha, hb]
        let s := { r with
          stack := Function.update (Function.update r.stack i (r.stack i).tail) j (r.stack j).tail }
        have hsa : s.stack i = as := by simp [s, hne, Function.update_of_ne, ha]
        have hsb : s.stack j = bs := by simp [s, hb]
        obtain ⟨z, t, hsteps, htime, hresult, hkeep⟩ := ih s bs hsa hsb
        refine ⟨z, 1 + 1 + t, Program.Executes.next htest (discardPair_executes x i j hne r) hsteps,
          ?_, by simpa using hresult, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro h hi hj
          rw [hkeep h hi hj]
          simp [s, Function.update_of_ne, hi, hj]
      · have htest : sameTop i j (r.view x) = false := by
          simp [sameTop, Registers.view, ha, hb, he]
        exact ⟨r, 1, Program.Executes.done htest, by omega, by simp [ha, he], fun _ _ _ => rfl⟩

private def reportEmptyPair {k : ℕ} (i j result : Fin k) : Program k :=
  .edit fun v =>
    ⟨fun h => if h = result then .push ((v.2 i).isNone && (v.2 j).isNone) else .keep,
      .stay, none⟩

/-- Compare two bit records by draining their common prefix.
The records can be copies of data that the caller needs to preserve. -/
def compareRecords {k : ℕ} (i j result : Fin k) : Program k :=
  .seq (samePrefix i j) (reportEmptyPair i j result)

theorem compareRecords_executes {k : ℕ} (x : Bits) (i j result : Fin k)
    (hne : i ≠ j) (hi : result ≠ i) (hj : result ≠ j) (r : Registers k) :
    ∃ s t, (compareRecords i j result).Executes x r s t ∧
      t ≤ 2 * min (r.stack i).length (r.stack j).length + 2 ∧
      s.stack result = decide (r.stack i = r.stack j) :: r.stack result := by
  obtain ⟨s, t, hs, ht, hd, hk⟩ := samePrefix_executes x i j hne r _ _ rfl rfl
  let e : View k → Edit k := fun v =>
    ⟨fun h => if h = result then .push ((v.2 i).isNone && (v.2 j).isNone) else .keep, .stay, none⟩
  have he := Program.Executes.edit (input := x) e s
  have hb : (((s.view x).2 i).isNone && ((s.view x).2 j).isNone) =
      decide (r.stack i = r.stack j) := by
    apply Bool.eq_iff_iff.mpr
    simpa [Registers.view, Bool.and_eq_true, List.head?_eq_none_iff] using hd
  refine ⟨_, t + 1, Program.Executes.seq hs he, by omega, ?_⟩
  simp [e, Edit.apply, StackChange.apply, hb, hk result hi hj]

end RecordComparison


section StackScans

open Specs.JointGeometry.Transducers
open Function (update)

/-- Update one work stack without changing the input head or the output. -/
private def putStack {k : ℕ} (r : Registers k) (i : Fin k) (bs : Bits) : Registers k :=
  {r with stack := update r.stack i bs}

@[simp] private theorem putStack_same {k : ℕ} (r : Registers k) (i : Fin k) (bs : Bits) :
    (putStack r i bs).stack i = bs := by simp [putStack]

private theorem putStack_other {k : ℕ} (r : Registers k) (i j : Fin k) (bs : Bits)
    (h : j ≠ i) : (putStack r i bs).stack j = r.stack j := by simp [putStack, update, h]

private theorem stack_edit {k : ℕ} (x : Bits) (r : Registers k) (i : Fin k)
    (change : View k → StackChange) :
    (Program.edit fun v => ⟨fun j => if j = i then change v else .keep, .stay, none⟩).Executes x r
      (putStack r i ((change (r.view x)).apply (r.stack i))) 1 := by
  have h := Program.Executes.edit (input := x)
    (fun v => ⟨fun j => if j = i then change v else .keep, .stay, none⟩) r
  convert h using 1
  simp only [putStack, Edit.apply, Move.offset, Int.add_zero, Option.elim_none]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj, update, StackChange.apply]

private def blankInput {k : ℕ} (v : View k) : Bool := v.1.isNone

private def countInputBody {k : ℕ} (targets : Fin k → Bool) : Program k :=
  scanEdit (fun i => if targets i then .push true else .keep) .right

private def countInput {k : ℕ} (targets : Fin k → Bool) : Program k :=
  .loop (fun v => !blankInput v) (countInputBody targets)

private def counted {k : ℕ} (targets : Fin k → Bool) (r : Registers k) (n : ℕ) : Registers k :=
  { r with
    head := r.head + n
    stack := fun i => if targets i then List.replicate n true ++ r.stack i else r.stack i }

private theorem countInputBody_executes {k : ℕ} (x : Bits) (r : Registers k)
    (targets : Fin k → Bool) :
    (countInputBody targets).Executes x r (counted targets r 1) 1 := by
  have h := Program.Executes.edit (input := x)
    (fun _ : View k => ⟨fun j => if targets j then .push true else .keep, .right, none⟩) r
  convert h using 1 <;> try rfl
  simp only [counted, Edit.apply, Move.offset, Option.elim_none, Nat.cast_one]
  congr 1
  funext j
  cases targets j <;> simp [StackChange.apply]

private theorem counted_add {k : ℕ} (targets : Fin k → Bool) (r : Registers k) (m n : ℕ) :
    counted targets (counted targets r m) n = counted targets r (m + n) := by
  simp only [counted, Nat.cast_add]
  congr 1
  · omega
  · funext i
    cases hi : targets i
    · simp
    · simp [← List.append_assoc, Nat.add_comm]

private theorem countInput_executes {k : ℕ} (targets : Fin k → Bool) (pre suffix : Bits)
    (r : Registers k) (hh : r.head = pre.length) :
    (countInput targets).Executes (pre ++ suffix) r (counted targets r suffix.length)
      (2 * suffix.length + 1) := by
  induction suffix generalizing pre r with
  | nil =>
    have hv := view_past_end r (pre ++ []) (by simp [hh])
    have htest : (!blankInput (r.view (pre ++ []))) = false := by rw [blankInput, hv]; rfl
    have he := Program.Executes.done (test := fun v => !blankInput v) (p := countInputBody targets) htest
    simpa [countInput, counted] using he
  | cons b bs ih =>
    let x := pre ++ b :: bs
    let s := counted targets r 1
    have hs : s.head = (pre ++ [b]).length := by simp [s, counted, hh]
    have htest : (!blankInput (r.view x)) = true := by
      rw [blankInput, show (r.view x).1 = some b from view_prefix r pre bs b hh]
      rfl
    have he := ih (pre ++ [b]) s hs
    have hx : (pre ++ [b]) ++ bs = x := by simp [x, List.append_assoc]
    rw [hx] at he
    have hrun := Program.Executes.next htest (countInputBody_executes x r targets) he
    change (countInput targets).Executes x r (counted targets s bs.length) _ at hrun
    have ht : 1 + 1 + (2 * bs.length + 1) = 2 * (b :: bs).length + 1 := by simp; omega
    simpa only [s, counted_add, ht, List.length_cons, Nat.add_comm 1 bs.length] using hrun

/-- Count the input bits in unary, then return the head to the origin.
The first counter is preserved while a second copy is consumed by the rewind. -/
def countAndRewind {k : ℕ} (counter rewind : Fin k) : Program k :=
  .seq (countInput (fun i => i = counter || i = rewind)) (walkInput rewind .left)

theorem countAndRewind_executes {k : ℕ} (counter rewind : Fin k) (hne : counter ≠ rewind)
    (x : Bits) :
    (countAndRewind counter rewind).Executes x (Registers.empty k)
      (putStack (Registers.empty k) counter (List.replicate x.length true))
      (4 * x.length + 2) := by
  let targets : Fin k → Bool := fun i => i = counter || i = rewind
  let r := counted targets (Registers.empty k) x.length
  have hcount : (countInput targets).Executes x (Registers.empty k) r (2 * x.length + 1) := by
    simpa [r] using countInput_executes targets [] x (Registers.empty k) (by rfl)
  have hw := Transducers.walkInput_correct x rewind Move.left r
  have hlen : (r.stack rewind).length = x.length := by simp [r, counted, targets, Registers.empty]
  rw [hlen] at hw
  have he := Program.Executes.seq hcount hw
  have hr :
      { r with
        stack := update r.stack rewind []
        head := r.head + (x.length : ℤ) * Move.left.offset } =
      putStack (Registers.empty k) counter (List.replicate x.length true) := by
    simp only [r, counted, Registers.empty, putStack, Move.offset, Int.mul_neg, Int.mul_one,
      Int.zero_add, add_neg_cancel]
    congr 1
    funext i
    by_cases hi : i = rewind
    · subst i
      simp [hne.symm, update]
    · simp [targets, hi, update]
  have ht : (2 * x.length + 1) + (2 * x.length + 1) = 4 * x.length + 2 := by omega
  rw [hr, ht] at he
  exact he

end StackScans


section BinaryRecords

open Specs.JointGeometry.Transducers
open Function (update)

private def topBit {k : ℕ} (r : Registers k) (i : Fin k) : Bool :=
  (r.stack i).head?.getD false

private def lessOr {k : ℕ} (i j : Fin k) (v : View k) : Bool :=
  (v.2 i).isSome || (v.2 j).isSome

private def compareBinaryStep {k : ℕ} (i j result : Fin k) : View k → Edit k :=
  fun v =>
    let a := (v.2 i).getD false
    let b := (v.2 j).getD false
    ⟨fun h =>
      if h = i || h = j then .pop else
      if h = result && a != b then .push b else .keep, .stay, none⟩

private def compareBinaryLoop {k : ℕ} (i j result : Fin k) : Program k :=
  .loop (lessOr i j) (.edit (compareBinaryStep i j result))

/-- Numeric comparison of little-endian bit strings, with implicit zero padding.
The input stacks are consumed, and the result is pushed onto its stack. -/
def compareBinary {k : ℕ} (i j result : Fin k) : Program k :=
  .seq (scanEdit fun h => if h = result then .push false else .keep)
    (compareBinaryLoop i j result)

private def lessWithTie (a b : ℕ) (previous : Bool) : Bool :=
  if a < b then true else if b < a then false else previous

private theorem lessWithTie_bit (a b : ℕ) (A B c : Bool) :
    lessWithTie (Nat.bit A a) (Nat.bit B b) c =
      lessWithTie a b (if A = B then c else B) := by
  rcases lt_trichotomy a b with h | rfl | h
  · have h' : Nat.bit A a < Nat.bit B b := by
      cases A <;> cases B <;> simp [Nat.bit_val] <;> omega
    simp [lessWithTie, h, h']
  · cases A <;> cases B <;> simp [lessWithTie, Nat.bit_val]
  · have h' : Nat.bit B b < Nat.bit A a := by
      cases A <;> cases B <;> simp [Nat.bit_val] <;> omega
    simp [lessWithTie, h, h', not_lt.mpr h.le, not_lt.mpr h'.le]

private theorem foldr_bit_head (a : Bits) :
    a.foldr Nat.bit 0 = Nat.bit (a.head?.getD false) (a.tail.foldr Nat.bit 0) := by
  cases a <;> rfl

private theorem compareBinaryStep_values {k : ℕ} (x : Bits) (r : Registers k)
    (i j result : Fin k) (hi : result ≠ i) (hj : result ≠ j) :
    let s := (compareBinaryStep i j result (r.view x)).apply r
    s.stack i = (r.stack i).tail ∧
    s.stack j = (r.stack j).tail ∧
    topBit s result = (if topBit r i = topBit r j then topBit r result else topBit r j) ∧
    s.head = r.head ∧ s.reversed = r.reversed ∧
    ∀ h, h ≠ i → h ≠ j → h ≠ result → s.stack h = r.stack h := by
  dsimp [compareBinaryStep, Edit.apply, Move.offset, Registers.view, topBit]
  refine ⟨by simp [StackChange.apply], by simp [StackChange.apply], ?_, by omega, rfl, ?_⟩
  · by_cases he : (r.stack i).head?.getD false = (r.stack j).head?.getD false
    · simp [hi, hj, he, StackChange.apply]
    · simp [hi, hj, he, StackChange.apply]
  · intro h h₁ h₂ h₃
    simp [h₁, h₂, h₃, StackChange.apply]

private theorem compareBinaryLoop_executes {k : ℕ} (x : Bits) (i j result : Fin k)
    (hi : result ≠ i) (hj : result ≠ j) (r : Registers k) (a b : Bits)
    (ha : r.stack i = a) (hb : r.stack j = b) :
    ∃ z t, (compareBinaryLoop i j result).Executes x r z t ∧
      t ≤ 2 * (a.length + b.length) + 1 ∧
      topBit z result = lessWithTie (a.foldr Nat.bit 0) (b.foldr Nat.bit 0) (topBit r result) ∧
      z.stack i = [] ∧ z.stack j = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ h, h ≠ i → h ≠ j → h ≠ result → z.stack h = r.stack h := by
  by_cases he : a = [] ∧ b = []
  · obtain ⟨rfl, rfl⟩ := he
    have htest : lessOr i j (r.view x) = false := by simp [lessOr, Registers.view, ha, hb]
    exact ⟨r, 1, Program.Executes.done htest, by decide, by simp [lessWithTie], ha, hb,
      rfl, rfl, fun _ _ _ _ => rfl⟩
  · have htest : lessOr i j (r.view x) = true := by
      cases a <;> cases b <;> simp_all [lessOr, Registers.view]
    let s := (compareBinaryStep i j result (r.view x)).apply r
    obtain ⟨hsa, hsb, hsr, hh, ho, hkeep⟩ := compareBinaryStep_values x r i j result hi hj
    have hsa' : s.stack i = a.tail := hsa.trans (congrArg List.tail ha)
    have hsb' : s.stack j = b.tail := hsb.trans (congrArg List.tail hb)
    have hlen : a.tail.length + b.tail.length < a.length + b.length := by
      cases a <;> cases b <;> simp_all
      all_goals omega
    obtain ⟨z, t, ht, htime, hr, hzi, hzj, hzh, hzo, hzk⟩ :=
      compareBinaryLoop_executes x i j result hi hj s a.tail b.tail hsa' hsb' 
    refine ⟨z, 1 + 1 + t, Program.Executes.next htest (Program.Executes.edit _ _) ht, by omega,
      ?_, hzi, hzj, hzh.trans hh, hzo.trans ho, ?_⟩
    · rw [hr, hsr]
      simp only [topBit, ha, hb]
      conv_rhs => rw [foldr_bit_head a, foldr_bit_head b, lessWithTie_bit]
    · intro h h₁ h₂ h₃
      exact (hzk h h₁ h₂ h₃).trans (hkeep h h₁ h₂ h₃)
termination_by a.length + b.length
decreasing_by exact hlen

theorem compareBinary_executes {k : ℕ} (x : Bits) (i j result : Fin k)
    (hi : result ≠ i) (hj : result ≠ j) (r : Registers k) :
    ∃ z t, (compareBinary i j result).Executes x r z t ∧
      t ≤ 2 * ((r.stack i).length + (r.stack j).length) + 2 ∧
      topBit z result = decide ((r.stack i).foldr Nat.bit 0 < (r.stack j).foldr Nat.bit 0) ∧
      z.stack i = [] ∧ z.stack j = [] ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ h, h ≠ i → h ≠ j → h ≠ result → z.stack h = r.stack h := by
  let s := putStack r result (false :: r.stack result)
  have hsi : s.stack i = r.stack i := putStack_other _ _ _ _ hi.symm
  have hsj : s.stack j = r.stack j := putStack_other _ _ _ _ hj.symm
  obtain ⟨z, t, hr, ht, hres, hzi, hzj, hzh, hzo, hkeep⟩ :=
    compareBinaryLoop_executes x i j result hi hj s _ _ hsi hsj
  have he := stack_edit x r result (fun _ => .push false)
  refine ⟨z, 1 + t, Program.Executes.seq he hr, by omega, ?_, hzi, hzj, hzh, hzo, ?_⟩
  · rw [hres, show topBit s result = false by simp [topBit, s]]
    by_cases h : (r.stack i).foldr Nat.bit 0 < (r.stack j).foldr Nat.bit 0 <;> simp [lessWithTie, h]
  · intro h h₁ h₂ h₃
    exact (hkeep h h₁ h₂ h₃).trans (putStack_other _ _ _ _ h₃)

end BinaryRecords


section Copying

open Specs.JointGeometry.Transducers

private def spread {k : ℕ} (src : Fin k) (targets : Fin k → Bool) : Program k :=
  .loop (nonemptyStack src) (.edit fun v =>
    ⟨fun j => if j = src then .pop else if targets j then .push ((v.2 src).getD false) else .keep,
     .stay, none⟩)

private def spreadState {k : ℕ} (r : Registers k) (src : Fin k) (targets : Fin k → Bool)
    (rest reversed : Bits) : Registers k :=
  {r with stack := fun j =>
    if j = src then rest else if targets j then reversed ++ r.stack j else r.stack j}

private theorem spread_executes {k : ℕ} (x : Bits) (r : Registers k) (src : Fin k)
    (targets : Fin k → Bool) (bs : Bits) (h : r.stack src = bs) :
    (spread src targets).Executes x r (spreadState r src targets [] bs.reverse) (2 * bs.length + 1) := by
  induction bs generalizing r with
  | nil =>
    have ht : nonemptyStack src (r.view x) = false := by simp [nonemptyStack, Registers.view, h]
    have hr : spreadState r src targets [] [] = r := by
      simp only [spreadState, List.nil_append, ite_self]
      cases r
      congr 1
      funext i
      by_cases hi : i = src <;> simp_all
    simpa only [spread, List.reverse_nil, List.length_nil, Nat.mul_zero, Nat.zero_add, hr] using
      (Program.Executes.done (p := .edit fun v =>
        ⟨fun j => if j = src then .pop else if targets j then .push ((v.2 src).getD false) else .keep,
          .stay, none⟩) ht)
  | cons b bs ih =>
    let s := spreadState r src targets bs [b]
    let e : View k → Edit k := fun v =>
      ⟨fun j => if j = src then .pop else if targets j then .push ((v.2 src).getD false) else .keep,
       .stay, none⟩
    have htest : nonemptyStack src (r.view x) = true := by simp [nonemptyStack, Registers.view, h]
    have hstep : (e (r.view x)).apply r = s := by
      simp only [e, s, Edit.apply, Move.offset, Int.add_zero, Option.elim_none, spreadState]
      congr 1
      funext j
      by_cases hj : j = src <;>
        cases targets j <;> simp [hj, StackChange.apply, Registers.view, h]
    have he := Program.Executes.edit (input := x) e r
    rw [hstep] at he
    have hn := ih s (by simp [s, spreadState])
    have hout :
        spreadState s src targets [] bs.reverse = spreadState r src targets [] (b :: bs).reverse := by
      simp only [s, spreadState]
      congr 1
      funext j
      by_cases hj : j = src <;> cases targets j <;>
        simp [hj, List.reverse_cons, List.append_assoc]
    rw [hout] at hn
    have hex := Program.Executes.next htest he hn
    have ht : 1 + 1 + (2 * bs.length + 1) = 2 * (b :: bs).length + 1 := by simp; omega
    rw [ht] at hex
    exact hex

/-- Discard a stack in time linear in the number of stored bits. -/
def clearStack {k : ℕ} (src : Fin k) : Program k := spread src (fun _ => false)

theorem clearStack_executes {k : ℕ} (x : Bits) (r : Registers k) (src : Fin k) :
    (clearStack src).Executes x r (putStack r src []) (2 * (r.stack src).length + 1) := by
  have he := spread_executes x r src (fun _ => false) (r.stack src) rfl
  have hr : spreadState r src (fun _ => false) [] (r.stack src).reverse = putStack r src [] := by
    simp only [spreadState, putStack]
    congr 1
    funext j
    by_cases h : j = src <;> simp [h, Function.update]
  rw [hr] at he
  exact he

/-- Copy an arbitrary bit record in order, restoring its source and emptying the scratch. -/
def copyStack {k : ℕ} (src dst scratch : Fin k) : Program k :=
  .seq (transferStack src scratch) (spread scratch (fun i => i = src || i = dst))

theorem copyStack_executes {k : ℕ} (x : Bits) (r : Registers k) (src dst scratch : Fin k)
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch) (he : r.stack scratch = []) :
    (copyStack src dst scratch).Executes x r (putStack r dst (r.stack src ++ r.stack dst))
      (4 * (r.stack src).length + 2) := by
  let s := putStack (putStack r src []) scratch (r.stack src).reverse
  let targets : Fin k → Bool := fun i => i = src || i = dst
  have h₁ : (transferStack src scratch).Executes x r s (2 * (r.stack src).length + 1) := by
    simpa [s, putStack, he] using Transducers.transferStack_correct x src scratch r hss
  have h₂ := spread_executes x s scratch targets (r.stack src).reverse (by simp [s])
  have hout :
      spreadState s scratch targets [] (r.stack src).reverse.reverse =
        putStack r dst (r.stack src ++ r.stack dst) := by
    simp only [spreadState, s, putStack, List.reverse_reverse]
    congr 1
    funext i
    by_cases hi : i = scratch
    · subst i
      simp [he, hds.symm, Function.update]
    by_cases hj : i = src
    · subst i
      simp [hss, hsd, targets, Function.update]
    by_cases hd : i = dst
    · subst i
      simp [hds, hsd.symm, targets, Function.update]
    · simp [hi, hj, hd, targets, Function.update]
  rw [hout, List.length_reverse] at h₂
  have h := Program.Executes.seq h₁ h₂
  have ht : (2 * (r.stack src).length + 1) + (2 * (r.stack src).length + 1) =
      4 * (r.stack src).length + 2 := by omega
  rw [ht] at h
  exact h

end Copying


section BinaryCounters

open Specs.JointGeometry.Transducers

private def bitValue (bs : Bits) : ℕ := bs.foldr Nat.bit 0

private theorem canonicalBits (bs : Bits) :
    (bitValue bs).bits = bs ↔ bs.getLast? ≠ some false := by
  induction bs with
  | nil => simp [bitValue]
  | cons b bs ih =>
    cases bs with
    | nil => cases b <;> decide
    | cons c cs =>
      change (Nat.bit b (bitValue (c :: cs))).bits = b :: c :: cs ↔
        (c :: cs).getLast? ≠ some false
      by_cases hv : bitValue (c :: cs) = 0
      · have hno : (c :: cs).getLast? = some false := by
          by_contra h
          have hi := ih.mpr h
          simp [hv] at hi
        rw [hv, hno]
        cases b <;> simp [Nat.bit_val]
      · rw [Nat.bits_append_bit _ _ (fun h => (hv h).elim), List.cons.injEq]
        exact and_iff_right rfl |>.trans ih

private def isCanonicalFrame {k : ℕ} (payload flag : Fin k) (v : View k) : Bool :=
  (v.2 flag == some true) && !(v.2 payload == some false)

private def recordFlag {k : ℕ} (flag : Fin k) (test : View k → Bool) : Program k :=
  .edit fun v => ⟨fun i => if i = flag then .push (test v) else .keep, .stay, none⟩

private theorem recordFlag_executes {k : ℕ} (x : Bits) (flag : Fin k) (test : View k → Bool)
    (r : Registers k) :
    (recordFlag flag test).Executes x r (putStack r flag (test (r.view x) :: r.stack flag)) 1 :=
  stack_edit x r flag (fun v => .push (test v))

/-- Decode a framed Nat into a little-endian stack, checking its canonical form.
The numeric value is never expanded into a unary counter. -/
def scanNatBits {k : ℕ} (scratch payload flag : Fin k) : Program k :=
  .seq (scanFramedBitsChecked scratch flag)
    (.seq (recordFlag flag (isCanonicalFrame scratch flag)) (transferStack scratch payload))

theorem scanNatBits_executes {k : ℕ} (scratch payload flag : Fin k)
    (hsf : scratch ≠ flag) (hsp : scratch ≠ payload) (hpf : payload ≠ flag)
    (suffix pre : Bits) (r : Registers k) (hh : r.head = pre.length)
    (he : r.stack scratch = []) (hp : r.stack payload = []) :
    ∃ z t, (scanNatBits scratch payload flag).Executes (pre ++ suffix) r z t ∧
      t ≤ 4 * suffix.length + 9 ∧ z.stack scratch = [] ∧
      z.stack flag = (readNat suffix).isSome :: (readBits suffix).isSome :: r.stack flag ∧
      (z.stack payload).length ≤ suffix.length ∧ z.reversed = r.reversed ∧
      (∀ i, i ≠ scratch → i ≠ payload → i ≠ flag → z.stack i = r.stack i) ∧
      ∀ n tail, readNat suffix = some (n, tail) →
        z.stack payload = n.bits ∧ z.head = r.head + (encodeNat n).length := by
  -- Establish the scan branch separately so truncated input has a bounded scratch stack too.
  let x := pre ++ suffix
  cases hb : readBits suffix with
  | none =>
    -- This branch can be proved with the same bound on the number of bits pushed by the frame scan.
    obtain ⟨s, t, hs, ht, hflag, hsize, ho, hkeep, _⟩ := scanFramedBitsChecked_executes scratch flag hsf suffix pre r hh
    have hn : readNat suffix = none := by simp [readNat, hb]
    have htest : isCanonicalFrame scratch flag (s.view x) = false := by
      simp [isCanonicalFrame, Registers.view, hflag, hb]
    let u := putStack s flag (false :: s.stack flag)
    have hu := recordFlag_executes x flag (isCanonicalFrame scratch flag) s
    rw [htest] at hu
    have hf := Transducers.transferStack_correct x scratch payload u hsp
    -- The input measure here is the length of the consumed framing prefix.
    have hsz : (s.stack scratch).length ≤ suffix.length := by
      simpa [he] using hsize
    have us : u.stack scratch = s.stack scratch := putStack_other _ _ _ _ hsf
    have up : u.stack payload = [] :=
      (putStack_other _ _ _ _ hpf).trans ((hkeep payload hsp.symm hpf).trans hp)
    refine ⟨_, t + (1 + (2 * (u.stack scratch).length + 1)), Program.Executes.seq hs
      (Program.Executes.seq hu hf), ?_, ?_, ?_, ?_, ho, ?_, ?_⟩
    · have hu' : u.stack scratch = s.stack scratch := putStack_other _ _ _ _ hsf
      rw [hu']
      omega
    · simp [Function.update_of_ne hsp]
    · simp [u, Function.update_of_ne hpf.symm, Function.update_of_ne hsf.symm,
        hflag, hb, hn]
    · simpa [us, up] using hsz
    · intro i hi hp' hf'
      simp [Function.update_of_ne hp', Function.update_of_ne hi, u, putStack_other _ _ _ _ hf',
        hkeep i hi hf']
    · simp [hn]
  | some pr =>
    obtain ⟨bits, rest⟩ := pr
    obtain ⟨s, t, hs, ht, hflag, hsize, ho, hkeep, hframe⟩ :=
      scanFramedBitsChecked_executes scratch flag hsf suffix pre r hh
    have hval := hframe bits rest hb
    have htest : isCanonicalFrame scratch flag (s.view x) =
        decide ((bitValue bits).bits = bits) := by
      simp [isCanonicalFrame, Registers.view, hflag, hb, hval.2, he, canonicalBits,
        List.head?_reverse]
      cases bits.getLast? with
      | none => rfl
      | some b => cases b <;> rfl
    let check := decide ((bitValue bits).bits = bits)
    let u := putStack s flag (check :: s.stack flag)
    have hu := recordFlag_executes x flag (isCanonicalFrame scratch flag) s
    rw [htest] at hu
    have hf := Transducers.transferStack_correct x scratch payload u hsp
    have hsz : bits.length ≤ suffix.length := by
      have hprefix := readBits_inverse hb
      rw [hprefix, List.length_append]
      have hframe_len (bs : Bits) : bs.length ≤ (frameBits bs).length := by
        induction bs with
        | nil => simp
        | cons b bs ih => simp [frameBits]; omega
      exact (hframe_len bits).trans (Nat.le_add_right _ _)
    have hread : readNat suffix =
        if (bitValue bits).bits = bits then some (bitValue bits, rest) else none := by
      rw [readNat, hb]
      change (if (bitValue bits).bits = bits then some (bitValue bits, rest) else none) = _
      rfl
    have hbflag : (readNat suffix).isSome = check := by
      rw [hread]
      by_cases hc : (bitValue bits).bits = bits <;> simp [hc, check]
    have hscratch : u.stack scratch = bits.reverse := by
      rw [show u.stack scratch = s.stack scratch from putStack_other _ _ _ _ hsf, hval.2, he,
        List.append_nil]
    have hpayload : u.stack payload = [] := by
      rw [show u.stack payload = s.stack payload from putStack_other _ _ _ _ hpf]
      exact (hkeep payload hsp.symm hpf).trans hp
    rw [hscratch, hpayload, List.reverse_reverse, List.append_nil] at hf
    rw [List.length_reverse] at hf
    refine ⟨_, t + (1 + (2 * bits.length + 1)), Program.Executes.seq hs
      (Program.Executes.seq hu hf), by omega, ?_, ?_, ?_, ho, ?_, ?_⟩
    · simp [Function.update_of_ne hsp]
    · simp [u, Function.update_of_ne hpf.symm, Function.update_of_ne hsf.symm, hflag, hb, hbflag]
    · simpa using hsz
    · intro i hi hp' hf'
      simp [Function.update_of_ne hp', Function.update_of_ne hi, u, putStack_other _ _ _ _ hf',
        hkeep i hi hf']
    · intro n tail h
      rw [hread] at h
      split at h
      next hc =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [Function.update_self, hc, u, putStack, encodeNat, hval.1]
        have hl : ∀ l : Bits, (frameBits l).length = 2 * l.length + 1 := by
          intro l
          induction l with
          | nil => rfl
          | cons b bs ih => simp [frameBits, ih]; omega
        rw [hl bits]
        simp [Int.add_assoc]
      next => contradiction

end BinaryCounters


section Decrement

open Specs.JointGeometry.Transducers
open Function (update)
open private push_pop_eq pop_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Transducers
open private foldr_bits from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BinaryModel

private def predBits : Bits → Bits
  | [] => []
  | [true] => []
  | true :: b :: bs => false :: b :: bs
  | false :: bs => true :: predBits bs

private theorem predBits_bits (n : ℕ) (hn : 0 < n) : predBits n.bits = (n - 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b with
    | false =>
      have hpos : 0 < n := by
        simp only [Nat.bit_val, Bool.toNat_false] at hn
        omega
      change true :: predBits n.bits = (Nat.bit false n - 1).bits
      rw [ih hpos, show Nat.bit false n - 1 = 2 * (n - 1) + 1 by simp [Nat.bit_val]; omega,
        Nat.bit1_bits]
    | true =>
      by_cases he : n = 0
      · subst n
        rfl
      · have hn' : n.bits ≠ [] := by
          intro he'
          apply he
          simpa [he'] using (foldr_bits n).symm
        rw [show Nat.bit true n - 1 = 2 * n by simp [Nat.bit_val], Nat.bit0_bits _ he]
        cases hbs : n.bits with
        | nil => exact (hn' hbs).elim
        | cons => rfl

private theorem predBits_replicate (m : ℕ) (tail : Bits) :
    predBits (List.replicate m false ++ true :: tail) =
      List.replicate m true ++ (if tail = [] then [] else false :: tail) := by
  induction m with
  | zero => cases tail <;> rfl
  | succ m ih =>
    change true :: predBits (List.replicate m false ++ true :: tail) =
      true :: (List.replicate m true ++ (if tail = [] then [] else false :: tail))
    rw [ih]

private theorem positive_bits (bs : Bits) (h : 0 < bitValue bs) :
    ∃ z tail, bs = List.replicate z false ++ true :: tail := by
  induction bs with
  | nil => simp [bitValue] at h
  | cons b bs ih =>
    cases b
    · have hb : 0 < bitValue bs := by
        change 0 < Nat.bit false (bitValue bs) at h
        simp [Nat.bit_val] at h
        omega
      obtain ⟨z, rest, rfl⟩ := ih hb
      exact ⟨z + 1, rest, rfl⟩
    · exact ⟨0, bs, rfl⟩

private def seekOne {k : ℕ} (src scratch : Fin k) : Program k :=
  .loop (fun v => v.2 src == some false) (.edit fun _ => popPush src scratch true)

private theorem seekOne_executes {k : ℕ} (x : Bits) (r : Registers k) (src scratch : Fin k)
    (hne : src ≠ scratch) (m : ℕ) (tail : Bits)
    (h : r.stack src = List.replicate m false ++ true :: tail) :
    (seekOne src scratch).Executes x r
      (putStack (putStack r src (true :: tail)) scratch
        (List.replicate m true ++ r.stack scratch)) (2 * m + 1) := by
  induction m generalizing r with
  | zero =>
    have he : (fun v : View k => v.2 src == some false) (r.view x) = false := by
      simp [Registers.view, h]
    have hs : putStack (putStack r src (true :: tail)) scratch
        (List.replicate 0 true ++ r.stack scratch) = r := by
      have h' : r.stack src = true :: tail := h
      simp [putStack, ← h', Function.update_eq_self]
    rw [hs]
    exact Program.Executes.done he
  | succ m ih =>
    let z := putStack (putStack r src (List.replicate m false ++ true :: tail)) scratch
      (true :: r.stack scratch)
    have ha : r.stack src = false :: (List.replicate m false ++ true :: tail) := h
    have hz : z.stack src = List.replicate m false ++ true :: tail := by
      simp [z, putStack_other _ _ _ _ hne]
    have hstep := Program.Executes.edit (input := x) (fun _ => popPush src scratch true) r
    rw [push_pop_eq hne] at hstep
    rw [ha] at hstep
    have hstep' : (Program.edit fun _ => popPush src scratch true).Executes x r z 1 := hstep
    have htest : (fun v : View k => v.2 src == some false) (r.view x) = true := by
      simp [Registers.view, ha]
    have ho := ih z hz
    have hout : putStack (putStack z src (true :: tail)) scratch
          (List.replicate m true ++ z.stack scratch) =
        putStack (putStack r src (true :: tail)) scratch
          (List.replicate (m + 1) true ++ r.stack scratch) := by
      simp only [z, putStack, Function.update_self]
      congr 1
      funext i
      by_cases hi : i = src
      · subst i
        simp [Function.update_of_ne hne]
      by_cases hs : i = scratch
      · subst i
        rw [Function.update_self, Function.update_self, List.replicate_add, List.append_assoc]
        rfl
      · simp [Function.update_of_ne hi, Function.update_of_ne hs]
    rw [hout] at ho
    have he := Program.Executes.next htest hstep' ho
    have ht : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
    rw [ht] at he
    exact he

private def zeroUnlessEmpty {k : ℕ} (src : Fin k) : Program k :=
  .edit fun v => ⟨fun i => if i = src && (v.2 src).isSome then .push false else .keep, .stay, none⟩

private theorem zeroUnlessEmpty_executes {k : ℕ} (x : Bits) (r : Registers k) (src : Fin k) :
    (zeroUnlessEmpty src).Executes x r
      (putStack r src (if r.stack src = [] then [] else false :: r.stack src)) 1 := by
  have he := Program.Executes.edit (input := x)
    (fun v => ⟨fun i => if i = src && (v.2 src).isSome then .push false else .keep, .stay, none⟩) r
  change (zeroUnlessEmpty src).Executes _ _ _ _ at he
  convert he using 1
  simp only [Edit.apply, Registers.view, Move.offset, Int.add_zero, Option.elim_none, putStack]
  congr 1
  funext i
  by_cases hi : i = src
  · subst i
    rw [Function.update_self]
    by_cases h : r.stack src = [] <;> simp [h, StackChange.apply]
  · simp [hi, Function.update, StackChange.apply]

private theorem discardTop_executes {k : ℕ} (x : Bits) (r : Registers k) (src : Fin k) :
    (discardTop src).Executes x r (putStack r src (r.stack src).tail) 1 :=
  stack_edit x r src (fun _ => .pop)

/-- Decrement a positive little-endian binary counter in linear time.
The scratch holds the borrow prefix until it is restored as ones. -/
def decrementBits {k : ℕ} (src scratch : Fin k) : Program k :=
  .seq (seekOne src scratch) (.seq (discardTop src)
    (.seq (zeroUnlessEmpty src) (transferStack scratch src)))

theorem decrementBits_executes {k : ℕ} (x : Bits) (r : Registers k) (src scratch : Fin k)
    (hne : src ≠ scratch) (he : r.stack scratch = []) (n : ℕ) (hn : 0 < n)
    (hs : r.stack src = n.bits) :
    ∃ t ≤ 4 * n.bits.length + 5, (decrementBits src scratch).Executes x r
      (putStack r src (n - 1).bits) t := by
  have hp : 0 < bitValue n.bits := by simpa [bitValue, foldr_bits] using hn
  obtain ⟨m, tail, hm⟩ := positive_bits n.bits hp
  let s := putStack (putStack r src (true :: tail)) scratch (List.replicate m true)
  have h₁ : (seekOne src scratch).Executes x r s (2 * m + 1) := by
    simpa [s, he] using seekOne_executes x r src scratch hne m tail (hs.trans hm)
  have hss : s.stack src = true :: tail := by simp [s, putStack_other _ _ _ _ hne]
  let u := putStack s src tail
  have h₂ : (discardTop src).Executes x s u 1 := by
    simpa [u, hss] using discardTop_executes x s src
  let v := putStack u src (if tail = [] then [] else false :: tail)
  have h₃ : (zeroUnlessEmpty src).Executes x u v 1 := by
    simpa [u, v] using zeroUnlessEmpty_executes x u src
  have h₄ := Transducers.transferStack_correct x scratch src v hne.symm
  have hv : v.stack scratch = List.replicate m true := by
    simp [v, u, s, putStack_other _ _ _ _ hne.symm]
  have hvs : v.stack src = if tail = [] then [] else false :: tail := by simp [v]
  have hrev : (List.replicate m true).reverse = List.replicate m true := List.reverse_replicate
  rw [hv, hvs, List.length_replicate, hrev] at h₄
  have hpred : predBits n.bits = List.replicate m true ++ (if tail = [] then [] else false :: tail) :=
    congrArg predBits hm |>.trans (predBits_replicate m tail)
  have hout :
      { v with
        stack := update (update v.stack scratch []) src
          (List.replicate m true ++ (if tail = [] then [] else false :: tail)) } =
      putStack r src (n - 1).bits := by
    rw [← predBits_bits n hn, hpred]
    simp only [v, u, s, putStack]
    congr 1
    funext i
    by_cases hi : i = src
    · subst i; simp
    by_cases hi' : i = scratch
    · subst i; simp [Function.update_of_ne hne.symm, he]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']
  rw [hout] at h₄
  refine ⟨(2 * m + 1) + (1 + (1 + (2 * m + 1))), ?_,
    Program.Executes.seq h₁ (Program.Executes.seq h₂ (Program.Executes.seq h₃ h₄))⟩
  rw [hm, List.length_append, List.length_replicate]
  omega

end Decrement


section CountedParsing

open Specs.JointGeometry.Transducers
open private foldr_bits from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BinaryModel

/-- Read exactly the number of items given by a binary count. The loop stops
at the first unsuccessful item read, even if the declared count is huge. -/
def readCounted {k : ℕ} (counter scratch flag : Fin k) (item : Program k) : Program k :=
  .loop (fun v => nonemptyStack counter v && v.2 flag == some true)
    (.seq (decrementBits counter scratch) item)

private theorem topBit_true_iff {k : ℕ} (r : Registers k) (i : Fin k) :
    topBit r i = true ↔ (r.stack i).head? = some true := by
  unfold topBit
  cases h : (r.stack i).head? with
  | none => simp
  | some b => cases b <;> simp

private theorem bits_nonempty (n : ℕ) (h : 0 < n) : n.bits ≠ [] := by
  intro he
  have hzero : n = 0 := by simpa [he, bitValue] using (show bitValue n.bits = n from foldr_bits n).symm
  omega

/-- Sequential item decoding with a state-dependent parser. This lets a word
parser pass its remaining degree allowance to the next exponent read. -/
def readStateItems {α μ : Type} (read : μ → Parser α) (step : μ → α → μ) :
    ℕ → μ → Parser (List α)
  | 0, _ => fun input => some ([], input)
  | n + 1, state => fun input => do
      let (a, rest) ← read state input
      let (as, tail) ← readStateItems read step n (step state a) rest
      pure (a :: as, tail)

@[simp] theorem readStateItems_const {α μ : Type} (r : Parser α) (step : μ → α → μ)
    (n : ℕ) (state : μ) (input : Bits) :
    readStateItems (fun _ => r) step n state input = readItems r n input := by
  induction n generalizing state input with
  | zero => rfl
  | succ n ih =>
    simp [readStateItems, readItems, ih]

/-- Semantics of an item program under a surrounding binary count. Its success
case consumes a nonempty prefix. Its failure case only has to set the failure flag. -/
private def ItemExecution {k : ℕ} {α μ : Type} (x : Bits) (counter scratch flag : Fin k)
    (item : Program k) (cost : ℕ) (read : μ → Parser α) (step : μ → α → μ)
    (representation : μ → Registers k → Prop) : Prop :=
  ∀ (pre suffix : Bits) (r : Registers k) (state : μ), x = pre ++ suffix → r.head = pre.length →
    representation state r → r.stack scratch = [] → topBit r flag = true →
    ∃ s t, item.Executes x r s t ∧ t ≤ cost ∧
      s.stack counter = r.stack counter ∧ s.stack scratch = [] ∧
      match read state suffix with
      | none => topBit s flag = false
      | some (a, rest) =>
        ∃ part : Bits, part ≠ [] ∧ suffix = part ++ rest ∧ s.head = (pre ++ part).length ∧
          topBit s flag = true ∧ representation (step state a) s

/-- The execution bound depends on the input length and the width of the
counter, independently of the numeric value declared in the header. -/
theorem readCounted_executes {k : ℕ} {α μ : Type} (x : Bits) (counter scratch flag : Fin k)
    (hc : counter ≠ scratch) (hf : flag ≠ counter) (item : Program k) (cost width : ℕ)
    (read : μ → Parser α) (step : μ → α → μ) (representation : μ → Registers k → Prop)
    (hkeep : ∀ state r bs, representation state r → representation state (putStack r counter bs))
    (hitem : ItemExecution x counter scratch flag item cost read step representation)
    (suffix pre : Bits) (r : Registers k) (state : μ) (n : ℕ)
    (hx : x = pre ++ suffix) (hh : r.head = pre.length)
    (hr : representation state r) (hscratch : r.stack scratch = []) (hflag : topBit r flag = true)
    (hcounter : r.stack counter = n.bits) (hw : n.bits.length ≤ width) :
    ∃ s t, (readCounted counter scratch flag item).Executes x r s t ∧
      t ≤ (suffix.length + 1) * (4 * width + 6 + cost) + 1 ∧
      match readStateItems read step n state suffix with
      | none => topBit s flag = false
      | some (items, rest) =>
        ∃ part : Bits, suffix = part ++ rest ∧ s.head = (pre ++ part).length ∧
          topBit s flag = true ∧ s.stack counter = [] ∧ s.stack scratch = [] ∧
          representation (items.foldl step state) s := by
  cases n with
  | zero =>
    have hn : r.stack counter = [] := by simpa using hcounter
    have ht : (fun v : View k => nonemptyStack counter v && v.2 flag == some true) (r.view x) = false := by
      simp [nonemptyStack, Registers.view, hn]
    refine ⟨r, 1, Program.Executes.done ht, by omega, ?_⟩
    simp only [readStateItems, List.foldl_nil]
    exact ⟨[], by simp, by simpa using hh, hflag, hn, hscratch, hr⟩
  | succ n =>
    let u := putStack r counter n.bits
    obtain ⟨a, hat, ha⟩ := decrementBits_executes x r counter scratch hc hscratch (n + 1)
      (Nat.succ_pos _) hcounter
    have hau : (decrementBits counter scratch).Executes x r u a := by simpa [u] using ha
    have hus : u.stack scratch = [] :=
      (putStack_other r counter scratch _ hc.symm).trans hscratch
    have huf : topBit u flag = true := by
      unfold topBit at *
      simpa [u, putStack_other _ _ _ _ hf] using hflag
    obtain ⟨z, b, hb, hbt, hzc, hzs, hread⟩ :=
      hitem pre suffix u state hx hh (hkeep _ _ _ hr) hus huf
    have hbtest : (fun v : View k => nonemptyStack counter v && v.2 flag == some true) (r.view x) = true := by
      simp [nonemptyStack, Registers.view, hcounter, bits_nonempty _ (Nat.succ_pos _),
        (topBit_true_iff _ _).mp hflag]
    have hbody := Program.Executes.seq hau hb
    let B := 4 * width + 6 + cost
    have hab : 1 + (a + b) ≤ B := by dsimp [B]; omega
    have hmore : B ≤ (suffix.length + 1) * B := by rw [Nat.add_mul, one_mul]; omega
    cases hd : read state suffix with
    | none =>
      rw [hd] at hread
      have hztest : (fun v : View k => nonemptyStack counter v && v.2 flag == some true) (z.view x) = false := by
        have hne : (z.stack flag).head? ≠ some true := by
          intro he
          have ht := (topBit_true_iff _ _).mpr he
          simp [hread] at ht
        simp [nonemptyStack, Registers.view, hne]
      refine ⟨z, 1 + (a + b) + 1, Program.Executes.next hbtest hbody
        (Program.Executes.done hztest), ?_, ?_⟩
      · change 1 + (a + b) + 1 ≤ (suffix.length + 1) * B + 1
        omega
      · simpa [readStateItems, hd] using hread
    | some res =>
      obtain ⟨v, rest⟩ := res
      rw [hd] at hread
      obtain ⟨part, hpart, heq, hhead, hvalid, hrepr⟩ := hread
      have hx' : x = (pre ++ part) ++ rest := by rw [hx, heq, List.append_assoc]
      have hzc' : z.stack counter = n.bits := by simpa [u] using hzc
      have hn' : n.bits.length ≤ width := by
        simp only [Nat.size_eq_bits_len] at hw ⊢
        exact (Nat.size_le_size (Nat.le_succ n)).trans hw
      have hshort : rest.length < suffix.length := by
        rw [heq, List.length_append]
        have hlen : 0 < part.length := List.length_pos_iff.mpr hpart
        omega
      obtain ⟨s, t, ht, htime, ho⟩ :=
        readCounted_executes x counter scratch flag hc hf item cost width read step representation
          hkeep hitem rest (pre ++ part) z (step state v) n hx' hhead hrepr hzs hvalid hzc' hn'
      refine ⟨s, 1 + (a + b) + t, Program.Executes.next hbtest hbody ht, ?_, ?_⟩
      · change 1 + (a + b) + t ≤ (suffix.length + 1) * B + 1
        have hfactor : (rest.length + 1) * B + B ≤ (suffix.length + 1) * B := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        change t ≤ (rest.length + 1) * B + 1 at htime
        omega
      · cases hex : readStateItems read step n (step state v) rest with
        | none => simpa [readStateItems, hd, hex] using ho
        | some out =>
          obtain ⟨vs, tail⟩ := out
          rw [hex] at ho
          obtain ⟨part', heq', hzhead, hzf, hzc, hzs', hfinal⟩ := ho
          simp [readStateItems, hd, hex]
          refine ⟨part ++ part', ?_, ?_, hzf, hzc, hzs', hfinal⟩
          · rw [heq, heq', List.append_assoc]
          · simpa [List.append_assoc] using hzhead
termination_by suffix.length
decreasing_by exact hshort

end CountedParsing


section StoringRecords

open Specs.JointGeometry.Transducers
open Function (update)
open private push_pop_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Transducers

private def pushBit {k : ℕ} (dest : Fin k) (b : Bool) : Program k :=
  scanEdit (fun i => if i = dest then .push b else .keep)

private theorem pushBit_executes {k : ℕ} (x : Bits) (r : Registers k) (dest : Fin k) (b : Bool) :
    (pushBit dest b).Executes x r (putStack r dest (b :: r.stack dest)) 1 :=
  stack_edit x r dest (fun _ => .push b)

private def tags (bs : Bits) : Bits := bs.flatMap fun b => [true, b]

private theorem frameBits_tags (bs : Bits) : frameBits bs = tags bs ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [frameBits, ih]
    rfl

private def prependTagged {k : ℕ} (src buf : Fin k) : Program k :=
  .loop (nonemptyStack src)
    (.seq (.edit fun v => popPush src buf ((v.2 src).getD false)) (pushBit buf true))

private theorem prependTagged_executes {k : ℕ} (x : Bits) (r : Registers k) (src buf : Fin k)
    (hne : src ≠ buf) (bs : Bits) (h : r.stack src = bs) :
    (prependTagged src buf).Executes x r
      (putStack (putStack r src []) buf (tags bs.reverse ++ r.stack buf)) (3 * bs.length + 1) := by
  induction bs generalizing r with
  | nil =>
    have htest : nonemptyStack src (r.view x) = false := by simp [nonemptyStack, Registers.view, h]
    have hs : putStack (putStack r src []) buf (tags [].reverse ++ r.stack buf) = r := by
      have hu : putStack r src [] = r := by
        unfold putStack
        rw [← h, Function.update_eq_self]
      rw [hu]
      simp [tags, putStack, Function.update_eq_self]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, hs]
    exact Program.Executes.done htest
  | cons b bs ih =>
    let a := putStack (putStack r src bs) buf (b :: r.stack buf)
    let s := putStack a buf (true :: b :: r.stack buf)
    have htest : nonemptyStack src (r.view x) = true := by simp [nonemptyStack, Registers.view, h]
    have ha := Program.Executes.edit (input := x)
      (fun v => popPush src buf ((v.2 src).getD false)) r
    have hhead : ((r.view x).2 src).getD false = b := by simp [Registers.view, h]
    rw [hhead, push_pop_eq hne, h] at ha
    have hb := pushBit_executes x a buf true
    have hbuf : a.stack buf = b :: r.stack buf := by simp [a]
    rw [hbuf] at hb
    have hbody := Program.Executes.seq ha hb
    have hss : s.stack src = bs := by simp [a, s, putStack_other _ _ _ _ hne]
    have ht := ih s hss
    have he := Program.Executes.next htest hbody ht
    have hout :
        putStack (putStack s src []) buf (tags bs.reverse ++ s.stack buf) =
        putStack (putStack r src []) buf (tags (b :: bs).reverse ++ r.stack buf) := by
      simp only [s, a, putStack, Function.update_self]
      congr 1
      funext i
      by_cases hs : i = src
      · subst i; simp [Function.update_of_ne hne]
      by_cases hb' : i = buf
      · subst i; simp [tags, List.reverse_cons, List.flatMap_append, List.append_assoc]
      · simp [Function.update_of_ne hs, Function.update_of_ne hb']
    have htime : 1 + (1 + 1) + (3 * bs.length + 1) = 3 * (b :: bs).length + 1 := by simp; omega
    rw [hout, htime] at he
    exact he

/-- Prepend a framed record to the buffer, consuming its reverse-ordered payload. -/
def prependFrame {k : ℕ} (src buf : Fin k) : Program k :=
  .seq (pushBit buf false) (prependTagged src buf)

theorem prependFrame_executes {k : ℕ} (x : Bits) (r : Registers k) (src buf : Fin k)
    (hne : src ≠ buf) :
    (prependFrame src buf).Executes x r
      (putStack (putStack r src []) buf (frameBits (r.stack src).reverse ++ r.stack buf))
      (3 * (r.stack src).length + 2) := by
  let s := putStack r buf (false :: r.stack buf)
  have hs : s.stack src = r.stack src := putStack_other _ _ _ _ hne
  have h := Program.Executes.seq (pushBit_executes x r buf false)
    (prependTagged_executes x s src buf hne (r.stack src) hs)
  have hout :
      putStack (putStack s src []) buf (tags (r.stack src).reverse ++ s.stack buf) =
        putStack (putStack r src []) buf (frameBits (r.stack src).reverse ++ r.stack buf) := by
    simp only [frameBits_tags, List.append_assoc, s, putStack, Function.update_self]
    congr 1
    funext i
    by_cases hi : i = buf
    · subst i; simp
    by_cases hj : i = src
    · subst i; simp [Function.update_of_ne hne]
    · simp [Function.update_of_ne hi, Function.update_of_ne hj]
  have ht : 1 + (3 * (r.stack src).length + 1) = 3 * (r.stack src).length + 2 := by omega
  rw [hout, ht] at h
  exact h

end StoringRecords


section StoreNaturals

open Specs.JointGeometry.Transducers
open Function (update)

/-- Read a natural-number frame and prepend it to a work buffer.
The buffer is useful only when the validity flag is set. -/
def storeNat {k : ℕ} (scratch payload flag buf : Fin k) : Program k :=
  .seq (scanNatBits scratch payload flag)
    (.seq (transferStack payload scratch) (prependFrame scratch buf))

theorem storeNat_executes {k : ℕ} (scratch payload flag buf : Fin k)
    (hsp : scratch ≠ payload) (hsf : scratch ≠ flag) (hpf : payload ≠ flag)
    (hsb : scratch ≠ buf) (hpb : payload ≠ buf) (hfb : flag ≠ buf)
    (suffix pre : Bits) (r : Registers k) (hh : r.head = pre.length)
    (he : r.stack scratch = []) (hp : r.stack payload = []) :
    ∃ z t, (storeNat scratch payload flag buf).Executes (pre ++ suffix) r z t ∧
      t ≤ 9 * suffix.length + 12 ∧ z.stack scratch = [] ∧ z.stack payload = [] ∧
      topBit z flag = (readNat suffix).isSome ∧ z.reversed = r.reversed ∧
      (∀ i, i ≠ scratch → i ≠ payload → i ≠ flag → i ≠ buf → z.stack i = r.stack i) ∧
      ∀ n tail, readNat suffix = some (n, tail) →
        z.stack buf = encodeNat n ++ r.stack buf ∧ z.head = r.head + (encodeNat n).length := by
  let x := pre ++ suffix
  obtain ⟨s, t, hs, ht, hse, hsflag, hsize, hso, hkeep, hsval⟩ :=
    scanNatBits_executes scratch payload flag hsf hsp hpf suffix pre r hh he hp
  let u := putStack (putStack s payload []) scratch (s.stack payload).reverse
  have hu : (transferStack payload scratch).Executes x s u (2 * (s.stack payload).length + 1) := by
    simpa [u, putStack, hse] using
      Transducers.transferStack_correct x payload scratch s hsp.symm
  let z := putStack (putStack u scratch []) buf (frameBits (s.stack payload) ++ u.stack buf)
  have hup : u.stack scratch = (s.stack payload).reverse := by simp [u]
  have hf : (prependFrame scratch buf).Executes x u z (3 * (s.stack payload).length + 2) := by
    simpa [z, hup] using prependFrame_executes x u scratch buf hsb
  have hflag : z.stack flag = s.stack flag := by
    simp [z, u, putStack_other _ _ _ _ hfb, putStack_other _ _ _ _ hsf.symm,
      putStack_other _ _ _ _ hpf.symm]
  have hbuf : u.stack buf = r.stack buf := by
    simp [u, putStack_other _ _ _ _ hsb.symm, putStack_other _ _ _ _ hpb.symm,
      hkeep buf hsb.symm hpb.symm hfb.symm]
  refine ⟨z, t + ((2 * (s.stack payload).length + 1) + (3 * (s.stack payload).length + 2)),
    Program.Executes.seq hs (Program.Executes.seq hu hf), by omega, ?_, ?_, ?_, hso, ?_, ?_⟩
  · simp [z, putStack_other _ _ _ _ hsb]
  · simp [z, u, putStack_other _ _ _ _ hpb, putStack_other _ _ _ _ hsp.symm]
  · simp [topBit, hflag, hsflag]
  · intro i hi hs' hf' hb'
    simp [z, u, putStack_other _ _ _ _ hi, putStack_other _ _ _ _ hs',
      putStack_other _ _ _ _ hb', hkeep i hi hs' hf']
  · intro n tail hn
    obtain ⟨hbits, hhead⟩ := hsval n tail hn
    exact ⟨by simp [z, hbits, hbuf, encodeNat], hhead⟩

/-- The five distinct registers used by a counted natural-number parser. -/
def storeNatList {k : ℕ} (slots : Fin 5 → Fin k) : Program k :=
  .seq (scanNatBits (slots 0) (slots 1) (slots 2))
    (readCounted (slots 1) (slots 0) (slots 2) (storeNat (slots 0) (slots 3) (slots 2) (slots 4)))

private theorem distinctSlots {k n : ℕ} {slots : Fin n → Fin k} (hi : Function.Injective slots)
    {a b : Fin n} (h : a ≠ b) : slots a ≠ slots b := fun he => h (hi he)

theorem storeNatList_executes {k : ℕ} (slots : Fin 5 → Fin k) (hslots : Function.Injective slots)
    (suffix pre : Bits) (r : Registers k) (hh : r.head = pre.length)
    (hscratch : r.stack (slots 0) = []) (hc : r.stack (slots 1) = []) (hp : r.stack (slots 3) = []) :
    ∃ z t, (storeNatList slots).Executes (pre ++ suffix) r z t ∧
      t ≤ 4 * suffix.length + 10 + (suffix.length + 1) * (13 * (pre ++ suffix).length + 18) ∧
      topBit z (slots 2) = (readList readNat suffix).isSome ∧
      ∀ ns tail, readList readNat suffix = some (ns, tail) →
        z.stack (slots 4) = ns.reverse.flatMap encodeNat ++ r.stack (slots 4) ∧
        z.head = r.head + (encodeList encodeNat ns).length := by
  let x := pre ++ suffix
  let s0 := slots 0
  let c := slots 1
  let flag := slots 2
  let p := slots 3
  let buf := slots 4
  have hn {a b : Fin 5} (h : a ≠ b) : slots a ≠ slots b := distinctSlots hslots h
  have hsc : s0 ≠ c := hn (by decide)
  have hsf : s0 ≠ flag := hn (by decide)
  have hcf : c ≠ flag := hn (by decide)
  have hsp : s0 ≠ p := hn (by decide)
  have hpf : p ≠ flag := hn (by decide)
  have hsb : s0 ≠ buf := hn (by decide)
  have hpb : p ≠ buf := hn (by decide)
  have hfb : flag ≠ buf := hn (by decide)
  have hpc : p ≠ c := hn (by decide)
  have hbc : buf ≠ c := hn (by decide)
  let item := storeNat s0 p flag buf
  let repr (seen : List ℕ) (regs : Registers k) : Prop :=
    regs.stack p = [] ∧ regs.stack buf = seen.flatMap encodeNat ++ r.stack buf
  have hrepr (seen : List ℕ) (regs : Registers k) (bs : Bits) (h : repr seen regs) :
      repr seen (putStack regs c bs) :=
    ⟨(putStack_other _ _ _ _ hpc).trans h.1, (putStack_other _ _ _ _ hbc).trans h.2⟩
  have hitem : ItemExecution x c s0 flag item (9 * x.length + 12) (fun _ => readNat) (fun a b => b :: a) repr := by
    intro pfx rest regs seen hx hhead hrep hscratch' _
    obtain ⟨z, t, hz, ht, hzsc, hzp, hzf, _, hkeep, hv⟩ :=
      storeNat_executes s0 p flag buf hsp hsf hpf hsb hpb hfb rest pfx regs hhead hscratch' hrep.1
    have hl : rest.length ≤ x.length := by rw [hx, List.length_append]; omega
    refine ⟨z, t, hx ▸ hz, by omega, hkeep c hsc.symm hpc.symm hcf hbc.symm, hzsc, ?_⟩
    cases hread : readNat rest with
    | none => simpa [hread] using hzf
    | some nr =>
      obtain ⟨n, tail⟩ := nr
      obtain ⟨hbuf, hhead'⟩ := hv _ _ hread
      have heq := nat_read_inverse _ _ _ hread
      have hlen : 0 < (encodeNat n).length := by
        rw [BinaryModel.encodeNat_length]
        omega
      simp only [hread]
      refine ⟨encodeNat n, List.ne_nil_of_length_pos hlen, heq, ?_, by simpa [hread] using hzf,
        hzp, ?_⟩
      · rw [hhead', hhead, List.length_append, Nat.cast_add]
      · simp [hbuf, hrep.2, List.append_assoc]
  obtain ⟨s, t, hs, ht, hse, hsf', hsw, _, hskeep, hsv⟩ :=
    scanNatBits_executes s0 c flag hsf hsc hcf suffix pre r hh hscratch hc
  have hcountflag : topBit s flag = (readNat suffix).isSome := by simp [topBit, hsf']
  cases hread : readNat suffix with
  | none =>
    have htest : (fun v : View k => nonemptyStack c v && v.2 flag == some true) (s.view x) = false := by
      have he' : (s.stack flag).head? ≠ some true := by simp [hsf', hread]
      simp [Registers.view, he']
    have hl : (readList readNat suffix) = none := by simp [readList, hread]
    refine ⟨s, t + 1, Program.Executes.seq hs (Program.Executes.done htest), by omega, ?_, ?_⟩
    · change topBit s flag = (readList readNat suffix).isSome
      rw [hcountflag, hread, hl]
      rfl
    · simp [hl]
  | some nr =>
    obtain ⟨n, rest⟩ := nr
    obtain ⟨hsn, hsh⟩ := hsv _ _ hread
    have hpre : s.head = (pre ++ encodeNat n).length := by
      rw [hsh, hh, List.length_append, Nat.cast_add]
    have heq := nat_read_inverse _ _ _ hread
    have hx : x = (pre ++ encodeNat n) ++ rest := by simp [x, heq, List.append_assoc]
    have hsr : repr [] s := by
      exact ⟨(hskeep p hsp.symm hpc hpf).trans hp, by simpa using hskeep buf hsb.symm hbc hfb.symm⟩
    have hnlen : n.bits.length ≤ x.length := by
      rw [hsn] at hsw
      dsimp [x]
      simp only [List.length_append]
      omega
    have hrest : rest.length ≤ suffix.length := by rw [heq, List.length_append]; omega
    obtain ⟨z, u, hu, hut, hres⟩ :=
      readCounted_executes x c s0 flag hsc.symm hcf.symm item (9 * x.length + 12) x.length
        (fun _ => readNat) (fun a b => b :: a) repr hrepr hitem rest (pre ++ encodeNat n) s [] n hx hpre
        hsr hse (by simpa [hread] using hcountflag) hsn hnlen
    simp only [readStateItems_const] at hres
    have htime : u ≤ (suffix.length + 1) * (13 * x.length + 18) + 1 := by
      have hl := Nat.mul_le_mul_right (13 * x.length + 18) (Nat.add_le_add_right hrest 1)
      have hb : 4 * x.length + 6 + (9 * x.length + 12) = 13 * x.length + 18 := by omega
      rw [hb] at hut
      omega
    have hlist : readList readNat suffix = readItems readNat n rest := by
      simp [readList, hread]
    refine ⟨z, t + u, Program.Executes.seq hs hu, ?_, ?_, ?_⟩
    · change t + u ≤ 4 * suffix.length + 10 + (suffix.length + 1) * (13 * x.length + 18)
      omega
    · change topBit z flag = (readList readNat suffix).isSome
      rw [hlist]
      cases he' : readItems readNat n rest with
      | none =>
        rw [he'] at hres
        exact hres
      | some data =>
        obtain ⟨items, tail⟩ := data
        rw [he'] at hres
        obtain ⟨_, _, _, hv, _, _, _⟩ := hres
        exact hv
    · intro ns tail h
      rw [hlist.symm.trans h] at hres
      obtain ⟨part, hp', hfinal, _, _, _, _, hbuf'⟩ := hres
      have hcanonical : suffix = encodeList encodeNat ns ++ tail :=
        list_read_inverse nat_read_inverse _ _ _ h
      have hlen : (encodeList encodeNat ns).length = (encodeNat n).length + part.length := by
        have hcompare : suffix.length = (encodeNat n).length + part.length + tail.length := by
          rw [heq, hp']
          simp [List.length_append, Nat.add_assoc]
        rw [hcanonical, List.length_append] at hcompare
        omega
      refine ⟨?_, ?_⟩
      · have reverse_fold (as acc : List ℕ) :
            as.foldl (fun a b => b :: a) acc = as.reverse ++ acc := by
          induction as generalizing acc with
          | nil => rfl
          | cons a as ih => simp [List.foldl_cons, ih, List.reverse_cons, List.append_assoc]
        simpa [reverse_fold] using hbuf'
      · rw [hfinal, hh, hlen]
        simp [List.length_append, Nat.cast_add]

end StoreNaturals


section BoundedIndices

open Specs.JointGeometry.Transducers
open private foldr_bits from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BinaryModel

/-- Slots 0 and 1 hold little-endian binary records. Compute their strict
comparison in slot 2 using slots 3, 4 and 5 as scratch. -/
def checkBelow {k : ℕ} (slots : Fin 6 → Fin k) : Program k :=
  .seq (copyStack (slots 0) (slots 3) (slots 5))
    (.seq (copyStack (slots 1) (slots 4) (slots 5))
      (compareBinary (slots 3) (slots 4) (slots 2)))

theorem checkBelow_executes {k : ℕ} (x : Bits) (slots : Fin 6 → Fin k)
    (hi : Function.Injective slots) (r : Registers k)
    (he₁ : r.stack (slots 3) = []) (he₂ : r.stack (slots 4) = []) (he₃ : r.stack (slots 5) = []) :
    ∃ z t, (checkBelow slots).Executes x r z t ∧
      t ≤ 6 * ((r.stack (slots 0)).length + (r.stack (slots 1)).length) + 6 ∧
      topBit z (slots 2) = decide (bitValue (r.stack (slots 0)) < bitValue (r.stack (slots 1))) ∧
      z.stack (slots 3) = [] ∧ z.stack (slots 4) = [] ∧ z.stack (slots 5) = [] ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ i, i ≠ slots 2 → i ≠ slots 3 → i ≠ slots 4 → z.stack i = r.stack i := by
  have hn {a b : Fin 6} (h : a ≠ b) : slots a ≠ slots b := distinctSlots hi h
  let s := putStack r (slots 3) (r.stack (slots 0) ++ r.stack (slots 3))
  have ha := copyStack_executes x r (slots 0) (slots 3) (slots 5)
    (hn (by decide)) (hn (by decide)) (hn (by decide)) he₃
  have hse : s.stack (slots 5) = [] := by rw [putStack_other _ _ _ _ (hn (by decide)), he₃]
  have hsb : s.stack (slots 1) = r.stack (slots 1) := putStack_other _ _ _ _ (hn (by decide))
  let u := putStack s (slots 4) (s.stack (slots 1) ++ s.stack (slots 4))
  have hb := copyStack_executes x s (slots 1) (slots 4) (slots 5)
    (hn (by decide)) (hn (by decide)) (hn (by decide)) hse
  have hua : u.stack (slots 3) = r.stack (slots 0) := by
    rw [putStack_other _ _ _ _ (hn (by decide))]
    simp [s, he₁]
  have hub : u.stack (slots 4) = r.stack (slots 1) := by
    rw [putStack_same, hsb, putStack_other _ _ _ _ (hn (by decide)), he₂, List.append_nil]
  obtain ⟨z, t, ht, hn', hz, hz₃, hz₄, hh, ho, hk⟩ :=
    compareBinary_executes x (slots 3) (slots 4) (slots 2) (hn (by decide)) (hn (by decide)) u
  rw [hua, hub] at hn' hz
  have he := Program.Executes.seq ha (Program.Executes.seq hb ht)
  rw [hsb] at he
  have hout (i : Fin k) (h₂ : i ≠ slots 2) (h₃ : i ≠ slots 3) (h₄ : i ≠ slots 4) :
      z.stack i = r.stack i :=
    (hk _ h₃ h₄ h₂).trans ((putStack_other _ _ _ _ h₄).trans (putStack_other _ _ _ _ h₃))
  refine ⟨z, _, he, by omega, hz, hz₃, hz₄, ?_, hh, ho, hout⟩
  rw [hout _ (hn (by decide)) (hn (by decide)) (hn (by decide)), he₃]

private def validFlag {k : ℕ} (flag : Fin k) (v : View k) : Bool := v.2 flag == some true
private def idle {k : ℕ} : Program k := scanEdit fun _ => .keep

private theorem idle_executes {k : ℕ} (x : Bits) (r : Registers k) : idle.Executes x r r 1 := by
  have h := Program.Executes.edit (input := x)
    (fun _ : View k => ⟨fun _ => .keep, .stay, none⟩) r
  simpa [idle, scanEdit, Edit.apply, StackChange.apply, Move.offset] using h

/-- Read and validate a variable index. Slot 1 holds the original arity in
binary, and slot 0 receives the parsed index in binary. -/
def scanSymbolBits {k : ℕ} (slots : Fin 6 → Fin k) : Program k :=
  .seq (scanNatBits (slots 5) (slots 0) (slots 2))
    (.branch (validFlag (slots 2)) (checkBelow slots) idle)

theorem scanSymbolBits_executes {k : ℕ} (slots : Fin 6 → Fin k) (hinj : Function.Injective slots)
    (n : ℕ) (suffix pre : Bits) (r : Registers k) (hh : r.head = pre.length)
    (h₀ : r.stack (slots 0) = []) (h₁ : r.stack (slots 1) = n.bits)
    (h₃ : r.stack (slots 3) = []) (h₄ : r.stack (slots 4) = []) (h₅ : r.stack (slots 5) = []) :
    ∃ z t, (scanSymbolBits slots).Executes (pre ++ suffix) r z t ∧
      t ≤ 10 * suffix.length + 6 * n.bits.length + 16 ∧
      topBit z (slots 2) = (readSymbol n suffix).isSome ∧
      z.stack (slots 1) = n.bits ∧ z.stack (slots 3) = [] ∧ z.stack (slots 4) = [] ∧
      z.stack (slots 5) = [] ∧ z.reversed = r.reversed ∧
      (∀ i, i ≠ slots 0 → i ≠ slots 2 → i ≠ slots 3 → i ≠ slots 4 → i ≠ slots 5 →
        z.stack i = r.stack i) ∧
      ∀ i tail, readSymbol n suffix = some (i, tail) →
        z.stack (slots 0) = i.val.bits ∧ z.head = r.head + (encodeSymbol i).length := by
  let x := pre ++ suffix
  have hn {a b : Fin 6} (h : a ≠ b) : slots a ≠ slots b := distinctSlots hinj h
  obtain ⟨s, t, hs, ht, hse, hflag, hsize, ho, hk, hsvalue⟩ :=
    scanNatBits_executes (slots 5) (slots 0) (slots 2)
      (hn (by decide)) (hn (by decide)) (hn (by decide)) suffix pre r hh h₅ h₀
  have hs₁ : s.stack (slots 1) = n.bits := (hk _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans h₁
  have hs₃ : s.stack (slots 3) = [] := (hk _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans h₃
  have hs₄ : s.stack (slots 4) = [] := (hk _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans h₄
  cases hread : readNat suffix with
  | none =>
    have hre : readSymbol n suffix = none := by simp [readSymbol, hread]
    have hb : validFlag (slots 2) (s.view x) = false := by
      simp [validFlag, Registers.view, hflag, hread]
    refine ⟨s, t + (1 + 1), Program.Executes.seq hs (Program.Executes.no hb (idle_executes x s)),
      by omega, ?_, hs₁, hs₃, hs₄, hse, ho, ?_, by simp [hre]⟩
    · simp [topBit, hflag, hread, hre]
    · intro i h0 h2 _ _ h5
      exact hk i h5 h0 h2
  | some mr =>
    obtain ⟨m, rest⟩ := mr
    have hs₀ := (hsvalue _ _ hread).1
    have hsh := (hsvalue _ _ hread).2
    have hb : validFlag (slots 2) (s.view x) = true := by
      simp [validFlag, Registers.view, hflag, hread]
    obtain ⟨z, u, hu, htime, hresult, hz₃, hz₄, hz₅, hzh, hzo, hzkeep⟩ :=
      checkBelow_executes x slots hinj s hs₃ hs₄ hse
    rw [hs₁] at htime
    have hresult' : topBit z (slots 2) = decide (m < n) := by
      rw [hresult, hs₀, hs₁]
      simp only [bitValue, foldr_bits]
    have hdecode : readSymbol n suffix =
        if h : m < n then some ((⟨m, h⟩ : Fin n), rest) else none := by
      unfold readSymbol
      rw [hread]
      change (if h : m < n then some ((⟨m, h⟩ : Fin n), rest) else none) = _
      rfl
    refine ⟨z, t + (1 + u), Program.Executes.seq hs (Program.Executes.yes hb hu),
      by omega, ?_, ?_, hz₃, hz₄, hz₅, hzo.trans ho, ?_, ?_⟩
    · rw [hresult', hdecode]
      by_cases h : m < n <;> simp [h]
    · exact (hzkeep _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hs₁
    · intro i h0 h2 h3 h4 h5
      exact (hzkeep i h2 h3 h4).trans (hk i h5 h0 h2)
    · intro i tail h
      rw [hdecode] at h
      split at h
      next hlt =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨(hzkeep _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hs₀,
          hzh.trans hsh⟩
      next => contradiction

end BoundedIndices


section FixedDegree

open Specs.JointGeometry.Transducers
open private foldr_bits from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BinaryModel

private def dispatchProgram {k : ℕ} (src : Fin k) (depth base place : ℕ)
    (accept : ℕ → Program k) (reject : Program k) : Program k :=
  .branch (nonemptyStack src)
    (match depth with
    | 0 => reject
    | m + 1 =>
      .branch (validFlag src)
        (.seq (discardTop src) (dispatchProgram src m (base + place) (2 * place) accept reject))
        (.seq (discardTop src) (dispatchProgram src m base (2 * place) accept reject)))
    (accept base)

private theorem putStack_restore {k : ℕ} (r : Registers k) (i : Fin k) :
    putStack r i (r.stack i) = r := by simp [putStack, Function.update_eq_self]

private theorem putStack_twice {k : ℕ} (r : Registers k) (i : Fin k) (a b : Bits) :
    putStack (putStack r i a) i b = putStack r i b := by
  simp [putStack, Function.update_idem]

private theorem dispatchProgram_executes {k : ℕ} (src : Fin k) (depth base place : ℕ)
    (accept : ℕ → Program k) (reject : Program k) (x : Bits) (r z : Registers k) (t : ℕ) (bs : Bits)
    (hbs : r.stack src = bs)
    (hr : (if bs.length ≤ depth then accept (base + place * bitValue bs) else reject).Executes x
      (putStack r src (bs.drop depth)) z t) :
    (dispatchProgram src depth base place accept reject).Executes x r z
      (3 * min depth bs.length + 1 + t) := by
  induction depth generalizing base place r bs with
  | zero =>
    cases bs with
    | nil =>
      have he : nonemptyStack src (r.view x) = false := by simp [nonemptyStack, Registers.view, hbs]
      have hstate : putStack r src [] = r := by rw [← hbs, putStack_restore]
      have hh : (accept base).Executes x r z t := by simpa [bitValue, hstate] using hr
      simpa [dispatchProgram] using
        (Program.Executes.no (p := reject) he hh)
    | cons b bs =>
      have he : nonemptyStack src (r.view x) = true := by simp [nonemptyStack, Registers.view, hbs]
      have hstate : putStack r src (b :: bs) = r := by rw [← hbs, putStack_restore]
      have hh : reject.Executes x r z t := by simpa [hstate] using hr
      simpa [dispatchProgram] using
        (Program.Executes.yes (q := accept base) he hh)
  | succ d ih =>
    cases bs with
    | nil =>
      have he : nonemptyStack src (r.view x) = false := by simp [nonemptyStack, Registers.view, hbs]
      have ht : (accept base).Executes x r z t := by
        simpa [bitValue, show putStack r src [] = r by rw [← hbs, putStack_restore]] using hr
      simpa only [dispatchProgram, List.length_nil, Nat.min_zero, Nat.mul_zero, Nat.zero_add] using
        (Program.Executes.no (p := Program.branch (validFlag src) _ _) he ht)
    | cons bit bs =>
      let r' := putStack r src bs
      have hp : (discardTop src).Executes x r r' 1 := by
        simpa [r', hbs] using discardTop_executes x r src
      have he : nonemptyStack src (r.view x) = true := by simp [nonemptyStack, Registers.view, hbs]
      have htrue : validFlag src (r.view x) = bit := by
        cases bit <;> simp [validFlag, Registers.view, hbs]
      have htest : (bit :: bs).length ≤ d + 1 ↔ bs.length ≤ d := by simp
      have hdrop : (bit :: bs).drop (d + 1) = bs.drop d := rfl
      have hval : bitValue (bit :: bs) = bit.toNat + 2 * bitValue bs := by
        simp [bitValue, Nat.bit_val, Nat.add_comm]
      simp only [htest, hdrop, hval] at hr
      have htime : 1 + (1 + (1 + (3 * min d bs.length + 1 + t))) =
          3 * min (d + 1) (bit :: bs).length + 1 + t := by
        simp only [List.length_cons, Nat.succ_min_succ]
        omega
      cases bit with
      | false =>
        have hb : base + place * (false.toNat + 2 * bitValue bs) =
            base + (2 * place) * bitValue bs := by
          simp [Nat.mul_assoc, Nat.mul_left_comm]
        rw [hb] at hr
        have hh := ih base (2 * place) r' bs (by simp [r'])
          (by simpa [r', putStack_twice] using hr)
        have hrun := Program.Executes.yes (q := accept base) he
          (Program.Executes.no (p := .seq (discardTop src)
            (dispatchProgram src d (base + place) (2 * place) accept reject))
            htrue (Program.Executes.seq hp hh))
        rw [htime] at hrun
        exact hrun
      | true =>
        have hb : base + place * (true.toNat + 2 * bitValue bs) =
            base + place + (2 * place) * bitValue bs := by
          simp [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm]
        rw [hb] at hr
        have hh := ih (base + place) (2 * place) r' bs (by simp [r'])
          (by simpa [r', putStack_twice] using hr)
        have hrun := Program.Executes.yes (q := accept base) he
          (Program.Executes.yes (q := .seq (discardTop src)
            (dispatchProgram src d base (2 * place) accept reject))
            htrue (Program.Executes.seq hp hh))
        rw [htime] at hrun
        exact hrun

/-- With a fixed exponent bound, branch to the program for the decoded
exponent, or to rejection. The branching depth depends only on that bound. -/
def dispatchExponent {k : ℕ} (src : Fin k) (cap : ℕ)
    (accept : ℕ → Program k) (reject : Program k) : Program k :=
  dispatchProgram src cap.size 0 1 (fun n => if n ≤ cap then accept n else reject) reject

theorem dispatchExponent_executes {k : ℕ} (src : Fin k) (cap n : ℕ)
    (accept : ℕ → Program k) (reject : Program k) (x : Bits) (r z : Registers k) (t : ℕ)
    (hn : r.stack src = n.bits)
    (hr : (if n ≤ cap then accept n else reject).Executes x (putStack r src (n.bits.drop cap.size)) z t) :
    (dispatchExponent src cap accept reject).Executes x r z
      (3 * min cap.size n.bits.length + 1 + t) := by
  apply dispatchProgram_executes _ _ _ _ _ _ _ _ _ _ _ hn
  have hv : bitValue n.bits = n := foldr_bits n
  simp only [hv, Nat.one_mul, Nat.zero_add]
  by_cases h : n ≤ cap
  · have hsize : n.bits.length ≤ cap.size := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le_size h
    simpa [h, hsize] using hr
  · by_cases hb : n.bits.length ≤ cap.size <;> simpa [h, hb] using hr

end FixedDegree


section DegreeBudget

open Specs.JointGeometry.Transducers

private def spendBudget {k : ℕ} (budget flag : Fin k) : ℕ → Program k
  | 0 => pushBit flag true
  | n + 1 =>
    .branch (nonemptyStack budget) (.seq (discardTop budget) (spendBudget budget flag n))
      (pushBit flag false)

private theorem spendBudget_executes {k : ℕ} (budget flag : Fin k) (hne : budget ≠ flag)
    (x : Bits) (r : Registers k) (available cost : ℕ)
    (h : r.stack budget = List.replicate available true) :
    ∃ t ≤ 2 * cost + 2, (spendBudget budget flag cost).Executes x r
      (putStack (putStack r budget (List.replicate (available - cost) true))
        flag (decide (cost ≤ available) :: r.stack flag)) t := by
  induction cost generalizing r available with
  | zero =>
    have hs : putStack r budget (List.replicate available true) = r := by
      rw [← h, putStack_restore]
    refine ⟨1, by decide, ?_⟩
    simpa [spendBudget, hs] using pushBit_executes x r flag true
  | succ cost ih =>
    cases available with
    | zero =>
      have he : nonemptyStack budget (r.view x) = false := by simp [nonemptyStack, Registers.view, h]
      have hs : putStack r budget [] = r := by
        rw [← show r.stack budget = [] from h, putStack_restore]
      refine ⟨1 + 1, by omega, ?_⟩
      simpa [spendBudget, hs] using
        (Program.Executes.no (p := (discardTop budget).seq (spendBudget budget flag cost))
          he (pushBit_executes x r flag false))
    | succ available =>
      let s := putStack r budget (List.replicate available true)
      have he : nonemptyStack budget (r.view x) = true := by
        simp [nonemptyStack, Registers.view, h, List.replicate_succ]
      have hp : (discardTop budget).Executes x r s 1 := by
        simpa [s, h, List.replicate_succ] using discardTop_executes x r budget
      obtain ⟨t, ht, hc⟩ := ih s available (by simp [s])
      have hout :
          putStack (putStack s budget (List.replicate (available - cost) true))
            flag (decide (cost ≤ available) :: s.stack flag) =
          putStack (putStack r budget (List.replicate (available + 1 - (cost + 1)) true))
            flag (decide (cost + 1 ≤ available + 1) :: r.stack flag) := by
        simp [s, putStack_twice, putStack_other _ _ _ _ hne.symm]
      rw [hout] at hc
      exact ⟨1 + (1 + t), by omega, Program.Executes.yes he (Program.Executes.seq hp hc)⟩

/-- Charge a binary exponent to the remaining unary degree budget. If the
exponent is larger than the fixed cap the program rejects immediately. -/
def chargeExponent {k : ℕ} (src budget flag : Fin k) (cap : ℕ) : Program k :=
  dispatchExponent src cap (spendBudget budget flag) (pushBit flag false)

theorem chargeExponent_executes {k : ℕ} (src budget flag : Fin k)
    (hsb : src ≠ budget) (hsf : src ≠ flag) (hbf : budget ≠ flag)
    (x : Bits) (r : Registers k) (cap available n : ℕ) (hcap : available ≤ cap)
    (he : r.stack src = n.bits) (hb : r.stack budget = List.replicate available true) :
    ∃ z t, (chargeExponent src budget flag cap).Executes x r z t ∧
      t ≤ 3 * cap.size + 2 * cap + 3 ∧
      topBit z flag = decide (n ≤ available) ∧
      (n ≤ available → z.stack budget = List.replicate (available - n) true ∧ z.stack src = []) ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧
      ∀ i, i ≠ src → i ≠ budget → i ≠ flag → z.stack i = r.stack i := by
  let u := putStack r src (n.bits.drop cap.size)
  have hu : u.stack budget = List.replicate available true :=
    (putStack_other _ _ _ _ hsb.symm).trans hb
  have hm : min cap.size n.bits.length ≤ cap.size := min_le_left _ _
  by_cases hc : n ≤ cap
  · obtain ⟨t, ht, hs⟩ := spendBudget_executes budget flag hbf x u available n hu
    let z := putStack (putStack u budget (List.replicate (available - n) true))
      flag (decide (n ≤ available) :: u.stack flag)
    have he' : (if n ≤ cap then spendBudget budget flag n else pushBit flag false).Executes
        x u z t := by simpa [hc, z] using hs
    refine ⟨z, _, dispatchExponent_executes src cap n _ _ x r z t he he', by omega,
      by simp [z, topBit], ?_, rfl, rfl, ?_⟩
    · intro _
      have hl : n.bits.length ≤ cap.size := by
        rw [Nat.size_eq_bits_len]
        exact Nat.size_le_size hc
      simp [z, u, putStack_other _ _ _ _ hbf, putStack_other _ _ _ _ hsf,
        putStack_other _ _ _ _ hsb, List.drop_of_length_le hl]
    · intro i hi hj hk
      simp [z, u, putStack_other _ _ _ _ hi, putStack_other _ _ _ _ hj, putStack_other _ _ _ _ hk]
  · let z := putStack u flag (false :: u.stack flag)
    have he' : (if n ≤ cap then spendBudget budget flag n else pushBit flag false).Executes
        x u z 1 := by simpa [hc, z] using pushBit_executes x u flag false
    have hno : ¬ n ≤ available := fun hh => hc (hh.trans hcap)
    refine ⟨z, _, dispatchExponent_executes src cap n _ _ x r z 1 he he', by omega,
      by simp [z, topBit, hno], fun h => (hno h).elim, rfl, rfl, ?_⟩
    intro i hi _ hk
    simp [z, u, putStack_other _ _ _ _ hi, putStack_other _ _ _ _ hk]

end DegreeBudget


section BoundedExponents

open Specs.JointGeometry.Transducers

private def readExponent (available : ℕ) : Parser ℕ := fun input => do
  let (n, rest) ← readNat input
  if n ≤ available then some (n, rest) else none

/-- Read a canonical exponent and subtract it from the remaining degree budget.
An unsuccessful parse or an insufficient budget clears the validity flag. -/
def scanExponent {k : ℕ} (slots : Fin 4 → Fin k) (cap : ℕ) : Program k :=
  .seq (scanNatBits (slots 0) (slots 1) (slots 2))
    (.branch (validFlag (slots 2)) (chargeExponent (slots 1) (slots 3) (slots 2) cap) idle)

theorem scanExponent_executes {k : ℕ} (slots : Fin 4 → Fin k) (hinj : Function.Injective slots)
    (cap available : ℕ) (hcap : available ≤ cap) (suffix pre : Bits) (r : Registers k)
    (hh : r.head = pre.length) (he : r.stack (slots 0) = []) (hp : r.stack (slots 1) = [])
    (hb : r.stack (slots 3) = List.replicate available true) :
    ∃ z t, (scanExponent slots cap).Executes (pre ++ suffix) r z t ∧
      t ≤ 4 * suffix.length + 3 * cap.size + 2 * cap + 13 ∧
      topBit z (slots 2) = (readExponent available suffix).isSome ∧
      z.stack (slots 0) = [] ∧ z.reversed = r.reversed ∧
      (∀ i, i ≠ slots 0 → i ≠ slots 1 → i ≠ slots 2 → i ≠ slots 3 → z.stack i = r.stack i) ∧
      ∀ n tail, readExponent available suffix = some (n, tail) →
        z.stack (slots 1) = [] ∧ z.stack (slots 3) = List.replicate (available - n) true ∧
        z.head = r.head + (encodeNat n).length := by
  let x := pre ++ suffix
  have hn {a b : Fin 4} (h : a ≠ b) : slots a ≠ slots b := distinctSlots hinj h
  obtain ⟨s, t, hs, ht, hse, hflag, _, ho, hk, hsvalue⟩ :=
    scanNatBits_executes (slots 0) (slots 1) (slots 2)
      (hn (by decide)) (hn (by decide)) (hn (by decide)) suffix pre r hh he hp
  have hsb : s.stack (slots 3) = List.replicate available true :=
    (hk _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hb
  cases hread : readNat suffix with
  | none =>
    have hvalid : validFlag (slots 2) (s.view x) = false := by
      simp [validFlag, Registers.view, hflag, hread]
    refine ⟨s, t + (1 + 1), Program.Executes.seq hs (Program.Executes.no hvalid (idle_executes x s)),
      by omega, ?_, hse, ho, ?_, by simp [readExponent, hread]⟩
    · simp [topBit, hflag, readExponent, hread]
    · intro i h0 h1 h2 _
      exact hk i h0 h1 h2
  | some nr =>
    obtain ⟨n, rest⟩ := nr
    obtain ⟨hsp, hsh⟩ := hsvalue _ _ hread
    have hvalid : validFlag (slots 2) (s.view x) = true := by
      simp [validFlag, Registers.view, hflag, hread]
    obtain ⟨z, u, hu, hut, hzflag, hbudget, hhead, hout, hkeep⟩ :=
      chargeExponent_executes (slots 1) (slots 3) (slots 2)
        (hn (by decide)) (hn (by decide)) (hn (by decide)) x s cap available n hcap hsp hsb
    refine ⟨z, t + (1 + u), Program.Executes.seq hs (Program.Executes.yes hvalid hu),
      by omega, ?_, ?_, hout.trans ho, ?_, ?_⟩
    · rw [hzflag]
      by_cases hh : n ≤ available <;> simp [readExponent, hread, hh]
    · exact (hkeep _ (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hse
    · intro i h0 h1 h2 h3
      exact (hkeep i h1 h3 h2).trans (hk i h0 h1 h2)
    · intro m tail h
      by_cases hbound : n ≤ available
      · have h' : n = m ∧ rest = tail := by simpa [readExponent, hread, hbound] using h
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨(hbudget hbound).2, (hbudget hbound).1, hhead.trans hsh⟩
      · simp [readExponent, hread, hbound] at h

end BoundedExponents


section WordParsing

private def readWeightedRecord (n available : ℕ) : Parser (Fin n × ℕ) :=
  readPair (readSymbol n) (readExponent available)

private theorem readWeightedRecord_eq (n available : ℕ) (input : Bits) :
    readWeightedRecord n available input = (do
      let (record, rest) ← readPair (readSymbol n) readNat input
      if record.2 ≤ available then some (record, rest) else none) := by
  cases hi : readSymbol n input with
  | none => simp [readWeightedRecord, readPair, hi]
  | some si =>
    obtain ⟨i, rest⟩ := si
    cases hn : readNat rest with
    | none => simp [readWeightedRecord, readPair, hi, readExponent, hn]
    | some nr =>
      obtain ⟨e, tail⟩ := nr
      by_cases he : e ≤ available <;> simp [readWeightedRecord, readPair, hi, readExponent, hn, he]

private theorem readWeightedItems_eq (n count available : ℕ) (input : Bits) :
    readStateItems (readWeightedRecord n) (fun a p => a - p.2) count available input = (do
      let (word, rest) ← readItems (readPair (readSymbol n) readNat) count input
      if weight word ≤ available then some (word, rest) else none) := by
  induction count generalizing available input with
  | zero => simp [readStateItems, readItems, weight]
  | succ count ih =>
    cases hp : readPair (readSymbol n) readNat input with
    | none => simp [readStateItems, readItems, readWeightedRecord_eq, hp]
    | some data =>
      obtain ⟨record, rest⟩ := data
      by_cases he : record.2 ≤ available
      · cases hw : readItems (readPair (readSymbol n) readNat) count rest with
        | none => simp [readStateItems, readItems, readWeightedRecord_eq, hp, he, ih, hw]
        | some data =>
          obtain ⟨word, tail⟩ := data
          have hbound : weight word ≤ available - record.2 ↔ weight (record :: word) ≤ available := by
            change (weight word ≤ available - record.2) ↔ record.2 + weight word ≤ available
            omega
          by_cases hh : weight word ≤ available - record.2
          · simp [readStateItems, readItems, readWeightedRecord_eq, hp, he, ih, hw, hh, hbound.mp hh]
          · simp [readStateItems, readItems, readWeightedRecord_eq, hp, he, ih, hw, hh, mt hbound.mpr hh]
      · cases hw : readItems (readPair (readSymbol n) readNat) count rest with
        | none => simp [readStateItems, readItems, readWeightedRecord_eq, hp, he, hw]
        | some data =>
          obtain ⟨word, tail⟩ := data
          have hno : ¬ weight (record :: word) ≤ available := by
            change ¬ record.2 + weight word ≤ available
            omega
          simp [readStateItems, readItems, readWeightedRecord_eq, hp, he, hw, hno]

/-- Decode sparse word records while decrementing the available total degree
after each exponent. The test includes repeated indices and zero exponents. -/
def readBoundedWord (n cap : ℕ) : Parser (WordData n) := fun input => do
  let (count, rest) ← readNat input
  readStateItems (readWeightedRecord n) (fun a p => a - p.2) count cap rest

theorem readBoundedWord_eq (n cap : ℕ) (input : Bits) :
    readBoundedWord n cap input = (do
      let (word, rest) ← readWord n input
      if weight word ≤ cap then some (word, rest) else none) := by
  cases h : readNat input with
  | none => simp [readBoundedWord, readWord, readList, h]
  | some data =>
    obtain ⟨count, rest⟩ := data
    simp [readBoundedWord, readWord, readList, h, readWeightedItems_eq]

end WordParsing


section WeightedRecords

open Specs.JointGeometry.Transducers

private def indexSlots {k : ℕ} (slots : Fin 7 → Fin k) (i : Fin 6) : Fin k :=
  slots ⟨i.val, by omega⟩

private def exponentRegister (i : Fin 4) : Fin 7 :=
  ![5, 0, 2, 6] i

private def exponentSlots {k : ℕ} (slots : Fin 7 → Fin k) : Fin 4 → Fin k :=
  slots ∘ exponentRegister

private theorem exponentRegister_injective : Function.Injective exponentRegister := by
  decide

/-- Validate an index and an exponent, recycling the temporary index stack.
Slot 1 holds the binary arity and slot 6 holds the remaining degree budget. -/
def validateWeightedRecord {k : ℕ} (slots : Fin 7 → Fin k) (cap : ℕ) : Program k :=
  .seq (scanSymbolBits (indexSlots slots))
    (.branch (validFlag (slots 2))
      (.seq (clearStack (slots 0)) (scanExponent (exponentSlots slots) cap)) idle)

theorem validateWeightedRecord_executes {k : ℕ}
    (slots : Fin 7 → Fin k) (hi : Function.Injective slots)
    (n cap available : ℕ) (hcap : available ≤ cap) (suffix pre : Bits) (r : Registers k)
    (hh : r.head = pre.length) (h0 : r.stack (slots 0) = []) (h1 : r.stack (slots 1) = n.bits)
    (h3 : r.stack (slots 3) = []) (h4 : r.stack (slots 4) = []) (h5 : r.stack (slots 5) = [])
    (h6 : r.stack (slots 6) = List.replicate available true) :
    ∃ z t, (validateWeightedRecord slots cap).Executes (pre ++ suffix) r z t ∧
      t ≤ 16 * suffix.length + 6 * n.bits.length + 3 * cap.size + 2 * cap + 31 ∧
      topBit z (slots 2) = (readWeightedRecord n available suffix).isSome ∧
      z.stack (slots 1) = n.bits ∧ z.stack (slots 3) = [] ∧ z.stack (slots 4) = [] ∧
      z.stack (slots 5) = [] ∧ z.reversed = r.reversed ∧
      (∀ i, (∀ j, i ≠ slots j) → z.stack i = r.stack i) ∧
      ∀ p tail, readWeightedRecord n available suffix = some (p, tail) →
        z.stack (slots 0) = [] ∧ z.stack (slots 6) = List.replicate (available - p.2) true ∧
        z.head = r.head + (encodePair encodeSymbol encodeNat p).length := by
  let x := pre ++ suffix
  have hn {a b : Fin 7} (h : a ≠ b) : slots a ≠ slots b := distinctSlots hi h
  have hsi : Function.Injective (indexSlots slots) :=
    fun a b h => Fin.ext (congrArg (fun i : Fin 7 => i.val) (hi h))
  have hei : Function.Injective (exponentSlots slots) := hi.comp exponentRegister_injective
  obtain ⟨s, t, hs, ht, hflag, hs1, hs3, hs4, hs5, hsout, hkeep, hsval⟩ :=
    scanSymbolBits_executes (indexSlots slots) hsi n suffix pre r hh h0 h1 h3 h4 h5
  cases hp : readSymbol n suffix with
  | none =>
    have hf : topBit s (slots 2) = false := by simpa [indexSlots, hp] using hflag
    have hb : validFlag (slots 2) (s.view x) = false := by
      have hne : (s.stack (slots 2)).head? ≠ some true := by
        intro he
        have he' := (topBit_true_iff _ _).mpr he
        simp [hf] at he'
      simp [validFlag, Registers.view, hne]
    have hread : readWeightedRecord n available suffix = none := by simp [readWeightedRecord, readPair, hp]
    refine ⟨s, t + (1 + 1), Program.Executes.seq hs (Program.Executes.no hb (idle_executes x s)),
      by omega, ?_, hs1, hs3, hs4, hs5, hsout, ?_, by simp [hread]⟩
    · simpa [hread] using hf
    · intro i hne
      exact hkeep i (hne 0) (hne 2) (hne 3) (hne 4) (hne 5)
  | some pr =>
    obtain ⟨i, rest⟩ := pr
    obtain ⟨hsi0, hshead⟩ := hsval i rest hp
    have hprefix := symbol_read_inverse n suffix i rest hp
    have hb : validFlag (slots 2) (s.view x) = true := by
      have hf : topBit s (slots 2) = true := by simpa [indexSlots, hp] using hflag
      simp [validFlag, Registers.view, (topBit_true_iff _ _).mp hf]
    let u := putStack s (slots 0) []
    have huc := clearStack_executes x s (slots 0)
    have hhead : u.head = (pre ++ encodeSymbol i).length := by
      change s.head = _
      rw [hshead, hh, List.length_append, Nat.cast_add]
    have hx : x = (pre ++ encodeSymbol i) ++ rest := by simp [x, hprefix, List.append_assoc]
    have hu5 : u.stack (slots 5) = [] := (putStack_other _ _ _ _ (hn (by decide))).trans hs5
    have hu6 : u.stack (slots 6) = List.replicate available true :=
      (putStack_other _ _ _ _ (hn (by decide))).trans
        ((hkeep _ (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))).trans h6)
    obtain ⟨z, j, hj, hjt, hzflag, hz5, hzout, huz, hzval⟩ :=
      scanExponent_executes (exponentSlots slots) hei cap available hcap rest (pre ++ encodeSymbol i) u
        hhead hu5 (by change u.stack (slots 0) = []; simp [u]) hu6
    rw [← hx] at hj
    have hread : readWeightedRecord n available suffix = (readExponent available rest).map
        (fun a => ((i, a.1), a.2)) := by simp [readWeightedRecord, readPair, hp, Option.map_eq_bind]
    have hlen : (s.stack (slots 0)).length ≤ suffix.length := by
      have hlen' : i.val.bits.length ≤ (encodeSymbol i).length := by
        change i.val.bits.length ≤ (encodeNat i.val).length
        rw [BinaryModel.encodeNat_length, Nat.size_eq_bits_len]
        omega
      change s.stack (slots 0) = i.val.bits at hsi0
      rw [hprefix, List.length_append, hsi0]
      exact hlen'.trans (Nat.le_add_right _ _)
    have hrest : rest.length ≤ suffix.length := by rw [hprefix, List.length_append]; omega
    have hpres (j : Fin k) (h0 : j ≠ slots 0) (h2 : j ≠ slots 2) (h5 : j ≠ slots 5) (h6 : j ≠ slots 6) :
        z.stack j = s.stack j :=
      (huz j h5 h0 h2 h6).trans (putStack_other _ _ _ _ h0)
    refine ⟨z, t + (1 + ((2 * (s.stack (slots 0)).length + 1) + j)),
      Program.Executes.seq hs (Program.Executes.yes hb (Program.Executes.seq huc hj)),
      by omega, ?_, ?_, ?_, ?_, hz5, hzout.trans hsout, ?_, ?_⟩
    · simpa [hread, exponentSlots, exponentRegister] using hzflag
    · exact (hpres _ (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hs1
    · exact (hpres _ (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hs3
    · exact (hpres _ (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))).trans hs4
    · intro j hne
      exact (hpres _ (hne 0) (hne 2) (hne 5) (hne 6)).trans
        (hkeep _ (hne 0) (hne 2) (hne 3) (hne 4) (hne 5))
    · intro p tail h
      rw [hread] at h
      cases he : readExponent available rest with
      | none => simp [he] at h
      | some pr =>
        obtain ⟨a, remaining⟩ := pr
        simp [he] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        obtain ⟨hz0, hz6, hout⟩ := hzval a remaining he
        refine ⟨hz0, hz6, ?_⟩
        change z.head = r.head + ((encodeSymbol i ++ encodeNat a).length : ℤ)
        change z.head = s.head + (encodeNat a).length at hout
        rw [hout, hshead, List.length_append, Nat.cast_add, Int.add_assoc]

end WeightedRecords


section WordBody

open Specs.JointGeometry.Transducers

private def recordSlots {k : ℕ} (slots : Fin 8 → Fin k) (i : Fin 7) : Fin k :=
  slots ⟨i.val, by omega⟩

/-- Validate the body of a word, starting after its binary record count.
Slot 7 holds that count, slot 1 holds the arity, and slot 6 holds the budget. -/
def validateWordBody {k : ℕ} (slots : Fin 8 → Fin k) (cap : ℕ) : Program k :=
  readCounted (slots 7) (slots 5) (slots 2) (validateWeightedRecord (recordSlots slots) cap)

theorem validateWordBody_executes {k : ℕ} (slots : Fin 8 → Fin k) (hinj : Function.Injective slots)
    (n cap count width : ℕ) (suffix pre : Bits) (r : Registers k)
    (hh : r.head = pre.length) (hc : r.stack (slots 7) = count.bits) (hw : count.bits.length ≤ width)
    (h0 : r.stack (slots 0) = []) (h1 : r.stack (slots 1) = n.bits)
    (h2 : topBit r (slots 2) = true) (h3 : r.stack (slots 3) = [])
    (h4 : r.stack (slots 4) = []) (h5 : r.stack (slots 5) = [])
    (h6 : r.stack (slots 6) = List.replicate cap true) :
    ∃ z t, (validateWordBody slots cap).Executes (pre ++ suffix) r z t ∧
      t ≤ (suffix.length + 1) *
        (4 * width + 16 * (pre ++ suffix).length + 6 * n.bits.length + 3 * cap.size + 2 * cap + 37) + 1 ∧
      match readStateItems (readWeightedRecord n) (fun a p => a - p.2) count cap suffix with
      | none => topBit z (slots 2) = false
      | some (word, tail) =>
        ∃ part : Bits, suffix = part ++ tail ∧ z.head = (pre ++ part).length ∧
          topBit z (slots 2) = true ∧ z.stack (slots 7) = [] ∧ z.stack (slots 5) = [] ∧
          z.stack (slots 0) = [] ∧ z.stack (slots 1) = n.bits ∧
          z.stack (slots 3) = [] ∧ z.stack (slots 4) = [] ∧
          z.stack (slots 6) = List.replicate (cap - weight word) true := by
  let x := pre ++ suffix
  let bound := 16 * x.length + 6 * n.bits.length + 3 * cap.size + 2 * cap + 31
  have hn {a b : Fin 8} (h : a ≠ b) : slots a ≠ slots b := distinctSlots hinj h
  have hi : Function.Injective (recordSlots slots) :=
    fun a b h => Fin.ext (congrArg (fun i : Fin 8 => i.val) (hinj h))
  let repr (available : ℕ) (s : Registers k) : Prop :=
    available ≤ cap ∧ s.stack (slots 0) = [] ∧ s.stack (slots 1) = n.bits ∧
      s.stack (slots 3) = [] ∧ s.stack (slots 4) = [] ∧
      s.stack (slots 6) = List.replicate available true
  let item := validateWeightedRecord (recordSlots slots) cap
  have hrepr : ∀ available s bs, repr available s → repr available (putStack s (slots 7) bs) := by
    intro available s bs h
    obtain ⟨ha, hs0, hs1, hs3, hs4, hs6⟩ := h
    refine ⟨ha, ?_, ?_, ?_, ?_, ?_⟩
    · exact (putStack_other _ _ _ _ (hn (by decide))).trans hs0
    · exact (putStack_other _ _ _ _ (hn (by decide))).trans hs1
    · exact (putStack_other _ _ _ _ (hn (by decide))).trans hs3
    · exact (putStack_other _ _ _ _ (hn (by decide))).trans hs4
    · exact (putStack_other _ _ _ _ (hn (by decide))).trans hs6
  have hitem : ItemExecution x (slots 7) (slots 5) (slots 2) item bound
      (readWeightedRecord n) (fun a p => a - p.2) repr := by
    intro pfx rest s available hx hhead hstate hs5 _
    obtain ⟨ha, hs0, hs1, hs3, hs4, hs6⟩ := hstate
    obtain ⟨z, t, hz, ht, hzf, hz1, hz3, hz4, hz5, _, hkeep, hres⟩ :=
      validateWeightedRecord_executes (recordSlots slots) hi n cap available ha
        rest pfx s hhead hs0 hs1 hs3 hs4 hs5 hs6
    have hlen : rest.length ≤ x.length := by rw [hx, List.length_append]; omega
    have hneq (j : Fin 7) : slots 7 ≠ recordSlots slots j :=
      hn (by intro h; have e := congrArg (fun i : Fin 8 => i.val) h; simp only at e; omega)
    refine ⟨z, t, hx ▸ hz, by dsimp [bound]; omega, hkeep _ hneq, hz5, ?_⟩
    cases he : readWeightedRecord n available rest with
    | none => simpa [he, recordSlots] using hzf
    | some data =>
      obtain ⟨p, tail⟩ := data
      have hraw : readPair (readSymbol n) readNat rest = some (p, tail) := by
        rw [readWeightedRecord_eq] at he
        cases har : readPair (readSymbol n) readNat rest with
        | none => simp [har] at he
        | some data =>
          obtain ⟨a, ar⟩ := data
          by_cases hab : a.2 ≤ available
          · simpa [har, hab] using congrArg id he
          · simp [har, hab] at he
      have hinv := pair_read_inverse (symbol_read_inverse n) nat_read_inverse _ _ _ hraw
      have hpos : 0 < (encodePair encodeSymbol encodeNat p).length := by
        simp only [encodePair, List.length_append, BinaryModel.encodeNat_length]
        omega
      obtain ⟨hz0, hz6, hzhead⟩ := hres p tail he
      refine ⟨encodePair encodeSymbol encodeNat p, List.ne_nil_of_length_pos hpos, hinv,
        ?_, ?_, (Nat.sub_le ..).trans ha, hz0, hz1, hz3, hz4, hz6⟩
      · rw [hzhead, hhead, List.length_append, Nat.cast_add]
      · simpa [he, recordSlots] using hzf
  obtain ⟨z, t, hz, ht, hout⟩ :=
    readCounted_executes x (slots 7) (slots 5) (slots 2) (hn (by decide)) (hn (by decide))
      item bound width (readWeightedRecord n) (fun a p => a - p.2) repr hrepr hitem
      suffix pre r cap count rfl hh ⟨Nat.le_refl _, h0, h1, h3, h4, h6⟩ h5 h2 hc hw
  have hbound : 4 * width + 6 + bound =
      4 * width + 16 * x.length + 6 * n.bits.length + 3 * cap.size + 2 * cap + 37 := by
    dsimp [bound]
    omega
  rw [hbound] at ht
  refine ⟨z, t, hz, ht, ?_⟩
  cases hread : readStateItems (readWeightedRecord n) (fun a p => a - p.2) count cap suffix with
  | none => simpa [hread] using hout
  | some data =>
    obtain ⟨word, tail⟩ := data
    rw [hread] at hout
    obtain ⟨part, he, hhead, hf, h7, hs5, _, hs0, hs1, hs3, hs4, hs6⟩ := hout
    have hweight (w : WordData n) (a : ℕ) :
        w.foldl (fun b p => b - p.2) a = a - weight w := by
      induction w generalizing a with
      | nil => simp [weight]
      | cons p ps ih => simp [List.foldl_cons, ih, weight, Nat.sub_sub]
    rw [hweight] at hs6
    exact ⟨part, he, hhead, hf, h7, hs5, hs0, hs1, hs3, hs4, hs6⟩

end WordBody


section Validation

open Specs.JointGeometry.Transducers

/-- No output is emitted and the designated stack is untouched. -/
private def preserves {k : ℕ} (i : Fin k) : Program k → Prop
  | .edit op => ∀ v, (op v).emit = none ∧ (op v).stack i = .keep
  | .seq p q | .branch _ p q => preserves i p ∧ preserves i q
  | .loop _ p => preserves i p

private theorem preserves_executes {k : ℕ} {i : Fin k} {x : Bits} {p : Program k}
    {r z : Registers k} {t : ℕ} (h : p.Executes x r z t) (hp : preserves i p) :
    z.reversed = r.reversed ∧ z.stack i = r.stack i := by
  induction h with
  | edit op r =>
    obtain ⟨he, hs⟩ := hp (r.view x)
    simp [Edit.apply, he, hs, StackChange.apply]
  | seq _ _ ih ih' =>
    exact ⟨(ih' hp.2).1.trans (ih hp.1).1, (ih' hp.2).2.trans (ih hp.1).2⟩
  | yes _ _ ih => exact ih hp.1
  | no _ _ ih => exact ih hp.2
  | done _ => exact ⟨rfl, rfl⟩
  | next _ _ _ ih ih' =>
    exact ⟨(ih' hp).1.trans (ih hp).1, (ih' hp).2.trans (ih hp).2⟩

private theorem preserves_dispatch {k : ℕ} (i src : Fin k) (h : i ≠ src)
    (depth base place : ℕ) (accept : ℕ → Program k) (reject : Program k)
    (ha : ∀ n, preserves i (accept n)) (hr : preserves i reject) :
    preserves i (dispatchProgram src depth base place accept reject) := by
  induction depth generalizing base place with
  | zero => exact ⟨hr, ha _⟩
  | succ n ih =>
    simp only [dispatchProgram, preserves]
    have hd : preserves i (discardTop src) := by simp [preserves, discardTop, scanEdit, h]
    exact ⟨⟨⟨hd, ih _ _⟩, ⟨hd, ih _ _⟩⟩, ha _⟩

private theorem preserves_spend {k : ℕ} (i budget flag : Fin k)
    (hb : i ≠ budget) (hf : i ≠ flag) (n : ℕ) :
    preserves i (spendBudget budget flag n) := by
  induction n with
  | zero => simp [spendBudget, pushBit, scanEdit, preserves, hf]
  | succ n ih => simp [spendBudget, pushBit, discardTop, scanEdit, preserves, hf, hb, ih]

private theorem preserves_charge {k : ℕ} {i src budget flag : Fin k}
    (hs : i ≠ src) (hb : i ≠ budget) (hf : i ≠ flag) (cap : ℕ) :
    preserves i (chargeExponent src budget flag cap) := by
  have hr : preserves i (pushBit flag false) := by simp [pushBit, scanEdit, preserves, hf]
  apply preserves_dispatch _ _ hs _ _ _ _ _ _ hr
  intro n
  split
  · exact preserves_spend _ _ _ hb hf _
  · exact hr

private theorem preserves_wordBody {k : ℕ} (slots : Fin 8 → Fin k) (i : Fin k)
    (h : ∀ j, i ≠ slots j) (cap : ℕ) :
    preserves i (validateWordBody slots cap) := by
  simp [validateWordBody, recordSlots, validateWeightedRecord, indexSlots, scanSymbolBits,
    checkBelow, compareBinary, compareBinaryLoop, compareBinaryStep, copyStack, scanExponent,
    exponentSlots, exponentRegister, scanNatBits, scanFramedBitsChecked, frameLoop, advance,
    takeBit, finishFrame, recordFlag, clearStack, spread, transferStack, scanTransfer, popPush,
    readCounted, decrementBits, seekOne, zeroUnlessEmpty, discardTop, idle, scanEdit, preserves,
    h, preserves_charge (h _) (h _) (h _)]

/-- Slots 0–7 are the existing word scanner's registers. Slots 8 and 9
hold the enclosing rule count and its scratch space. Slot 10 retains
the input length for the final rewind. -/
private abbrev validationSlots (i : Fin 8) : Fin 11 := ⟨i.val, by omega⟩

private theorem validationSlots_injective : Function.Injective validationSlots :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin 11 => j.val) h)

private theorem validationSlots_lt (i : Fin 8) : (validationSlots i).val < 8 := i.isLt

private def fillStack {k : ℕ} (i : Fin k) : ℕ → Program k
  | 0 => idle
  | n + 1 => .seq (pushBit i true) (fillStack i n)

private theorem fillStack_executes {k : ℕ} (x : Bits) (i : Fin k) (r : Registers k) (n : ℕ) :
    (fillStack i n).Executes x r (putStack r i (List.replicate n true ++ r.stack i)) (n + 1) := by
  induction n generalizing r with
  | zero => simpa [fillStack, putStack_restore] using idle_executes x r
  | succ n ih =>
    have h := Program.Executes.seq (pushBit_executes x r i true)
      (ih (putStack r i (true :: r.stack i)))
    simpa [fillStack, putStack_twice, List.replicate_succ', List.append_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using h

private theorem preserves_fill {k : ℕ} {i j : Fin k} (h : i ≠ j) (n : ℕ) :
    preserves i (fillStack j n) := by
  induction n with
  | zero => simp [fillStack, idle, scanEdit, preserves]
  | succ n ih => simp [fillStack, pushBit, scanEdit, preserves, h, ih]


private def wordReady (n : ℕ) (r : Registers 11) : Prop :=
  r.stack 0 = [] ∧ r.stack 1 = n.bits ∧ r.stack 3 = [] ∧ r.stack 4 = [] ∧
    r.stack 5 = [] ∧ r.stack 6 = [] ∧ r.stack 7 = []

private abbrev guard (p : Program 11) : Program 11 := .branch (validFlag 2) p idle

private theorem guard_executes {p : Program 11} {x : Bits} {r z : Registers 11} {t : ℕ}
    (h : topBit r 2 = true) (hr : p.Executes x r z t) :
    (guard p).Executes x r z (1 + t) := by
  apply Program.Executes.yes _ hr
  simp [validFlag, Registers.view, (topBit_true_iff _ _).mp h]

private theorem guard_stops (p : Program 11) (x : Bits) (r : Registers 11)
    (h : topBit r 2 = false) : (guard p).Executes x r r 2 := by
  apply Program.Executes.no _ (idle_executes x r)
  change ((r.stack 2).head? == some true) = false
  cases he : (r.stack 2).head? with
  | none => rfl
  | some b => simpa [topBit, he] using h

private def checkedWord (n cap : ℕ) (unit : Bool) : Parser (WordData n) := fun input => do
  let (w, tail) ← readBoundedWord n cap input
  if unit && decide (weight w ≠ cap) then none else some (w, tail)

private def closeWord (unit : Bool) : Program 11 :=
  .seq (if unit then recordFlag 2 (fun v => !(nonemptyStack 6 v)) else idle) (clearStack 6)

private def checkWord (cap : ℕ) (unit : Bool) : Program 11 :=
  .seq (fillStack 6 cap)
    (.seq (scanNatBits 5 7 2) (guard (.seq (validateWordBody validationSlots cap)
      (guard (closeWord unit)))))

private theorem preserves_scanNat {k : ℕ} {i a b c : Fin k}
    (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) : preserves i (scanNatBits a b c) := by
  simp [scanNatBits, scanFramedBitsChecked, frameLoop, advance, takeBit, finishFrame, recordFlag,
    transferStack, scanTransfer, popPush, scanEdit, preserves, ha, hb, hc]

private theorem preserves_counted {k : ℕ} {i a b c : Fin k} {p : Program k}
    (ha : i ≠ a) (hb : i ≠ b) (hp : preserves i p) : preserves i (readCounted a b c p) := by
  simp [readCounted, decrementBits, seekOne, zeroUnlessEmpty, discardTop,
    transferStack, scanTransfer, popPush, scanEdit, preserves, ha, hb, hp]

private theorem preserves_checkWord (i : Fin 11) (hi : 8 ≤ i.val) (cap : ℕ) (unit : Bool) :
    preserves i (checkWord cap unit) := by
  have hn (j : Fin 8) : i ≠ validationSlots j := by
    intro he
    have := validationSlots_lt j
    rw [← he] at this
    omega
  have hclose : preserves i (closeWord unit) := by
    cases unit <;> simp [closeWord, recordFlag, clearStack, spread, idle, scanEdit, preserves,
      show i ≠ 2 from hn 2, show i ≠ 6 from hn 6]
  simp [checkWord, preserves, idle, scanEdit, preserves_fill (show i ≠ 6 from hn 6),
    preserves_scanNat (show i ≠ 5 from hn 5) (show i ≠ 7 from hn 7) (show i ≠ 2 from hn 2),
    preserves_wordBody validationSlots i hn, hclose]

/-- Successful parser runs consume a nonempty prefix and reestablish the invariant. -/
private def RunsParser {α : Type} (x : Bits) (ready : Registers 11 → Prop)
    (p : Program 11) (read : Parser α) (bound : ℕ) : Prop :=
  ∀ (pre suffix : Bits) (r : Registers 11), x = pre ++ suffix → r.head = (pre.length : ℤ) → ready r →
    ∃ z t, p.Executes x r z t ∧ t ≤ bound ∧
      match read suffix with
      | none => topBit z 2 = false
      | some (_, tail) =>
        ∃ part : Bits, part ≠ [] ∧ suffix = part ++ tail ∧ z.head = ((pre ++ part).length : ℤ) ∧
          topBit z 2 = true ∧ ready z

private def bodyCost (cap L : ℕ) : ℕ :=
  (L + 1) * (26 * L + 3 * cap.size + 2 * cap + 37) + 1

private def wordCost (cap L : ℕ) : ℕ :=
  cap + 1 + (4 * L + 9) + 1 + bodyCost cap L + 1 + (2 * cap + 2)

private theorem closeWord_executes (x : Bits) (r : Registers 11) (cap weight' : ℕ)
    (unit : Bool) (hb : r.stack 6 = List.replicate (cap - weight') true)
    (hw : weight' ≤ cap) (hf : topBit r 2 = true) :
    ∃ z t, (closeWord unit).Executes x r z t ∧ t ≤ 2 * cap + 2 ∧
      z.head = r.head ∧ z.stack 6 = [] ∧
      topBit z 2 = !(unit && decide (weight' ≠ cap)) ∧
      (∀ i, i ≠ 2 → i ≠ 6 → z.stack i = r.stack i) := by
  have htest : (!(nonemptyStack 6 (r.view x))) = decide (weight' = cap) := by
    cases he : cap - weight' with
    | zero =>
      have h : weight' = cap := by omega
      simp [nonemptyStack, Registers.view, hb, h]
    | succ m =>
      have h : weight' ≠ cap := by omega
      simp [nonemptyStack, Registers.view, hb, he, h, List.replicate_succ]
  let s := if unit then putStack r 2 (decide (weight' = cap) :: r.stack 2) else r
  have hs : (if unit then recordFlag 2 (fun v => !(nonemptyStack 6 v)) else idle).Executes
      x r s 1 := by
    cases unit
    · exact idle_executes x r
    · simpa [s, htest] using recordFlag_executes x 2 (fun v => !(nonemptyStack 6 v)) r
  have h6 : s.stack 6 = r.stack 6 := by cases unit <;> simp [s, putStack_other _ _ _ _ (by decide : (6 : Fin 11) ≠ 2)]
  have hc := clearStack_executes x s 6
  refine ⟨putStack s 6 [], _, Program.Executes.seq hs hc, ?_, ?_, by simp, ?_, ?_⟩
  · rw [h6, hb, List.length_replicate]
    omega
  · cases unit <;> rfl
  · cases unit
    · simpa [s, topBit, putStack_other _ _ _ _ (by decide : (2 : Fin 11) ≠ 6)] using hf
    · by_cases h : weight' = cap <;>
        simp [s, topBit, putStack_other _ _ _ _ (by decide : (2 : Fin 11) ≠ 6), h]
  · intro i hi hj
    cases unit <;> simp [s, putStack_other _ _ _ _ hi, putStack_other _ _ _ _ hj]

private theorem checkWord_executes (x : Bits) (n cap : ℕ) (unit : Bool)
    (hn : n.bits.length ≤ x.length) :
    RunsParser x (wordReady n) (checkWord cap unit) (checkedWord n cap unit)
      (wordCost cap x.length) := by
  intro pre suffix r hx hh hr
  obtain ⟨hr0, hr1, hr3, hr4, hr5, hr6, hr7⟩ := hr
  let s := putStack r 6 (List.replicate cap true)
  have hs : (fillStack 6 cap).Executes x r s (cap + 1) := by
    simpa [s, hr6] using fillStack_executes x 6 r cap
  have hs5 : s.stack 5 = [] := by simpa [s, putStack] using hr5
  have hs7 : s.stack 7 = [] := by simpa [s, putStack] using hr7
  obtain ⟨u, t, hu, ht, hu5, hflag, hwidth, _, hkeep, hvalue⟩ :=
    scanNatBits_executes (5 : Fin 11) 7 2 (by decide) (by decide) (by decide)
      suffix pre s hh hs5 hs7
  rw [← hx] at hu
  have hlen : suffix.length ≤ x.length := by rw [hx, List.length_append]; omega
  have hf : topBit u 2 = (readNat suffix).isSome := by simp [topBit, hflag]
  cases hread : readNat suffix with
  | none =>
    have hbad : topBit u 2 = false := by simp [hf, hread]
    have hrun := Program.Executes.seq hs (Program.Executes.seq hu (guard_stops (.seq (validateWordBody validationSlots cap) (guard (closeWord unit))) x u hbad))
    refine ⟨u, _, hrun, ?_, ?_⟩
    · have hp : 0 < bodyCost cap x.length := by simp [bodyCost]
      unfold wordCost
      omega
    · simpa [checkedWord, readBoundedWord, hread] using hbad
  | some data =>
    obtain ⟨count, tail⟩ := data
    obtain ⟨hu7, huhead⟩ := hvalue _ _ hread
    let pfx := pre ++ encodeNat count
    have hhead : u.head = (pfx.length : ℤ) := by
      rw [huhead, show s.head = r.head from rfl, hh, List.length_append, Nat.cast_add]
    have heq := nat_read_inverse _ _ _ hread
    have hxt : x = pfx ++ tail := by simp [pfx, hx, heq, List.append_assoc]
    have hwidth' : count.bits.length ≤ x.length := by rw [hu7] at hwidth; omega
    have hf' : topBit u 2 = true := by simp [hf, hread]
    have uk (i : Fin 11) (h5 : i ≠ 5) (h7 : i ≠ 7) (h2 : i ≠ 2) :
        u.stack i = s.stack i := hkeep i h5 h7 h2
    obtain ⟨z, b, hz, hb, hout⟩ := validateWordBody_executes validationSlots
      validationSlots_injective n cap count x.length tail pfx u hhead hu7 hwidth'
      (by change u.stack 0 = []; rw [uk 0 (by decide) (by decide) (by decide)]; simpa [s, putStack] using hr0)
      (by change u.stack 1 = n.bits; rw [uk 1 (by decide) (by decide) (by decide)]; simpa [s, putStack] using hr1)
      hf'
      (by change u.stack 3 = []; rw [uk 3 (by decide) (by decide) (by decide)]; simpa [s, putStack] using hr3)
      (by change u.stack 4 = []; rw [uk 4 (by decide) (by decide) (by decide)]; simpa [s, putStack] using hr4)
      hu5 (by change u.stack 6 = List.replicate cap true; rw [uk 6 (by decide) (by decide) (by decide)]; simp [s])
    rw [← hxt] at hz hb
    have htail : tail.length ≤ x.length := by rw [hxt, List.length_append]; omega
    have hb' : b ≤ bodyCost cap x.length := by
      unfold bodyCost
      refine hb.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) ?_) _)
      omega
    cases hbody : readStateItems (readWeightedRecord n) (fun a p => a - p.2) count cap tail with
    | none =>
      rw [hbody] at hout
      have hrun := Program.Executes.seq hs (Program.Executes.seq hu
        (guard_executes hf' (Program.Executes.seq hz (guard_stops (closeWord unit) x z hout))))
      refine ⟨z, _, hrun, ?_, ?_⟩
      · unfold wordCost; omega
      · simpa [checkedWord, readBoundedWord, hread, hbody] using (show topBit z 2 = false from hout)
    | some data =>
      obtain ⟨w, rest⟩ := data
      rw [hbody] at hout
      obtain ⟨part, hpart, hzhead, hzf, hz7, hz5, hz0, hz1, hz3, hz4, hz6⟩ := hout
      have hrbw : readBoundedWord n cap suffix = some (w, rest) := by
        simp [readBoundedWord, hread, hbody]
      have hw : weight w ≤ cap := by
        rw [readBoundedWord_eq] at hrbw
        cases hraw : readWord n suffix with
        | none => simp [hraw] at hrbw
        | some data =>
          obtain ⟨v, rem⟩ := data
          by_cases h : weight v ≤ cap
          · simp [hraw, h] at hrbw
            simpa [hrbw.1] using h
          · simp [hraw, h] at hrbw
      obtain ⟨q, c, hq, hc, hqh, hq6, hqf, hqkeep⟩ :=
        closeWord_executes x z cap (weight w) unit hz6 hw hzf
      have hrun := Program.Executes.seq hs (Program.Executes.seq hu
        (guard_executes hf' (Program.Executes.seq hz (guard_executes hzf hq))))
      refine ⟨q, _, hrun, ?_, ?_⟩
      · unfold wordCost; omega
      · have hcw : checkedWord n cap unit suffix =
            (if (unit && decide (weight w ≠ cap)) = true then none else some (w, rest)) := by
          simp [checkedWord, hrbw]
        rw [hcw]
        cases hreject : unit && decide (weight w ≠ cap) with
        | true => simpa only [hreject, Bool.not_true, ite_true] using hqf
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hp : encodeNat count ≠ [] := by
            apply List.ne_nil_of_length_pos
            rw [BinaryModel.encodeNat_length]
            omega
          refine ⟨encodeNat count ++ part, by simp [hp], ?_, ?_, by simpa only [hreject, Bool.not_false] using hqf,
            ?_⟩
          · rw [heq, hpart, List.append_assoc]
          · simpa [pfx, List.append_assoc] using hqh.trans hzhead
          · exact ⟨(hqkeep 0 (by decide) (by decide)).trans hz0,
              (hqkeep 1 (by decide) (by decide)).trans hz1,
              (hqkeep 3 (by decide) (by decide)).trans hz3,
              (hqkeep 4 (by decide) (by decide)).trans hz4,
              (hqkeep 5 (by decide) (by decide)).trans hz5, hq6,
              (hqkeep 7 (by decide) (by decide)).trans hz7⟩


private theorem runsPair {α β : Type} {x : Bits} {ready : Registers 11 → Prop}
    {p q : Program 11} {a : Parser α} {b : Parser β} {m n : ℕ}
    (hp : RunsParser x ready p a m) (hq : RunsParser x ready q b n) :
    RunsParser x ready (.seq p (guard q)) (readPair a b) (m + n + 2) := by
  intro pre suffix r hx hh hr
  obtain ⟨s, t, hs, ht, hread⟩ := hp pre suffix r hx hh hr
  cases ha : a suffix with
  | none =>
    rw [ha] at hread
    exact ⟨s, t + 2, Program.Executes.seq hs (guard_stops q x s hread), by omega,
      by simpa [readPair, ha] using hread⟩
  | some data =>
    obtain ⟨v, tail⟩ := data
    rw [ha] at hread
    obtain ⟨part, hpne, hpart, hsh, hsf, hsr⟩ := hread
    have hx' : x = (pre ++ part) ++ tail := by rw [hx, hpart, List.append_assoc]
    obtain ⟨z, u, hz, hu, hrest⟩ := hq (pre ++ part) tail s hx' hsh hsr
    refine ⟨z, t + (1 + u), Program.Executes.seq hs (guard_executes hsf hz), by omega, ?_⟩
    cases hb : b tail with
    | none =>
      rw [hb] at hrest
      simpa [readPair, ha, hb] using hrest
    | some data =>
      obtain ⟨w, rem⟩ := data
      rw [hb] at hrest
      obtain ⟨part', _, he, hzhead, hzf, hzr⟩ := hrest
      have hpair : readPair a b suffix = some ((v, w), rem) := by simp [readPair, ha, hb]
      rw [hpair]
      exact ⟨part ++ part', by simp [hpne], by rw [hpart, he, List.append_assoc],
        by simpa [List.append_assoc] using hzhead, hzf, hzr⟩

private def checkedRule (n d : ℕ) : Parser (WordData n × WordData n) :=
  readPair (checkedWord n d false) (checkedWord n d false)

private def checkRule (d : ℕ) : Program 11 :=
  .seq (checkWord d false) (guard (checkWord d false))

private def checkRules (d : ℕ) : Program 11 :=
  .seq (scanNatBits 9 8 2) (guard (readCounted 8 9 2 (checkRule d)))

private def ruleReady (n : ℕ) (r : Registers 11) : Prop :=
  wordReady n r ∧ r.stack 8 = [] ∧ r.stack 9 = []

private def ruleCost (d L : ℕ) : ℕ := wordCost d L + wordCost d L + 2

private def rulesCost (d L : ℕ) : ℕ :=
  4 * L + 9 + 1 + (L + 1) * (4 * L + 6 + ruleCost d L) + 1

private theorem preserves_checkRule (i : Fin 11) (hi : 8 ≤ i.val) (d : ℕ) :
    preserves i (checkRule d) := by
  simp [checkRule, preserves, preserves_checkWord i hi, idle, scanEdit]

private theorem checkRules_executes (x : Bits) (n d : ℕ) (hn : n.bits.length ≤ x.length) :
    RunsParser x (ruleReady n) (checkRules d) (readList (checkedRule n d)) (rulesCost d x.length) := by
  have hpair : RunsParser x (wordReady n) (checkRule d) (checkedRule n d)
      (ruleCost d x.length) :=
    runsPair (checkWord_executes x n d false hn) (checkWord_executes x n d false hn)
  let repr : Unit → Registers 11 → Prop := fun _ => wordReady n
  have hkeep : ∀ state r bs, repr state r → repr state (putStack r 8 bs) := by
    intro state r bs hr
    simpa [repr, wordReady, putStack] using hr
  have hitem : ItemExecution x 8 9 2 (checkRule d) (ruleCost d x.length)
      (fun _ => checkedRule n d) (fun _ _ => ()) repr := by
    intro pre suffix r state hx hh hr hs _
    obtain ⟨z, t, hz, ht, hp⟩ := hpair pre suffix r hx hh hr
    have h8 := (preserves_executes hz (preserves_checkRule 8 (by decide) d)).2
    have h9 := (preserves_executes hz (preserves_checkRule 9 (by decide) d)).2
    exact ⟨z, t, hz, ht, h8, h9.trans hs, hp⟩
  intro pre suffix r hx hh hr
  obtain ⟨s, t, hs, ht, hs9, hsf, hswidth, _, hskeep, hval⟩ :=
    scanNatBits_executes (9 : Fin 11) 8 2 (by decide) (by decide) (by decide)
      suffix pre r hh hr.2.2 hr.2.1
  rw [← hx] at hs
  have hlen : suffix.length ≤ x.length := by rw [hx, List.length_append]; omega
  have hf : topBit s 2 = (readNat suffix).isSome := by simp [topBit, hsf]
  cases hread : readNat suffix with
  | none =>
    have hbad : topBit s 2 = false := by simp [hf, hread]
    refine ⟨s, _, Program.Executes.seq hs (guard_stops (readCounted 8 9 2 (checkRule d)) x s hbad), ?_, ?_⟩
    · unfold rulesCost
      omega
    · simpa [readList, hread] using hbad
  | some data =>
    obtain ⟨count, tail⟩ := data
    obtain ⟨hs8, hshead⟩ := hval _ _ hread
    let pfx := pre ++ encodeNat count
    have hhead : s.head = (pfx.length : ℤ) := by rw [hshead, hh, List.length_append, Nat.cast_add]
    have heq := nat_read_inverse _ _ _ hread
    have hxt : x = pfx ++ tail := by simp [pfx, hx, heq, List.append_assoc]
    have htail : tail.length ≤ x.length := by rw [hxt, List.length_append]; omega
    have hwidth : count.bits.length ≤ x.length := by rw [hs8] at hswidth; omega
    have hf' : topBit s 2 = true := by simp [hf, hread]
    have hsr : repr () s := by
      obtain ⟨h0, h1, h3, h4, h5, h6, h7⟩ := hr.1
      exact ⟨(hskeep 0 (by decide) (by decide) (by decide)).trans h0,
        (hskeep 1 (by decide) (by decide) (by decide)).trans h1,
        (hskeep 3 (by decide) (by decide) (by decide)).trans h3,
        (hskeep 4 (by decide) (by decide) (by decide)).trans h4,
        (hskeep 5 (by decide) (by decide) (by decide)).trans h5,
        (hskeep 6 (by decide) (by decide) (by decide)).trans h6,
        (hskeep 7 (by decide) (by decide) (by decide)).trans h7⟩
    obtain ⟨z, u, hz, hu, hout⟩ :=
      readCounted_executes x 8 9 2 (by decide) (by decide) (checkRule d) (ruleCost d x.length)
        x.length (fun _ => checkedRule n d) (fun _ _ => ()) repr hkeep hitem
        tail pfx s () count hxt hhead hsr hs9 hf' hs8 hwidth
    simp only [readStateItems_const] at hout
    have hut := hu.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right (4 * x.length + 6 + ruleCost d x.length) (Nat.add_le_add_right htail 1)) 1)
    refine ⟨z, _, Program.Executes.seq hs (guard_executes hf' hz), by unfold rulesCost; omega, ?_⟩
    have hl : readList (checkedRule n d) suffix = readItems (checkedRule n d) count tail := by
      simp [readList, hread]
    rw [hl]
    cases hparse : readItems (checkedRule n d) count tail with
    | none => simpa only [hparse] using hout
    | some data =>
      obtain ⟨rs, rest⟩ := data
      rw [hparse] at hout
      obtain ⟨part, hpart, hzh, hzf, hz8, hz9, hzr⟩ := hout
      have hne : encodeNat count ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [BinaryModel.encodeNat_length]
        omega
      exact ⟨encodeNat count ++ part, by simp [hne], by rw [heq, hpart, List.append_assoc],
        by simpa [pfx, List.append_assoc] using hzh, hzf, hzr, hz8, hz9⟩

private theorem checkQuery_executes (x : Bits) (n : ℕ) (hn : n.bits.length ≤ x.length) :
    RunsParser x (ruleReady n) (checkWord 1 true) (checkedWord n 1 true) (wordCost 1 x.length) := by
  intro pre suffix r hx hh hr
  obtain ⟨z, t, hz, ht, hout⟩ := checkWord_executes x n 1 true hn pre suffix r hx hh hr.1
  refine ⟨z, t, hz, ht, ?_⟩
  cases hread : checkedWord n 1 true suffix with
  | none => simpa only [hread] using hout
  | some data =>
    rw [hread] at hout
    obtain ⟨part, hp, he, hzh, hf, hready⟩ := hout
    exact ⟨part, hp, he, hzh, hf, hready,
      (preserves_executes hz (preserves_checkWord 8 (by decide) 1 true)).2.trans hr.2.1,
      (preserves_executes hz (preserves_checkWord 9 (by decide) 1 true)).2.trans hr.2.2⟩


private def readWhen {α : Type} (ok : α → Bool) (p : Parser α) : Parser α := fun input =>
  (p input).bind fun (a, tail) => if ok a then some (a, tail) else none

private theorem checkedSide_eq (n d : ℕ) :
    checkedWord n d false = readWhen (fun w => decide (weight w ≤ d)) (readWord n) := by
  funext x
  rw [checkedWord, readBoundedWord_eq]
  unfold readWhen
  cases h : readWord n x with
  | none => simp
  | some data =>
    obtain ⟨w, rest⟩ := data
    by_cases hw : weight w ≤ d <;> simp [hw]

private theorem checkedQuery_eq (n : ℕ) :
    checkedWord n 1 true = readWhen (fun w => decide (weight w = 1)) (readWord n) := by
  funext x
  rw [checkedWord, readBoundedWord_eq]
  unfold readWhen
  cases h : readWord n x with
  | none => simp
  | some data =>
    obtain ⟨w, rest⟩ := data
    by_cases hw : weight w = 1
    · simp [hw]
    · by_cases hl : weight w ≤ 1 <;> simp [hw, hl]

private def sideOK {n : ℕ} (d : ℕ) : WordData n × WordData n → Bool :=
  fun (u, v) => decide (weight u ≤ d ∧ weight v ≤ d)

private theorem checkedRule_eq (n d : ℕ) :
    checkedRule n d = readWhen (sideOK d) (readPair (readWord n) (readWord n)) := by
  funext x
  simp only [checkedRule, checkedSide_eq]
  unfold readPair readWhen
  cases h : readWord n x with
  | none => simp [h]
  | some data =>
    obtain ⟨w, rest⟩ := data
    cases h' : readWord n rest with
    | none =>
      by_cases hw : weight w ≤ d <;> simp [h, h', hw]
    | some data =>
      obtain ⟨v, tail⟩ := data
      by_cases hw : weight w ≤ d <;> by_cases hv : weight v ≤ d <;>
        simp [h, h', hw, hv, sideOK]

private theorem readItems_when {α : Type} (ok : α → Bool) (r : Parser α) (n : ℕ) (x : Bits) :
    readItems (readWhen ok r) n x = readWhen (List.all · ok) (readItems r n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold readItems
    cases h : r x with
    | none => simp [readWhen, h]
    | some data =>
      obtain ⟨a, rest⟩ := data
      cases ha : ok a <;> cases hr : readItems r n rest <;>
        simp [ih, readWhen, h, ha, hr]
      rename_i res
      obtain ⟨as, tail⟩ := res
      cases hall : as.all ok <;> simp [hall, ← List.all_eq_true]

private theorem checkedRules_eq (n d : ℕ) :
    readList (checkedRule n d) = readWhen (List.all · (sideOK d))
      (readList (readPair (readWord n) (readWord n))) := by
  funext x
  rw [checkedRule_eq]
  unfold readList
  cases h : readNat x with
  | none => simp [readWhen, h]
  | some data =>
    obtain ⟨c, tail⟩ := data
    simp [h, readItems_when, readWhen]

private def checkedTail (n d : ℕ) : Parser
    (List (WordData n × WordData n) × (WordData n × WordData n)) :=
  readPair (readList (checkedRule n d)) (readPair (checkedWord n 1 true) (checkedWord n 1 true))

private def checkTail (d : ℕ) : Program 11 :=
  .seq (checkRules d) (guard (.seq (checkWord 1 true) (guard (checkWord 1 true))))

private def tailCost (d L : ℕ) : ℕ :=
  rulesCost d L + (wordCost 1 L + wordCost 1 L + 2) + 2

private theorem checkTail_executes (x : Bits) (n d : ℕ) (hn : n.bits.length ≤ x.length) :
    RunsParser x (ruleReady n) (checkTail d) (checkedTail n d) (tailCost d x.length) :=
  runsPair (checkRules_executes x n d hn)
    (runsPair (checkQuery_executes x n hn) (checkQuery_executes x n hn))

private theorem preserves_tail (d : ℕ) : preserves 10 (checkTail d) := by
  have hscan := preserves_scanNat (by decide : (10 : Fin 11) ≠ 9)
    (by decide : (10 : Fin 11) ≠ 8) (by decide : (10 : Fin 11) ≠ 2)
  have hcount := preserves_counted (c := 2) (by decide : (10 : Fin 11) ≠ 8)
    (by decide : (10 : Fin 11) ≠ 9) (preserves_checkRule 10 (by decide) d)
  simp [checkTail, checkRules, preserves, idle, scanEdit, hscan, hcount,
    preserves_checkWord 10 (by decide)]

private def checkedReplacement (d : ℕ) : Parser ReplacementInput := fun x => do
  let (n, rest) ← readNat x
  let ((rs, left, right), tail) ← checkedTail n d rest
  pure (⟨n, rs, left, right⟩, tail)

private theorem checkedReplacement_eq (d : ℕ) (x : Bits) :
    checkedReplacement d x = readWhen (bounded d) readReplacement x := by
  unfold checkedReplacement readReplacement
  cases h : readNat x with
  | none => simp [readWhen, h]
  | some data =>
    obtain ⟨n, rest⟩ := data
    simp [readWhen, h]
    simp only [checkedTail, checkedRules_eq, checkedQuery_eq]
    generalize readPair (readWord n) (readWord n) = rawRule
    unfold readPair
    cases hr : readList rawRule rest with
    | none => simp [readWhen, hr]
    | some data =>
      obtain ⟨rs, afterRules⟩ := data
      cases hl : readWord n afterRules with
      | none =>
        cases hOK : rs.all (sideOK d) <;> simp [readWhen, hr, hl, hOK, -List.all_eq_true]
      | some data =>
        obtain ⟨left, afterLeft⟩ := data
        cases hright : readWord n afterLeft with
        | none =>
          cases hOK : rs.all (sideOK d) <;> by_cases hw : weight left = 1 <;>
            simp [readWhen, hr, hl, hright, hOK, hw, -List.all_eq_true]
        | some data =>
          obtain ⟨right, tail⟩ := data
          cases hOK : rs.all (sideOK d) <;> by_cases hw : weight left = 1 <;>
            by_cases hw' : weight right = 1 <;>
            (have hb : bounded d (⟨n, rs, left, right⟩ : ReplacementInput) =
                (rs.all (sideOK d) && decide (weight left = 1 ∧ weight right = 1)) := rfl
             simp [readWhen, hr, hl, hright, hOK, hw, hw', hb, -List.all_eq_true])

private def keptInput (d : ℕ) (x : Bits) : Bits :=
  match checkedReplacement d x with
  | some (_, []) => x
  | _ => []

private theorem keptInput_eq (d : ℕ) (x : Bits) : keptInput d x = checkReplacement d x := by
  unfold keptInput checkReplacement Specs.JointGeometry.ReplacementReduction.checkReplacement
  rw [checkedReplacement_eq]
  cases hr : readReplacement x with
  | none => simp [readWhen, hr]
  | some data =>
    obtain ⟨a, tail⟩ := data
    cases tail with
    | nil =>
      have he := replacement_read_inverse _ _ _ hr
      rw [List.append_nil] at he
      have hcanon : encodeReplacement a = x := he.symm
      cases hb : bounded d a <;> simp [readWhen, hr, hcanon, hb]
    | cons b tail =>
      cases hb : bounded d a <;> simp [readWhen, hr, hb]

private def copyInput : Program 11 :=
  .loop (fun v => !blankInput v) (.edit fun v => ⟨fun _ => .keep, .right, v.1⟩)

private theorem copyInput_executes (pre suffix : Bits) (r : Registers 11)
    (hh : r.head = (pre.length : ℤ)) :
    copyInput.Executes (pre ++ suffix) r
      { r with head := (pre ++ suffix).length, reversed := suffix.reverse ++ r.reversed }
      (2 * suffix.length + 1) := by
  induction suffix generalizing pre r with
  | nil =>
    have hv : (r.view (pre ++ [])).1 = none := by
      simp [Registers.view, hh]
    have hd : (fun v : View 11 => !blankInput v) (r.view (pre ++ [])) = false := by
      simp only [blankInput, hv, Option.isNone_none, Bool.not_true]
    have hz : { r with head := ↑(pre ++ []).length, reversed := ([] : Bits).reverse ++ r.reversed } = r := by
      cases r
      simp_all only [List.append_nil, List.reverse_nil, List.nil_append]
    rw [hz]
    exact Program.Executes.done hd
  | cons b bs ih =>
    let s : Registers 11 := {r with head := r.head + 1, reversed := b :: r.reversed}
    have hv := view_prefix r pre bs b hh
    have he : (Program.edit fun v => ⟨fun _ => .keep, .right, v.1⟩).Executes
        (pre ++ b :: bs) r s 1 := by
      simpa [s, Edit.apply, StackChange.apply, Move.offset, hv] using
        (Program.Executes.edit (input := pre ++ b :: bs) (fun v => ⟨fun _ => .keep, .right, v.1⟩) r)
    have hs : s.head = ((pre ++ [b]).length : ℤ) := by simp [s, hh]
    have hc := ih (pre ++ [b]) s hs
    rw [show (pre ++ [b]) ++ bs = pre ++ b :: bs by simp [List.append_assoc]] at hc
    have ht : (fun v : View 11 => !blankInput v) (r.view (pre ++ b :: bs)) = true := by
      simp [blankInput, hv]
    have hrun := Program.Executes.next ht he hc
    simpa [copyInput, s, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hrun


private def validEnd (v : View 11) : Bool := validFlag 2 v && blankInput v

private def finishValidation : Program 11 :=
  .branch validEnd (.seq (walkInput 10 .left) copyInput) idle

private theorem finishValidation_stops (x : Bits) (r : Registers 11)
    (he : validEnd (r.view x) = false) : finishValidation.Executes x r r 2 :=
  Program.Executes.no he (idle_executes x r)

private theorem finishValidation_copies (x : Bits) (r : Registers 11)
    (he : validEnd (r.view x) = true) (hh : r.head = (x.length : ℤ))
    (hn : r.stack 10 = List.replicate x.length true) (ho : r.reversed = []) :
    ∃ z, finishValidation.Executes x r z (4 * x.length + 3) ∧ z.reversed.reverse = x := by
  have hwalk := Transducers.walkInput_correct x 10 .left r
  simp only [hn, List.length_replicate] at hwalk
  let s : Registers 11 := {r with head := 0, stack := Function.update r.stack 10 []}
  have hs : (walkInput 10 .left).Executes x r s (2 * x.length + 1) := by
    simpa [s, hh, Move.offset] using hwalk
  have hc := copyInput_executes [] x s rfl
  simp only [List.nil_append] at hc
  have ht : 1 + ((2 * x.length + 1) + (2 * x.length + 1)) = 4 * x.length + 3 := by omega
  refine ⟨_, ht ▸ Program.Executes.yes he (Program.Executes.seq hs hc), ?_⟩
  simp [s, ho]

private def checkProgram (d : ℕ) : Program 11 :=
  .seq (countAndRewind 10 9) (.seq (scanNatBits 0 1 2)
    (guard (.seq (checkTail d) finishValidation)))

private def validationCost (d L : ℕ) : ℕ :=
  (4 * L + 2) + (4 * L + 9) + 1 + tailCost d L + (4 * L + 3)

private theorem checkProgram_executes (d : ℕ) (x : Bits) :
    ∃ z t, (checkProgram d).Executes x (Registers.empty 11) z t ∧
      t ≤ validationCost d x.length ∧ z.reversed.reverse = keptInput d x := by
  let s := putStack (Registers.empty 11) 10 (List.replicate x.length true)
  have hs : (countAndRewind 10 9).Executes x (Registers.empty 11) s (4 * x.length + 2) :=
    countAndRewind_executes 10 9 (by decide) x
  obtain ⟨u, t, hu, ht, hu0, hflag, hwidth, huo, hkeep, hval⟩ :=
    scanNatBits_executes (0 : Fin 11) 1 2 (by decide) (by decide) (by decide)
      x [] s rfl (by simp [s, putStack, Registers.empty]) (by simp [s, putStack, Registers.empty])
  simp only [List.nil_append] at hu
  have hf : topBit u 2 = (readNat x).isSome := by simp [topBit, hflag]
  have huo' : u.reversed = [] := huo
  cases hread : readNat x with
  | none =>
    have hbad : topBit u 2 = false := by simp [hf, hread]
    refine ⟨u, _, Program.Executes.seq hs (Program.Executes.seq hu
      (guard_stops (.seq (checkTail d) finishValidation) x u hbad)), ?_, ?_⟩
    · unfold validationCost; omega
    · simp [keptInput, checkedReplacement, hread, huo']
  | some data =>
    obtain ⟨n, tail⟩ := data
    obtain ⟨hu1, huhead⟩ := hval _ _ hread
    have hhead : u.head = ((encodeNat n).length : ℤ) := by simpa [s, putStack, Registers.empty] using huhead
    have heq := nat_read_inverse _ _ _ hread
    have hn : n.bits.length ≤ x.length := by simpa [hu1] using hwidth
    have hfu : topBit u 2 = true := by simp [hf, hread]
    have hempty (i : Fin 11) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) (h10 : i ≠ 10) :
        u.stack i = [] := by rw [hkeep i h0 h1 h2]; simp [s, putStack, Registers.empty, h10]
    have hready : ruleReady n u :=
      ⟨⟨hu0, hu1, hempty 3 (by decide) (by decide) (by decide) (by decide),
        hempty 4 (by decide) (by decide) (by decide) (by decide),
        hempty 5 (by decide) (by decide) (by decide) (by decide),
        hempty 6 (by decide) (by decide) (by decide) (by decide),
        hempty 7 (by decide) (by decide) (by decide) (by decide)⟩,
        hempty 8 (by decide) (by decide) (by decide) (by decide),
        hempty 9 (by decide) (by decide) (by decide) (by decide)⟩
    obtain ⟨z, v, hz, hv, hout⟩ := checkTail_executes x n d hn (encodeNat n) tail u heq hhead hready
    obtain ⟨hzo, hz10⟩ := preserves_executes hz (preserves_tail d)
    have hzout : z.reversed = [] := hzo.trans huo'
    have hzlen : z.stack 10 = List.replicate x.length true :=
      hz10.trans ((hkeep 10 (by decide) (by decide) (by decide)).trans (by simp [s]))
    have hfinish {w : Registers 11} {c : ℕ} (hw : finishValidation.Executes x z w c) :
        (checkProgram d).Executes x (Registers.empty 11) w
          ((4 * x.length + 2) + (t + (1 + (v + c)))) :=
      Program.Executes.seq hs (Program.Executes.seq hu (guard_executes hfu (Program.Executes.seq hz hw)))
    cases hc : checkedTail n d tail with
    | none =>
      rw [hc] at hout
      have hflag' : validFlag 2 (z.view x) = false := by
        have hne : (z.stack 2).head? ≠ some true := by
          intro h
          have := (topBit_true_iff _ _).mpr h
          simp [hout] at this
        simp [validFlag, Registers.view, hne]
      refine ⟨z, _, hfinish (finishValidation_stops x z (by simp [validEnd, hflag'])), ?_, ?_⟩
      · unfold validationCost; omega
      · simp [keptInput, checkedReplacement, hread, hc, hzout]
    | some data =>
      obtain ⟨⟨rs, left, right⟩, rem⟩ := data
      rw [hc] at hout
      obtain ⟨part, _, hpart, hzh, hzf, _⟩ := hout
      have hflag' : validFlag 2 (z.view x) = true := by
        simp [validFlag, Registers.view, (topBit_true_iff _ _).mp hzf]
      cases rem with
      | nil =>
        have hh : z.head = (x.length : ℤ) := by simpa [heq, hpart] using hzh
        have hblank : blankInput (z.view x) = true := by simp [blankInput, Registers.view, hh]
        obtain ⟨w, hw, hwo⟩ := finishValidation_copies x z
          (by simp [validEnd, hflag', hblank]) hh hzlen hzout
        refine ⟨w, _, hfinish hw, ?_, ?_⟩
        · unfold validationCost; omega
        · simpa [keptInput, checkedReplacement, hread, hc] using hwo
      | cons b bs =>
        have hx : x = (encodeNat n ++ part) ++ b :: bs := by rw [heq, hpart, List.append_assoc]
        have hview : (z.view x).1 = some b := hx ▸ view_prefix z (encodeNat n ++ part) bs b hzh
        have hend : validEnd (z.view x) = false := by simp [validEnd, blankInput, hview]
        refine ⟨z, _, hfinish (finishValidation_stops x z hend), ?_, ?_⟩
        · unfold validationCost; omega
        · simp [keptInput, checkedReplacement, hread, hc, hzout]

/-- Validation, including rejection of trailing data, runs in polynomial bit time. -/
theorem checkReplacement_time : CheckReplacementTime := by
  intro d
  let X : Polynomial ℕ := Polynomial.X
  let C := Polynomial.C (R := ℕ)
  let word (cap : ℕ) : Polynomial ℕ :=
    C (cap + 1) + (4 * X + 9) + 1 +
      ((X + 1) * (26 * X + C (3 * cap.size) + C (2 * cap) + 37) + 1) +
      1 + C (2 * cap + 2)
  let rules : Polynomial ℕ :=
    4 * X + 9 + 1 + (X + 1) * (4 * X + 6 + (word d + word d + 2)) + 1
  let bound : Polynomial ℕ :=
    (4 * X + 2) + (4 * X + 9) + 1 + (rules + (word 1 + word 1 + 2) + 2) + (4 * X + 3)
  apply Transducers.polynomialPrograms (checkProgram d) (checkReplacement d) bound
  intro x
  obtain ⟨z, t, hz, ht, ho⟩ := checkProgram_executes d x
  have hbound : bound.eval x.length = validationCost d x.length := by
    simp [bound, rules, word, X, C, validationCost, tailCost, rulesCost, ruleCost, wordCost,
      bodyCost, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast]
  exact ⟨z, t, hbound ▸ ht, hz, ho.trans (keptInput_eq d x)⟩

end Validation

end JointGeometry.ReplacementReduction
