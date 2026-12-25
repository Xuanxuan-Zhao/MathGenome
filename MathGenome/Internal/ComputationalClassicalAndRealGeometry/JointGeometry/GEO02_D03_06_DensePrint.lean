import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_DenseReadWord
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_DenseEmitArray
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_DensePrint
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_DenseEmitArray
namespace JointGeometry.ReplacementReduction

open Specs.JointGeometry
open Specs.JointGeometry.BinaryModel
open Specs.JointGeometry.ReplacementReduction
open Specs.JointGeometry.Transducers

section UnaryPrefix

open private counted counted_add countInputBody countInputBody_executes view_prefix
  view_past_end from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

private def leadingOnes (x : Bits) : ℕ := (x.takeWhile id).length

private def afterLeadingOnes (x : Bits) : Bits := x.dropWhile id

private theorem unaryPrefix_split (x : Bits) :
    List.replicate (leadingOnes x) true ++ afterLeadingOnes x = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · rfl
    · simpa [leadingOnes, afterLeadingOnes, List.replicate_succ] using
        (congrArg (true :: ·) ih)

private theorem leadingOnes_le (x : Bits) : leadingOnes x ≤ x.length := by
  have h := congrArg List.length (unaryPrefix_split x)
  simp only [List.length_append, List.length_replicate] at h
  omega

private theorem afterLeadingOnes_first (x : Bits) :
    (afterLeadingOnes x).head? ≠ some true := by
  induction x with
  | nil => decide
  | cons b bs ih =>
    cases b
    · simp [afterLeadingOnes]
    · simpa [afterLeadingOnes] using ih

private def oneAtHead {k : ℕ} (v : View k) : Bool := v.1 == some true

/-- Count initial unary tokens, stopping on the delimiter or at EOF. -/
private def scanUnaryPrefix {k : ℕ} (target : Fin k → Bool) : Program k :=
  .loop oneAtHead (countInputBody target)

private theorem scanUnaryPrefix_executes {k : ℕ} (target : Fin k → Bool)
    (pre x : Bits) (r : Registers k) (hh : r.head = pre.length) :
    (scanUnaryPrefix target).Executes (pre ++ x) r (counted target r (leadingOnes x))
      (2 * leadingOnes x + 1) := by
  induction x generalizing r pre with
  | nil =>
    have hv := view_past_end r (pre ++ []) (by simp [hh])
    have ht : oneAtHead (r.view (pre ++ [])) = false := by rw [oneAtHead, hv]; rfl
    simpa [scanUnaryPrefix, leadingOnes, counted] using
      (Program.Executes.done (p := countInputBody target) ht)
  | cons b bs ih =>
    cases b with
    | false =>
      have hv := view_prefix r pre bs false hh
      have ht : oneAtHead (r.view (pre ++ false :: bs)) = false := by simp [oneAtHead, hv]
      simpa [scanUnaryPrefix, leadingOnes, counted] using
        (Program.Executes.done (p := countInputBody target) ht)
    | true =>
      let s := counted target r 1
      have hs : s.head = ((pre ++ [true]).length : ℤ) := by simp [s, counted, hh]
      have hv := view_prefix r pre bs true hh
      have ht : oneAtHead (r.view (pre ++ true :: bs)) = true := by simp [oneAtHead, hv]
      have he := ih (pre ++ [true]) s hs
      rw [show (pre ++ [true]) ++ bs = pre ++ true :: bs by simp [List.append_assoc]] at he
      have hrun := Program.Executes.next ht
        (countInputBody_executes (pre ++ true :: bs) r target) he
      change (scanUnaryPrefix target).Executes (pre ++ true :: bs) r
        (counted target s (leadingOnes bs)) _ at hrun
      have hl : leadingOnes (true :: bs) = 1 + leadingOnes bs := by
        simp [leadingOnes, Nat.add_comm]
      rw [hl]
      simpa only [s, counted_add, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] using hrun

private theorem scanUnaryPrefix_view {k : ℕ} (target : Fin k → Bool)
    (pre x : Bits) (r : Registers k) (hh : r.head = pre.length) :
    ((counted target r (leadingOnes x)).view (pre ++ x)).1 = (afterLeadingOnes x).head? := by
  let front := pre ++ List.replicate (leadingOnes x) true
  have hf : pre ++ x = front ++ afterLeadingOnes x := by
    exact (congrArg (pre ++ ·) (unaryPrefix_split x)).symm.trans (List.append_assoc _ _ _).symm
  have hhead : (counted target r (leadingOnes x)).head = (front.length : ℤ) := by
    simp [counted, front, hh]
  rw [hf]
  cases h : afterLeadingOnes x with
  | nil => exact view_past_end _ _ (by simp [hhead])
  | cons b bs => exact view_prefix _ front bs b hhead

private theorem afterLeadingOnes_delimiter (x : Bits) :
    (afterLeadingOnes x = []) ∨ ∃ tail, afterLeadingOnes x = false :: tail := by
  cases h : afterLeadingOnes x with
  | nil => exact Or.inl rfl
  | cons b bs =>
    cases b
    · exact Or.inr ⟨bs, rfl⟩
    · exact False.elim (afterLeadingOnes_first x (by simp [h]))

end UnaryPrefix

open private putStack putStack_same putStack_other
  counted topBit topBit_true_iff validFlag idle idle_executes
  ItemExecution nat_read_inverse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput
open private eval_monotone from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Transducers

section Layout

-- Slots 0–6 serve the reader, 7–15 serve the array emitter, and 16–18
-- hold the outer counter, its scratch stack, and the header buffer.
private abbrev RegisterCount (width : ℕ) := 19 + 5 * width

private def slot (w : ℕ) (i : Fin 19) : Fin (RegisterCount w) :=
  ⟨i.val, by change i.val < 19 + 5 * w; have := i.isLt; omega⟩

@[simp] private theorem slot_eq {w : ℕ} {i j : Fin 19} : slot w i = slot w j ↔ i = j := by
  simp [Fin.ext_iff, slot]

private def varying (w : ℕ) (kind : Fin 5) (i : Fin w) : Fin (RegisterCount w) :=
  ⟨19 + 5 * i.val + kind.val, by
    change 19 + 5 * i.val + kind.val < 19 + 5 * w
    have := i.isLt
    have := kind.isLt
    omega⟩

private theorem varying_eq {w : ℕ} {a b : Fin 5} {i j : Fin w} :
    varying w a i = varying w b j ↔ a = b ∧ i = j := by
  simp only [Fin.ext_iff, varying]
  have := a.isLt
  have := b.isLt
  omega

@[simp] private theorem slot_ne_varying {w : ℕ} {a : Fin 19} {b : Fin 5} {i : Fin w} :
    slot w a ≠ varying w b i := by
  have := a.isLt
  intro h
  have he := congrArg (fun j : Fin (RegisterCount w) => j.val) h
  change a.val = 19 + 5 * i.val + b.val at he
  omega

@[simp] private theorem varying_ne_slot {w : ℕ} {a : Fin 19} {b : Fin 5} {i : Fin w} :
    varying w b i ≠ slot w a := Ne.symm slot_ne_varying

private def readerSlots (w : ℕ) (i : Fin 6) : Fin (RegisterCount w) :=
  slot w (Fin.castLE (by decide) i)

private theorem readerSlots_injective (w : ℕ) : Function.Injective (readerSlots w) := by
  intro i j h
  exact Fin.ext (congrArg (fun a : Fin (RegisterCount w) => a.val) h)

private theorem readerCounter_ne (w : ℕ) (i : Fin 6) : slot w 6 ≠ readerSlots w i := by
  have := i.isLt
  intro h
  have he := congrArg (fun j : Fin (RegisterCount w) => j.val) h
  change 6 = i.val at he
  omega

private def controls (w : ℕ) (i : Fin 7) : Fin (RegisterCount w) :=
  slot w ⟨7 + i.val, by have := i.isLt; omega⟩

private def levels (w : ℕ) : List (Fin (RegisterCount w) × Fin (RegisterCount w)) :=
  (List.finRange w).map fun i => (varying w 0 i, varying w 1 i)

private def bank (w : ℕ) (kind : Fin 5) : List (Fin (RegisterCount w)) :=
  (List.finRange w).map (varying w kind)

private abbrev tupleBank (w : ℕ) := bank w 2
private abbrev leftBank (w : ℕ) := bank w 3
private abbrev rightBank (w : ℕ) := bank w 4

@[simp] private theorem bank_length (w : ℕ) (kind : Fin 5) : (bank w kind).length = w := by
  simp [bank]

private theorem bank_nodup (w : ℕ) (kind : Fin 5) : (bank w kind).Nodup :=
  (List.nodup_finRange w).map fun _ _ h => (varying_eq.mp h).2

@[simp] private theorem slot_notMem_bank (w : ℕ) (a : Fin 19) (kind : Fin 5) :
    slot w a ∉ bank w kind := by
  simp [bank, List.mem_map]

private theorem bank_disjoint (w : ℕ) {a b : Fin 5} (hab : a ≠ b) :
    ∀ j ∈ bank w a, j ∉ bank w b := by
  intro j hj hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  obtain ⟨i', _, he⟩ := List.mem_map.mp hk
  exact hab (varying_eq.mp he.symm).1

private theorem mem_loopSlots {w : ℕ} {j : Fin (RegisterCount w)}
    (h : j ∈ DenseEmitArray.loopSlots (levels w)) :
    ∃ i : Fin w, j = varying w 0 i ∨ j = varying w 1 i := by
  simp only [DenseEmitArray.loopSlots, levels, List.flatMap_map,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨i, _, hi⟩ := h
  exact ⟨i, hi⟩

private theorem loopSlots_nodup (w : ℕ) : (DenseEmitArray.loopSlots (levels w)).Nodup := by
  unfold DenseEmitArray.loopSlots levels
  simp only [List.flatMap_map, List.Nodup, List.pairwise_flatMap]
  refine ⟨?_, (List.nodup_finRange w).imp ?_⟩
  · intro i _
    simp [varying_eq]
  · intro i j hij u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [varying_eq, hij]

private theorem loopSlots_disjoint (w : ℕ) {a : Fin 5} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∀ j ∈ DenseEmitArray.loopSlots (levels w), j ∉ bank w a := by
  intro j hj hk
  obtain ⟨i, hi⟩ := mem_loopSlots hj
  obtain ⟨i', _, he⟩ := List.mem_map.mp hk
  rcases hi with rfl | rfl
  · exact h0 (varying_eq.mp he).1
  · exact h1 (varying_eq.mp he).1

private theorem arrayLayout (w : ℕ) :
    DenseEmitArray.Layout (controls w) (slot w 14) (slot w 15) (levels w)
      (tupleBank w) (leftBank w) (rightBank w) := by
  refine ⟨?_, by simp [levels], by simp [levels], by simp [levels]⟩
  let headers : List (Fin 19) := [14, 15, 7, 8, 9, 10, 11, 12, 13]
  have hheaders : headers.Nodup := by decide
  have hfixed : slot w 14 :: slot w 15 :: (List.finRange 7).map (controls w) =
      headers.map (slot w) := rfl
  change ((slot w 14 :: slot w 15 :: (List.finRange 7).map (controls w)) ++
    DenseEmitArray.loopSlots (levels w) ++ tupleBank w ++ leftBank w ++ rightBank w).Nodup
  rw [hfixed]
  simp only [List.append_assoc, List.nodup_append, List.mem_append]
  refine ⟨hheaders.map (fun _ _ h => slot_eq.mp h), ⟨loopSlots_nodup w,
    ⟨bank_nodup w 2, ⟨bank_nodup w 3, bank_nodup w 4, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro j hj v hv e
    exact bank_disjoint w (show (3 : Fin 5) ≠ 4 by decide) j hj (e ▸ hv)
  · intro j hj v hv e
    subst v
    exact hv.elim (bank_disjoint w (show (2 : Fin 5) ≠ 3 by decide) j hj)
      (bank_disjoint w (show (2 : Fin 5) ≠ 4 by decide) j hj)
  · intro j hj v hv e
    subst v
    rcases hv with hv | hv | hv
    · exact loopSlots_disjoint w (a := 2) (by decide) (by decide) j hj hv
    · exact loopSlots_disjoint w (a := 3) (by decide) (by decide) j hj hv
    · exact loopSlots_disjoint w (a := 4) (by decide) (by decide) j hj hv
  · intro j hj v hv e
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
    subst v
    rcases hv with hv | hv | hv | hv
    · obtain ⟨i, e | e⟩ := mem_loopSlots hv <;> exact slot_ne_varying e
    · exact slot_notMem_bank _ _ _ hv
    · exact slot_notMem_bank _ _ _ hv
    · exact slot_notMem_bank _ _ _ hv

private theorem reader_for_bank (w : ℕ) (kind : Fin 5) :
    ∃ p : Program (RegisterCount w),
      DenseReadWord.ReaderContract (readerSlots w) (slot w 6) (bank w kind) p :=
  DensePrinting.reader_exists _ _ _ (readerSlots_injective w) (readerCounter_ne w)
    (bank_nodup w kind) (fun _ => slot_notMem_bank w _ kind) (slot_notMem_bank w _ kind)

end Layout

section PairReadiness

/-- The three read-only unary bounds are the only persistent nonempty work stacks. -/
private def seedStack (w n : ℕ) (i : Fin (RegisterCount w)) : Bits :=
  if i = slot w 3 then List.replicate (n - 1) true
  else if i = slot w 13 then List.replicate n true
  else if i = slot w 14 then List.replicate (n + 1) true
  else []

/-- The parser and emitter may change their flags, and the rule loop owns the count. -/
private def variableStacks (w : ℕ) : List (Fin (RegisterCount w)) :=
  [slot w 2, slot w 10, slot w 11, slot w 12, slot w 16]

private def PairReady (w n : ℕ) (r : Registers (RegisterCount w)) : Prop :=
  ∀ j, j ∉ variableStacks w → r.stack j = seedStack w n j

private def EmptyBank {K : ℕ} (r : Registers K) (bank' : List (Fin K)) : Prop :=
  ∀ j ∈ bank', r.stack j = []

private def ReaderReady (w n : ℕ) (r : Registers (RegisterCount w)) : Prop :=
  r.stack (slot w 3) = List.replicate (n - 1) true ∧
  r.stack (slot w 0) = [] ∧ r.stack (slot w 1) = [] ∧ r.stack (slot w 6) = [] ∧
  r.stack (slot w 4) = [] ∧ r.stack (slot w 5) = []

private theorem PairReady.fixed {w n : ℕ} {r : Registers (RegisterCount w)}
    (h : PairReady w n r) (i : Fin 19) (hi : i ∉ ([2, 10, 11, 12, 16] : List (Fin 19))) :
    r.stack (slot w i) = seedStack w n (slot w i) :=
  h _ (by simpa [variableStacks] using hi)

private theorem PairReady.reader {w n : ℕ} {r : Registers (RegisterCount w)}
    (h : PairReady w n r) : ReaderReady w n r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa (config := {decide := true}) [seedStack] using h.fixed 3 (by decide)
  · simpa (config := {decide := true}) [seedStack] using h.fixed 0 (by decide)
  · simpa (config := {decide := true}) [seedStack] using h.fixed 1 (by decide)
  · simpa (config := {decide := true}) [seedStack] using h.fixed 6 (by decide)
  · simpa (config := {decide := true}) [seedStack] using h.fixed 4 (by decide)
  · simpa (config := {decide := true}) [seedStack] using h.fixed 5 (by decide)

private theorem PairReady.variable {w n : ℕ} {r : Registers (RegisterCount w)}
    (h : PairReady w n r) (kind : Fin 5) (i : Fin w) :
    r.stack (varying w kind i) = [] := by
  simpa (config := { decide := true }) [seedStack] using h (varying w kind i) (by simp [variableStacks])

private theorem PairReady.bank {w n : ℕ} {r : Registers (RegisterCount w)}
    (h : PairReady w n r) (kind : Fin 5) : EmptyBank r (bank w kind) := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  exact h.variable kind i

private theorem PairReady.clean {w n : ℕ} {r : Registers (RegisterCount w)}
    (h : PairReady w n r) :
    DenseEmitArray.Clean (controls w) (slot w 15) (levels w) (tupleBank w) r := by
  change r.stack (slot w 7) = [] ∧ r.stack (slot w 8) = [] ∧
    r.stack (slot w 9) = [] ∧ r.stack (slot w 15) = [] ∧
    EmptyBank r (DenseEmitArray.loopSlots (levels w)) ∧ EmptyBank r (tupleBank w)
  refine ⟨?_, ?_, ?_, ?_, ?_, h.bank 2⟩
  · simpa (config := { decide := true }) [seedStack] using h.fixed 7 (by decide)
  · simpa (config := { decide := true }) [seedStack] using h.fixed 8 (by decide)
  · simpa (config := { decide := true }) [seedStack] using h.fixed 9 (by decide)
  · simpa (config := { decide := true }) [seedStack] using h.fixed 15 (by decide)
  · intro j hj
    obtain ⟨i, e | e⟩ := mem_loopSlots hj <;> subst j <;> exact h.variable _ i

private def whenFlag {K : ℕ} (flag : Fin K) (p : Program K) : Program K :=
  .branch (validFlag flag) p idle

private theorem whenFlag_runs {K : ℕ} {flag : Fin K} {p : Program K} {x : Bits}
    {r z : Registers K} {t : ℕ} (h : topBit r flag = true) (hr : p.Executes x r z t) :
    (whenFlag flag p).Executes x r z (1 + t) := by
  apply Program.Executes.yes _ hr
  simp [validFlag, Registers.view, (topBit_true_iff _ _).mp h]

private theorem whenFlag_stops {K : ℕ} {flag : Fin K} (p : Program K) (x : Bits)
    (r : Registers K) (h : topBit r flag = false) :
    (whenFlag flag p).Executes x r r 2 := by
  apply Program.Executes.no _ (idle_executes x r)
  change ((r.stack flag).head? == some true) = false
  cases he : (r.stack flag).head? with
  | none => rfl
  | some b => simpa [topBit, he] using h

end PairReadiness

section ReadBanks

open private weight_eq_length from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_DenseReadWord
open private ReadsOnlyCode list_read_inverse pair_read_inverse symbol_read_inverse
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

private theorem word_read_inverse (n : ℕ) : ReadsOnlyCode (readWord n) encodeWord :=
  list_read_inverse (pair_read_inverse (symbol_read_inverse n) nat_read_inverse)

private theorem readBoundedWord_code {n w : ℕ} (u : WordData n) (rest : Bits)
    (h : WordDefs.length u.value ≤ w) :
    readBoundedWord n w (encodeWord u ++ rest) = some (u, rest) := by
  simp [readBoundedWord_eq, JointGeometry.BinaryModel.readWord_encodeWord n u rest,
    weight_eq_length, h]

/-- Successful reads restore every non-bank stack other than the success flag. -/
private def BankExecution (w : ℕ) (kind : Fin 5) (p : Program (RegisterCount w))
    (C : ℕ) : Prop :=
  ∀ (x pre suffix : Bits) (r : Registers (RegisterCount w)) (n : ℕ),
    x = pre ++ suffix → r.head = pre.length → 0 < n → n ≤ x.length →
    ReaderReady w n r → EmptyBank r (bank w kind) →
    ∃ z t, p.Executes x r z t ∧ t ≤ C * (x.length + 1)^3 ∧
      z.reversed = r.reversed ∧ z.stack (slot w 16) = r.stack (slot w 16) ∧
      z.stack (slot w 17) = r.stack (slot w 17) ∧
      match readBoundedWord n w suffix with
      | none => topBit z (slot w 2) = false
      | some (u, rest) =>
        encodeWord u ≠ [] ∧ suffix = encodeWord u ++ rest ∧
        z.head = (pre ++ encodeWord u).length ∧ topBit z (slot w 2) = true ∧
        DenseReadWord.storedIndices z (bank w kind) ((DenseReadWord.occurrences u).map Fin.val) ∧
        (∀ j, j ∉ bank w kind → j ≠ slot w 2 → z.stack j = r.stack j)

private theorem bankExecution {w : ℕ} {kind : Fin 5} {p : Program (RegisterCount w)}
    (hp : DenseReadWord.ReaderContract (readerSlots w) (slot w 6) (bank w kind) p) :
    ∃ C, BankExecution w kind p C := by
  obtain ⟨C, hp⟩ := hp
  refine ⟨C, ?_⟩
  intro x pre suffix r n hx hh hn hnx hr hb
  subst x
  obtain ⟨hm, h0, h1, h6, h4, h5⟩ := hr
  obtain ⟨z, t, hz, ht, ho, hkeep, hvalid, hz0, hresult⟩ :=
    hp pre suffix r n hn hnx hh hm h0 h1 h6 h4 h5 hb
  have h16 := hkeep (slot w 16) (slot_notMem_bank _ _ _) (by simp)
    (by simp [readerSlots]) (by simp [readerSlots]) (by simp [readerSlots])
    (by simp [readerSlots]) (by simp [readerSlots])
  have h17 := hkeep (slot w 17) (slot_notMem_bank _ _ _) (by simp)
    (by simp [readerSlots]) (by simp [readerSlots]) (by simp [readerSlots])
    (by simp [readerSlots]) (by simp [readerSlots])
  refine ⟨z, t, hz, ht, ho, h16, h17, ?_⟩
  cases hf : topBit z (slot w 2) with
  | false =>
    rw [readBoundedWord_eq]
    cases hread : readWord n suffix with
    | none => rfl
    | some data =>
      obtain ⟨u, rest⟩ := data
      by_cases hu : WordDefs.length u.value ≤ w
      · have hflag := hvalid u rest (word_read_inverse n _ _ _ hread) (by simpa using hu)
        have ht' : topBit z (slot w 2) = true := (topBit_true_iff _ _).mpr hflag
        simp [hf] at ht'
      · simp [weight_eq_length, hu]
  | true =>
    have hv : (z.view (pre ++ suffix)).2 (readerSlots w 2) = some true :=
      (topBit_true_iff _ _).mp hf
    rw [hv] at hresult
    simp only [beq_self_eq_true, ite_true] at hresult
    obtain ⟨u, rest, hu, hsplit, _, hhead, hsize, hbank, hz1, hz6, hz4, hz5⟩ := hresult
    rw [hsplit, readBoundedWord_code u rest (by simpa using hsize)]
    refine ⟨hu, rfl, hhead, rfl, hbank, ?_⟩
    intro j hj hflag
    by_cases e0 : j = slot w 0
    · subst j
      exact hz0.trans h0.symm
    by_cases e1 : j = slot w 1
    · subst j
      exact hz1.trans h1.symm
    by_cases e6 : j = slot w 6
    · subst j
      exact hz6.trans h6.symm
    by_cases e4 : j = slot w 4
    · subst j
      exact hz4.trans h4.symm
    by_cases e5 : j = slot w 5
    · subst j
      exact hz5.trans h5.symm
    exact hkeep j hj e6 e0 e1 hflag e4 e5

end ReadBanks

section EmitPairs

private noncomputable def pairCoefficients {n : ℕ} (w : ℕ) (uv : WordData n × WordData n) :
    List ℚ :=
  denseCoefficients w (difference uv.1 uv.2)

private noncomputable def pairCode {n : ℕ} (w : ℕ) (uv : WordData n × WordData n) : Bits :=
  encodeList encodeRat (pairCoefficients w uv)

private def ArrayReady (w n : ℕ) (r : Registers (RegisterCount w)) : Prop :=
  r.stack (slot w 13) = List.replicate n true ∧
  r.stack (slot w 14) = List.replicate (n + 1) true ∧
  DenseEmitArray.Clean (controls w) (slot w 15) (levels w) (tupleBank w) r

private def Loaded {w n : ℕ} (r : Registers (RegisterCount w)) (kind : Fin 5)
    (u : WordData n) : Prop :=
  DenseReadWord.storedIndices r (bank w kind) ((DenseReadWord.occurrences u).map Fin.val)

private theorem Loaded.stack_length {w n : ℕ} {r : Registers (RegisterCount w)} {kind : Fin 5}
    {u : WordData n} (h : Loaded r kind u) :
    ∀ j ∈ bank w kind, (r.stack j).length ≤ n := by
  intro j hj
  have hm := List.mem_map_of_mem (f := r.stack) hj
  rw [h.2, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rw [← he]
    simp [DenseReadWord.indexCode, Nat.succ_le_of_lt i.isLt]
  · rw [(List.mem_replicate.mp hm).2]
    simp

private theorem Loaded.congr {w n : ℕ} {r z : Registers (RegisterCount w)} {kind : Fin 5}
    {u : WordData n} (h : Loaded r kind u)
    (he : ∀ j ∈ bank w kind, z.stack j = r.stack j) : Loaded z kind u :=
  ⟨h.1, (List.map_congr_left he).trans h.2⟩

private def emitCost (w : ℕ) (P : Polynomial ℕ) (L : ℕ) : ℕ :=
  P.eval L + (w * (2 * L + 1) + 1) + (w * (2 * L + 1) + 1)

/-- Print one coefficient array and release both occurrence banks. -/
private def EmitExecution (w : ℕ) (p : Program (RegisterCount w)) (P : Polynomial ℕ) : Prop :=
  ∀ (x : Bits) (r : Registers (RegisterCount w)) (n : ℕ) (uv : WordData n × WordData n),
    n ≤ x.length → ArrayReady w n r → Loaded r 3 uv.1 → Loaded r 4 uv.2 →
    ∃ z t, p.Executes x r z t ∧ t ≤ emitCost w P x.length ∧ z.head = r.head ∧
      z.reversed = (pairCode w uv).reverse ++ r.reversed ∧
      EmptyBank z (leftBank w) ∧ EmptyBank z (rightBank w) ∧
      (∀ j, j ∉ leftBank w → j ∉ rightBank w → j ≠ slot w 10 →
        j ≠ slot w 11 → j ≠ slot w 12 → z.stack j = r.stack j)

private theorem emitExecution_exists (he : DenseEmitArray.EmitterExists)
    (hc : DenseEmitArray.ClearBankExists) (w : ℕ) :
    ∃ p P, EmitExecution w p P := by
  obtain ⟨emit, P, hem⟩ := he _ _ _ _ _ _ _ (arrayLayout w)
  obtain ⟨clearL, hclearL⟩ := hc (leftBank w)
  obtain ⟨clearR, hclearR⟩ := hc (rightBank w)
  refine ⟨.seq emit (.seq clearL clearR), P, ?_⟩
  intro x r n uv hn ⟨hnr, hbound, hclean⟩ hu hv
  obtain ⟨s, ts, hs, ht, hhead, hout, _, hkeepBanks, hkeep⟩ :=
    hem x r n uv.1 uv.2 hnr hbound hclean hu hv
  have hleft := hu.congr (fun j hj => hkeepBanks j (List.mem_append_left _ hj))
  have hright := hv.congr (fun j hj => hkeepBanks j (List.mem_append_right _ hj))
  obtain ⟨u, tu, hu, htu, hul, huh, huo, hframeL⟩ :=
    hclearL x s n hleft.stack_length
  have hright' := hright.congr (fun j hj =>
    hframeL j (bank_disjoint w (show (4 : Fin 5) ≠ 3 by decide) j hj))
  obtain ⟨z, tz, hz, htz, hzr, hzh, hzo, hframeR⟩ :=
    hclearR x u n hright'.stack_length
  have hcost : P.eval n ≤ P.eval x.length := eval_monotone P hn
  have hclearCost : w * (2 * n + 1) + 1 ≤ w * (2 * x.length + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left w (by omega)) 1
  simp only [bank_length] at htu htz
  refine ⟨z, ts + (tu + tz), .seq hs (.seq hu hz), ?_, hzh.trans (huh.trans hhead),
    ?_, ?_, hzr, ?_⟩
  · unfold emitCost
    omega
  · rw [hzo, huo, hout]
    simp [levels, pairCode, pairCoefficients]
  · intro j hj
    exact (hframeR j (bank_disjoint w (show (3 : Fin 5) ≠ 4 by decide) j hj)).trans (hul j hj)
  · intro j hl hr h10 h11 h12
    exact (hframeR j hr).trans ((hframeL j hl).trans (hkeep j h10 h11 h12))

private def sidePair (w n : ℕ) : Parser (WordData n × WordData n) :=
  readPair (readBoundedWord n w) (readBoundedWord n w)

private theorem sidePair_code {w n : ℕ} (u v : WordData n) (tail : Bits)
    (hu : WordDefs.length u.value ≤ w) (hv : WordDefs.length v.value ≤ w) :
    sidePair w n ((encodeWord u ++ encodeWord v) ++ tail) = some ((u, v), tail) := by
  simp [sidePair, readPair, List.append_assoc, readBoundedWord_code _ _ hu,
    readBoundedWord_code _ _ hv]

private def pairCost (w CL CR : ℕ) (P : Polynomial ℕ) (L : ℕ) : ℕ :=
  CL * (L + 1)^3 + CR * (L + 1)^3 + emitCost w P L + 4

private def PairExecution (w : ℕ) (p : Program (RegisterCount w)) (CL CR : ℕ)
    (P : Polynomial ℕ) : Prop :=
  ∀ (x pre suffix : Bits) (r : Registers (RegisterCount w)) (n : ℕ),
    x = pre ++ suffix → r.head = pre.length → 0 < n → n ≤ x.length → PairReady w n r →
    ∃ z t, p.Executes x r z t ∧ t ≤ pairCost w CL CR P x.length ∧
      z.stack (slot w 16) = r.stack (slot w 16) ∧ z.stack (slot w 17) = r.stack (slot w 17) ∧
      match sidePair w n suffix with
      | none => topBit z (slot w 2) = false
      | some (uv, rest) =>
        ∃ part, part ≠ [] ∧ suffix = part ++ rest ∧ z.head = (pre ++ part).length ∧
          topBit z (slot w 2) = true ∧ PairReady w n z ∧
          z.reversed = (pairCode w uv).reverse ++ r.reversed

private theorem pairExecution {w CL CR : ℕ} {P : Polynomial ℕ}
    {readL readR emit : Program (RegisterCount w)}
    (hL : BankExecution w 3 readL CL) (hR : BankExecution w 4 readR CR)
    (hE : EmitExecution w emit P) :
    PairExecution w (.seq readL (whenFlag (slot w 2)
      (.seq readR (whenFlag (slot w 2) emit)))) CL CR P := by
  intro x pre suffix r n hx hh hn hnL hready
  obtain ⟨s, t, hs, ht, hso, hs16, hs17, hLout⟩ :=
    hL x pre suffix r n hx hh hn hnL hready.reader (hready.bank 3)
  cases hreadL : readBoundedWord n w suffix with
  | none =>
    rw [hreadL] at hLout
    refine ⟨s, t + 2, .seq hs (whenFlag_stops _ _ _ hLout), ?_, hs16, hs17, ?_⟩
    · unfold pairCost
      omega
    · simpa [sidePair, readPair, hreadL] using hLout
  | some data =>
    obtain ⟨u, rest⟩ := data
    rw [hreadL] at hLout
    obtain ⟨hune, husplit, hsh, hsf, hsu, hkeepL⟩ := hLout
    let pre' := pre ++ encodeWord u
    have hx' : x = pre' ++ rest := by rw [hx, husplit, List.append_assoc]
    have hfixed (i : Fin 19) (hi : i ≠ 2) : s.stack (slot w i) = r.stack (slot w i) :=
      hkeepL _ (slot_notMem_bank _ _ _) (by simpa using hi)
    have hsReady : ReaderReady w n s := by
      obtain ⟨hm, h0, h1, h6, h4, h5⟩ := hready.reader
      exact ⟨(hfixed 3 (by decide)).trans hm, (hfixed 0 (by decide)).trans h0,
        (hfixed 1 (by decide)).trans h1, (hfixed 6 (by decide)).trans h6,
        (hfixed 4 (by decide)).trans h4, (hfixed 5 (by decide)).trans h5⟩
    have hsRight : EmptyBank s (rightBank w) := by
      intro j hj
      have hf : j ≠ slot w 2 := fun e => slot_notMem_bank w 2 4 (e ▸ hj)
      exact (hkeepL j (bank_disjoint w (show (4 : Fin 5) ≠ 3 by decide) j hj) hf).trans
        (hready.bank 4 j hj)
    obtain ⟨z, a, hz, ha, hzo, hz16, hz17, hRout⟩ :=
      hR x pre' rest s n hx' hsh hn hnL hsReady hsRight
    cases hreadR : readBoundedWord n w rest with
    | none =>
      rw [hreadR] at hRout
      refine ⟨z, t + (1 + (a + 2)), .seq hs (whenFlag_runs hsf
        (.seq hz (whenFlag_stops emit x z hRout))), ?_, hz16.trans hs16, hz17.trans hs17, ?_⟩
      · unfold pairCost
        omega
      · simpa [sidePair, readPair, hreadL, hreadR] using hRout
    | some data =>
      obtain ⟨v, tail⟩ := data
      rw [hreadR] at hRout
      obtain ⟨_, hsplit, hzh, hzf, hzv, hkeepR⟩ := hRout
      have hkeep (j : Fin (RegisterCount w)) (hl : j ∉ leftBank w)
          (hr : j ∉ rightBank w) (hf : j ≠ slot w 2) : z.stack j = r.stack j :=
        (hkeepR j hr hf).trans (hkeepL j hl hf)
      have hfix (i : Fin 19) (hi : i ≠ 2) : z.stack (slot w i) = r.stack (slot w i) :=
        hkeep _ (slot_notMem_bank _ _ _) (slot_notMem_bank _ _ _) (by simpa using hi)
      have hloadL := Loaded.congr (show Loaded s 3 u from hsu) fun j hj =>
        hkeepR j (bank_disjoint w (show (3 : Fin 5) ≠ 4 by decide) j hj)
          (fun e => slot_notMem_bank w 2 3 (e ▸ hj))
      have harray : ArrayReady w n z := by
        have hclean := hready.clean
        obtain ⟨hc7, hc8, hc9, hc15, hcl, hct⟩ := hclean
        have hn' : r.stack (slot w 13) = List.replicate n true := by
          simpa (config := {decide := true}) [seedStack] using hready.fixed 13 (by decide)
        have hnplus : r.stack (slot w 14) = List.replicate (n + 1) true := by
          simpa (config := {decide := true}) [seedStack] using hready.fixed 14 (by decide)
        refine ⟨(hfix 13 (by decide)).trans hn', (hfix 14 (by decide)).trans hnplus,
          (hfix 7 (by decide)).trans hc7, (hfix 8 (by decide)).trans hc8,
          (hfix 9 (by decide)).trans hc9, (hfix 15 (by decide)).trans hc15, ?_, ?_⟩
        · intro j hj
          have hf : j ≠ slot w 2 := by
            obtain ⟨i, hi | hi⟩ := mem_loopSlots hj <;> rw [hi] <;> exact varying_ne_slot
          exact (hkeep j (loopSlots_disjoint w (a := 3) (by decide) (by decide) j hj)
            (loopSlots_disjoint w (a := 4) (by decide) (by decide) j hj) hf).trans (hcl j hj)
        · intro j hj
          exact (hkeep j (bank_disjoint w (show (2 : Fin 5) ≠ 3 by decide) j hj)
            (bank_disjoint w (show (2 : Fin 5) ≠ 4 by decide) j hj)
            (fun e => slot_notMem_bank w 2 2 (e ▸ hj))).trans (hct j hj)
      obtain ⟨q, b, hq, hb, hqh, hqo, hleft, hright, hkeepE⟩ :=
        hE x z n (u, v) hnL harray hloadL hzv
      have hEfixed (i : Fin 19) (h10 : i ≠ 10) (h11 : i ≠ 11) (h12 : i ≠ 12) :
          q.stack (slot w i) = z.stack (slot w i) :=
        hkeepE _ (slot_notMem_bank _ _ _) (slot_notMem_bank _ _ _)
          (by simpa using h10) (by simpa using h11) (by simpa using h12)
      have hqf : topBit q (slot w 2) = true := by
        unfold topBit
        rwa [hEfixed 2 (by decide) (by decide) (by decide)]
      have hqReady : PairReady w n q := by
        intro j hj
        by_cases hl : j ∈ leftBank w
        · exact (hleft j hl).trans ((hready.bank 3 j hl).symm.trans
            (hready j hj))
        by_cases hr : j ∈ rightBank w
        · exact (hright j hr).trans ((hready.bank 4 j hr).symm.trans
            (hready j hj))
        have hnflags : j ≠ slot w 2 ∧ j ≠ slot w 10 ∧ j ≠ slot w 11 ∧
            j ≠ slot w 12 ∧ j ≠ slot w 16 := by simpa [variableStacks] using hj
        exact (hkeepE j hl hr hnflags.2.1 hnflags.2.2.1 hnflags.2.2.2.1).trans
          ((hkeep j hl hr hnflags.1).trans (hready j hj))
      refine ⟨q, t + (1 + (a + (1 + b))),
        .seq hs (whenFlag_runs hsf (.seq hz (whenFlag_runs hzf hq))), ?_,
        (hEfixed 16 (by decide) (by decide) (by decide)).trans (hz16.trans hs16),
        (hEfixed 17 (by decide) (by decide) (by decide)).trans (hz17.trans hs17), ?_⟩
      · unfold pairCost
        omega
      · have hd : sidePair w n suffix = some ((u, v), tail) := by
          simp [sidePair, readPair, hreadL, hreadR]
        rw [hd]
        refine ⟨encodeWord u ++ encodeWord v, by simp [hune], ?_, ?_, hqf, hqReady, ?_⟩
        · rw [husplit, hsplit, List.append_assoc]
        · simpa [pre', List.append_assoc] using hqh.trans hzh
        · rw [hqo, hzo, hso]

end EmitPairs

section Headers

/-- Print a framed copy of a little-endian binary counter. -/
private def emitHeader (w : ℕ) : Program (RegisterCount w) :=
  .seq (copyStack (slot w 16) (slot w 18) (slot w 17))
    (.seq (transferStack (slot w 18) (slot w 17))
      (.seq (prependFrame (slot w 17) (slot w 18)) (emitStack (slot w 18))))

private theorem emitHeader_executes (w : ℕ) (x : Bits) (r : Registers (RegisterCount w))
    (n : ℕ) (hn : r.stack (slot w 16) = n.bits) (hs : r.stack (slot w 17) = [])
    (hb : r.stack (slot w 18) = []) :
    (emitHeader w).Executes x r {r with reversed := (encodeNat n).reverse ++ r.reversed}
      (13 * n.bits.length + 8) := by
  let c := slot w 16
  let s := slot w 17
  let b := slot w 18
  have hcb : c ≠ b := by simp [c, b]
  have hcs : c ≠ s := by simp [c, s]
  have hbs : b ≠ s := by simp [b, s]
  have hc' : r.stack c = n.bits := hn
  have hs' : r.stack s = [] := hs
  have hb' : r.stack b = [] := hb
  let r₁ := putStack r b n.bits
  have h₁ : (copyStack c b s).Executes x r r₁ (4 * n.bits.length + 2) := by
    simpa only [r₁, hc', hb', List.append_nil] using copyStack_executes x r c b s hcb hcs hbs hs
  let r₂ := putStack (putStack r₁ b []) s n.bits.reverse
  have h₂ : (transferStack b s).Executes x r₁ r₂ (2 * n.bits.length + 1) := by
    simpa [r₂, r₁, putStack, Function.update_of_ne hbs.symm, hs'] using
      JointGeometry.Transducers.transferStack_correct x b s r₁ hbs
  let r₃ := putStack (putStack r₂ s []) b (encodeNat n)
  have h₃ : (prependFrame s b).Executes x r₂ r₃ (3 * n.bits.length + 2) := by
    simpa [r₃, r₂, encodeNat, putStack, Function.update_of_ne hbs] using
      prependFrame_executes x r₂ s b hbs.symm
  have h₄ : (emitStack b).Executes x r₃
      {r with reversed := (encodeNat n).reverse ++ r.reversed} (2 * (encodeNat n).length + 1) := by
    have hh := JointGeometry.Transducers.emitStack_correct x b r₃
    have hr₃ : r₃.stack b = encodeNat n := putStack_same _ _ _
    have hstack : Function.update r₃.stack b [] = r.stack := by
      funext j
      by_cases hj : j = b
      · subst j
        simp [hb']
      by_cases hj' : j = s
      · subst j
        simp [r₃, r₂, r₁, putStack, hs', hbs.symm]
      · simp [r₃, r₂, r₁, putStack, hj, hj']
    have hhead : r₃.head = r.head := rfl
    have hout : r₃.reversed = r.reversed := rfl
    simpa only [hr₃, hstack, hhead, hout] using hh
  have ht : (4 * n.bits.length + 2) + ((2 * n.bits.length + 1) +
      ((3 * n.bits.length + 2) + (2 * (encodeNat n).length + 1))) = 13 * n.bits.length + 8 := by
    rw [JointGeometry.BinaryModel.encodeNat_length, Nat.size_eq_bits_len]
    omega
  rw [← ht]
  exact .seq h₁ (.seq h₂ (.seq h₃ h₄))

private def scanHeader (w : ℕ) : Program (RegisterCount w) :=
  .seq (scanNatBits (slot w 17) (slot w 16) (slot w 2)) (whenFlag (slot w 2) (emitHeader w))

private def headerCost (L : ℕ) : ℕ := 17 * L + 18

private theorem scanHeader_executes (w : ℕ) (x pre suffix : Bits) (r : Registers (RegisterCount w))
    (n : ℕ) (hx : x = pre ++ suffix) (hh : r.head = pre.length)
    (hr : PairReady w n r) (hc : r.stack (slot w 16) = []) :
    ∃ z t, (scanHeader w).Executes x r z t ∧ t ≤ headerCost x.length ∧
      match readNat suffix with
      | none => topBit z (slot w 2) = false
      | some (value, tail) =>
        suffix = encodeNat value ++ tail ∧ z.head = (pre ++ encodeNat value).length ∧
        PairReady w n z ∧ z.stack (slot w 16) = value.bits ∧ value.bits.length ≤ x.length ∧
        topBit z (slot w 2) = true ∧ z.reversed = (encodeNat value).reverse ++ r.reversed := by
  subst x
  have hs17 : r.stack (slot w 17) = [] := by
    simpa (config := {decide := true}) [seedStack] using hr.fixed 17 (by decide)
  have hs18 : r.stack (slot w 18) = [] := by
    simpa (config := {decide := true}) [seedStack] using hr.fixed 18 (by decide)
  obtain ⟨s, t, hs, ht, hs17', hf, hj, ho, hkeep, hread⟩ :=
    scanNatBits_executes (slot w 17) (slot w 16) (slot w 2) (by simp) (by simp) (by simp)
      suffix pre r hh hs17 hc
  have hl : suffix.length ≤ (pre ++ suffix).length := by simp
  cases hd : readNat suffix with
  | none =>
    have hflag : topBit s (slot w 2) = false := by
      unfold topBit
      rw [hf, hd]
      rfl
    exact ⟨s, t + 2, .seq hs (whenFlag_stops (emitHeader w) _ s hflag),
      by unfold headerCost; omega, hflag⟩
  | some data =>
    obtain ⟨m, tail⟩ := data
    obtain ⟨hc, hhead⟩ := hread _ _ hd
    have hflag : topBit s (slot w 2) = true := by
      unfold topBit
      rw [hf, hd]
      rfl
    have hs18' := (hkeep (slot w 18) (by simp) (by simp) (by simp)).trans hs18
    have he := emitHeader_executes w (pre ++ suffix) s m hc hs17' hs18'
    have hsize : m.bits.length ≤ suffix.length := hc ▸ hj
    refine ⟨_, t + (1 + (13 * m.bits.length + 8)), .seq hs (whenFlag_runs hflag he),
      by unfold headerCost; omega, nat_read_inverse _ _ _ hd, ?_, ?_, hc,
      le_trans hsize hl, hflag, by rw [ho]⟩
    · simpa [hh, List.length_append, Nat.cast_add] using hhead
    · intro j h
      have hcount : j ≠ slot w 16 := fun e => h (by simp [e, variableStacks])
      have hflag : j ≠ slot w 2 := fun e => h (by simp [e, variableStacks])
      by_cases e : j = slot w 17
      · subst j
        exact hs17'.trans (hs17.symm.trans (hr _ h))
      exact (hkeep j e hcount hflag).trans (hr j h)

end Headers

section RuleLoop

private noncomputable def appendPair {n : ℕ} (w : ℕ) (out : Bits) (uv : WordData n × WordData n) :
    Bits := (pairCode w uv).reverse ++ out

private theorem fold_pairCodes {n : ℕ} (w : ℕ) (rules : List (WordData n × WordData n))
    (out : Bits) :
    rules.foldl (appendPair w) out = (rules.flatMap (pairCode w)).reverse ++ out := by
  induction rules generalizing out with
  | nil => rfl
  | cons uv rules ih => simp [ih, appendPair, List.reverse_append, List.append_assoc]

private def rulesAndQuery {w : ℕ} (pair : Program (RegisterCount w)) : Program (RegisterCount w) :=
  .seq (readCounted (slot w 16) (slot w 17) (slot w 2) pair) (whenFlag (slot w 2) pair)

private def rulesCost (w CL CR : ℕ) (P : Polynomial ℕ) (L : ℕ) : ℕ :=
  (L + 1) * (4 * L + 6 + pairCost w CL CR P L) + 1 + (2 + pairCost w CL CR P L)

private theorem rulesAndQuery_executes {w CL CR : ℕ} {P : Polynomial ℕ}
    {pair : Program (RegisterCount w)} (hpair : PairExecution w pair CL CR P)
    (x pre suffix : Bits) (r : Registers (RegisterCount w)) (n count : ℕ)
    (hx : x = pre ++ suffix) (hh : r.head = pre.length) (hn : 0 < n) (hnL : n ≤ x.length)
    (hc : r.stack (slot w 16) = count.bits) (hwidth : count.bits.length ≤ x.length)
    (hf : topBit r (slot w 2) = true) (hr : PairReady w n r) :
    ∃ z t, (rulesAndQuery pair).Executes x r z t ∧ t ≤ rulesCost w CL CR P x.length ∧
      ∀ rules tail uv rest, readItems (sidePair w n) count suffix = some (rules, tail) →
        sidePair w n tail = some (uv, rest) →
        z.reversed = ((rules.flatMap (pairCode w)) ++ pairCode w uv).reverse ++ r.reversed := by
  let repr (out : Bits) (s : Registers (RegisterCount w)) : Prop :=
    PairReady w n s ∧ s.reversed = out
  have hscratch : r.stack (slot w 17) = [] := by
    simpa (config := {decide := true}) [seedStack] using hr.fixed 17 (by decide)
  have hrepr : ∀ out s bs, repr out s → repr out (putStack s (slot w 16) bs) := by
    rintro out s bs ⟨hs, ho⟩
    refine ⟨?_, ho⟩
    intro j hj
    exact (putStack_other _ _ _ _ (fun e => hj (by simp [e, variableStacks]))).trans (hs j hj)
  have hitem : ItemExecution x (slot w 16) (slot w 17) (slot w 2) pair
      (pairCost w CL CR P x.length) (fun _ => sidePair w n) (appendPair w) repr := by
    intro pre' suffix' s out he hhead hrepr' hclean _
    obtain ⟨z, t, hz, ht, hc', hs', hout⟩ := hpair x pre' suffix' s n he hhead hn hnL hrepr'.1
    refine ⟨z, t, hz, ht, hc', hs'.trans hclean, ?_⟩
    cases hp : sidePair w n suffix' with
    | none => simpa only [hp] using hout
    | some result =>
      obtain ⟨uv, rest⟩ := result
      rw [hp] at hout
      obtain ⟨part, hne, hsplit, hzhead, hzflag, hzready, ho⟩ := hout
      simp only [hp]
      exact ⟨part, hne, hsplit, hzhead, hzflag, hzready, ho.trans
        (congrArg ((pairCode w uv).reverse ++ ·) hrepr'.2)⟩
  obtain ⟨s, t, hs, ht, hout⟩ :=
    readCounted_executes x (slot w 16) (slot w 17) (slot w 2) (by simp) (by simp)
      pair (pairCost w CL CR P x.length) x.length (fun _ => sidePair w n) (appendPair w) repr
      hrepr hitem suffix pre r r.reversed count hx hh ⟨hr, rfl⟩ hscratch hf hc hwidth
  simp only [readStateItems_const] at hout
  have hbase : t ≤ (x.length + 1) * (4 * x.length + 6 + pairCost w CL CR P x.length) + 1 := by
    have hlen : suffix.length ≤ x.length := by rw [hx]; simp
    exact ht.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hlen 1)) 1)
  cases hd : readItems (sidePair w n) count suffix with
  | none =>
    rw [hd] at hout
    exact ⟨s, t + 2, .seq hs (whenFlag_stops pair x s hout), by unfold rulesCost; omega,
      fun _ _ _ _ h _ => by contradiction⟩
  | some data =>
    obtain ⟨rules, tail⟩ := data
    rw [hd] at hout
    obtain ⟨part, hsplit, hhead, hsf, _, _, hrules, hsout⟩ := hout
    have hx' : x = (pre ++ part) ++ tail := by rw [hx, hsplit, List.append_assoc]
    obtain ⟨z, a, hz, ha, _, _, hquery⟩ := hpair x (pre ++ part) tail s n hx' hhead hn hnL hrules
    refine ⟨z, t + (1 + a), .seq hs (whenFlag_runs hsf hz), by unfold rulesCost; omega, ?_⟩
    intro rules' tail' uv rest h hd'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [hd'] at hquery
    obtain ⟨_, _, _, _, _, _, hzout⟩ := hquery
    rw [hzout, hsout, fold_pairCodes, List.reverse_append, List.append_assoc]

end RuleLoop

section PrinterBody

private def printerBody {w : ℕ} (pair : Program (RegisterCount w)) : Program (RegisterCount w) :=
  .seq (scanHeader w) (whenFlag (slot w 2)
    (.seq (clearStack (slot w 16))
      (.seq (scanHeader w) (whenFlag (slot w 2) (rulesAndQuery pair)))))

private def bodyCost (w CL CR : ℕ) (P : Polynomial ℕ) (L : ℕ) : ℕ :=
  2 * headerCost L + (2 * L + 1) + rulesCost w CL CR P L + 4

private theorem printerBody_executes {w CL CR : ℕ} {P : Polynomial ℕ}
    {pair : Program (RegisterCount w)} (hpair : PairExecution w pair CL CR P)
    (x pre suffix : Bits) (r : Registers (RegisterCount w)) (n : ℕ)
    (hx : x = pre ++ suffix) (hh : r.head = pre.length) (hn : 0 < n) (hnL : n ≤ x.length)
    (hr : PairReady w n r) (hc : r.stack (slot w 16) = []) :
    ∃ z t, (printerBody pair).Executes x r z t ∧ t ≤ bodyCost w CL CR P x.length ∧
      ∀ arity mid count afterCount rules tail uv rest,
        readNat suffix = some (arity, mid) → readNat mid = some (count, afterCount) →
        readItems (sidePair w n) count afterCount = some (rules, tail) →
        sidePair w n tail = some (uv, rest) →
        z.reversed =
          (encodeNat arity ++ encodeNat count ++ rules.flatMap (pairCode w) ++
            pairCode w uv).reverse ++ r.reversed := by
  obtain ⟨s, t, hs, ht, hscan⟩ := scanHeader_executes w x pre suffix r n hx hh hr hc
  cases hd : readNat suffix with
  | none =>
    rw [hd] at hscan
    exact ⟨s, t + 2, .seq hs (whenFlag_stops _ _ _ hscan), by unfold bodyCost; omega,
      fun _ _ _ _ _ _ _ _ h _ _ _ => by contradiction⟩
  | some data =>
    obtain ⟨arity, mid⟩ := data
    rw [hd] at hscan
    obtain ⟨hsplit, hsh, hsr, hsc, hscsize, hsf, hso⟩ := hscan
    let s₁ := putStack s (slot w 16) []
    have hs₁ := clearStack_executes x s (slot w 16)
    have hs₁r : PairReady w n s₁ := by
      intro j hj
      exact (putStack_other _ _ _ _ (fun e => hj (by simp [e, variableStacks]))).trans (hsr j hj)
    let pre₁ := pre ++ encodeNat arity
    have hx₁ : x = pre₁ ++ mid := by rw [hx, hsplit, List.append_assoc]
    obtain ⟨a, u, ha, hu, hcount⟩ :=
      scanHeader_executes w x pre₁ mid s₁ n hx₁ hsh hs₁r (putStack_same _ _ _)
    cases hd' : readNat mid with
    | none =>
      rw [hd'] at hcount
      refine ⟨a, t + (1 + ((2 * (s.stack (slot w 16)).length + 1) + (u + 2))),
        .seq hs (whenFlag_runs hsf (.seq hs₁ (.seq ha (whenFlag_stops _ _ _ hcount)))),
        ?_, ?_⟩
      · rw [hsc]
        unfold bodyCost
        omega
      · intro arity' mid' count afterCount rules tail uv rest h h' _ _
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hd'] at h'
        contradiction
    | some data =>
      obtain ⟨count, afterCount⟩ := data
      rw [hd'] at hcount
      obtain ⟨hasplit, hah, har, hac, haw, haf, hao⟩ := hcount
      let pre₂ := pre₁ ++ encodeNat count
      have hx₂ : x = pre₂ ++ afterCount := by
        rw [hx₁, hasplit]
        simp [pre₂, List.append_assoc]
      obtain ⟨z, b, hz, hb, hout⟩ :=
        rulesAndQuery_executes hpair x pre₂ afterCount a n count hx₂ hah hn hnL hac haw haf har
      refine ⟨z, t + (1 + ((2 * (s.stack (slot w 16)).length + 1) + (u + (1 + b)))),
        .seq hs (whenFlag_runs hsf (.seq hs₁ (.seq ha (whenFlag_runs haf hz)))), ?_, ?_⟩
      · rw [hsc]
        unfold bodyCost
        omega
      · intro arity' mid' count' afterCount' rules tail uv rest h h' hrules hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hd'] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        have hs₁o : s₁.reversed = s.reversed := rfl
        rw [hout _ _ _ _ hrules hq, hao, hs₁o, hso]
        simp [List.reverse_append, List.append_assoc]

end PrinterBody

section CanonicalInput

private theorem rule_lengths {b : ReplacementInput} {d : ℕ} (h : b.HasBoundedSides d)
    (uv : WordData b.arity × WordData b.arity) (huv : uv ∈ b.rules) :
    WordDefs.length uv.1.value ≤ max d 1 ∧ WordDefs.length uv.2.value ≤ max d 1 := by
  have hm : (uv.1.value, uv.2.value) ∈ b.ruleValues := by
    exact List.mem_map.mpr ⟨uv, huv, by cases uv; rfl⟩
  exact ⟨(h.1 _ hm).1.trans (le_max_left _ _), (h.1 _ hm).2.trans (le_max_left _ _)⟩

private theorem positive_arity {b : ReplacementInput} {d : ℕ} (h : b.HasBoundedSides d) :
    0 < b.arity := by
  cases hb : b.left with
  | nil =>
    have hl := h.2.1
    simp [hb, WordData.value, WordDefs.length] at hl
  | cons ie rest => exact Nat.zero_lt_of_lt ie.1.isLt

private theorem readRuleCodes {w n : ℕ} (rules : List (WordData n × WordData n)) (tail : Bits)
    (hc : ∀ uv ∈ rules, WordDefs.length uv.1.value ≤ w ∧ WordDefs.length uv.2.value ≤ w) :
    readItems (sidePair w n) rules.length
      (rules.flatMap (encodePair encodeWord encodeWord) ++ tail) = some (rules, tail) := by
  induction rules with
  | nil => rfl
  | cons uv rules ih =>
    have huv := hc uv (by simp)
    have hrest := ih (fun v hv => hc v (List.mem_cons_of_mem _ hv))
    have he := sidePair_code uv.1 uv.2
      (rules.flatMap (encodePair encodeWord encodeWord) ++ tail) huv.1 huv.2
    simp [List.append_assoc] at he
    simp [readItems, encodePair, List.append_assoc, he, hrest]

private theorem canonical_prefix (n : ℕ) (tail : Bits) :
    leadingOnes (List.replicate n true ++ false :: tail) = n ∧
    afterLeadingOnes (List.replicate n true ++ false :: tail) = false :: tail := by
  induction n with
  | zero => simp [leadingOnes, afterLeadingOnes]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    constructor
    · simpa only [List.replicate_succ, List.cons_append, leadingOnes, List.takeWhile_cons,
        id_eq, ite_true, List.length_cons] using congrArg Nat.succ h₁
    · simpa only [List.replicate_succ, List.cons_append, afterLeadingOnes, List.dropWhile_cons,
        id_eq, ite_true] using h₂

end CanonicalInput

section UnaryArity

private def arityTargets (w : ℕ) (j : Fin (RegisterCount w)) : Bool :=
  j == slot w 3 || j == slot w 13 || j == slot w 14

private def positivePrefix (w : ℕ) (v : View (RegisterCount w)) : Bool :=
  v.1 == some false && (v.2 (slot w 13)).isSome

/-- Consume the delimiter and adjust two of the unary stacks to n-1 and n+1. -/
private def prepareArity (w : ℕ) : Program (RegisterCount w) :=
  scanEdit (fun j =>
    if j = slot w 3 then .pop else if j = slot w 14 then .push true else .keep) .right

private def prefixState (w n : ℕ) : Registers (RegisterCount w) :=
  counted (arityTargets w) (Registers.empty _) n

private theorem prefixTest (w : ℕ) (x : Bits) :
    positivePrefix w ((prefixState w (leadingOnes x)).view x) =
      ((afterLeadingOnes x).head? == some false && decide (0 < leadingOnes x)) := by
  have h := scanUnaryPrefix_view (arityTargets w) [] x (Registers.empty _) rfl
  change ((prefixState w (leadingOnes x)).view x).1 = _ at h
  rw [positivePrefix, h]
  simp only [Registers.view, prefixState, counted, arityTargets, Registers.empty, beq_self_eq_true,
    Bool.or_true, List.append_nil]
  by_cases hz : leadingOnes x = 0 <;> simp [hz, Nat.pos_iff_ne_zero]

private def prepared (w n : ℕ) : Registers (RegisterCount w) :=
  ⟨((List.replicate n true ++ [false]).length : ℤ), seedStack w n, []⟩

private theorem prepareArity_executes (w : ℕ) (x : Bits) (n : ℕ) :
    (prepareArity w).Executes x (prefixState w n) (prepared w n) 1 := by
  have h := Program.Executes.edit (input := x)
    (fun _ => ⟨fun j => if j = slot w 3 then .pop else if j = slot w 14 then .push true else .keep,
      .right, none⟩) (prefixState w n)
  change (prepareArity w).Executes x (prefixState w n) _ 1 at h
  convert h using 1
  simp only [Edit.apply, prefixState, counted, Registers.empty,
    prepared, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    zero_add, Nat.cast_add, Nat.cast_one, Move.offset, Option.elim_none]
  congr 1
  funext j
  by_cases h3 : j = slot w 3
  · subst j
    simp [seedStack, arityTargets, StackChange.apply]
  by_cases h13 : j = slot w 13
  · subst j
    simp (config := {decide := true}) [seedStack, arityTargets, StackChange.apply, h3]
  by_cases h14 : j = slot w 14
  · subst j
    simp (config := {decide := true}) [seedStack, arityTargets, StackChange.apply, h3, h13,
      List.replicate_succ]
  · simp [seedStack, arityTargets, StackChange.apply, h3, h13, h14]

private def densePrinter {w : ℕ} (pair : Program (RegisterCount w)) : Program (RegisterCount w) :=
  .seq (scanUnaryPrefix (arityTargets w))
    (.branch (positivePrefix w) (.seq (prepareArity w) (printerBody pair)) idle)

private def printerCost (w CL CR : ℕ) (P : Polynomial ℕ) (L : ℕ) : ℕ :=
  2 * L + 3 + bodyCost w CL CR P L

private theorem densePrinter_executes {d CL CR : ℕ} {P : Polynomial ℕ}
    {pair : Program (RegisterCount (max d 1))}
    (hpair : PairExecution (max d 1) pair CL CR P) (x : Bits) :
    ∃ z t, (densePrinter pair).Executes x (Registers.empty _) z t ∧
      t ≤ printerCost (max d 1) CL CR P x.length ∧
      (x = [] → z.reversed = []) ∧
      ∀ b : ReplacementInput, x = withUnaryArity b → b.HasBoundedSides d →
        z.reversed = (denseEncode b.arity
          (b.rules.map (pairCoefficients (max d 1)))
          (pairCoefficients (max d 1) (b.left, b.right))).reverse := by
  let w := max d 1
  let n := leadingOnes x
  let s := prefixState w n
  have hs : (scanUnaryPrefix (arityTargets w)).Executes x (Registers.empty _) s (2 * n + 1) :=
    scanUnaryPrefix_executes (arityTargets w) [] x (Registers.empty _) rfl
  have hnL : n ≤ x.length := leadingOnes_le x
  cases ht : positivePrefix w (s.view x) with
  | false =>
    refine ⟨s, (2 * n + 1) + (1 + 1), .seq hs (.no ht (idle_executes x s)),
      by unfold printerCost; omega, fun _ => rfl, ?_⟩
    intro b hx hb
    have hx' : x = List.replicate b.arity true ++ false :: encodeReplacement b := by
      simpa [Specs.JointGeometry.ReplacementReduction.withUnaryArity, List.append_assoc] using hx
    have hp := canonical_prefix b.arity (encodeReplacement b)
    have htest : positivePrefix w (s.view x) = true := by
      change positivePrefix w ((prefixState w (leadingOnes x)).view x) = true
      rw [prefixTest, hx', hp.1, hp.2]
      simp [positive_arity hb]
    rw [ht] at htest
    contradiction
  | true =>
    have htest := prefixTest w x
    change positivePrefix w (s.view x) = _ at htest
    rw [ht] at htest
    obtain ⟨tail, htail⟩ : ∃ tail, afterLeadingOnes x = false :: tail := by
      rcases afterLeadingOnes_delimiter x with hz | hs'
      · simp [hz] at htest
      · exact hs'
    have hn : 0 < n := by simpa [htail] using htest.symm
    let pre := List.replicate n true ++ [false]
    have hx : x = pre ++ tail := by
      have he := (unaryPrefix_split x).symm
      rw [htail] at he
      simpa [pre, n, List.append_assoc] using he
    have hp : (prepareArity w).Executes x s (prepared w n) 1 := prepareArity_executes w x n
    have hready : PairReady w n (prepared w n) := fun _ _ => rfl
    have hempty : (prepared w n).stack (slot w 16) = [] := by
      simp (config := {decide := true}) [prepared, seedStack]
    obtain ⟨z, t, hz, htime, hout⟩ :=
      printerBody_executes hpair x pre tail (prepared w n) n hx rfl hn hnL hready hempty
    refine ⟨z, (2 * n + 1) + (1 + (1 + t)), .seq hs (.yes ht (.seq hp hz)),
      by unfold printerCost; omega, ?_, ?_⟩
    · intro h
      rw [h] at hnL
      simp at hnL
      omega
    · intro b hbx hb
      have hx' : x = List.replicate b.arity true ++ false :: encodeReplacement b := by
        simpa [Specs.JointGeometry.ReplacementReduction.withUnaryArity, List.append_assoc] using hbx
      have hc := canonical_prefix b.arity (encodeReplacement b)
      have hnb : n = b.arity := by change leadingOnes x = _; rw [hx', hc.1]
      have htb : tail = encodeReplacement b := by
        have he := htail
        rw [hx', hc.2] at he
        exact (List.cons.inj he).2.symm
      rw [hnb, htb] at hout
      let q := encodeWord b.left ++ encodeWord b.right
      let rulesBits := b.rules.flatMap (encodePair encodeWord encodeWord) ++ q
      let mid := encodeNat b.rules.length ++ rulesBits
      have h₁ : readNat (encodeReplacement b) = some (b.arity, mid) := by
        have he : encodeReplacement b = encodeNat b.arity ++ mid := by
          simp [encodeReplacement, encodeList, mid, rulesBits, q, List.append_assoc]
        rw [he]
        exact JointGeometry.BinaryModel.readNat_encodeNat _ _
      have h₂ : readNat mid = some (b.rules.length, rulesBits) :=
        JointGeometry.BinaryModel.readNat_encodeNat _ _
      have h₃ : readItems (sidePair w b.arity) b.rules.length rulesBits = some (b.rules, q) :=
        readRuleCodes _ _ (rule_lengths hb)
      have hleft : WordDefs.length b.left.value ≤ w := by
        rw [hb.2.1]
        exact le_max_right d 1
      have hright : WordDefs.length b.right.value ≤ w := by
        rw [hb.2.2]
        exact le_max_right d 1
      have h₄ : sidePair w b.arity q = some ((b.left, b.right), []) := by
        simpa [q] using sidePair_code b.left b.right [] hleft hright
      have ho := hout b.arity mid b.rules.length rulesBits b.rules q (b.left, b.right) []
        h₁ h₂ h₃ h₄
      have he : denseEncode b.arity (b.rules.map (pairCoefficients w))
          (pairCoefficients w (b.left, b.right)) =
          encodeNat b.arity ++ encodeNat b.rules.length ++ b.rules.flatMap (pairCode w) ++
            pairCode w (b.left, b.right) := by
        simp only [denseEncode, encodeList, List.length_map, List.flatMap_map, List.append_assoc]
        rfl
      rw [he]
      simpa only [prepared, List.append_nil] using ho

end UnaryArity

/-- Assemble the printer from the certified word reader and the two frozen array contracts. -/
theorem densePrint_time_conditional :
    DenseEmitArray.EmitterExists → DenseEmitArray.ClearBankExists → DensePrintTime := by
  intro emitter clear d
  let w := max d 1
  obtain ⟨readL, hL⟩ := reader_for_bank w 3
  obtain ⟨readR, hR⟩ := reader_for_bank w 4
  obtain ⟨CL, hL⟩ := bankExecution hL
  obtain ⟨CR, hR⟩ := bankExecution hR
  obtain ⟨emit, P, hE⟩ := emitExecution_exists emitter clear w
  let pair : Program (RegisterCount w) :=
    .seq readL (whenFlag (slot w 2) (.seq readR (whenFlag (slot w 2) emit)))
  have hp : PairExecution w pair CL CR P := pairExecution hL hR hE
  let X : Polynomial ℕ := Polynomial.X
  let header := 17 * X + 18
  let clearBoth := 2 * (Polynomial.C w * (2 * X + 1) + 1)
  let pairBound := Polynomial.C CL * (X + 1)^3 + Polynomial.C CR * (X + 1)^3 +
    (P + clearBoth) + 4
  let rulesBound := (X + 1) * (4 * X + 6 + pairBound) + 1 + (2 + pairBound)
  let bound := 2 * X + 3 + (2 * header + (2 * X + 1) + rulesBound + 4)
  have hbound (L : ℕ) : bound.eval L = printerCost w CL CR P L := by
    simp [bound, rulesBound, pairBound, clearBoth, header, X, printerCost, bodyCost,
      headerCost, rulesCost, pairCost, emitCost, two_mul, Nat.add_assoc]
  have total := densePrinter_executes (d := d) hp
  let result (x : Bits) : Registers (RegisterCount w) := Classical.choose (total x)
  let print (x : Bits) : Bits := (result x).reversed.reverse
  refine ⟨print, JointGeometry.Transducers.polynomialPrograms (densePrinter pair) print bound ?_,
    ?_, ?_⟩
  · intro x
    obtain ⟨t, ht, htime, _⟩ := Classical.choose_spec (total x)
    exact ⟨result x, t, by rwa [hbound], ht, rfl⟩
  · obtain ⟨_, _, _, hempty, _⟩ := Classical.choose_spec (total [])
    change (Classical.choose (total [])).reversed.reverse = []
    exact congrArg List.reverse (hempty rfl)
  · intro b hb
    obtain ⟨_, _, _, _, hvalid⟩ := Classical.choose_spec (total (withUnaryArity b))
    have hv := hvalid b rfl hb
    change (Classical.choose (total (withUnaryArity b))).reversed.reverse = _
    rw [hv, List.reverse_reverse]
    congr 1

end JointGeometry.ReplacementReduction

theorem _root_.«JointGeometry».«ReplacementReduction».«densePrint_time» : _root_.«Specs».«JointGeometry».«ReplacementReduction».«DensePrintTime» :=
  @_root_.«JointGeometry».«ReplacementReduction».«densePrint_time_conditional» (@_root_.«JointGeometry».«ReplacementReduction».«DensePrinting».«array_emitter_exists») (@_root_.«JointGeometry».«ReplacementReduction».«DensePrinting».«clear_bank_exists»)
