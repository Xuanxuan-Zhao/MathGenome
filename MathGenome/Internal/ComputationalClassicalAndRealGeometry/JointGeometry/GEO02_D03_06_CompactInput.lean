import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_CompactInput
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finsupp.Weight

namespace JointGeometry.ReplacementReduction

open Specs.JointGeometry.BinaryModel
open Specs.JointGeometry.Transducers
open Function (update)

abbrev compactInput := Specs.JointGeometry.ReplacementReduction.compactInput

open private putStack putStack_same putStack_other stack_edit pushBit pushBit_executes
  discardTop_executes samePrefix samePrefix_executes reportEmptyPair
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

private def takeStackBit {k : ℕ} (src dst : Fin k) : Program k :=
  .edit fun v => popPush src dst ((v.2 src).getD false)

private theorem takeStackBit_executes {k : ℕ} (x : Bits) (r : Registers k)
    (src dst : Fin k) (hne : src ≠ dst) (b : Bool) (bs : Bits)
    (h : r.stack src = b :: bs) :
    (takeStackBit src dst).Executes x r
      (putStack (putStack r src bs) dst (b :: r.stack dst)) 1 := by
  unfold takeStackBit
  have hv : (r.view x).2 src = some b := by simp [Registers.view, h]
  convert Program.Executes.edit (input := x) (fun v => popPush src dst ((v.2 src).getD false)) r using 1
  simp only [putStack, popPush, Edit.apply, Move.offset, Int.add_zero, Option.elim_none, hv,
    Option.getD_some]
  congr 1
  funext j
  by_cases hs : j = src
  · subst j
    simp [hne, h, StackChange.apply]
  by_cases hd : j = dst
  · subst j
    simp [hne.symm, StackChange.apply]
  · simp [hs, hd, StackChange.apply]

private def topTrue {k : ℕ} (i : Fin k) (v : View k) : Bool :=
  v.2 i == some true

/-- Pop a framed record from a work stack and accumulate its payload in reverse. -/
private def unframeLoop {k : ℕ} (src dst : Fin k) : Program k :=
  .loop (topTrue src) (.seq (discardTop src) (takeStackBit src dst))

private def unframeStack {k : ℕ} (src dst : Fin k) : Program k :=
  .seq (unframeLoop src dst) (discardTop src)

private theorem unframeLoop_executes {k : ℕ} (x : Bits) (r : Registers k)
    (src dst : Fin k) (hne : src ≠ dst) (payload rest : Bits)
    (h : r.stack src = frameBits payload ++ rest) :
    (unframeLoop src dst).Executes x r
      (putStack (putStack r src (false :: rest)) dst (payload.reverse ++ r.stack dst))
      (3 * payload.length + 1) := by
  induction payload generalizing r with
  | nil =>
    have he : r.stack src = false :: rest := by simpa [frameBits] using h
    have ht : topTrue src (r.view x) = false := by simp [topTrue, Registers.view, he]
    have hr : putStack (putStack r src (false :: rest)) dst (r.stack dst) = r := by
      simp only [putStack, ← he, Function.update_eq_self]
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add, hr, unframeLoop]
      using (Program.Executes.done (p := .seq (discardTop src) (takeStackBit src dst)) ht)
  | cons b bs ih =>
    have he : r.stack src = true :: b :: (frameBits bs ++ rest) := by simpa [frameBits] using h
    let s := putStack r src (b :: (frameBits bs ++ rest))
    let u := putStack (putStack s src (frameBits bs ++ rest)) dst (b :: s.stack dst)
    have hs : (discardTop src).Executes x r s 1 := by
      simpa [s, he] using discardTop_executes x r src
    have hu := takeStackBit_executes x s src dst hne b (frameBits bs ++ rest) (by simp [s, putStack])
    have hsrc : u.stack src = frameBits bs ++ rest := by simp [u, putStack, hne]
    have hdst : u.stack dst = b :: r.stack dst := by simp [u, s, putStack, hne.symm]
    have ht : topTrue src (r.view x) = true := by simp [topTrue, Registers.view, he]
    have hx := Program.Executes.next ht (Program.Executes.seq hs hu) (ih u hsrc)
    have hout :
        putStack (putStack u src (false :: rest)) dst (bs.reverse ++ u.stack dst) =
        putStack (putStack r src (false :: rest)) dst ((b :: bs).reverse ++ r.stack dst) := by
      rw [hdst, List.reverse_cons, List.append_assoc]
      simp only [List.singleton_append, u, s, putStack]
      congr 1
      funext i
      by_cases hin : i = src
      · subst i; simp [hne]
      by_cases hid : i = dst
      · subst i; simp
      · simp [hin, hid]
    rw [hout] at hx
    have htime : 1 + (1 + 1) + (3 * bs.length + 1) = 3 * (b :: bs).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [htime] at hx
    exact hx

private theorem unframeStack_executes {k : ℕ} (x : Bits) (r : Registers k)
    (src dst : Fin k) (hne : src ≠ dst) (payload rest : Bits)
    (h : r.stack src = frameBits payload ++ rest) :
    (unframeStack src dst).Executes x r
      (putStack (putStack r src rest) dst (payload.reverse ++ r.stack dst))
      (3 * payload.length + 2) := by
  let s := putStack (putStack r src (false :: rest)) dst (payload.reverse ++ r.stack dst)
  have hs : s.stack src = false :: rest := by simp [s, putStack, hne]
  have hx := Program.Executes.seq (unframeLoop_executes x r src dst hne payload rest h)
    (discardTop_executes x s src)
  have hout : putStack s src (s.stack src).tail =
      putStack (putStack r src rest) dst (payload.reverse ++ r.stack dst) := by
    simp only [s, putStack]
    congr 1
    funext i
    by_cases hin : i = src
    · subst i; simp [hne]
    by_cases hid : i = dst
    · subst i; simp [hne.symm]
    · simp [hin, hid]
  rw [hout] at hx
  exact hx

open private sameTop discardPair discardPair_executes
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_06_ValidateInput

private theorem commonPrefix_effect {k : ℕ} {x : Bits} (i j : Fin k)
    {r s : Registers k} {t : ℕ} (h : (samePrefix i j).Executes x r s t) :
    s.head = r.head ∧ s.reversed = r.reversed ∧
      (s.stack i).length ≤ (r.stack i).length ∧ (s.stack j).length ≤ (r.stack j).length := by
  generalize hp : samePrefix i j = p at h
  induction h with
  | done => exact ⟨rfl, rfl, le_rfl, le_rfl⟩
  | next htest hb _ ihb ihrest =>
    injection hp with _ hbody
    subst_vars
    obtain ⟨hh, ho, hi, hj⟩ := ihrest rfl
    cases hb
    simp only [discardPair, scanEdit, Edit.apply, Move.offset, Int.add_zero, Option.elim_none] at *
    rw [hh, ho]
    exact ⟨rfl, rfl,
      hi.trans (by simp [StackChange.apply, List.length_tail]),
      hj.trans (by simp [StackChange.apply, List.length_tail])⟩
  | edit | seq | yes | no => cases hp

/-- Compare two scratch records and free both stacks, keeping the equality bit. -/
private def compareAndClear {k : ℕ} (a b flag : Fin k) : Program k :=
  .seq (compareRecords a b flag) (.seq (clearStack a) (clearStack b))

private theorem compareAndClear_executes {k : ℕ} (x : Bits) (r : Registers k)
    (a b flag : Fin k) (hab : a ≠ b) (hfa : flag ≠ a) (hfb : flag ≠ b) :
    ∃ t ≤ 2 * min (r.stack a).length (r.stack b).length +
        2 * (r.stack a).length + 2 * (r.stack b).length + 4,
      (compareAndClear a b flag).Executes x r
        (putStack (putStack (putStack r a []) b []) flag
          (decide (r.stack a = r.stack b) :: r.stack flag)) t := by
  obtain ⟨s, t, hs, ht, hnil, hkeep⟩ := samePrefix_executes x a b hab r _ _ rfl rfl
  obtain ⟨hhead, hout, ha, hb⟩ := commonPrefix_effect a b hs
  have hflag : (((s.view x).2 a).isNone && ((s.view x).2 b).isNone) =
      decide (r.stack a = r.stack b) := by
    apply Bool.eq_iff_iff.mpr
    simpa [Registers.view, Bool.and_eq_true, List.head?_eq_none_iff] using hnil
  let z := putStack s flag (decide (r.stack a = r.stack b) :: r.stack flag)
  have hz : (reportEmptyPair a b flag).Executes x s z 1 := by
    simpa [reportEmptyPair, z, hflag, StackChange.apply, hkeep flag hfa hfb]
      using stack_edit x s flag
        (fun v => .push ((v.2 a).isNone && (v.2 b).isNone))
  let u := putStack z a []
  have hua : z.stack a = s.stack a := putStack_other _ _ _ _ hfa.symm
  have hub : u.stack b = s.stack b := by simp [u, z, putStack, hab.symm, hfb.symm]
  have he := Program.Executes.seq (Program.Executes.seq hs hz)
    (Program.Executes.seq (clearStack_executes x z a) (clearStack_executes x u b))
  have heq : putStack u b [] =
      putStack (putStack (putStack r a []) b []) flag
        (decide (r.stack a = r.stack b) :: r.stack flag) := by
    cases r
    cases s
    simp only [putStack, u, z] at *
    congr 1
    · funext i
      by_cases hia : i = a
      · subst i; simp [hab, hfa.symm]
      by_cases hib : i = b
      · subst i; simp [hfb.symm]
      by_cases hif : i = flag
      · subst i; simp [hfa, hfb]
      · simpa [hia, hib, hif] using hkeep i hia hib
  rw [heq, hua, hub] at he
  exact ⟨_, by omega, he⟩

/-- The pending dictionary is in encounter order. Its payloads are reversed so
that popping a frame reconstructs its little-endian identifier. -/
private def dictionaryCode (entries : List Bits) : Bits :=
  entries.flatMap (fun bs => frameBits bs.reverse)

private theorem dictionaryCode_cons (record : Bits) (entries : List Bits) :
    dictionaryCode (record :: entries) = frameBits record.reverse ++ dictionaryCode entries := by
  rfl

private theorem frameBits_length (bs : Bits) : (frameBits bs).length = 2 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp only [frameBits, List.length_cons, ih]; omega

private theorem dictionaryCode_cons_length (record : Bits) (entries : List Bits) :
    (dictionaryCode (record :: entries)).length =
      2 * record.length + 1 + (dictionaryCode entries).length := by
  simp [dictionaryCode_cons, frameBits_length]

/-- Dictionary lookup uses slots 0–6 for the pending scan, key, copies,
match flag, and unary rank. Slots 7–8 retain the dictionary and its size.
The parser and output buffers occupy higher slots. -/
private abbrev WorkCount := 24

private def lookupStep : Program WorkCount :=
  .seq (unframeStack 0 2) (.seq (copyStack 1 3 4)
    (.seq (compareAndClear 2 3 5)
      (.edit fun v => ⟨fun i => if i = 6 then (if !topTrue 5 v then .push true else .keep) else .keep, .stay, none⟩)))

private def lookupTest (v : View WorkCount) : Bool :=
  nonemptyStack 0 v && !topTrue 5 v

private def lookupDictionary : Program WorkCount :=
  .loop lookupTest lookupStep

private theorem lookupStep_executes (x : Bits) (r : Registers WorkCount)
    (record : Bits) (entries : List Bits)
    (hp : r.stack 0 = dictionaryCode (record :: entries))
    (ha : r.stack 2 = []) (hb : r.stack 3 = []) (hc : r.stack 4 = []) :
    let next := putStack (putStack r 0 (dictionaryCode entries))
      5 (decide (record = r.stack 1) :: r.stack 5)
    let z := if record = r.stack 1 then next else putStack next 6 (true :: r.stack 6)
    ∃ t ≤ 7 * record.length + 6 * (r.stack 1).length + 9,
      lookupStep.Executes x r z t := by
  dsimp only
  let u := putStack (putStack r 0 (dictionaryCode entries)) 2 record
  have hu : (unframeStack 0 2).Executes x r u (3 * record.length + 2) := by
    simpa [u, ha] using
      unframeStack_executes x r 0 2 (by decide) record.reverse (dictionaryCode entries)
        (hp.trans (dictionaryCode_cons record entries))
  let s := putStack u 3 (r.stack 1)
  have hu₁ : u.stack 1 = r.stack 1 := by simp (config := { decide := true }) [u, putStack]
  have hu₃ : u.stack 3 = [] := by simp (config := { decide := true }) [u, putStack, hb]
  have hu₄ : u.stack 4 = [] := by simp (config := { decide := true }) [u, putStack, hc]
  have hs : (copyStack 1 3 4).Executes x u s (4 * (r.stack 1).length + 2) := by
    simpa [s, hu₁, hu₃] using copyStack_executes x u 1 3 4 (by decide) (by decide) (by decide) hu₄
  obtain ⟨t, ht, he⟩ := compareAndClear_executes x s 2 3 5 (by decide) (by decide) (by decide)
  have hs₂ : s.stack 2 = record := by simp (config := { decide := true }) [s, u, putStack]
  have hs₃ : s.stack 3 = r.stack 1 := by simp [s, putStack]
  have hs₅ : s.stack 5 = r.stack 5 := by simp (config := { decide := true }) [s, u, putStack]
  rw [hs₂, hs₃, hs₅] at he
  let next := putStack (putStack r 0 (dictionaryCode entries))
    5 (decide (record = r.stack 1) :: r.stack 5)
  have hn : putStack (putStack (putStack s 2 []) 3 []) 5
      (decide (record = r.stack 1) :: r.stack 5) = next := by
    simp only [next, s, u, putStack]
    congr 1
    funext i
    by_cases h2 : i = 2
    · subst i; simp (config := { decide := true }) [ha]
    by_cases h3 : i = 3
    · subst i; simp (config := { decide := true }) [hb]
    by_cases h5 : i = 5
    · subst i; simp
    · simp [Function.update_of_ne h5, Function.update_of_ne h2, Function.update_of_ne h3]
  rw [hn] at he
  have hv : topTrue 5 (next.view x) = decide (record = r.stack 1) := by
    simp [next, topTrue, Registers.view, putStack]
  have h6 : next.stack 6 = r.stack 6 := by
    simp (config := { decide := true }) [next, putStack]
  have hlast := stack_edit x next (6 : Fin WorkCount)
    (fun v => if !topTrue 5 v then .push true else .keep)
  rw [hv, h6] at hlast
  have hres : putStack next 6
      ((if !decide (record = r.stack 1) then StackChange.push true else .keep).apply (r.stack 6)) =
      if record = r.stack 1 then next else putStack next 6 (true :: r.stack 6) := by
    by_cases hh : record = r.stack 1
    · simp [hh, StackChange.apply, putStack, ← h6]
    · simp [hh, StackChange.apply]
  rw [hres] at hlast
  refine ⟨_, ?_, Program.Executes.seq hu (Program.Executes.seq hs (Program.Executes.seq he hlast))⟩
  rw [hs₂, hs₃] at ht
  have hm := Nat.min_le_left record.length (r.stack 1).length
  omega

private theorem lookupDictionary_executes (x : Bits) (r : Registers WorkCount)
    (entries : List Bits) (offset : ℕ)
    (hp : r.stack 0 = dictionaryCode entries)
    (ha : r.stack 2 = []) (hb : r.stack 3 = []) (hc : r.stack 4 = [])
    (hf : topTrue 5 (r.view x) = false)
    (hr : r.stack 6 = List.replicate offset true) :
    ∃ z t, lookupDictionary.Executes x r z t ∧
      t ≤ (dictionaryCode entries).length * (6 * (r.stack 1).length + 17) + 1 ∧
      z.stack 6 = List.replicate (offset + entries.idxOf (r.stack 1)) true ∧
      topTrue 5 (z.view x) = decide (r.stack 1 ∈ entries) ∧
      z.stack 2 = [] ∧ z.stack 3 = [] ∧ z.stack 4 = [] ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧
      (z.stack 0).length ≤ (dictionaryCode entries).length ∧
      (z.stack 5).length ≤ (r.stack 5).length + entries.length ∧
      ∀ i, i ≠ 0 → i ≠ 5 → i ≠ 6 → z.stack i = r.stack i := by
  induction entries generalizing r offset with
  | nil =>
    have hstop : lookupTest (r.view x) = false := by
      simp [lookupTest, nonemptyStack, Registers.view, hp, dictionaryCode]
    exact ⟨r, 1, Program.Executes.done hstop, by omega, by simpa using hr,
      by simpa using hf, ha, hb, hc, rfl, rfl, by rw [hp], by simp, fun _ _ _ _ => rfl⟩
  | cons record entries ih =>
    have hgo : lookupTest (r.view x) = true := by
      unfold lookupTest
      rw [hf, Bool.not_false, Bool.and_true]
      simp only [nonemptyStack, Registers.view,
        hp, dictionaryCode_cons]
      cases h : record.reverse <;> simp [frameBits]
    obtain ⟨t, ht, he⟩ := lookupStep_executes x r record entries hp ha hb hc
    let next := putStack (putStack r 0 (dictionaryCode entries))
      5 (decide (record = r.stack 1) :: r.stack 5)
    change lookupStep.Executes x r (if record = r.stack 1 then next
      else putStack next 6 (true :: r.stack 6)) t at he
    have hp' (z : Registers WorkCount) (hz : z = next ∨ z = putStack next 6 (true :: r.stack 6)) :
        z.stack 0 = dictionaryCode entries ∧ z.head = r.head ∧ z.reversed = r.reversed ∧
        ∀ i, i ≠ 0 → i ≠ 5 → i ≠ 6 → z.stack i = r.stack i := by
      rcases hz with rfl | rfl <;> simp (config := { decide := true }) [next, putStack]
      all_goals intro i hi hj hk; simp [hi, hj, hk]
    have hcost :
        1 + t + ((dictionaryCode entries).length * (6 * (r.stack 1).length + 17) + 1) ≤
          (dictionaryCode (record :: entries)).length * (6 * (r.stack 1).length + 17) + 1 := by
      rw [dictionaryCode_cons_length, Nat.add_mul, Nat.add_mul]
      have hwide := Nat.le_mul_of_pos_right (n := 2 * record.length) (m := 6 * (r.stack 1).length + 17)
        (by omega)
      have hmore := Nat.mul_le_mul_left (2 * record.length)
        (show 4 ≤ 6 * (r.stack 1).length + 17 by omega)
      simp only [Nat.one_mul] at *
      omega
    by_cases hsame : record = r.stack 1
    · simp only [hsame, ite_true] at he
      have hfound : topTrue 5 (next.view x) = true := by simp [next, topTrue, Registers.view, putStack, hsame]
      have hstop : lookupTest (next.view x) = false := by simp [lookupTest, hfound]
      obtain ⟨hn, hh, ho, hk⟩ := hp' next (Or.inl rfl)
      refine ⟨next, 1 + t + 1, Program.Executes.next hgo he (Program.Executes.done hstop),
        ?_, ?_, ?_, ?_, ?_, ?_, hh, ho, ?_, ?_, hk⟩
      · exact (Nat.add_le_add_left (Nat.le_add_left _ _) _).trans hcost
      · simp (config := { decide := true }) [next, putStack, hsame, hr]
      · simpa [hsame] using hfound
      · exact (hk 2 (by decide) (by decide) (by decide)).trans ha
      · exact (hk 3 (by decide) (by decide) (by decide)).trans hb
      · exact (hk 4 (by decide) (by decide) (by decide)).trans hc
      · rw [hn, dictionaryCode_cons_length]; omega
      · simp [next, putStack]
    · simp only [hsame, ite_false] at he
      let s := putStack next 6 (true :: r.stack 6)
      obtain ⟨hs, hsh, hso, hk⟩ := hp' s (Or.inr rfl)
      have hflag : topTrue 5 (s.view x) = false := by
        simp (config := { decide := true }) [s, next, putStack, topTrue, Registers.view, hsame]
      have hcount : s.stack 6 = List.replicate (offset + 1) true := by
        simp [s, putStack, hr, List.replicate_succ]
      obtain ⟨z, j, hz, hj, hjrank, hjflag, hza, hzb, hzc, hzh, hzo, hpz, hfz, hzk⟩ :=
        ih s (offset + 1) hs ((hk 2 (by decide) (by decide) (by decide)).trans ha)
          ((hk 3 (by decide) (by decide) (by decide)).trans hb)
          ((hk 4 (by decide) (by decide) (by decide)).trans hc) hflag hcount
      have hkey := hk 1 (by decide) (by decide) (by decide)
      rw [hkey] at hj hjrank hjflag
      refine ⟨z, 1 + t + j, Program.Executes.next hgo he hz,
        (Nat.add_le_add_left hj _).trans hcost, ?_, ?_, hza, hzb, hzc,
        hzh.trans hsh, hzo.trans hso, hpz.trans (by rw [dictionaryCode_cons_length]; omega), ?_, fun i hi hf hr => (hzk i hi hf hr).trans (hk i hi hf hr)⟩
      · simpa [List.idxOf_cons, hsame, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using hjrank
      · simpa [Ne.symm hsame] using hjflag
      · simp (config := { decide := true }) [s, next, putStack] at hfz
        simpa [Nat.add_right_comm, Nat.add_assoc] using hfz

open Specs.JointGeometry.ReplacementReduction (CompactInputTime bounded weight)
open private eval_monotone from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Transducers

private theorem weight_eq_length {n : ℕ} (w : WordData n) :
    weight w = Specs.JointGeometry.WordDefs.length w.value := by
  change weight w = Finsupp.degree w.value
  induction w with
  | nil => rfl
  | cons p ps ih =>
    change p.2 + weight ps = Finsupp.degree (Finsupp.single p.1 p.2 + WordData.value ps)
    rw [map_add, Finsupp.degree_single, ih]

private theorem bounded_of_hasBoundedSides (d : ℕ) (a : ReplacementInput)
    (h : a.HasBoundedSides d) : bounded d a = true := by
  rcases h with ⟨h, hl, hr⟩
  simp only [bounded, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, weight_eq_length]
  refine ⟨?_, hl, hr⟩
  rintro ⟨u, v⟩ huv
  exact h (u.value, v.value) (List.mem_map_of_mem huv)

/-- Validation lets the core program use a canonical-input invariant. The
combined machine has a bound on every binary string, including malformed ones. -/
private theorem compactTime_of_validatedProgram
    (program : ℕ → Program WorkCount) (bound : ℕ → Polynomial ℕ)
    (empty : ∀ d, ∃ z t, t ≤ (bound d).eval 0 ∧
      (program d).Executes [] (Registers.empty WorkCount) z t ∧ z.reversed = [])
    (valid : ∀ d a, bounded d a = true → ∃ z t, t ≤ (bound d).eval (encodeReplacement a).length ∧
      (program d).Executes (encodeReplacement a) (Registers.empty WorkCount) z t ∧
        z.reversed.reverse = withUnaryArity (compactInput a)) :
    CompactInputTime := by
  intro d
  let f : Bits → Bits := fun x =>
    match readReplacement (checkReplacement d x) with
    | some (a, []) => withUnaryArity (compactInput a)
    | _ => []
  have hnone : readReplacement [] = none := rfl
  have hcheck : ∀ x, checkReplacement d x = [] ∨
      ∃ a, checkReplacement d x = x ∧ x = encodeReplacement a ∧ bounded d a = true := by
    intro x
    unfold checkReplacement Specs.JointGeometry.ReplacementReduction.checkReplacement
    split
    · rename_i a hread
      split
      · rename_i h
        exact Or.inr ⟨a, rfl, h.1.symm, h.2⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  have hcode (a : ReplacementInput) :
      readReplacement (encodeReplacement a) = some (a, []) := by
    simpa using JointGeometry.BinaryModel.readReplacement_encodeReplacement a []
  have hvalid (a : ReplacementInput) (ha : bounded d a = true) :
      checkReplacement d (encodeReplacement a) = encodeReplacement a := by
    simp [checkReplacement, Specs.JointGeometry.ReplacementReduction.checkReplacement, hcode, ha]
  have hempty : checkReplacement d [] = [] := rfl
  refine ⟨f, ?_, by simp [f, hempty, hnone], fun a ha => ?_⟩
  · obtain ⟨kv, mv, pv, hv⟩ := checkReplacement_time d
    obtain ⟨m, hm⟩ := JointGeometry.Transducers.structuredPrograms (program d)
    obtain ⟨k, machine, hmachine⟩ := JointGeometry.Transducers.composeMachines mv m
    refine ⟨k, machine, 2 * pv + 2 * bound d + 2, fun x => ?_⟩
    obtain ⟨sv, hsv, hmv⟩ := hv x
    have hrun : ∃ z t, t ≤ (bound d).eval x.length ∧
        (program d).Executes (checkReplacement d x) (Registers.empty WorkCount) z t ∧
        z.reversed.reverse = f x := by
      rcases hcheck x with he | ⟨a, hi, hx, ha⟩
      · obtain ⟨z, t, ht, hsteps, ho⟩ := empty d
        exact ⟨z, t, ht.trans (eval_monotone _ (Nat.zero_le _)), he.symm ▸ hsteps,
          by simp [f, he, ho, hnone]⟩
      · obtain ⟨z, t, ht, hsteps, ho⟩ := valid d a ha
        exact ⟨z, t, hx.symm ▸ ht, (hi.trans hx).symm ▸ hsteps,
          by simp [f, hx, hvalid a ha, hcode, ho]⟩
    obtain ⟨z, sc, hsc, hsteps, ho⟩ := hrun
    obtain ⟨tc, htc, hmc⟩ := hm _ _ _ hsteps
    obtain ⟨t, ht, hout⟩ := hmachine _ _ _ _ _ hmv (ho ▸ hmc)
    exact ⟨t, by simpa [Polynomial.eval_add, Polynomial.eval_mul] using
      (show t ≤ 2 * pv.eval x.length + 2 * (bound d).eval x.length + 2 by omega), hout⟩
  · simp [f, hvalid a (bounded_of_hasBoundedSides d a ha), hcode]

section DictionarySemantics

open Specs.JointGeometry.ReplacementReduction (letters renumber)

private def positiveLetters {n : ℕ} (xs : WordData n) : List (Fin n) :=
  xs.filterMap fun (i, exponent) => if exponent = 0 then none else some i

private def insertLetter {α : Type} [DecidableEq α] (dict : List α) (key : α) : List α :=
  if key ∈ dict then dict else dict ++ [key]

private theorem eraseDups_snoc {α : Type} [DecidableEq α] (xs : List α) (key : α) :
    (xs ++ [key]).eraseDups = insertLetter xs.eraseDups key := by
  rw [List.eraseDups_append]
  by_cases h : key ∈ xs <;> simp [insertLetter, h, List.removeAll, List.eraseDups_cons]

open private foldr_bits from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BinaryModel

private theorem natBits_injective : Function.Injective Nat.bits := by
  intro a b h
  simpa only [foldr_bits] using congrArg (fun bs => bs.foldr Nat.bit 0) h

private theorem idxOf_map_injective {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f) (a : α) (xs : List α) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : b = a
    · simp [h]
    · simp [show f b ≠ f a from fun he => h (hf he), h]

/-- Ranks assigned online do not change as later positive records are read. -/
private theorem stableRank {n : ℕ} (i : Fin n) (pre post : List (Fin n)) :
    ((pre.eraseDups.map (fun j : Fin n => j.val.bits)).idxOf i.val.bits) =
      ((pre ++ i :: post).eraseDups).idxOf i := by
  rw [idxOf_map_injective (fun j : Fin n => j.val.bits)
    (natBits_injective.comp Fin.val_injective) i pre.eraseDups, List.eraseDups_append]
  by_cases hi : i ∈ pre
  · rw [List.idxOf_append_of_mem (List.mem_eraseDups.mpr hi)]
  · have hpre : i ∉ pre.eraseDups := fun h => hi (List.mem_eraseDups.mp h)
    rw [List.idxOf_eq_length hpre, List.idxOf_append_of_notMem hpre]
    simp [List.removeAll, hi, List.eraseDups_cons]

private theorem renumber_eq_ranks {n : ℕ} (dict : List (Fin n)) (w : WordData n)
    (h : ∀ i ∈ positiveLetters w, i ∈ dict) :
    (renumber dict w).map (fun (i, e) => (i.val, e)) =
      w.filterMap (fun (i, e) => if e = 0 then none else some (dict.idxOf i, e)) := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i, e⟩ := p
    by_cases he : e = 0
    · simpa [renumber, he] using ih (by simpa [positiveLetters, he] using h)
    · have hi : i ∈ dict := h _ (by simp [positiveLetters, he])
      obtain ⟨j, hj⟩ : ∃ j, dict.finIdxOf? i = some j := by
        cases hf : dict.finIdxOf? i with
        | none => exact False.elim ((List.finIdxOf?_eq_none_iff.mp hf) hi)
        | some j => exact ⟨j, rfl⟩
      have hv : j.val = dict.idxOf i := by
        have hx := List.idxOf?_eq_map_finIdxOf?_val (xs := dict) (a := i)
        rw [hj] at hx
        symm
        simpa [List.idxOf?, List.idxOf, List.findIdx?_eq_some_iff_findIdx_eq] using hx
      have hp : positiveLetters ((i, e) :: ps) = i :: positiveLetters ps := by
        simp [positiveLetters, he]
      have hs := ih (fun k hk => h k (hp.symm ▸ List.mem_cons_of_mem _ hk))
      simp [renumber, he, hj, hv]
      exact hs

end DictionarySemantics

section OutputBuffer

private def hideBuffer {k : ℕ} (buffer : Fin k) (v : View k) : View k :=
  (v.1, update v.2 buffer none)

private def writesElsewhere {k : ℕ} (buffer : Fin k) : Program k → Prop
  | .edit op => ∀ v, (op v).stack buffer = .keep
  | .seq p q | .branch _ p q => writesElsewhere buffer p ∧ writesElsewhere buffer q
  | .loop _ p => writesElsewhere buffer p

/-- Redirect output edits to an unused work stack. This allows a header to be
printed first even if its value becomes known only after encoding the body. -/
private def bufferOutput {k : ℕ} (buffer : Fin k) : Program k → Program k
  | .edit op => .edit fun v =>
    let e := op (hideBuffer buffer v)
    ⟨update e.stack buffer (e.emit.elim .keep .push), e.input, none⟩
  | .seq p q => .seq (bufferOutput buffer p) (bufferOutput buffer q)
  | .branch test p q => .branch (test ∘ hideBuffer buffer) (bufferOutput buffer p) (bufferOutput buffer q)
  | .loop test p => .loop (test ∘ hideBuffer buffer) (bufferOutput buffer p)

private def buffered {k : ℕ} (buffer : Fin k) (base output : Bits) (r : Registers k) :
    Registers k :=
  { putStack r buffer (r.reversed ++ base) with reversed := output }

private theorem hideBuffer_buffered {k : ℕ} (x : Bits) (r : Registers k)
    (buf : Fin k) (base output : Bits) (he : r.stack buf = []) :
    hideBuffer buf ((buffered buf base output r).view x) = r.view x := by
  simp only [hideBuffer, buffered, putStack, Registers.view]
  congr 1
  funext i
  by_cases hi : i = buf <;> simp [hi, he]

private theorem bufferOutput_executes {k : ℕ} {x : Bits} {p : Program k}
    {r s : Registers k} {t : ℕ} (h : p.Executes x r s t)
    (buf : Fin k) (base output : Bits)
    (hp : writesElsewhere buf p) (he : r.stack buf = []) :
    s.stack buf = [] ∧
      (bufferOutput buf p).Executes x (buffered buf base output r)
        (buffered buf base output s) t := by
  induction h with
  | edit op r =>
    have hkeep : (op (r.view x)).stack buf = .keep := hp _
    have hv := hideBuffer_buffered x r buf base output he
    refine ⟨by simp [Edit.apply, hkeep, StackChange.apply, he], ?_⟩
    let edit : View k → Edit k := fun v =>
      let e := op (hideBuffer buf v)
      ⟨update e.stack buf (e.emit.elim .keep .push), e.input, none⟩
    change (Program.edit edit).Executes x _ _ _
    have hout : (edit ((buffered buf base output r).view x)).apply (buffered buf base output r) =
        buffered buf base output ((op (r.view x)).apply r) := by
      dsimp only [edit]
      rw [hv]
      simp only [buffered, putStack, Edit.apply, Option.elim_none]
      congr 1
      funext i
      by_cases hi : i = buf
      · subst i
        cases (op (r.view x)).emit <;> simp [StackChange.apply]
      · simp [Function.update_of_ne hi]
    rw [← hout]
    exact Program.Executes.edit edit _
  | seq _ _ ih ih' =>
    obtain ⟨hm, h₁⟩ := ih hp.1 he
    obtain ⟨hs, h₂⟩ := ih' hp.2 hm
    exact ⟨hs, Program.Executes.seq h₁ h₂⟩
  | yes ht _ ih =>
    obtain ⟨hs, h₁⟩ := ih hp.1 he
    exact ⟨hs, Program.Executes.yes (by simpa [Function.comp_def, hideBuffer_buffered x _ buf base output he] using ht) h₁⟩
  | no ht _ ih =>
    obtain ⟨hs, h₁⟩ := ih hp.2 he
    exact ⟨hs, Program.Executes.no (by simpa [Function.comp_def, hideBuffer_buffered x _ buf base output he] using ht) h₁⟩
  | done ht =>
    exact ⟨he, Program.Executes.done (by simpa [Function.comp_def, hideBuffer_buffered x _ buf base output he] using ht)⟩
  | next ht _ _ ih ih' =>
    obtain ⟨hm, h₁⟩ := ih hp he
    obtain ⟨hs, h₂⟩ := ih' hp hm
    exact ⟨hs, Program.Executes.next (by simpa [Function.comp_def, hideBuffer_buffered x _ buf base output he] using ht) h₁ h₂⟩

private theorem bufferUnaryAsNat_executes {k : ℕ} (x : Bits) (r : Registers k)
    (src scratch buf : Fin k) (h₁ : src ≠ scratch) (h₂ : buf ≠ src) (h₃ : buf ≠ scratch)
    (n : ℕ) (hr : r.stack src = List.replicate n true) (hs : r.stack scratch = []) :
    ∃ t ≤ 12 * n + 2, (bufferOutput buf (emitUnaryAsNat src scratch)).Executes x r
      (putStack (putStack r src []) buf ((encodeNat n).reverse ++ r.stack buf)) t := by
  let s := { putStack r buf [] with reversed := [] }
  have hsrc : s.stack src = List.replicate n true := by simp [s, putStack, h₂.symm, hr]
  have hsc : s.stack scratch = [] := by simp [s, putStack, h₃.symm, hs]
  obtain ⟨t, ht, he⟩ := JointGeometry.Transducers.emitUnaryAsNat_correct x src scratch s n h₁ hsrc hsc
  have hkeep : writesElsewhere buf (emitUnaryAsNat src scratch) := by
    simp [emitUnaryAsNat, emitNatBody, halveUnary, halveBody, emitBit, transferStack, scanTransfer,
      scanEdit, discardTop, popPush, writesElsewhere, h₂, h₃]
  obtain ⟨_, hrun⟩ := bufferOutput_executes he buf (r.stack buf) r.reversed hkeep (by simp [s, putStack])
  have hin : buffered buf (r.stack buf) r.reversed s = r := by
    simp [buffered, s, putStack]
  have hout :
      buffered buf (r.stack buf) r.reversed
        { s with stack := update s.stack src [], reversed := (encodeNat n).reverse ++ s.reversed } =
      putStack (putStack r src []) buf ((encodeNat n).reverse ++ r.stack buf) := by
    simp only [buffered, s, putStack, List.append_nil]
    congr 1
    funext i
    by_cases hi : i = buf
    · subst i; simp
    · simp [Function.update_of_ne hi]
      by_cases hsrc : i = src <;> simp [hsrc, hi]
  rw [hin, hout] at hrun
  exact ⟨t, ht, hrun⟩

end OutputBuffer

section CanonicalInput

private theorem registers_eq {k : ℕ} {r s : Registers k}
    (h : r.head = s.head) (hs : ∀ i, r.stack i = s.stack i) (ho : r.reversed = s.reversed) :
    r = s := by
  cases r
  cases s
  simp_all [funext_iff]

/-- For the validated core, the natural-number scan needs no failure flag
after it returns. Clear that flag so subsequent scans start with empty scratch. -/
private def scanNatClean {k : ℕ} (scratch dst flag : Fin k) : Program k :=
  .seq (scanNatBits scratch dst flag) (clearStack flag)

private theorem scanNatClean_executes {k : ℕ} (scratch dst flag : Fin k)
    (hsd : scratch ≠ dst) (hsf : scratch ≠ flag) (hdf : dst ≠ flag)
    (pre rest : Bits) (r : Registers k) (n : ℕ)
    (hr : r.head = pre.length) (hs : r.stack scratch = [])
    (hd : r.stack dst = []) (hf : r.stack flag = []) :
    ∃ t ≤ 4 * (encodeNat n ++ rest).length + 14,
      (scanNatClean scratch dst flag).Executes (pre ++ encodeNat n ++ rest) r
        { putStack r dst n.bits with head := (pre ++ encodeNat n).length } t := by
  let suffix := encodeNat n ++ rest
  have hp : readNat suffix = some (n, rest) := JointGeometry.BinaryModel.readNat_encodeNat n rest
  have hb : readBits suffix = some (n.bits, rest) :=
    JointGeometry.BinaryModel.readBits_frameBits n.bits rest
  obtain ⟨z, t, hsteps, ht, hscratch, hflag, _, ho, hkeep, hdecoded⟩ :=
    scanNatBits_executes scratch dst flag hsf hsd hdf suffix pre r hr hs hd
  obtain ⟨hbits, hhead⟩ := hdecoded n rest hp
  have hlen : (z.stack flag).length = 2 := by simp [hflag, hp, hb, hf]
  have he := Program.Executes.seq hsteps (clearStack_executes (pre ++ suffix) z flag)
  have hout : putStack z flag [] = { putStack r dst n.bits with head := (pre ++ encodeNat n).length } := by
    apply registers_eq
    · simp [putStack, hhead, hr]
    · intro i
      by_cases hif : i = flag
      · subst i; simp [putStack, hdf.symm, hf]
      by_cases hid : i = dst
      · subst i; simp [putStack, hdf, hbits]
      by_cases his : i = scratch
      · subst i; simp [putStack, hsf, hsd, hs, hscratch]
      · simp [putStack, hif, hid, hkeep i his hid hif]
    · exact ho
  rw [hout, hlen] at he
  use t + 5, by simpa [suffix, Nat.add_assoc] using Nat.add_le_add_right ht 5
  simpa [scanNatClean, suffix, List.append_assoc] using he

/-- Counted traversal of already decoded lists. On input strings accepted by
the validator, the count equals the number of canonical item encodings. -/
private theorem countedCanonical_executes {k : ℕ} {α μ : Type}
    (x : Bits) (count scratch flag : Fin k)
    (hcs : count ≠ scratch) (hfc : flag ≠ count)
    (item : Program k) (cost width : ℕ)
    (invariant : List α → μ → Registers k → Prop) (step : μ → α → μ)
    (hput : ∀ as m r bs, invariant as m r → invariant as m (putStack r count bs))
    (hitem : ∀ a as m r, invariant (a :: as) m r → r.stack scratch = [] → topTrue flag (r.view x) = true →
      ∃ s t, item.Executes x r s t ∧ t ≤ cost ∧ invariant as (step m a) s ∧
        s.stack count = r.stack count ∧ s.stack scratch = [] ∧ topTrue flag (s.view x) = true)
    (items : List α) (m : μ) (r : Registers k)
    (hi : invariant items m r) (hs : r.stack scratch = []) (hf : topTrue flag (r.view x) = true)
    (hc : r.stack count = items.length.bits) (hw : items.length.bits.length ≤ width) :
    ∃ z t, (readCounted count scratch flag item).Executes x r z t ∧
      t ≤ items.length * (4 * width + 6 + cost) + 1 ∧
      invariant [] (items.foldl step m) z ∧ z.stack count = [] ∧
        z.stack scratch = [] ∧ topTrue flag (z.view x) = true := by
  induction items generalizing m r with
  | nil =>
    have hc' : r.stack count = [] := by simpa using hc
    have ht : (fun v => nonemptyStack count v && topTrue flag v) (r.view x) = false := by
      simp [nonemptyStack, Registers.view, hc']
    exact ⟨r, 1, Program.Executes.done ht, by simp, hi, hc', hs, hf⟩
  | cons a items ih =>
    have hpos : 0 < (a :: items).length := List.length_pos_iff.mpr (List.cons_ne_nil _ _)
    have hnonempty : (r.stack count).head?.isSome = true := by
      rw [List.isSome_head?]
      rw [hc]
      exact fun he => (Nat.ne_of_gt hpos) (natBits_injective (by simpa using he))
    have hgo : (fun v => nonemptyStack count v && topTrue flag v) (r.view x) = true := by
      simp only [hf, Bool.and_true]
      exact hnonempty
    let s := putStack r count items.length.bits
    obtain ⟨j, hj, hdec⟩ := decrementBits_executes x r count scratch hcs hs _ hpos hc
    have hdec' : (decrementBits count scratch).Executes x r s j := by simpa [s] using hdec
    have hsi : invariant (a :: items) m s := hput _ m r _ hi
    have hss : s.stack scratch = [] := by simp [s, putStack, hcs.symm, hs]
    have hsf : topTrue flag (s.view x) = true := by
      simpa [topTrue, Registers.view, s, putStack, hfc] using hf
    obtain ⟨u, l, hu, hl, hui, huc, hus, huf⟩ := hitem a items m s hsi hss hsf
    have huw : items.length.bits.length ≤ width := by
      rw [Nat.size_eq_bits_len] at hw ⊢
      exact (Nat.size_le_size (Nat.le_succ _)).trans hw
    have huc' : u.stack count = items.length.bits := by simp [huc, s, putStack]
    obtain ⟨z, t, hz, ht, hzi, hzc, hzs, hzf⟩ := ih (step m a) u hui hus huf huc' huw
    refine ⟨z, 1 + (j + l) + t, Program.Executes.next hgo (Program.Executes.seq hdec' hu) hz,
      ?_, hzi, hzc, hzs, hzf⟩
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end CanonicalInput

section PersistentDictionary

private def prepareLookup : Program WorkCount :=
  .seq (copyStack 7 2 4) (transferStack 2 0)

private def appendKey : Program WorkCount :=
  .seq (prependFrame 1 0) (.seq (transferStack 0 7)
    (scanEdit fun i => if i = 8 then .push true else .keep))

private def rememberLetter : Program WorkCount :=
  .seq prepareLookup (.seq lookupDictionary (.seq (clearStack 0)
    (.seq (.branch (topTrue 5) (clearStack 1) appendKey) (clearStack 5))))

private theorem dictionaryCode_append (as bs : List Bits) :
    dictionaryCode (as ++ bs) = dictionaryCode as ++ dictionaryCode bs := by
  simp [dictionaryCode]

private theorem prepareLookup_executes (x : Bits) (r : Registers WorkCount)
    (h₀ : r.stack 0 = []) (h₂ : r.stack 2 = []) (h₄ : r.stack 4 = [])
    (entries : List Bits) (hd : r.stack 7 = (dictionaryCode entries).reverse) :
    prepareLookup.Executes x r (putStack r 0 (dictionaryCode entries))
      (6 * (dictionaryCode entries).length + 3) := by
  let s := putStack r 2 (dictionaryCode entries).reverse
  have hs : (copyStack 7 2 4).Executes x r s (4 * (dictionaryCode entries).length + 2) := by
    simpa [hd, h₂, s] using copyStack_executes x r 7 2 4 (by decide) (by decide) (by decide) h₄
  have hu := JointGeometry.Transducers.transferStack_correct x 2 0 s (by decide)
  have hs2 : s.stack 2 = (dictionaryCode entries).reverse := by simp [s, putStack]
  have hx : { s with stack := update (update s.stack 2 []) 0 ((s.stack 2).reverse ++ s.stack 0) } =
      putStack r 0 (dictionaryCode entries) := by
    have hs0 : s.stack 0 = [] := by simp (config := { decide := true }) [s, putStack, h₀]
    rw [hs0, hs2, List.reverse_reverse, List.append_nil]
    simp [s, putStack, ← h₂]
  rw [hx, hs2, List.length_reverse] at hu
  have he := Program.Executes.seq hs hu
  have htime : 4 * (dictionaryCode entries).length + 2 + (2 * (dictionaryCode entries).length + 1) =
      6 * (dictionaryCode entries).length + 3 := by omega
  rw [htime] at he
  exact he

private theorem appendKey_executes (x : Bits) (r : Registers WorkCount)
    (h₀ : r.stack 0 = []) (entries : List Bits)
    (hd : r.stack 7 = (dictionaryCode entries).reverse) :
    appendKey.Executes x r
      (putStack (putStack (putStack r 1 []) 7 (dictionaryCode (entries ++ [r.stack 1])).reverse)
        8 (true :: r.stack 8))
      (7 * (r.stack 1).length + 6) := by
  let s := putStack (putStack r 1 []) 0 (frameBits (r.stack 1).reverse)
  have hs : (prependFrame 1 0).Executes x r s (3 * (r.stack 1).length + 2) := by
    simpa [h₀, s] using prependFrame_executes x r 1 0 (by decide)
  let u := putStack (putStack r 1 []) 7 (dictionaryCode (entries ++ [r.stack 1])).reverse
  have hs0 : s.stack 0 = frameBits (r.stack 1).reverse := by simp [s, putStack]
  have hs7 : s.stack 7 = (dictionaryCode entries).reverse := by
    simp (config := { decide := true }) [s, putStack, hd]
  have hu := JointGeometry.Transducers.transferStack_correct x 0 7 s (by decide)
  have hx : { s with stack := update (update s.stack 0 []) 7 ((s.stack 0).reverse ++ s.stack 7) } = u := by
    have hcode : dictionaryCode (entries ++ [r.stack 1]) =
        dictionaryCode entries ++ frameBits (r.stack 1).reverse := by
      simp [dictionaryCode]
    rw [show (s.stack 0).reverse ++ s.stack 7 =
      (dictionaryCode (entries ++ [r.stack 1])).reverse by rw [hs0, hs7, hcode, List.reverse_append]]
    simp only [u, s, putStack]
    congr 1
    funext i
    by_cases hi : i = 7
    · subst i; simp
    by_cases hz : i = 0
    · subst i; simp (config := { decide := true }) [h₀]
    · simp [hi, hz]
  rw [hx, hs0, frameBits_length, List.length_reverse] at hu
  have hu8 : u.stack 8 = r.stack 8 := by simp (config := { decide := true }) [u, putStack]
  have he := Program.Executes.seq hs (Program.Executes.seq hu (pushBit_executes x u 8 true))
  rw [hu8] at he
  have htime : 3 * (r.stack 1).length + 2 + (2 * (2 * (r.stack 1).length + 1) + 1 + 1) =
      7 * (r.stack 1).length + 6 := by omega
  rw [htime] at he
  exact he

private theorem dictionaryCode_length_ge (entries : List Bits) :
    entries.length ≤ (dictionaryCode entries).length := by
  induction entries with
  | nil => simp
  | cons e es ih =>
    rw [dictionaryCode_cons_length, List.length_cons]
    omega

private theorem rememberLetter_executes (x : Bits) (r : Registers WorkCount)
    (entries : List Bits)
    (h₀ : r.stack 0 = []) (h₂ : r.stack 2 = []) (h₃ : r.stack 3 = []) (h₄ : r.stack 4 = [])
    (h₅ : r.stack 5 = []) (h₆ : r.stack 6 = [])
    (hd : r.stack 7 = (dictionaryCode entries).reverse)
    (hc : r.stack 8 = List.replicate entries.length true) :
    ∃ z t, rememberLetter.Executes x r z t ∧
      t ≤ (dictionaryCode entries).length * (6 * (r.stack 1).length + 27) +
        10 * (r.stack 1).length + 20 ∧
      z.stack 0 = [] ∧ z.stack 1 = [] ∧ z.stack 2 = [] ∧ z.stack 3 = [] ∧ z.stack 4 = [] ∧
      z.stack 5 = [] ∧ z.stack 6 = List.replicate (entries.idxOf (r.stack 1)) true ∧
      z.stack 7 = (dictionaryCode (insertLetter entries (r.stack 1))).reverse ∧
      z.stack 8 = List.replicate (insertLetter entries (r.stack 1)).length true ∧
      z.head = r.head ∧ z.reversed = r.reversed ∧ (∀ i, 9 ≤ i.val → z.stack i = r.stack i) := by
  let s := putStack r 0 (dictionaryCode entries)
  have hs := prepareLookup_executes x r h₀ h₂ h₄ entries hd
  have ha (i : Fin WorkCount) (hi : i ≠ 0) : s.stack i = r.stack i := by simp [s, putStack, hi]
  have hf : topTrue 5 (s.view x) = false := by
    simp [topTrue, Registers.view, ha 5 (by decide), h₅]
  obtain ⟨u, j, hu, hj, hur, huf, hu₂, hu₃, hu₄, huh, huo, hpend, hflags, hkeep⟩ :=
    lookupDictionary_executes x s entries 0 (by simp [s, putStack])
      ((ha 2 (by decide)).trans h₂) ((ha 3 (by decide)).trans h₃) ((ha 4 (by decide)).trans h₄)
      hf ((ha 6 (by decide)).trans h₆)
  rw [ha 1 (by decide), Nat.zero_add] at hur
  rw [ha 1 (by decide)] at hj huf
  let v := putStack u 0 []
  have hv := clearStack_executes x u 0
  have vkeep (i : Fin WorkCount) (h0 : i ≠ 0) (h5 : i ≠ 5) (h6 : i ≠ 6) :
      v.stack i = r.stack i := by
    exact (putStack_other _ _ _ _ h0).trans ((hkeep i h0 h5 h6).trans (ha i h0))
  have vk : v.stack 1 = r.stack 1 := vkeep 1 (by decide) (by decide) (by decide)
  have vt : topTrue 5 (v.view x) = decide (r.stack 1 ∈ entries) := by
    simpa (config := { decide := true }) [v, putStack, topTrue, Registers.view] using huf
  let newEntries := insertLetter entries (r.stack 1)
  let w := putStack (putStack (putStack v 1 []) 7 (dictionaryCode newEntries).reverse)
    8 (List.replicate newEntries.length true)
  have hbranch :
      ∃ l ≤ 10 * (r.stack 1).length + 7,
        (Program.branch (topTrue 5) (clearStack 1) appendKey).Executes x v w l := by
    by_cases hmem : r.stack 1 ∈ entries
    · have he : putStack v 1 [] = w := by
        refine registers_eq (by rfl) ?_ (by rfl)
        intro i
        have h7 := vkeep 7 (by decide) (by decide) (by decide)
        have h8 := vkeep 8 (by decide) (by decide) (by decide)
        by_cases hi8 : i = 8
        · subst i
          simp (config := { decide := true }) [w, newEntries, insertLetter, hmem, putStack, h8, hc]
        by_cases hi7 : i = 7
        · subst i
          simp (config := { decide := true }) [w, newEntries, insertLetter, hmem, putStack, h7, hd]
        · simp [w, putStack, hi8, hi7]
      have hex := clearStack_executes x v 1
      rw [he, vk] at hex
      exact ⟨1 + (2 * (r.stack 1).length + 1), by omega,
        Program.Executes.yes (by simp [vt, hmem]) hex⟩
    · have hex := appendKey_executes x v (by simp [v, putStack]) entries
        ((vkeep 7 (by decide) (by decide) (by decide)).trans hd)
      rw [vk, (vkeep 8 (by decide) (by decide) (by decide)).trans hc] at hex
      have hw : w = putStack
          (putStack (putStack v 1 []) 7 (dictionaryCode (entries ++ [r.stack 1])).reverse)
          8 (true :: List.replicate entries.length true) := by
        simp [w, newEntries, insertLetter, hmem, List.replicate_succ]
      rw [← hw] at hex
      exact ⟨1 + (7 * (r.stack 1).length + 6), by omega,
        Program.Executes.no (by simp [vt, hmem]) hex⟩
  obtain ⟨l, hl, hstep⟩ := hbranch
  let z := putStack w 5 []
  have hz := clearStack_executes x w 5
  have hflaglen : (w.stack 5).length ≤ entries.length := by
    simpa (config := { decide := true }) [w, v, putStack, ha 5 (by decide), h₅] using hflags
  have hrun := Program.Executes.seq hs
    (Program.Executes.seq hu (Program.Executes.seq hv (Program.Executes.seq hstep hz)))
  refine ⟨z, _, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hentrylen := dictionaryCode_length_ge entries
    rw [show 6 * (r.stack 1).length + 27 = (6 * (r.stack 1).length + 17) + 10 by omega, Nat.mul_add]
    simp only [Nat.mul_comm _ 10]
    omega
  · simp (config := { decide := true }) [z, w, v, putStack]
  · simp (config := { decide := true }) [z, w, putStack]
  · simp (config := { decide := true }) [z, w, v, putStack, hu₂]
  · simp (config := { decide := true }) [z, w, v, putStack, hu₃]
  · simp (config := { decide := true }) [z, w, v, putStack, hu₄]
  · simp [z, putStack]
  · simp (config := { decide := true }) [z, w, v, putStack, hur]
  · simp (config := { decide := true }) [z, w, putStack, newEntries]
  · simp (config := { decide := true }) [z, w, putStack, newEntries]
  · exact huh
  · exact huo
  · intro i hi
    have h0 : i ≠ 0 := fun he => (show ¬9 ≤ (0 : Fin WorkCount).val by decide) (he ▸ hi)
    have h1 : i ≠ 1 := fun he => (show ¬9 ≤ (1 : Fin WorkCount).val by decide) (he ▸ hi)
    have h5 : i ≠ 5 := fun he => (show ¬9 ≤ (5 : Fin WorkCount).val by decide) (he ▸ hi)
    have h6 : i ≠ 6 := fun he => (show ¬9 ≤ (6 : Fin WorkCount).val by decide) (he ▸ hi)
    have h7 : i ≠ 7 := fun he => (show ¬9 ≤ (7 : Fin WorkCount).val by decide) (he ▸ hi)
    have h8 : i ≠ 8 := fun he => (show ¬9 ≤ (8 : Fin WorkCount).val by decide) (he ▸ hi)
    simpa [z, w, putStack, h1, h5, h7, h8] using vkeep i h0 h5 h6

end PersistentDictionary

section CompactionProgram

private def appendFrameCode (src dest : Fin WorkCount) : Program WorkCount :=
  .seq (transferStack src 19) (.seq (prependFrame 19 21) (transferStack 21 dest))

/-- Write the count of positive records before their accumulated codes.
Slot 17 retains the complete body in reverse order. -/
private def appendWordCode : Program WorkCount :=
  .seq (bufferOutput 17 (emitUnaryAsNat 15 18))
    (.seq (transferStack 16 19) (transferStack 19 17))

private def compactRecord : Program WorkCount :=
  .seq (scanNatClean 9 1 10) (.seq (scanNatClean 9 11 10)
    (.branch (nonemptyStack 11)
      (.seq rememberLetter (.seq (bufferOutput 16 (emitUnaryAsNat 6 18))
        (.seq (appendFrameCode 11 16) (scanEdit fun i => if i = 15 then .push true else .keep))))
      (clearStack 1)))

private def compactWord : Program WorkCount :=
  .seq (scanNatClean 9 12 10) (.seq (readCounted 12 9 14 compactRecord) appendWordCode)

private def compactRule : Program WorkCount := .seq compactWord compactWord

/-- Skip the original arity and keep the rule count in binary. Its encoding
also starts the buffered body of the translated instance. -/
private def compactHeader : Program WorkCount :=
  .seq (scanNatClean 9 20 10) (.seq (clearStack 20)
    (.seq (scanNatClean 9 13 10) (.seq (copyStack 13 11 19)
      (.seq (appendFrameCode 11 17) (pushBit 14 true)))))

private def compactBody : Program WorkCount :=
  .seq compactHeader (.seq (readCounted 13 9 14 compactRule) compactRule)

private def finishCompaction : Program WorkCount :=
  .seq (copyRecord 8 18) (.seq (emitBit false)
    (.seq (emitUnaryAsNat 8 18) (.seq (transferStack 17 19) (emitStack 19))))

private def compactProgram : Program WorkCount :=
  .branch (fun v => v.1.isSome) (.seq compactBody finishCompaction) (scanEdit fun _ => .keep)

private theorem compactProgram_empty :
    compactProgram.Executes [] (Registers.empty WorkCount) (Registers.empty WorkCount) 2 := by
  unfold compactProgram
  apply Program.Executes.no (t := 1)
  · rfl
  · exact Program.Executes.edit _ _

private theorem appendFrameCode_executes (x : Bits) (r : Registers WorkCount)
    (src dest : Fin WorkCount) (ha : src ≠ 19) (hb : src ≠ 21)
    (_hc : dest ≠ 19) (hd : dest ≠ 21) (he : dest ≠ src)
    (h₁ : r.stack 19 = []) (h₂ : r.stack 21 = []) :
    (appendFrameCode src dest).Executes x r
      (putStack (putStack r src []) dest ((frameBits (r.stack src)).reverse ++ r.stack dest))
      (9 * (r.stack src).length + 6) := by
  let s := putStack (putStack r src []) 19 (r.stack src).reverse
  have hs : (transferStack src 19).Executes x r s (2 * (r.stack src).length + 1) := by
    simpa [s, putStack, h₁] using JointGeometry.Transducers.transferStack_correct x src 19 r ha
  let u := putStack (putStack r src []) 21 (frameBits (r.stack src))
  have hu : (prependFrame 19 21).Executes x s u (3 * (r.stack src).length + 2) := by
    have hsrc : s.stack 19 = (r.stack src).reverse := by simp [s, putStack]
    have hdst : s.stack 21 = [] := by simp (config := { decide := true }) [s, putStack, h₂, hb.symm]
    have hx := prependFrame_executes x s 19 21 (by decide)
    rw [hsrc, hdst, List.reverse_reverse, List.append_nil, List.length_reverse] at hx
    have hout : putStack (putStack s 19 []) 21 (frameBits (r.stack src)) = u := by
      refine registers_eq (by rfl) ?_ (by rfl)
      intro i
      by_cases hi : i = 21
      · subst i; simp [u, putStack]
      by_cases hsrc : i = 19
      · subst i; simp (config := { decide := true }) [u, s, putStack, ha.symm, h₁]
      · simp [u, s, putStack, hi, hsrc]
    rw [hout] at hx
    exact hx
  have hdest : u.stack dest = r.stack dest := by simp [u, putStack, hd, he]
  have hframe : u.stack 21 = frameBits (r.stack src) := by simp [u, putStack]
  have hz := JointGeometry.Transducers.transferStack_correct x 21 dest u hd.symm
  rw [hdest, hframe, frameBits_length] at hz
  have hx := Program.Executes.seq hs (Program.Executes.seq hu hz)
  have hout :
      { u with stack := update (update u.stack 21 []) dest ((frameBits (r.stack src)).reverse ++ r.stack dest) } =
      putStack (putStack r src []) dest ((frameBits (r.stack src)).reverse ++ r.stack dest) := by
    refine registers_eq (by rfl) ?_ (by rfl)
    intro i
    by_cases hi : i = dest
    · subst i; simp [putStack]
    by_cases hi21 : i = 21
    · subst i; simp [putStack, hd.symm, hb.symm, h₂]
    · simp [u, putStack, hi, hi21]
  rw [hout] at hx
  have htime : 2 * (r.stack src).length + 1 +
      (3 * (r.stack src).length + 2 + (2 * (2 * (r.stack src).length + 1) + 1)) =
      9 * (r.stack src).length + 6 := by omega
  rw [htime] at hx
  exact hx

private theorem finishCompaction_executes (x : Bits) (r : Registers WorkCount)
    (n : ℕ) (body : Bits)
    (hc : r.stack 8 = List.replicate n true) (hs : r.stack 18 = [])
    (htmp : r.stack 19 = []) (hb : r.stack 17 = body.reverse) :
    ∃ z t, finishCompaction.Executes x r z t ∧ t ≤ 16 * n + 4 * body.length + 7 ∧
      z.reversed = body.reverse ++ (encodeNat n).reverse ++ false :: List.replicate n true ++ r.reversed := by
  let s : Registers WorkCount := { r with reversed := List.replicate n true ++ r.reversed }
  have hcopy : (copyRecord 8 18).Executes x r s (4 * n + 2) := by
    simpa [s, hc] using JointGeometry.Transducers.copyRecord_correct x 8 18 r (by decide) hs
  let u : Registers WorkCount := {s with reversed := false :: s.reversed}
  have hem : (emitBit false).Executes x s u 1 := by
    simpa [emitBit, scanEdit, Edit.apply, StackChange.apply, Move.offset, u] using
      (Program.Executes.edit (input := x) (fun _ => ⟨fun _ => .keep, .stay, some false⟩) s)
  obtain ⟨j, hj, hnat⟩ := JointGeometry.Transducers.emitUnaryAsNat_correct x 8 18 u n
    (by decide) hc hs
  let v : Registers WorkCount :=
    { u with stack := update u.stack 8 [], reversed := (encodeNat n).reverse ++ u.reversed }
  have hv1 : v.stack 17 = body.reverse := by
    simp (config := { decide := true }) [v, u, s, hb]
  have hv2 : v.stack 19 = [] := by
    simp (config := { decide := true }) [v, u, s, htmp]
  let w := putStack (putStack v 17 []) 19 body
  have htransfer : (transferStack 17 19).Executes x v w (2 * body.length + 1) := by
    simpa [w, putStack, hv1, hv2] using
      JointGeometry.Transducers.transferStack_correct x 17 19 v (by decide)
  have he := JointGeometry.Transducers.emitStack_correct x 19 w
  have hw : w.stack 19 = body := by simp [w, putStack]
  rw [hw] at he
  refine ⟨_, _, Program.Executes.seq hcopy
    (Program.Executes.seq hem (Program.Executes.seq hnat (Program.Executes.seq htransfer he))),
      by omega, ?_⟩
  simp [w, v, u, s, putStack, List.append_assoc]

private abbrev recordScratch (i : Fin WorkCount) : Prop :=
  i.val ≤ 6 ∨ i ∈ ([9, 10, 11, 18, 19, 21] : List (Fin WorkCount))

private def recordDictionary (entries : List Bits) (r : Registers WorkCount) : Prop :=
  r.stack 7 = (dictionaryCode entries).reverse ∧
  r.stack 8 = List.replicate entries.length true ∧
  ∀ i, recordScratch i → r.stack i = []

private def recordCost (L : ℕ) : ℕ := L * (6 * L + 27) + 100 * (L + 1)

private theorem compactRecord_executes (pre tail : Bits) (key exp : ℕ)
    (r : Registers WorkCount) (entries : List Bits)
    (hh : r.head = pre.length) (hd : recordDictionary entries r)
    (hlen : (dictionaryCode entries).length ≤ pre.length) :
    let x := pre ++ encodeNat key ++ encodeNat exp ++ tail
    let es := if exp = 0 then entries else insertLetter entries key.bits
    ∃ z t, compactRecord.Executes x r z t ∧ t ≤ recordCost x.length ∧
      z.head = (pre ++ encodeNat key ++ encodeNat exp).length ∧
      recordDictionary es z ∧ (dictionaryCode es).length ≤ (pre ++ encodeNat key ++ encodeNat exp).length ∧
      z.stack 15 = (if exp = 0 then r.stack 15 else true :: r.stack 15) ∧
      z.stack 16 = (if exp = 0 then r.stack 16 else
        (encodeNat exp).reverse ++ (encodeNat (entries.idxOf key.bits)).reverse ++ r.stack 16) ∧
      z.reversed = r.reversed ∧
      ∀ i, 12 ≤ i.val → i ≠ 15 → i ≠ 16 → z.stack i = r.stack i := by
  let x := pre ++ encodeNat key ++ encodeNat exp ++ tail
  change ∃ z t, compactRecord.Executes x r z t ∧ _
  obtain ⟨hd₇, hd₈, he⟩ := hd
  let s := { putStack r 1 key.bits with head := (pre ++ encodeNat key).length }
  obtain ⟨j, hj, hscan⟩ := scanNatClean_executes (9 : Fin WorkCount) 1 10
    (by decide) (by decide) (by decide) pre (encodeNat exp ++ tail) r key hh
    (he 9 (by decide)) (he 1 (by decide)) (he 10 (by decide))
  have hscan' : (scanNatClean 9 1 10).Executes x r s j := by
    simpa [x, s, List.append_assoc] using hscan
  let u := { putStack s 11 exp.bits with head := (pre ++ encodeNat key ++ encodeNat exp).length }
  have hsk (i : Fin WorkCount) (hi : i ≠ 1) : s.stack i = r.stack i := by simp [s, putStack, hi]
  obtain ⟨l, hl, hexp⟩ := scanNatClean_executes (9 : Fin WorkCount) 11 10
    (by decide) (by decide) (by decide) (pre ++ encodeNat key) tail s exp rfl
    ((hsk 9 (by decide)).trans (he 9 (by decide))) ((hsk 11 (by decide)).trans (he 11 (by decide)))
    ((hsk 10 (by decide)).trans (he 10 (by decide)))
  have huk (i : Fin WorkCount) (hi : i ≠ 1) (hj : i ≠ 11) : u.stack i = r.stack i := by
    simp [u, putStack, hj, hsk i hi]
  have huk₁ : u.stack 1 = key.bits := by simp (config := { decide := true }) [u, s, putStack]
  have huk₁₁ : u.stack 11 = exp.bits := by simp [u, putStack]
  have hun (i : Fin WorkCount) (hi : recordScratch i) (hj : i ≠ 1) (hk : i ≠ 11) : u.stack i = [] :=
    (huk i hj hk).trans (he i hi)
  have ht₀ : j + l ≤ 8 * x.length + 28 := by simp [x] at hj hl ⊢; omega
  have hkeyLen : key.bits.length ≤ x.length := by
    simp [x, encodeNat, frameBits_length]
    omega
  have hexpLen : exp.bits.length ≤ x.length := by
    simp [x, encodeNat, frameBits_length]
    omega
  have hdLen : (dictionaryCode entries).length ≤ x.length := by simp [x]; omega
  have trank : entries.idxOf key.bits ≤ x.length :=
    List.idxOf_le_length.trans ((dictionaryCode_length_ge entries).trans hdLen)
  have hext (i : Fin WorkCount) (hi : 12 ≤ i.val) : i ≠ 1 ∧ i ≠ 11 := by
    constructor
    · intro h; exact (show ¬12 ≤ (1 : Fin WorkCount).val by decide) (h ▸ hi)
    · intro h; exact (show ¬12 ≤ (11 : Fin WorkCount).val by decide) (h ▸ hi)
  by_cases hzero : exp = 0
  · subst exp
    let z := putStack u 1 []
    have hz := clearStack_executes x u 1
    have htest : nonemptyStack 11 (u.view x) = false := by
      simp [nonemptyStack, Registers.view, huk₁₁]
    have hbranch := Program.Executes.no (p := .seq rememberLetter
      (.seq (bufferOutput 16 (emitUnaryAsNat 6 18))
        (.seq (appendFrameCode 11 16) (scanEdit fun i => if i = 15 then .push true else .keep))))
      htest hz
    have hrun := Program.Executes.seq hscan' (Program.Executes.seq hexp hbranch)
    refine ⟨z, _, hrun, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · change j + (l + (1 + (2 * (u.stack 1).length + 1))) ≤ recordCost x.length
      rw [huk₁]
      unfold recordCost
      omega
    · unfold recordDictionary
      refine ⟨?_, ?_, ?_⟩
      · simpa (config := { decide := true }) [z, putStack] using
          (huk 7 (by decide) (by decide)).trans hd₇
      · simpa (config := { decide := true }) [z, putStack] using
          (huk 8 (by decide) (by decide)).trans hd₈
      · intro i hi
        by_cases h1 : i = 1
        · subst i; simp [z, putStack]
        by_cases h11 : i = 11
        · subst i; simp (config := { decide := true }) [z, putStack, huk₁₁]
        · simpa [z, putStack, h1] using hun i hi h1 h11
    · simp only [ite_true, List.length_append]
      omega
    · simpa (config := { decide := true }) [z, putStack] using huk 15 (by decide) (by decide)
    · simpa (config := { decide := true }) [z, putStack] using huk 16 (by decide) (by decide)
    · intro i hi _ _
      obtain ⟨hn, hm⟩ := hext i hi
      simpa [z, putStack, hn] using huk i hn hm
  · obtain ⟨v, m, hv, hm, hv₀, hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇, hv₈, hvh, hvo, hvk⟩ :=
      rememberLetter_executes x u entries
        (hun 0 (by decide) (by decide) (by decide)) (hun 2 (by decide) (by decide) (by decide))
        (hun 3 (by decide) (by decide) (by decide)) (hun 4 (by decide) (by decide) (by decide))
        (hun 5 (by decide) (by decide) (by decide)) (hun 6 (by decide) (by decide) (by decide))
        ((huk 7 (by decide) (by decide)).trans hd₇) ((huk 8 (by decide) (by decide)).trans hd₈)
    rw [huk₁] at hm hv₆ hv₇ hv₈
    have hv18 : v.stack 18 = [] :=
      (hvk 18 (by decide)).trans (hun 18 (by decide) (by decide) (by decide))
    obtain ⟨b, hb, hbuf⟩ := bufferUnaryAsNat_executes x v 6 18 16
      (by decide) (by decide) (by decide) _ hv₆ hv18
    let w := putStack (putStack v 6 []) 16
      ((encodeNat (entries.idxOf key.bits)).reverse ++ v.stack 16)
    let y := putStack (putStack w 11 []) 16 ((frameBits (w.stack 11)).reverse ++ w.stack 16)
    let z := putStack y 15 (true :: y.stack 15)
    have hw19 : w.stack 19 = [] := by
      simpa (config := { decide := true }) [w, putStack] using
        (hvk 19 (by decide)).trans (hun 19 (by decide) (by decide) (by decide))
    have hw21 : w.stack 21 = [] := by
      simpa (config := { decide := true }) [w, putStack] using
        (hvk 21 (by decide)).trans (hun 21 (by decide) (by decide) (by decide))
    have hw11 : w.stack 11 = exp.bits := by
      simpa (config := { decide := true }) [w, putStack] using (hvk 11 (by decide)).trans huk₁₁
    have hframe := appendFrameCode_executes x w 11 16
      (by decide) (by decide) (by decide) (by decide) (by decide) hw19 hw21
    have hz := pushBit_executes x y 15 true
    have htest : nonemptyStack 11 (u.view x) = true := by
      have hbits : exp.bits ≠ [] :=
        fun heq => hzero (natBits_injective (by simpa using heq))
      simp [nonemptyStack, Registers.view, huk₁₁, hbits]
    have hrun := Program.Executes.seq hscan' (Program.Executes.seq hexp
      (Program.Executes.yes (q := clearStack 1) htest (Program.Executes.seq hv
        (Program.Executes.seq hbuf (Program.Executes.seq hframe hz)))))
    refine ⟨z, _, hrun, ?_, hvh, ?_, ?_, ?_, ?_, hvo, ?_⟩
    · have hbound := Nat.mul_le_mul hdLen
        (show 6 * key.bits.length + 27 ≤ 6 * x.length + 27 by omega)
      change _ ≤ recordCost x.length
      unfold recordCost
      rw [hw11]
      omega
    · simp only [hzero, ite_false, recordDictionary]
      refine ⟨?_, ?_, ?_⟩
      · simpa (config := { decide := true }) [z, y, w, putStack] using hv₇
      · simpa (config := { decide := true }) [z, y, w, putStack] using hv₈
      · intro i hi
        rcases hi with hlo | hhi
        · have hfinite : ∀ j : Fin WorkCount, j.val ≤ 6 →
              j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
          have hcases := hfinite i hlo
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (config := { decide := true }) [z, y, w, putStack, hv₀, hv₁, hv₂, hv₃, hv₄, hv₅]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhi
          rcases hhi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (config := { decide := true }) [z, y, w, putStack]
          all_goals rw [hvk _ (by decide)]; exact hun _ (by decide) (by decide) (by decide)
    · simp only [hzero, ite_false, insertLetter]
      split
      · simp only [List.length_append]; omega
      · rw [dictionaryCode_append, dictionaryCode_cons]
        simp [dictionaryCode, encodeNat, frameBits_length] at hlen ⊢
        omega
    · have h15 := (hvk 15 (by decide)).trans (huk 15 (by decide) (by decide))
      simp (config := { decide := true }) [z, y, w, putStack, hzero, h15]
    · have h16 := (hvk 16 (by decide)).trans (huk 16 (by decide) (by decide))
      simp (config := { decide := true }) [z, y, w, putStack, hzero, encodeNat, h16, (hvk 11 (by decide)).trans huk₁₁, List.append_assoc]
    · intro i hi h15 h16
      obtain ⟨hn, h11⟩ := hext i hi
      have h6 : i ≠ 6 := fun he => (show ¬12 ≤ (6 : Fin WorkCount).val by decide) (he ▸ hi)
      have hiv : 9 ≤ i.val := by omega
      simpa [z, y, w, putStack, h15, h16, h11, h6] using (hvk i hiv).trans (huk i hn h11)

private theorem appendWordCode_executes (x : Bits) (r : Registers WorkCount)
    (n : ℕ) (code : Bits)
    (hc : r.stack 15 = List.replicate n true) (hb : r.stack 16 = code.reverse)
    (hs : r.stack 18 = []) (htmp : r.stack 19 = []) :
    ∃ t ≤ 12 * n + 4 * code.length + 4, appendWordCode.Executes x r
      (putStack (putStack (putStack r 15 []) 16 []) 17
        (((encodeNat n) ++ code).reverse ++ r.stack 17)) t := by
  obtain ⟨j, hj, hnat⟩ := bufferUnaryAsNat_executes x r 15 18 17
    (by decide) (by decide) (by decide) n hc hs
  let s := putStack (putStack r 15 []) 17 ((encodeNat n).reverse ++ r.stack 17)
  let u := putStack (putStack s 16 []) 19 code
  have hs16 : s.stack 16 = code.reverse := by simp (config := { decide := true }) [s, putStack, hb]
  have hs19 : s.stack 19 = [] := by simp (config := { decide := true }) [s, putStack, htmp]
  have hu : (transferStack 16 19).Executes x s u (2 * code.length + 1) := by
    simpa [u, putStack, hs16, hs19] using JointGeometry.Transducers.transferStack_correct x 16 19 s (by decide)
  have hu19 : u.stack 19 = code := by simp [u, putStack]
  have hu17 : u.stack 17 = (encodeNat n).reverse ++ r.stack 17 := by
    simp (config := { decide := true }) [u, s, putStack]
  have hf := JointGeometry.Transducers.transferStack_correct x 19 17 u (by decide)
  rw [hu17, hu19] at hf
  have hout : { u with stack := update (update u.stack 19 []) 17 (code.reverse ++
        ((encodeNat n).reverse ++ r.stack 17)) } =
      putStack (putStack (putStack r 15 []) 16 []) 17
        ((encodeNat n ++ code).reverse ++ r.stack 17) := by
    refine registers_eq (by rfl) ?_ (by rfl)
    intro i
    by_cases hi17 : i = 17
    · subst i; simp [putStack, List.reverse_append, List.append_assoc]
    by_cases hi19 : i = 19
    · subst i; simp (config := { decide := true }) [putStack, htmp]
    by_cases hi16 : i = 16
    · subst i; simp (config := { decide := true }) [u, putStack]
    · simp [u, s, putStack, hi16, hi17, hi19]
  rw [hout] at hf
  exact ⟨_, by omega, Program.Executes.seq hnat (Program.Executes.seq hu hf)⟩

open Specs.JointGeometry.ReplacementReduction (letters renumber)

private def recordCode {n : ℕ} (p : Fin n × ℕ) : Bits :=
  encodeNat p.1.val ++ encodeNat p.2

private def rankCode (p : ℕ × ℕ) : Bits :=
  encodeNat p.1 ++ encodeNat p.2

private def rankedWord {n : ℕ} (alphabet : List (Fin n)) (w : WordData n) : List (ℕ × ℕ) :=
  w.filterMap fun (i, e) => if e = 0 then none else some (alphabet.idxOf i, e)

private theorem rankedWord_append {n : ℕ} (alphabet : List (Fin n)) (u v : WordData n) :
    rankedWord alphabet (u ++ v) = rankedWord alphabet u ++ rankedWord alphabet v := by
  simp [rankedWord]

private theorem encodeWord_ranked {n : ℕ} (alphabet : List (Fin n)) (w : WordData n)
    (h : ∀ i ∈ positiveLetters w, i ∈ alphabet) :
    encodeWord (renumber alphabet w) = encodeList rankCode (rankedWord alphabet w) := by
  unfold encodeWord encodeList
  have he := renumber_eq_ranks alphabet w h
  change ((renumber alphabet w).map (fun (i, e) => (i.val, e))) = rankedWord alphabet w at he
  rw [← he, List.length_map, List.flatMap_map]
  rfl

private theorem recordCode_length_ge {n : ℕ} (w : WordData n) :
    w.length ≤ (w.flatMap recordCode).length := by
  induction w with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, recordCode, encodeNat,
      frameBits_length]
    omega

private theorem outputWord_length_le {n : ℕ} (alphabet : List (Fin n)) (w : WordData n) (L : ℕ)
    (ha : alphabet.length ≤ L) (hw : (w.flatMap recordCode).length ≤ L) :
    ((rankedWord alphabet w).flatMap rankCode).length ≤ w.length * (4 * L + 2) := by
  induction w with
  | nil => simp [rankedWord]
  | cons p ps ih =>
    rcases p with ⟨i, e⟩
    have hidx : (alphabet.idxOf i).bits.length ≤ L :=
      (by rw [Nat.size_eq_bits_len]; exact (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans (List.idxOf_le_length.trans ha))
    simp only [List.flatMap_cons, List.length_append] at hw
    have he : e.bits.length ≤ L := by
      simp [recordCode, encodeNat, frameBits_length] at hw
      omega
    have htail := ih (by omega)
    by_cases hz : e = 0
    · change ((rankedWord alphabet ((i, e) :: ps)).flatMap rankCode).length ≤ (ps.length + 1) * _
      rw [show rankedWord alphabet ((i, e) :: ps) = rankedWord alphabet ps by simp [rankedWord, hz]]
      rw [Nat.add_mul]
      omega
    · simp only [rankedWord, List.filterMap_cons, hz, ite_false, List.flatMap_cons, List.length_append,
        rankCode, List.length_cons, encodeNat, frameBits_length]
      rw [Nat.add_mul]
      change _ + _ + ((rankedWord alphabet ps).flatMap rankCode).length ≤ _
      omega

private theorem positiveLetters_append {n : ℕ} (u v : WordData n) :
    positiveLetters (u ++ v) = positiveLetters u ++ positiveLetters v := by
  simp [positiveLetters]

private theorem insertLetter_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (xs : List α) (a : α) :
    insertLetter (xs.map f) (f a) = (insertLetter xs a).map f := by
  have hmem : f a ∈ xs.map f ↔ a ∈ xs := by
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      rwa [← hf he]
    · exact List.mem_map_of_mem
  simp only [insertLetter, hmem]
  split <;> simp

private def wordCost (L : ℕ) : ℕ :=
  4 * L + 14 + (L * (4 * L + 6 + recordCost L) + 1) +
    (12 * L + 4 * (L * (4 * L + 2)) + 4)

private theorem compactWord_executes {n : ℕ}
    (pre tail : Bits) (word : WordData n) (r : Registers WorkCount)
    (before after : List (Fin n))
    (hh : r.head = pre.length)
    (hd : recordDictionary (before.eraseDups.map (fun i : Fin n => i.val.bits)) r)
    (hdl : (dictionaryCode (before.eraseDups.map (fun i : Fin n => i.val.bits))).length ≤ pre.length)
    (hc : r.stack 12 = []) (hn : r.stack 15 = []) (hb : r.stack 16 = []) (hf : r.stack 14 = [true])
    (ha : ((before ++ positiveLetters word ++ after).eraseDups).length ≤
      (pre ++ encodeWord word ++ tail).length) :
    let x := pre ++ encodeWord word ++ tail
    let alphabet := (before ++ positiveLetters word ++ after).eraseDups
    ∃ z t, compactWord.Executes x r z t ∧ t ≤ wordCost x.length ∧
      z.head = (pre ++ encodeWord word).length ∧
      recordDictionary ((before ++ positiveLetters word).eraseDups.map (fun i : Fin n => i.val.bits)) z ∧
      (dictionaryCode ((before ++ positiveLetters word).eraseDups.map
        (fun i : Fin n => i.val.bits))).length ≤ (pre ++ encodeWord word).length ∧
      z.stack 12 = [] ∧ z.stack 15 = [] ∧ z.stack 16 = [] ∧ z.reversed = r.reversed ∧
      z.stack 17 = (encodeList rankCode (rankedWord alphabet word)).reverse ++ r.stack 17 ∧
      ∀ i, 13 ≤ i.val → i ≠ 15 → i ≠ 16 → i ≠ 17 → z.stack i = r.stack i := by
  let x := pre ++ encodeWord word ++ tail
  let alphabet := (before ++ positiveLetters word ++ after).eraseDups
  let keyBits (i : Fin n) := i.val.bits
  let header := pre ++ encodeNat word.length
  let consumed (processed : WordData n) := header ++ processed.flatMap recordCode
  let entries (processed : WordData n) := (before ++ positiveLetters processed).eraseDups.map keyBits
  let encoded (processed : WordData n) := (rankedWord alphabet processed).flatMap rankCode
  let inv (remaining processed : WordData n) (s : Registers WorkCount) : Prop :=
    processed ++ remaining = word ∧
      s.head = (consumed processed).length ∧ recordDictionary (entries processed) s ∧
      (dictionaryCode (entries processed)).length ≤ (consumed processed).length ∧
      s.stack 15 = List.replicate (rankedWord alphabet processed).length true ∧
      s.stack 16 = (encoded processed).reverse ∧ s.reversed = r.reversed ∧
      ∀ i, 13 ≤ i.val → i ≠ 15 → i ≠ 16 → s.stack i = r.stack i
  change ∃ z t, compactWord.Executes x r z t ∧ _
  have hword : encodeWord word = encodeNat word.length ++ word.flatMap recordCode := rfl
  have hkey : Function.Injective keyBits := natBits_injective.comp Fin.val_injective
  have hcount : word.length ≤ x.length := by
    have := recordCode_length_ge word
    simp only [x, hword, List.length_append]
    omega
  have hwidth : word.length.bits.length ≤ x.length := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hcount
  have hput (as m : WordData n) (s : Registers WorkCount) (bs : Bits)
      (hi : inv as m s) : inv as m (putStack s 12 bs) := by
    obtain ⟨heq, hs, ⟨hd7, hd8, hds⟩, hlebn, h15, h16, ho, hk⟩ := hi
    refine ⟨heq, hs, ⟨?_, ?_, ?_⟩, hlebn, ?_, ?_, ho, ?_⟩
    · simpa (config := { decide := true }) [putStack] using hd7
    · simpa (config := { decide := true }) [putStack] using hd8
    · intro i hi
      have hn : i ≠ 12 := fun h => (show ¬recordScratch (12 : Fin WorkCount) by decide) (h ▸ hi)
      simpa [putStack, hn] using hds i hi
    · simpa (config := { decide := true }) [putStack] using h15
    · simpa (config := { decide := true }) [putStack] using h16
    · intro i hi h15 h16
      have h : i ≠ 12 := fun h => (show ¬13 ≤ (12 : Fin WorkCount).val by decide) (h ▸ hi)
      simpa [putStack, h] using hk i hi h15 h16
  have hitem (a : Fin n × ℕ) (as m : WordData n) (s : Registers WorkCount)
      (hi : inv (a :: as) m s) (hs : s.stack 9 = []) (ht : topTrue 14 (s.view x) = true) :
      ∃ z t, compactRecord.Executes x s z t ∧ t ≤ recordCost x.length ∧ inv as (m ++ [a]) z ∧
        z.stack 12 = s.stack 12 ∧ z.stack 9 = [] ∧ topTrue 14 (z.view x) = true := by
    obtain ⟨i, e⟩ := a
    obtain ⟨hm, hhead, hdict, hlen, hcnt, hbuf, ho, hkeep⟩ := hi
    have hx : x = consumed m ++ encodeNat i.val ++ encodeNat e ++ (as.flatMap recordCode ++ tail) := by
      simp only [x, hword, consumed, header, List.append_assoc]
      rw [show word.flatMap recordCode = (m ++ (i, e) :: as).flatMap recordCode by rw [hm]]
      simp [List.flatMap_append, recordCode, List.append_assoc]
    obtain ⟨z, t, hst, ht', hzh, hzd, hzlen, hz15, hz16, hzo, hzk⟩ :=
      compactRecord_executes (consumed m) (as.flatMap recordCode ++ tail) i.val e s _ hhead hdict hlen
    rw [← hx] at hst ht'
    have hp : consumed (m ++ [(i, e)]) = consumed m ++ encodeNat i.val ++ encodeNat e := by
      simp [consumed, recordCode, List.flatMap_append, List.append_assoc]
    have ha' : (before ++ positiveLetters m ++ positiveLetters ((i, e) :: as) ++ after).eraseDups = alphabet := by
      show _ = (before ++ positiveLetters word ++ after).eraseDups
      rw [← hm, positiveLetters_append]
      simp [List.append_assoc]
    have hend : ((m ++ [(i, e)]) ++ as) = word := by simpa [List.append_assoc] using hm
    have hentry : entries (m ++ [(i, e)]) =
        if e = 0 then entries m else insertLetter (entries m) i.val.bits := by
      by_cases h0 : e = 0
      · simp [entries, positiveLetters, h0]
      have hone : positiveLetters ([(i, e)] : WordData n) = [i] := by simp [positiveLetters, h0]
      simp only [entries, h0, ite_false, positiveLetters_append, hone, ← List.append_assoc,
        eraseDups_snoc]
      exact (insertLetter_map keyBits hkey _ i).symm
    refine ⟨z, t, hst, ht', ⟨hend, hp.symm ▸ hzh, ?_, ?_, ?_, ?_, hzo.trans ho, ?_⟩,
      hzk 12 (by decide) (by decide) (by decide), hzd.2.2 9 (by decide), ?_⟩
    · rwa [hentry]
    · rwa [hentry, hp]
    · rw [rankedWord_append, List.length_append]
      by_cases h0 : e = 0 <;> simp [rankedWord, h0, hz15, hcnt, List.replicate_succ]
    · rw [show encoded (m ++ [(i, e)]) = encoded m ++ (rankedWord alphabet [(i, e)]).flatMap rankCode
        by simp [encoded, rankedWord_append]]
      by_cases h0 : e = 0
      · simp [rankedWord, h0, hz16, hbuf]
      · have htail : positiveLetters ((i, e) :: as) = i :: positiveLetters as := by simp [positiveLetters, h0]
        rw [htail, List.append_assoc (before ++ positiveLetters m)] at ha'
        have hrank : (entries m).idxOf i.val.bits = alphabet.idxOf i := by
          rw [← ha']
          exact stableRank i (before ++ positiveLetters m) (positiveLetters as ++ after)
        simp [rankedWord, rankCode, h0, hz16, hbuf, hrank, List.reverse_append, List.append_assoc]
    · intro j hj h15 h16
      exact (hzk j (by omega) h15 h16).trans (hkeep j hj h15 h16)
    · have hflag := hzk 14 (by decide) (by decide) (by decide)
      simpa [topTrue, Registers.view, hflag] using ht
  obtain ⟨j, hj, hscan⟩ := scanNatClean_executes (9 : Fin WorkCount) 12 10
    (by decide) (by decide) (by decide) pre (word.flatMap recordCode ++ tail) r word.length hh
    (hd.2.2 9 (by decide)) hc (hd.2.2 10 (by decide))
  let s : Registers WorkCount := { putStack r 12 word.length.bits with head := header.length }
  have hs : (scanNatClean 9 12 10).Executes x r s j := by
    simpa [s, header, x, hword, List.append_assoc] using hscan
  have hinit : inv word [] s := by
    refine ⟨rfl, by simp [s, consumed], ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, rfl, ?_⟩
    · simpa (config := { decide := true }) [s, putStack, entries, positiveLetters, keyBits] using hd.1
    · simpa (config := { decide := true }) [s, putStack, entries, positiveLetters, keyBits] using hd.2.1
    · intro i hi
      have hn : i ≠ 12 := fun h => (show ¬recordScratch (12 : Fin WorkCount) by decide) (h ▸ hi)
      simpa [s, putStack, hn] using hd.2.2 i hi
    · simp [consumed, header, entries, positiveLetters, keyBits, List.length_append]
      omega
    · simpa (config := { decide := true }) [s, putStack, rankedWord] using hn
    · simpa (config := { decide := true }) [s, putStack, encoded, rankedWord] using hb
    · intro i hi _ _
      have h : i ≠ 12 := fun h => (show ¬13 ≤ (12 : Fin WorkCount).val by decide) (h ▸ hi)
      simp [s, putStack, h]
  obtain ⟨u, t, hu, ht, hui, hu12, _, _⟩ :=
    countedCanonical_executes x 12 9 14 (by decide) (by decide) compactRecord (recordCost x.length)
      x.length inv (fun m a => m ++ [a]) hput hitem word [] s hinit
      (by simpa (config := { decide := true }) [s, putStack] using hd.2.2 9 (by decide))
      (by simp (config := { decide := true }) [s, putStack, topTrue, Registers.view, hf])
      (by simp [s, putStack]) hwidth
  obtain ⟨hw, huh, hud, hul, hu15, hu16, huo, huk⟩ := hui
  rw [List.append_nil] at hw
  rw [hw] at huh hud hul hu15 hu16
  obtain ⟨k, hk, hfinal⟩ := appendWordCode_executes x u _ _ hu15 hu16
    (hud.2.2 18 (by decide)) (hud.2.2 19 (by decide))
  have hcode : (encoded word).length ≤ word.length * (4 * x.length + 2) := by
    exact outputWord_length_le alphabet word x.length ha (by simp [x, hword]; omega)
  have hrankedlen : (rankedWord alphabet word).length ≤ x.length :=
    (List.length_filterMap_le _ _).trans hcount
  refine ⟨_, _, Program.Executes.seq hs (Program.Executes.seq hu hfinal), ?_, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, huo, ?_, ?_⟩
  · change _ ≤ wordCost x.length
    unfold wordCost
    have ht' := Nat.mul_le_mul_right (4 * x.length + 6 + recordCost x.length) hcount
    have hcode' := hcode.trans (Nat.mul_le_mul_right (4 * x.length + 2) hcount)
    have hj' : j ≤ 4 * x.length + 14 := by simp [x, hword] at hj ⊢; omega
    omega
  · simpa [consumed, header, hword, List.append_assoc, putStack] using huh
  · simpa (config := { decide := true }) [putStack] using hud.1
  · simpa (config := { decide := true }) [putStack, entries] using hud.2.1
  · intro i hi
    have h15 : i ≠ 15 := fun h => (show ¬recordScratch (15 : Fin WorkCount) by decide) (h ▸ hi)
    have h16 : i ≠ 16 := fun h => (show ¬recordScratch (16 : Fin WorkCount) by decide) (h ▸ hi)
    have h17 : i ≠ 17 := fun h => (show ¬recordScratch (17 : Fin WorkCount) by decide) (h ▸ hi)
    simpa [putStack, h15, h16, h17] using hud.2.2 i hi
  · simpa [consumed, header, hword, List.append_assoc] using hul
  · simpa (config := { decide := true }) [putStack] using hu12
  · simp (config := { decide := true }) [putStack]
  · simp (config := { decide := true }) [putStack]
  · simp [putStack, encodeList, encoded, alphabet, huk 17 (by decide) (by decide) (by decide)]
  · intro i hi h15 h16 h17
    simpa [putStack, h15, h16, h17] using huk i hi h15 h16

private structure WordReady {n : ℕ} (before : List (Fin n)) (pre : Bits)
    (r : Registers WorkCount) : Prop where
  head : r.head = pre.length
  dictionary : recordDictionary (before.eraseDups.map (fun i => i.val.bits)) r
  size : (dictionaryCode (before.eraseDups.map (fun i => i.val.bits))).length ≤ pre.length
  counter : r.stack 12 = []
  flag : r.stack 14 = [true]
  lengthEmpty : r.stack 15 = []
  bodyEmpty : r.stack 16 = []

private theorem wordReady_updateCounter {n : ℕ} (before : List (Fin n)) (pre : Bits)
    (r : Registers WorkCount) (bs : Bits) (hr : WordReady before pre r) :
    WordReady before pre (putStack r 13 bs) := by
  refine ⟨hr.head, ⟨?_, ?_, ?_⟩, hr.size, ?_, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) [putStack] using hr.dictionary.1
  · simpa (config := { decide := true }) [putStack] using hr.dictionary.2.1
  · intro i hi
    have hn : i ≠ 13 := fun h => (show ¬recordScratch (13 : Fin WorkCount) by decide) (h ▸ hi)
    simpa [putStack, hn] using hr.dictionary.2.2 i hi
  · simpa (config := { decide := true }) [putStack] using hr.counter
  · simpa (config := { decide := true }) [putStack] using hr.flag
  · simpa (config := { decide := true }) [putStack] using hr.lengthEmpty
  · simpa (config := { decide := true }) [putStack] using hr.bodyEmpty

private theorem compactRule_executes {n : ℕ} (pre tail : Bits) (left right : WordData n)
    (before after alphabet : List (Fin n)) (r : Registers WorkCount)
    (hr : WordReady before pre r)
    (halphabet : alphabet = (before ++ positiveLetters (left ++ right) ++ after).eraseDups)
    (hsize : alphabet.length ≤ (pre ++ encodeWord left ++ encodeWord right ++ tail).length) :
    let x := pre ++ encodeWord left ++ encodeWord right ++ tail
    ∃ z t, compactRule.Executes x r z t ∧ t ≤ 2 * wordCost x.length ∧
      WordReady (before ++ positiveLetters (left ++ right)) (pre ++ encodeWord left ++ encodeWord right) z ∧
      z.reversed = r.reversed ∧ z.stack 13 = r.stack 13 ∧
      z.stack 17 =
        (encodeWord (renumber alphabet left) ++ encodeWord (renumber alphabet right)).reverse ++ r.stack 17 := by
  let x := pre ++ encodeWord left ++ encodeWord right ++ tail
  have heqLeft : (before ++ positiveLetters left ++ (positiveLetters right ++ after)).eraseDups = alphabet := by
    simp [halphabet, positiveLetters_append, List.append_assoc]
  have heqRight : (before ++ positiveLetters left ++ positiveLetters right ++ after).eraseDups = alphabet := by
    simp [halphabet, positiveLetters_append, List.append_assoc]
  have hleft : ∀ i ∈ positiveLetters left, i ∈ alphabet := by
    intro i hi
    rw [← heqLeft, List.mem_eraseDups]
    simp [hi]
  have hright : ∀ i ∈ positiveLetters right, i ∈ alphabet := by
    intro i hi
    rw [← heqRight, List.mem_eraseDups]
    simp [hi]
  have hsl : (before ++ positiveLetters left ++ (positiveLetters right ++ after)).eraseDups.length ≤
      (pre ++ encodeWord left ++ (encodeWord right ++ tail)).length := by
    rw [heqLeft]
    simpa [List.append_assoc] using hsize
  obtain ⟨s, j, hs, hj, hsh, hsd, hsl', hs12, hs15, hs16, hso, hs17, hsk⟩ :=
    compactWord_executes pre (encodeWord right ++ tail) left r before (positiveLetters right ++ after)
      hr.head hr.dictionary hr.size hr.counter hr.lengthEmpty hr.bodyEmpty hr.flag hsl
  have hsr : (before ++ positiveLetters left ++ positiveLetters right ++ after).eraseDups.length ≤ x.length :=
    heqRight.symm ▸ hsize
  obtain ⟨z, k, hz, hk, hzh, hzd, hzl, hz12, hz15, hz16, hzo, hz17, hzk⟩ :=
    compactWord_executes (pre ++ encodeWord left) tail right s (before ++ positiveLetters left) after
      hsh hsd hsl' hs12 hs15 hs16 (by rw [hsk 14 (by decide) (by decide) (by decide) (by decide)]; exact hr.flag) hsr
  have hsteps : compactRule.Executes x r z (j + k) := by
    apply Program.Executes.seq (s := s)
    · simpa [x, List.append_assoc] using hs
    · exact hz
  have hj' : j ≤ wordCost x.length := by simpa [x, List.append_assoc] using hj
  have hk' : k ≤ wordCost x.length := hk
  refine ⟨z, j + k, hsteps, by change j + k ≤ 2 * wordCost x.length; omega, ⟨hzh, ?_, ?_, hz12, ?_, hz15, hz16⟩, hzo.trans hso, ?_, ?_⟩
  · simpa [positiveLetters_append, List.append_assoc] using hzd
  · simpa [positiveLetters_append, List.append_assoc] using hzl
  · rw [hzk 14 (by decide) (by decide) (by decide) (by decide),
      hsk 14 (by decide) (by decide) (by decide) (by decide), hr.flag]
  · exact (hzk 13 (by decide) (by decide) (by decide) (by decide)).trans
      (hsk 13 (by decide) (by decide) (by decide) (by decide))
  · rw [heqLeft, ← encodeWord_ranked alphabet left hleft] at hs17
    rw [heqRight, ← encodeWord_ranked alphabet right hright] at hz17
    simp [hz17, hs17, List.reverse_append, List.append_assoc]

private theorem compactHeader_executes (arity count : ℕ) (tail : Bits) :
    let x := encodeNat arity ++ encodeNat count ++ tail
    let pre := encodeNat arity ++ encodeNat count
    ∃ z t, compactHeader.Executes x (Registers.empty WorkCount) z t ∧
      t ≤ 24 * x.length + 40 ∧ WordReady ([] : List (Fin arity)) pre z ∧
      z.reversed = [] ∧ z.stack 13 = count.bits ∧ z.stack 17 = (encodeNat count).reverse := by
  let x := encodeNat arity ++ encodeNat count ++ tail
  let r := Registers.empty WorkCount
  let pre := encodeNat arity ++ encodeNat count
  change ∃ z t, compactHeader.Executes x r z t ∧ _
  let s := { putStack r 20 arity.bits with head := (encodeNat arity).length }
  obtain ⟨j, hj, hs⟩ := scanNatClean_executes (9 : Fin WorkCount) 20 10
    (by decide) (by decide) (by decide) [] (encodeNat count ++ tail) r arity rfl rfl rfl rfl
  have hs' : (scanNatClean 9 20 10).Executes x r s j := by
    simpa [x, s, List.append_assoc] using hs
  let u := putStack s 20 []
  have hu := clearStack_executes x s 20
  let v := { putStack u 13 count.bits with head := pre.length }
  obtain ⟨k, hk, hv⟩ := scanNatClean_executes (9 : Fin WorkCount) 13 10
    (by decide) (by decide) (by decide) (encodeNat arity) tail u count rfl
    rfl rfl rfl
  have hv' : (scanNatClean 9 13 10).Executes x u v k := hv
  let w := putStack v 11 count.bits
  have hw : (copyStack 13 11 19).Executes x v w (4 * count.bits.length + 2) := by
    have hv13 : v.stack 13 = count.bits := by simp [v, putStack]
    have hv11 : v.stack 11 = [] := by simp (config := { decide := true }) [v, u, s, r, putStack, Registers.empty]
    simpa [hv13, hv11, w] using copyStack_executes x v 13 11 19 (by decide) (by decide) (by decide)
      (by simp (config := { decide := true }) [v, u, s, r, putStack, Registers.empty])
  let y := putStack (putStack w 11 []) 17 (encodeNat count).reverse
  have hy : (appendFrameCode 11 17).Executes x w y (9 * count.bits.length + 6) := by
    have hw11 : w.stack 11 = count.bits := by simp [w, putStack]
    have hw17 : w.stack 17 = [] := by simp (config := { decide := true }) [w, v, u, s, r, putStack, Registers.empty]
    simpa [hw11, hw17, encodeNat, y] using appendFrameCode_executes x w 11 17
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp (config := { decide := true }) [w, v, u, s, r, putStack, Registers.empty])
      (by simp (config := { decide := true }) [w, v, u, s, r, putStack, Registers.empty])
  let z := putStack y 14 [true]
  have hz : (pushBit 14 true).Executes x y z 1 := by
    have hy14 : y.stack 14 = [] := by simp (config := { decide := true }) [y, w, v, u, s, r, putStack, Registers.empty]
    simpa [z, hy14] using pushBit_executes x y 14 true
  have hrun := Program.Executes.seq hs' (Program.Executes.seq hu
    (Program.Executes.seq hv' (Program.Executes.seq hw (Program.Executes.seq hy hz))))
  refine ⟨z, _, hrun, ?_, ⟨rfl, ⟨?_, ?_, ?_⟩, by simp [dictionaryCode], ?_, ?_, ?_, ?_⟩,
    rfl, ?_, ?_⟩
  · have hs20 : s.stack 20 = arity.bits := by simp [s, putStack]
    change _ ≤ 24 * x.length + 40
    rw [hs20]
    simp only [x, encodeNat, frameBits_length, List.length_append] at hj hk ⊢
    omega
  all_goals simp (config := { decide := true }) [z, y, w, v, u, s, r, putStack, Registers.empty, dictionaryCode]
  intro i hi
  have h12 : i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 17 ∧ i ≠ 20 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      subst i <;> exact (by decide : ¬ recordScratch _) hi
  obtain ⟨h13, h14, h17, _⟩ := h12
  by_cases h11 : i = 11
  · subst i; simp (config := { decide := true })
  · simp [h11, h13, h14, h17]

private abbrev RuleData (n : ℕ) := WordData n × WordData n

private def ruleCode {n : ℕ} (p : RuleData n) : Bits :=
  encodeWord p.1 ++ encodeWord p.2

private def ruleRecords {n : ℕ} (rules : List (RuleData n)) : WordData n :=
  rules.flatMap fun p => p.1 ++ p.2

private def rankedRuleCode {n : ℕ} (alphabet : List (Fin n)) (p : RuleData n) : Bits :=
  encodeWord (renumber alphabet p.1) ++ encodeWord (renumber alphabet p.2)

private theorem ruleRecords_length_le {n : ℕ} (rules : List (RuleData n)) :
    (ruleRecords rules).length ≤ (rules.flatMap ruleCode).length := by
  induction rules with
  | nil => rfl
  | cons p rest ih =>
    have hl := recordCode_length_ge p.1
    have hr := recordCode_length_ge p.2
    simp only [ruleRecords, List.flatMap_cons, List.length_append] at ih ⊢
    simp only [ruleCode, encodeWord, encodeList, List.length_append]
    change _ ≤ ((encodeNat p.1.length).length + (p.1.flatMap recordCode).length) +
      ((encodeNat p.2.length).length + (p.2.flatMap recordCode).length) + _
    omega

private theorem ruleCount_length_le {n : ℕ} (rules : List (RuleData n)) :
    rules.length ≤ (rules.flatMap ruleCode).length := by
  induction rules with
  | nil => simp
  | cons p rest ih =>
    have hnonempty : 0 < (ruleCode p).length := by
      simp only [ruleCode, encodeWord, encodeList, List.length_append, encodeNat, frameBits_length]
      omega
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem eraseDups_length_le {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ ((eraseDups_length_le _).trans (List.length_filter_le _ _))
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem replacementCode_eq (a : ReplacementInput) :
    encodeReplacement a = encodeNat a.arity ++ encodeNat a.rules.length ++
      a.rules.flatMap ruleCode ++ encodeWord a.left ++ encodeWord a.right := by
  simp [encodeReplacement, encodeList, List.append_assoc]
  rfl

private theorem alphabet_length_le (a : ReplacementInput) :
    (letters a).length ≤ (encodeReplacement a).length := by
  let f : WordData a.arity := ruleRecords a.rules ++ a.left ++ a.right
  have hb := ruleRecords_length_le a.rules
  have hl := recordCode_length_ge a.left
  have hr := recordCode_length_ge a.right
  have hf : f.length ≤ (encodeReplacement a).length := by
    rw [replacementCode_eq]
    simp only [f, encodeWord, encodeList, List.length_append]
    change _ ≤ _ + _ + (a.rules.flatMap ruleCode).length +
      ((encodeNat a.left.length).length + (a.left.flatMap recordCode).length) +
      ((encodeNat a.right.length).length + (a.right.flatMap recordCode).length)
    omega
  have he : (letters a).length ≤ (positiveLetters f).length :=
    eraseDups_length_le _
  exact he.trans ((List.length_filterMap_le _ _).trans hf)

private theorem compactRules_executes {n : ℕ} (pre tail : Bits) (rules : List (RuleData n))
    (after alphabet : List (Fin n)) (r : Registers WorkCount)
    (hr : WordReady ([] : List (Fin n)) pre r) (hc : r.stack 13 = rules.length.bits)
    (halphabet : alphabet = (positiveLetters (ruleRecords rules) ++ after).eraseDups)
    (ha : alphabet.length ≤ (pre ++ rules.flatMap ruleCode ++ tail).length) :
    let x := pre ++ rules.flatMap ruleCode ++ tail
    ∃ z t, (readCounted 13 9 14 compactRule).Executes x r z t ∧
      t ≤ x.length * (4 * x.length + 6 + 2 * wordCost x.length) + 1 ∧
      WordReady (positiveLetters (ruleRecords rules)) (pre ++ rules.flatMap ruleCode) z ∧
      z.reversed = r.reversed ∧
      z.stack 17 = (rules.flatMap (rankedRuleCode alphabet)).reverse ++ r.stack 17 := by
  let x := pre ++ rules.flatMap ruleCode ++ tail
  let consumed (rs : List (RuleData n)) := pre ++ rs.flatMap ruleCode
  let keys (rs : List (RuleData n)) := positiveLetters (ruleRecords rs)
  let inv (remaining processed : List (RuleData n)) (s : Registers WorkCount) :=
    processed ++ remaining = rules ∧ WordReady (keys processed) (consumed processed) s ∧
      s.reversed = r.reversed ∧
      s.stack 17 = (processed.flatMap (rankedRuleCode alphabet)).reverse ++ r.stack 17
  have hkeyAppend (rs ss : List (RuleData n)) : keys (rs ++ ss) = keys rs ++ keys ss := by
    simp [keys, ruleRecords, positiveLetters_append]
  have hstep (a : RuleData n) (as m : List (RuleData n)) (s : Registers WorkCount)
      (hi : inv (a :: as) m s) (_hs : s.stack 9 = []) (_hf : topTrue 14 (s.view x) = true) :
      ∃ z t, compactRule.Executes x s z t ∧ t ≤ 2 * wordCost x.length ∧
        inv as (m ++ [a]) z ∧ z.stack 13 = s.stack 13 ∧ z.stack 9 = [] ∧
        topTrue 14 (z.view x) = true := by
    obtain ⟨hm, hready, ho, hbuf⟩ := hi
    obtain ⟨l, r'⟩ := a
    have hx : x = consumed m ++ encodeWord l ++ encodeWord r' ++ (as.flatMap ruleCode ++ tail) := by
      simp [x, consumed, ← hm, ruleCode, List.append_assoc]
    have hal : alphabet = (keys m ++ positiveLetters (l ++ r') ++ (keys as ++ after)).eraseDups := by
      rw [halphabet, ← hm, show positiveLetters (ruleRecords (m ++ (l, r') :: as)) =
        keys (m ++ (l, r') :: as) by rfl, hkeyAppend]
      simp [keys, ruleRecords, positiveLetters_append, List.append_assoc]
    obtain ⟨z, t, hz, ht, hzr, hzo, hzc, hzbuf⟩ :=
      compactRule_executes (consumed m) (as.flatMap ruleCode ++ tail) l r'
        (keys m) (keys as ++ after) alphabet s hready hal (hx ▸ ha)
    rw [← hx] at hz ht
    refine ⟨z, t, hz, ht, ⟨by simpa [List.append_assoc] using hm, ?_, hzo.trans ho, ?_⟩,
      hzc, hzr.dictionary.2.2 9 (by decide), ?_⟩
    · simpa [hkeyAppend, keys, consumed, ruleRecords, ruleCode, positiveLetters_append, List.append_assoc] using hzr
    · simp [hzbuf, hbuf, rankedRuleCode, List.reverse_append, List.append_assoc]
    · simp [topTrue, Registers.view, hzr.flag]
  have hbound : rules.length ≤ x.length := by
    have := ruleCount_length_le rules
    simp only [x, List.length_append]
    omega
  have hwidth : rules.length.bits.length ≤ x.length := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hbound
  have hinit : inv rules [] r := ⟨rfl, by simpa [keys, consumed, ruleRecords, positiveLetters] using hr, rfl, by simp⟩
  obtain ⟨z, t, hz, ht, hzi, _, _, _⟩ := countedCanonical_executes x 13 9 14
    (by decide) (by decide) compactRule (2 * wordCost x.length) x.length inv (fun m a => m ++ [a])
    (fun as m s bs ⟨h, hready, ho, hb⟩ => ⟨h, wordReady_updateCounter _ _ _ _ hready, ho,
      by simpa (config := { decide := true }) [putStack] using hb⟩)
    hstep rules [] r hinit (hr.dictionary.2.2 9 (by decide))
    (by simp [topTrue, Registers.view, hr.flag]) hc hwidth
  obtain ⟨he, hready, ho, hb⟩ := hzi
  rw [List.append_nil] at he
  rw [he] at hready hb
  exact ⟨z, t, hz, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hbound) _), hready, ho, hb⟩

private def compactBodyCode (a : ReplacementInput) : Bits :=
  encodeNat a.rules.length ++ a.rules.flatMap (rankedRuleCode (letters a)) ++
    encodeWord (renumber (letters a) a.left) ++ encodeWord (renumber (letters a) a.right)

private theorem compactCode_eq (a : ReplacementInput) :
    withUnaryArity (compactInput a) = List.replicate (letters a).length true ++
      [false] ++ encodeNat (letters a).length ++ compactBodyCode a := by
  simp [withUnaryArity, Specs.JointGeometry.ReplacementReduction.withUnaryArity, compactInput,
    Specs.JointGeometry.ReplacementReduction.compactInput, encodeReplacement, encodeList,
    encodePair, compactBodyCode, List.flatMap_map, List.append_assoc]
  rfl

private def compactBodyCost (L : ℕ) : ℕ :=
  (24 * L + 40) + (L * (4 * L + 6 + 2 * wordCost L) + 1) + 2 * wordCost L

private theorem compactBody_executes (a : ReplacementInput) :
    let x := encodeReplacement a
    ∃ z t, compactBody.Executes x (Registers.empty WorkCount) z t ∧
      t ≤ compactBodyCost x.length ∧ z.reversed = [] ∧
      z.stack 8 = List.replicate (letters a).length true ∧
      z.stack 17 = (compactBodyCode a).reverse ∧ z.stack 18 = [] ∧ z.stack 19 = [] := by
  let x := encodeReplacement a
  let tail := encodeWord a.left ++ encodeWord a.right
  let header := encodeNat a.arity ++ encodeNat a.rules.length
  let inputRules := a.rules.flatMap ruleCode
  let after := positiveLetters (a.left ++ a.right)
  let before := positiveLetters (ruleRecords a.rules)
  have hx : x = header ++ inputRules ++ tail := by
    simp [x, replacementCode_eq, header, inputRules, tail, List.append_assoc]
  have halphabet : letters a = (before ++ after).eraseDups := by
    simp [letters, ruleRecords, before, after, positiveLetters_append, List.append_assoc]
    rfl
  obtain ⟨u, j, hu, hj, hur, huo, hut, hub⟩ :=
    compactHeader_executes a.arity a.rules.length (inputRules ++ tail)
  have hx' : header ++ (inputRules ++ tail) = x := by simp [hx, List.append_assoc]
  change compactHeader.Executes (header ++ (inputRules ++ tail)) _ _ _ at hu
  change j ≤ 24 * (header ++ (inputRules ++ tail)).length + 40 at hj
  rw [hx'] at hu hj
  have hsize : (letters a).length ≤ x.length := alphabet_length_le a
  obtain ⟨s, k, hs, hk, hsr, hso, hsb⟩ :=
    compactRules_executes header tail a.rules after (letters a) u hur hut halphabet (hx ▸ hsize)
  rw [← hx] at hs hk
  have hs' : (letters a).length ≤ (header ++ inputRules ++ encodeWord a.left ++ encodeWord a.right ++ []).length := by
    simpa [hx, tail, List.append_assoc] using hsize
  have hkeys : letters a = (before ++ positiveLetters (a.left ++ a.right) ++ []).eraseDups := by
    simpa [after] using halphabet
  obtain ⟨z, l, hz, hl, hzr, hzo, _, hzb⟩ :=
    compactRule_executes (header ++ inputRules) [] a.left a.right before [] (letters a) s hsr hkeys hs'
  have hq : header ++ inputRules ++ encodeWord a.left ++ encodeWord a.right ++ [] = x := by
    simp [hx, tail, List.append_assoc]
  rw [hq] at hz hl
  refine ⟨z, _, Program.Executes.seq hu (Program.Executes.seq hs hz), ?_,
    hzo.trans (hso.trans huo), ?_, ?_, hzr.dictionary.2.2 18 (by decide), hzr.dictionary.2.2 19 (by decide)⟩
  · change _ ≤ compactBodyCost x.length
    unfold compactBodyCost
    omega
  · simpa [← halphabet, after] using hzr.dictionary.2.1
  · simp [compactBodyCode, hzb, hsb, hub, List.reverse_append, List.append_assoc]

private theorem stack_length_le_steps {k : ℕ} {x : Bits} {p : Program k}
    {r s : Registers k} {t : ℕ} (h : p.Executes x r s t) (i : Fin k) :
    (s.stack i).length ≤ (r.stack i).length + t := by
  induction h with
  | edit op r =>
    change ((op (r.view x)).stack i |>.apply (r.stack i)).length ≤ _
    cases (op (r.view x)).stack i <;> simp [StackChange.apply, List.length_tail]
    omega
  | seq _ _ h₁ h₂ | next _ _ _ h₁ h₂ => omega
  | yes _ _ ih | no _ _ ih => omega
  | done => simp

private theorem compactProgram_executes (a : ReplacementInput) :
    let x := encodeReplacement a
    ∃ z t, compactProgram.Executes x (Registers.empty WorkCount) z t ∧
      t ≤ 21 * compactBodyCost x.length + 8 ∧
      z.reversed.reverse = withUnaryArity (compactInput a) := by
  let x := encodeReplacement a
  obtain ⟨s, j, hbody, hj, ho, hc, hb, hs, ht⟩ := compactBody_executes a
  have hbodylen : (compactBodyCode a).length ≤ j := by
    simpa [hb, Registers.empty] using stack_length_le_steps hbody 17
  have harity : (letters a).length ≤ j := by
    simpa [hc, Registers.empty] using stack_length_le_steps hbody 8
  obtain ⟨z, k, hz, hk, hfinished⟩ :=
    finishCompaction_executes x s (letters a).length (compactBodyCode a) hc hs ht hb
  have hnonempty : (encodeReplacement a).head?.isSome = true := by
    have h : encodeReplacement a ≠ [] := by
      rw [replacementCode_eq]
      intro hn
      have hm : (encodeNat a.arity).length = 0 := by
        have := congrArg List.length hn
        simp only [List.length_append, List.length_nil] at this
        omega
      simp [encodeNat, frameBits_length] at hm
    simpa only [List.isSome_head?] using h
  refine ⟨z, 1 + (j + k), ?_, by omega, ?_⟩
  · apply Program.Executes.yes (p := .seq compactBody finishCompaction) (q := scanEdit fun _ => .keep)
    · simpa [Registers.view, Registers.empty, List.head?_eq_getElem?] using hnonempty
    · exact Program.Executes.seq hbody hz
  · rw [hfinished, ho, compactCode_eq]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]

private noncomputable def compactPolynomial : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let R := X * (6 * X + 27) + 100 * (X + 1)
  let W := 4 * X + 14 + (X * (4 * X + 6 + R) + 1) + (12 * X + 4 * (X * (4 * X + 2)) + 4)
  21 * ((24 * X + 40) + (X * (4 * X + 6 + 2 * W) + 1) + 2 * W) + 8

private theorem compactPolynomial_eval (L : ℕ) :
    compactPolynomial.eval L = 21 * compactBodyCost L + 8 := by
  simp [compactPolynomial, compactBodyCost, wordCost, recordCost, Polynomial.eval_add,
    Polynomial.eval_mul]

/-- Compact alphabets for validated replacement instances in polynomial bit time. -/
theorem compactInput_time : CompactInputTime := by
  apply compactTime_of_validatedProgram (fun _ => compactProgram) (fun _ => compactPolynomial)
  · intro _
    exact ⟨Registers.empty WorkCount, 2, by rw [compactPolynomial_eval]; decide,
      compactProgram_empty, rfl⟩
  · intro _ a _
    obtain ⟨z, t, hsteps, ht, houtput⟩ := compactProgram_executes a
    exact ⟨z, t, by rwa [compactPolynomial_eval], hsteps, houtput⟩

end CompactionProgram

end JointGeometry.ReplacementReduction
